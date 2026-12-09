package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

/**
 * Early-exit vectorization of search loops: trial division
 * (while (d * d <= x) { if (x % d == 0) ...; d++; }) and scans
 * (while (a[i] < pivot) i++).
 *
 * In a search loop (SearchLoop) an iteration depends on nothing but its
 * induction variable d. A new loop in front of the header evaluates the exit
 * conditions of the iterations d, d+s, d+2s, d+3s in one vector kernel
 * (LaneKernel) and skips ahead by 4s while none of them holds. Otherwise it
 * enters the original loop at the first lane j whose condition holds, with
 * d + js, and the original loop leaves through the right exit, normally at
 * once. That branch is easy to predict, whereas a scan's own exit test goes
 * either way at random.
 */
public final class SkipAhead {
    /** Iterations tested per step of the new loop. */
    static final int LANES = 4;
    /** Nibble m: the lowest set bit of the 4-bit mask m, or 4 for m = 0. */
    private static final long FIRST_LANE = firstLaneTable();

    private SkipAhead() {}

    public static boolean run(Function f) {
        boolean changed = false;
        Set<BasicBlock> done = new HashSet<>();
        while (true) {
            SearchLoop loop = SearchLoop.find(f, done);
            if (loop == null) break;
            done.add(loop.header);
            if (transform(loop)) changed = true;
        }
        return changed;
    }

    private static long firstLaneTable() {
        long table = 0;
        for (int m = 0; m < 1 << LANES; m++) {
            long lane = m == 0 ? LANES : Integer.numberOfTrailingZeros(m);
            table |= lane << (4 * m);
        }
        return table;
    }

    private static boolean transform(SearchLoop loop) {
        Function function = loop.function;
        BasicBlock header = loop.header;
        Instruction iv = loop.iv;
        long step = loop.step;
        BasicBlock pre = null;
        for (BasicBlock p : function.predecessors().get(header)) {
            if (!loop.body.contains(p)) pre = p;
        }
        LaneKernel k = LaneKernel.build(loop);
        if (k == null) return false;

        // skip:   dk = phi [d0, pre], [next, skip]
        //         mask = kernel(dk, invariants...)
        //         next = dk + 4s
        //         br mask == 0, skip, found
        // found:  lane = lowest set bit of mask (nibble 'mask' of FIRST_LANE)
        //         br header                        (the header's d is dk + lane * s)
        // The back edge does not wait for the kernel (next depends on dk only),
        // and the lane is found only on the way out.
        BasicBlock skip = function.newBlock(header.name + ".skip");
        Instruction dk = Instruction.phi(Ty.I32);
        skip.append(dk);
        List<Value> args = new ArrayList<>();
        args.add(dk);
        args.addAll(k.args().subList(1, k.args().size()));
        Instruction lanes = Instruction.kernel(Ty.I32, k.text(), args);
        skip.append(lanes);
        Instruction next = Instruction.binary(Op.ADD, dk, Const.i32(LANES * step));
        skip.append(next);
        Instruction stay = Instruction.icmp("eq", lanes, Const.i32(0));
        skip.append(stay);
        BasicBlock found = function.newBlock(header.name + ".found");
        skip.append(Instruction.condbr(stay, skip, found));
        Instruction shift = Instruction.cast(Op.ZEXT, Instruction.binary(Op.SHL, lanes, Const.i32(2)), Ty.I64);
        found.append((Instruction) shift.op(0));
        found.append(shift);
        Instruction nibble = Instruction.binary(Op.LSHR, Const.of(Ty.I64, FIRST_LANE), shift);
        found.append(nibble);
        Instruction low = Instruction.cast(Op.TRUNC, nibble, Ty.I32);
        found.append(low);
        Instruction lane = Instruction.binary(Op.AND, low, Const.i32(15));
        found.append(lane);
        Value moved = lane;
        if (Math.abs(step) != 1) {
            Instruction scaled = Instruction.binary(Op.MUL, lane, Const.i32(Math.abs(step)));
            found.append(scaled);
            moved = scaled;
        }
        Instruction entry = Instruction.binary(step > 0 ? Op.ADD : Op.SUB, dk, moved);
        found.append(entry);
        found.append(Instruction.br(header));
        dk.addIncoming(iv.incoming(pre), pre);
        dk.addIncoming(next, skip);
        function.blocks.add(function.blocks.indexOf(header), skip);
        function.blocks.add(function.blocks.indexOf(header), found);

        List<BasicBlock> targets = pre.terminator().targets;
        for (int t = 0; t < targets.size(); t++) {
            if (targets.get(t) == header) targets.set(t, skip);
        }
        int slot = iv.targets.indexOf(pre);
        iv.setOperand(slot, entry);
        iv.targets.set(slot, found);
        return true;
    }
}
