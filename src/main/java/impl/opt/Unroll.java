package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * Unrolling of counted single-block loops.
 *
 * Under clang -O0 every loop-carried value goes through a stack slot once
 * per iteration (a store at the latch, a load at the header), which puts a
 * store-to-load forwarding delay on each recurrence. In a block of k
 * iterations the carried values stay in registers in between, and the
 * induction variable and branch overhead is paid once.
 *
 * Shape: a block B that is its own latch, ending in
 *   i' = add i, c   (c > 0, i a phi of B)
 *   condbr (icmp slt/sle i', n), B, exit   (n defined outside B)
 * Result:
 *   guard:  if i + (k-1)c < n (in i64, so no wrap is possible) goto U else B
 *   U:      k copies of the body; same test on the last i' -> U, else rest
 *   rest:   the original test on the last i' -> B (remaining iterations) or exit
 * B stays as the loop for the remaining iterations. The i64 test admits
 * exactly the k iterations the original would run, without overflow.
 */
public final class Unroll {
    private static final int FOUR = 40;
    private static final int TWO = 100;

    private Unroll() {}

    public static boolean run(Function f) {
        boolean changed = false;
        for (BasicBlock b : new ArrayList<>(f.blocks)) changed |= unroll(f, b);
        return changed;
    }

    private static boolean unroll(Function f, BasicBlock b) {
        Instruction term = b.terminator();
        if (term == null || term.op != Op.CONDBR) return false;
        boolean loopOnTrue = term.targets.get(0) == b;
        if (loopOnTrue == (term.targets.get(1) == b)) return false;
        BasicBlock exit = term.targets.get(loopOnTrue ? 1 : 0);
        if (!(term.op(0) instanceof Instruction cmp) || cmp.op != Op.ICMP || cmp.block != b) return false;
        String pred = loopOnTrue ? cmp.pred : Fold.inverse(cmp.pred);
        if (!pred.equals("slt") && !pred.equals("sle")) return false;
        if (!(cmp.op(0) instanceof Instruction step) || step.op != Op.ADD || step.block != b) return false;
        if (!(step.op(0) instanceof Instruction iv) || iv.op != Op.PHI || iv.block != b || iv.ty != Ty.I32) return false;
        if (!(step.op(1) instanceof Const c) || c.value <= 0 || c.value > 1 << 16) return false;
        Value bound = cmp.op(1);
        if (bound instanceof Instruction bi && bi.block == b) return false;
        List<BasicBlock> preds = f.predecessors().get(b);
        if (preds.size() != 2 || preds.contains(exit)) return false;
        BasicBlock pre = preds.get(0) == b ? preds.get(1) : preds.get(0);
        if (pre == b || iv.incoming(b) != step) return false;

        List<Instruction> phis = b.phis();
        List<Instruction> body = new ArrayList<>();
        for (Instruction i : b.insts) {
            if (i.op == Op.ALLOCA) return false;
            if (i.op != Op.PHI && i != term) body.add(i);
            // Values of B may leave B only through phis of exit, on the edge from B.
            for (Instruction u : i.users) {
                if (u.block == b) continue;
                if (u.block != exit || u.op != Op.PHI) return false;
                for (int k = 0; k < u.numOps(); k++) {
                    if (u.op(k) == i && u.targets.get(k) != b) return false;
                }
            }
        }
        int k = body.size() <= FOUR ? 4 : body.size() <= TWO ? 2 : 0;
        if (k == 0) return false;

        BasicBlock guard = f.newBlock(b.name + ".unroll.guard");
        BasicBlock loop = f.newBlock(b.name + ".unroll");
        BasicBlock rest = f.newBlock(b.name + ".unroll.rest");
        int at = f.blocks.indexOf(b);
        f.blocks.addAll(at, List.of(guard, loop, rest));

        // pre -> guard -> (loop | B)
        List<BasicBlock> targets = pre.terminator().targets;
        for (int t = 0; t < targets.size(); t++) {
            if (targets.get(t) == b) targets.set(t, guard);
        }
        b.replacePhiIncomingBlock(pre, guard);
        Instruction wideBound = Instruction.cast(Op.SEXT, bound, Ty.I64);
        guard.append(wideBound);
        long span = (k - 1) * c.value;
        guard.append(Instruction.condbr(test(guard, iv.incoming(guard), span, pred, wideBound), loop, b));

        // loop: phis, then k copies of the body.
        Map<Instruction, Instruction> heads = new HashMap<>();
        for (Instruction p : phis) {
            Instruction q = Instruction.phi(p.ty);
            q.addIncoming(p.incoming(guard), guard);
            loop.append(q);
            heads.put(p, q);
        }
        Map<Value, Value> copy = null;
        for (int j = 0; j < k; j++) {
            Map<Value, Value> next = new HashMap<>();
            for (Instruction p : phis) next.put(p, j == 0 ? heads.get(p) : lookup(copy, p.incoming(b)));
            for (Instruction i : body) {
                Instruction clone = i.copy();
                for (int o = 0; o < clone.numOps(); o++) clone.setOperand(o, lookup(next, i.op(o)));
                loop.append(clone);
                next.put(i, clone);
            }
            copy = next;
        }
        for (Instruction p : phis) heads.get(p).addIncoming(lookup(copy, p.incoming(b)), loop);
        loop.append(Instruction.condbr(test(loop, copy.get(step), span, pred, wideBound), loop, rest));

        // rest: the original exit test after the last copy.
        Value last = copy.get(cmp);
        rest.append(loopOnTrue ? Instruction.condbr(last, b, exit) : Instruction.condbr(last, exit, b));
        for (Instruction p : phis) p.addIncoming(lookup(copy, p.incoming(b)), rest);
        for (Instruction e : exit.phis()) {
            Value v = e.incoming(b);
            if (v != null) e.addIncoming(lookup(copy, v), rest);
        }
        return true;
    }

    /** icmp pred (sext i + span), wideBound in i64, appended to block. */
    private static Instruction test(BasicBlock block, Value i, long span, String pred, Value wideBound) {
        Instruction wide = Instruction.cast(Op.SEXT, i, Ty.I64);
        Instruction plus = Instruction.binary(Op.ADD, wide, Const.of(Ty.I64, span));
        Instruction cmp = Instruction.icmp(pred, plus, wideBound);
        block.append(wide);
        block.append(plus);
        block.append(cmp);
        return cmp;
    }

    private static Value lookup(Map<Value, Value> map, Value v) {
        Value mapped = map.get(v);
        return mapped == null ? v : mapped;
    }
}
