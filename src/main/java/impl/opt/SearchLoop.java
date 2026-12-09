package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * A search loop, the loops SkipAhead takes: an iteration depends on nothing
 * but the induction variable.
 *
 * Shape: an innermost loop whose header has one phi d (i32), updated to
 * d + s (constant s) on the only back edge, and whose blocks hold only
 * i1/i8/i32 arithmetic, compares, selects, branches and loads of array
 * elements a[..][d + c] (then s = 1 or -1). An iteration then depends on
 * nothing but d: it leaves through one of the exiting branches, or it
 * continues with d + s and has no other effect. Loops that divide by a
 * variable or load are taken.
 */
final class SearchLoop {
    final Function function;
    final BasicBlock header;
    final BasicBlock latch;
    final Set<BasicBlock> body;
    final Instruction iv;
    final long step;

    private SearchLoop(Function f, BasicBlock header, BasicBlock latch, Set<BasicBlock> body, Instruction iv,
            long step) {
        this.function = f;
        this.header = header;
        this.latch = latch;
        this.body = body;
        this.iv = iv;
        this.step = step;
    }

    /** The first search loop of f whose header is not in done, or null. */
    static SearchLoop find(Function f, Set<BasicBlock> done) {
        DomTree dom = new DomTree(f);
        for (BasicBlock latch : dom.rpo) {
            for (BasicBlock h : latch.successors()) {
                if (done.contains(h) || !dom.dominates(h, latch)) continue;
                SearchLoop loop = match(dom, h, latch);
                if (loop != null) return loop;
            }
        }
        return null;
    }

    private static SearchLoop match(DomTree dom, BasicBlock h, BasicBlock latch) {
        List<BasicBlock> preds = dom.preds.get(h);
        if (preds.size() != 2 || !preds.contains(latch) || preds.get(0) == preds.get(1)) return null;
        Set<BasicBlock> body = new HashSet<>(List.of(h));
        Deque<BasicBlock> work = new ArrayDeque<>();
        if (body.add(latch)) work.push(latch);
        while (!work.isEmpty()) {
            for (BasicBlock p : dom.preds.get(work.pop())) {
                if (!dom.isReachable(p)) continue;
                if (body.add(p)) work.push(p);
            }
        }
        List<Instruction> phis = h.phis();
        if (phis.size() != 1 || phis.get(0).ty != Ty.I32) return null;
        Instruction iv = phis.get(0);
        Long step = offset(iv, iv.incoming(latch));
        if (step == null || step == 0) return null;
        if (!acyclic(h, latch, body)) return null;
        boolean worth = false;
        for (BasicBlock b : body) {
            for (Instruction i : b.insts) {
                if (i.op == Op.PHI && i != iv) return null;
                if (!vectorizable(i, body, iv, step)) return null;
                if ((i.op == Op.SDIV || i.op == Op.SREM) && !(i.op(1) instanceof Const) || i.op == Op.LOAD) worth = true;
            }
        }
        return worth ? new SearchLoop(dom.function, h, latch, body, iv, step) : null;
    }

    /**
     * True if the body without the edge latch -> h has no cycle, so that an
     * iteration that takes no exit reaches the latch (no inner loop, also no
     * irreducible one).
     */
    private static boolean acyclic(BasicBlock h, BasicBlock latch, Set<BasicBlock> body) {
        Map<BasicBlock, Integer> pending = new HashMap<>();
        for (BasicBlock b : body) pending.put(b, 0);
        for (BasicBlock b : body) {
            for (BasicBlock s : b.successors()) {
                if (body.contains(s) && !(b == latch && s == h)) pending.merge(s, 1, Integer::sum);
            }
        }
        Deque<BasicBlock> ready = new ArrayDeque<>();
        for (BasicBlock b : body) {
            if (pending.get(b) == 0) ready.push(b);
        }
        int seen = 0;
        while (!ready.isEmpty()) {
            BasicBlock b = ready.pop();
            seen++;
            for (BasicBlock s : b.successors()) {
                if (body.contains(s) && !(b == latch && s == h) && pending.merge(s, -1, Integer::sum) == 0) {
                    ready.push(s);
                }
            }
        }
        return seen == body.size();
    }

    /** The constant c if v is d + c (or d - (-c)) for the induction variable d, else null. */
    static Long offset(Instruction iv, Value v) {
        if (v == iv) return 0L;
        if (!(v instanceof Instruction n)) return null;
        if (n.op == Op.ADD && n.op(0) == iv && n.op(1) instanceof Const c) return c.value;
        if (n.op == Op.ADD && n.op(1) == iv && n.op(0) instanceof Const c) return c.value;
        if (n.op == Op.SUB && n.op(0) == iv && n.op(1) instanceof Const c) return Const.normalize(Ty.I32, -c.value);
        return null;
    }

    private static boolean lane(Ty ty) {
        return ty == Ty.I1 || ty == Ty.I8 || ty == Ty.I32;
    }

    private static boolean vectorizable(Instruction i, Set<BasicBlock> body, Instruction iv, long step) {
        // An address; in the loop only a load can use it (no other instruction takes a pointer here).
        if (i.op == Op.GEP) return true;
        if (i.op == Op.LOAD) return neighbors(i, body, iv, step) != null;
        if (!lane(i.ty) && i.ty != Ty.VOID) return false;
        for (Value v : i.operands()) {
            if (!lane(v.ty)) return false;
        }
        return switch (i.op) {
            case ADD, SUB, MUL, AND, OR, XOR, ICMP, SELECT, ZEXT, SEXT, TRUNC, PHI -> true;
            case SDIV, SREM -> i.ty == Ty.I32;
            case SHL, ASHR, LSHR -> i.op(1) instanceof Const c && c.value >= 0 && c.value < i.ty.bits();
            case BR -> body.contains(i.targets.get(0));
            case CONDBR -> body.contains(i.targets.get(0)) || body.contains(i.targets.get(1));
            default -> false;
        };
    }

    /**
     * The array levels of a load of a[..][d + c] (s = 1 or -1) whose other
     * indices are loop-invariant, from an object of at least four elements;
     * null for any other load.
     */
    static List<Instruction> neighbors(Instruction load, Set<BasicBlock> body, Instruction iv, long step) {
        if ((load.ty != Ty.I32 && load.ty != Ty.I8) || Math.abs(step) != 1) return null;
        if (!(load.op(0) instanceof Instruction p) || p.op != Op.GEP) return null;
        List<Instruction> levels = IfConvert.arrayLevels(p);
        if (levels == null || levels.isEmpty() || levels.get(levels.size() - 1) != p) return null;
        if (!IfConvert.element(p.typeText).equals(load.ty.text) || offset(iv, p.op(2)) == null) return null;
        if (p.op(0) instanceof Instruction base && body.contains(base.block)) return null;
        long total = 1;
        for (Instruction level : levels) {
            total *= IfConvert.length(level.typeText);
            if (total > 1L << 40) return null;
        }
        return total >= SkipAhead.LANES ? levels : null;
    }
}
