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
 * induction variable and branch overhead is paid once. Smaller bodies fit
 * more copies before spills and code size outweigh the saved branches.
 *
 * Shape: a block B that is its own latch, ending in
 *   i' = add i, s   (i a phi of B; s a constant or defined outside B)
 *   condbr (icmp slt/sle i', n), B, exit   (n defined outside B)
 * or the mirror image, a decreasing i (s < 0) tested with sgt/sge.
 * Result, with lim = n - (k-1)s computed in i64 (so no wrap is possible):
 *   guard:  if i < lim (i + (k-1)s < n; and s > 0 if s is a variable) goto U else B
 *   U:      k copies of the body; same test on the last i' -> U, else rest
 *   rest:   the original test on the last i' -> B (remaining iterations) or exit
 * B stays as the loop for the remaining iterations. Since i moves
 * monotonically, the i64 test admits exactly the k iterations the original
 * would run, and none of them wraps.
 *
 * Peeling: when a phi of B starts from an arbitrary value but is carried by
 * a remainder by a constant (x = (x * c + y) % d), one copy of the body
 * runs between guard and U (the guard then admits k + 1 iterations,
 * lim = n - k*s). U's phis then only ever hold remainders, so range
 * analysis bounds every step of U, not only the steps after the first
 * (see RangeFold: conditional subtraction, folded magic multiplier).
 */
public final class Unroll {
    private static final int SIXTEEN = 12;
    private static final int EIGHT = 24;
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
        // The stepped value may stand on either side of the comparison (i' < n or n > i').
        int stepSide = isAddOf(cmp.op(0), b) ? 0 : 1;
        if (stepSide == 1) pred = Fold.swapped(pred);
        boolean up = pred.equals("slt") || pred.equals("sle");
        if (!up && !pred.equals("sgt") && !pred.equals("sge")) return false;
        if (!(cmp.op(stepSide) instanceof Instruction step) || !isAddOf(step, b)) return false;
        Instruction iv = isPhiOf(step.op(0), b) ? (Instruction) step.op(0)
                : isPhiOf(step.op(1), b) ? (Instruction) step.op(1) : null;
        if (iv == null || iv.ty != Ty.I32) return false;
        Value s = step.op(0) == iv ? step.op(1) : step.op(0);
        if (s instanceof Const c) {
            if (up ? c.value <= 0 || c.value > 1 << 16 : c.value >= 0 || c.value < -(1 << 16)) return false;
        } else if (s.ty != Ty.I32 || s instanceof Instruction si && si.block == b) {
            return false;
        }
        Value bound = cmp.op(1 - stepSide);
        if (bound instanceof Instruction bi && bi.block == b) return false;
        List<BasicBlock> preds = f.predecessors().get(b);
        if (preds.size() != 2 || preds.contains(exit)) return false;
        BasicBlock pre = preds.get(0) == b ? preds.get(1) : preds.get(0);
        if (pre == b || iv.incoming(b) != step) return false;

        closeValues(f, b, exit);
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
        int k = body.size() <= SIXTEEN ? 16 : body.size() <= EIGHT ? 8
                : body.size() <= FOUR ? 4 : body.size() <= TWO ? 2 : 0;
        if (k == 0) return false;
        // A call already amortizes the loop branch. Avoid growing call sites further.
        if (k > 4 && body.stream().anyMatch(i -> i.op == Op.CALL)) k = 4;
        boolean peel = false;
        for (Instruction p : phis) {
            peel |= p.incoming(b) instanceof Instruction r && r.block == b && r.op == Op.SREM
                    && r.op(1) instanceof Const && !(p.incoming(pre) instanceof Const);
        }
        int span = peel ? k : k - 1;

        BasicBlock guard = f.newBlock(b.name + ".unroll.guard");
        BasicBlock loop = f.newBlock(b.name + ".unroll");
        BasicBlock rest = f.newBlock(b.name + ".unroll.rest");
        BasicBlock first = peel ? f.newBlock(b.name + ".unroll.peel") : null;
        int at = f.blocks.indexOf(b);
        f.blocks.addAll(at, peel ? List.of(guard, first, loop, rest) : List.of(guard, loop, rest));

        // pre -> guard -> (loop | B)
        List<BasicBlock> targets = pre.terminator().targets;
        for (int t = 0; t < targets.size(); t++) {
            if (targets.get(t) == b) targets.set(t, guard);
        }
        b.replacePhiIncomingBlock(pre, guard);
        Value distance;
        if (s instanceof Const c) {
            distance = Const.of(Ty.I64, span * c.value);
        } else {
            Instruction wideStep = append(guard, Instruction.cast(Op.SEXT, s, Ty.I64));
            distance = append(guard, Instruction.binary(Op.MUL, wideStep, Const.of(Ty.I64, span)));
        }
        Instruction wideBound = append(guard, Instruction.cast(Op.SEXT, bound, Ty.I64));
        Instruction lim = append(guard, Instruction.binary(Op.SUB, wideBound, distance));
        Instruction enter = test(guard, iv.incoming(guard), pred, lim);
        if (!(s instanceof Const)) {
            // A variable step must move i toward n, or i would not be monotonic.
            Instruction direction = append(guard, Instruction.icmp(up ? "sgt" : "slt", s, Const.i32(0)));
            enter = append(guard, Instruction.binary(Op.AND, direction, enter));
        }
        guard.append(Instruction.condbr(enter, peel ? first : loop, b));

        // first (when peeling): one copy of the body; the guard has admitted it.
        BasicBlock into = guard;
        Map<Value, Value> peeled = new HashMap<>();
        if (peel) {
            for (Instruction p : phis) peeled.put(p, p.incoming(guard));
            for (Instruction i : body) {
                Instruction clone = i.copy();
                for (int o = 0; o < clone.numOps(); o++) clone.setOperand(o, lookup(peeled, i.op(o)));
                first.append(clone);
                peeled.put(i, clone);
            }
            first.append(Instruction.br(loop));
            into = first;
        }

        // loop: phis, then k copies of the body.
        Map<Instruction, Instruction> heads = new HashMap<>();
        // Split a private sum into two alternating chains. No intermediate
        // value may be observed. Wrapping i32 addition is associative.
        Map<Instruction, Value> partial = new HashMap<>();
        for (Instruction p : phis) {
            Instruction q = Instruction.phi(p.ty);
            q.addIncoming(peel ? lookup(peeled, p.incoming(b)) : p.incoming(guard), into);
            loop.append(q);
            heads.put(p, q);
            if (k >= 4 && p != iv && p.ty == Ty.I32 && p.users.size() == 1
                    && p.incoming(b) instanceof Instruction add && add.block == b
                    && add.op == Op.ADD && add.op(0) == p
                    && add.users.stream().noneMatch(u -> u != p && u.block == b)) {
                partial.put(p, Const.i32(0));
            }
        }
        Map<Value, Value> copy = null;
        for (int j = 0; j < k; j++) {
            Map<Value, Value> next = new HashMap<>();
            for (Instruction p : phis) {
                Value carried = j == 0 ? heads.get(p) : lookup(copy, p.incoming(b));
                // Use the sum from two steps ago, saving the other for the next step.
                if (partial.containsKey(p)) {
                    Value previous = partial.get(p);
                    partial.put(p, carried);
                    carried = previous;
                }
                next.put(p, carried);
            }
            for (Instruction i : body) {
                Instruction clone = i.copy();
                for (int o = 0; o < clone.numOps(); o++) clone.setOperand(o, lookup(next, i.op(o)));
                loop.append(clone);
                next.put(i, clone);
            }
            copy = next;
        }
        for (Instruction p : phis) {
            Value update = p.incoming(b);
            if (partial.containsKey(p)) {
                copy.put(update, append(loop, Instruction.binary(Op.ADD, copy.get(update), partial.get(p))));
            }
            heads.get(p).addIncoming(lookup(copy, update), loop);
        }
        loop.append(Instruction.condbr(test(loop, copy.get(step), pred, lim), loop, rest));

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

    /**
     * When exit's only predecessor is B, a value of B used beyond exit (by
     * the outer loop's phi, say) is routed through a phi of exit, the form
     * the unrolling below handles. Every block reached from B other than B
     * is reached through exit, so the phi dominates those uses.
     */
    private static void closeValues(Function f, BasicBlock b, BasicBlock exit) {
        if (f.predecessors().get(exit).size() != 1) return;
        for (Instruction i : b.insts) {
            List<Instruction> outside = new ArrayList<>();
            for (Instruction u : i.users) {
                if (u.block != b && !(u.block == exit && u.op == Op.PHI)) outside.add(u);
            }
            if (outside.isEmpty()) continue;
            Instruction phi = Instruction.phi(i.ty);
            exit.insert(0, phi);
            phi.addIncoming(i, b);
            for (Instruction u : outside) u.replaceOperand(i, phi);
        }
    }

    /** icmp pred (sext i), lim in i64, appended to block. */
    private static Instruction test(BasicBlock block, Value i, String pred, Value lim) {
        Instruction wide = append(block, Instruction.cast(Op.SEXT, i, Ty.I64));
        return append(block, Instruction.icmp(pred, wide, lim));
    }

    private static Instruction append(BasicBlock block, Instruction i) {
        block.append(i);
        return i;
    }

    private static boolean isAddOf(Value v, BasicBlock b) {
        return v instanceof Instruction i && i.op == Op.ADD && i.block == b;
    }

    private static boolean isPhiOf(Value v, BasicBlock b) {
        return v instanceof Instruction i && i.op == Op.PHI && i.block == b;
    }

    private static Value lookup(Map<Value, Value> map, Value v) {
        Value mapped = map.get(v);
        return mapped == null ? v : mapped;
    }
}
