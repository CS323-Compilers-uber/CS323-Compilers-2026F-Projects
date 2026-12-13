package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import impl.opt.Ranges.Interval;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Loop versioning on signs. A remainder or quotient by a constant needs
 * sign corrections, and a recurrence through remainders cannot be folded
 * (see ModFold), unless its dividend is known to be non-negative. Values
 * that are non-negative on entry to a loop often stay so (x * c + y >= 0
 * for x, y >= 0), but range analysis cannot know the entry values when
 * they come from the input.
 *
 * Shape: a block U that is its own latch, with one other predecessor pre,
 * exiting to a block whose only predecessor is U (the unrolled loop of
 * Unroll). The phis of U that may be negative and that feed the dividend of
 * a division by a positive constant whose dividend may be negative are
 * tested on entry:
 *   pre -> G:  if every such phi starts >= 0 goto F else U
 *   F:  a copy of U, looping to itself, exiting to U's exit
 * F's phis start non-negative (the condition of the edge G -> F), and range
 * analysis decides whether they stay so. The copy is kept only if range
 * analysis then shows some dividend in F non-negative; otherwise the
 * function is restored. Values of U used after the loop are merged by phis
 * of the exit, which only U and F reach.
 */
public final class SignVersion {
    private SignVersion() {}

    public static boolean run(Function f) {
        boolean changed = false;
        for (BasicBlock u : new ArrayList<>(f.blocks)) changed |= version(f, u);
        return changed;
    }

    private static boolean version(Function f, BasicBlock u) {
        Instruction term = u.terminator();
        if (term == null || term.op != Op.CONDBR) return false;
        boolean loopOnTrue = term.targets.get(0) == u;
        if (loopOnTrue == (term.targets.get(1) == u)) return false;
        BasicBlock exit = term.targets.get(loopOnTrue ? 1 : 0);
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        List<BasicBlock> ps = preds.get(u);
        if (ps.size() != 2 || preds.get(exit).size() != 1) return false;
        BasicBlock pre = ps.get(0) == u ? ps.get(1) : ps.get(0);
        if (pre == u || pre.terminator() == null || u.insts.stream().anyMatch(i -> i.op == Op.ALLOCA)) return false;

        Ranges r = Ranges.of(f);
        if (!r.isReachable(u)) return false;
        List<Instruction> divisions = new ArrayList<>();
        for (Instruction i : u.insts) {
            if ((i.op == Op.SREM || i.op == Op.SDIV) && i.ty == Ty.I32 && i.op(1) instanceof Const d && d.value > 1) {
                Interval x = r.at(i.op(0), u);
                if (x != null && x.lo() < 0) divisions.add(i);
            }
        }
        if (divisions.isEmpty()) return false;
        Set<Instruction> feeding = feeding(u, divisions);
        List<Instruction> tested = new ArrayList<>();
        for (Instruction p : u.phis()) {
            if (!feeding.contains(p)) continue;
            Interval in = r.range(p), start = r.at(p.incoming(pre), pre);
            if (p.ty != Ty.I32 || in == null || in.lo() >= 0) continue;
            if (start == null || start.hi() < 0) return false;
            tested.add(p);
        }
        if (tested.isEmpty()) return false;

        BasicBlock g = f.newBlock(u.name + ".signs");
        BasicBlock fast = f.newBlock(u.name + ".nonneg");
        f.blocks.addAll(f.blocks.indexOf(u), List.of(g, fast));
        List<BasicBlock> targets = pre.terminator().targets;
        targets.replaceAll(t -> t == u ? g : t);
        u.replacePhiIncomingBlock(pre, g);
        Instruction all = null;
        for (Instruction p : tested) {
            Instruction c = Instruction.icmp("sge", p.incoming(g), Const.i32(0));
            g.append(c);
            if (all != null) {
                c = Instruction.binary(Op.AND, all, c);
                g.append(c);
            }
            all = c;
        }
        g.append(Instruction.condbr(all, fast, u));

        Map<Value, Value> copy = copyLoop(u, g, fast);
        List<Instruction> merged = mergeExit(u, fast, exit, copy);

        Ranges after = Ranges.of(f);
        for (Instruction d : divisions) {
            Interval x = after.at(((Instruction) copy.get(d)).op(0), fast);
            if (x != null && x.lo() >= 0) return true;
        }
        // No gain: undo.
        for (Instruction m : merged) {
            m.replaceAllUsesWith(m.op(0));
            m.erase();
        }
        for (Instruction e : exit.phis()) e.removeIncoming(fast);
        for (Instruction i : fast.insts) i.dropOperands();
        for (Instruction i : g.insts) i.dropOperands();
        f.blocks.remove(fast);
        f.blocks.remove(g);
        targets.replaceAll(t -> t == g ? u : t);
        u.replacePhiIncomingBlock(g, pre);
        return false;
    }

    /** F as a copy of U that loops to itself, its phis starting from U's values on the edge from G. */
    private static Map<Value, Value> copyLoop(BasicBlock u, BasicBlock g, BasicBlock fast) {
        Map<Value, Value> copy = new HashMap<>();
        List<Instruction> phis = u.phis();
        for (Instruction p : phis) {
            Instruction q = Instruction.phi(p.ty);
            q.addIncoming(p.incoming(g), g);
            fast.append(q);
            copy.put(p, q);
        }
        for (Instruction i : u.insts) {
            if (i.op == Op.PHI) continue;
            Instruction c = i.copy();
            for (int o = 0; o < c.numOps(); o++) c.setOperand(o, lookup(copy, i.op(o)));
            c.targets.replaceAll(t -> t == u ? fast : t);
            fast.append(c);
            copy.put(i, c);
        }
        for (Instruction p : phis) ((Instruction) copy.get(p)).addIncoming(lookup(copy, p.incoming(u)), fast);
        return copy;
    }

    /**
     * The exit, now reached from U and F: its phis get F's values, and each
     * other value of U used after the loop is merged by a new phi (returned).
     */
    private static List<Instruction> mergeExit(BasicBlock u, BasicBlock fast, BasicBlock exit, Map<Value, Value> copy) {
        for (Instruction e : exit.phis()) {
            Value v = e.incoming(u);
            if (v != null) e.addIncoming(lookup(copy, v), fast);
        }
        List<Instruction> merged = new ArrayList<>();
        for (Instruction i : u.insts) {
            List<Instruction> outside = new ArrayList<>();
            for (Instruction user : i.users) {
                if (user.block == u || user.block == fast || user.block == null) continue;
                if (user.block == exit && user.op == Op.PHI) continue;
                outside.add(user);
            }
            if (outside.isEmpty()) continue;
            Instruction m = Instruction.phi(i.ty);
            exit.insert(0, m);
            m.addIncoming(i, u);
            m.addIncoming(copy.get(i), fast);
            for (Instruction user : outside) user.replaceOperand(i, m);
            merged.add(m);
        }
        return merged;
    }

    /** The phis of U whose values reach a dividend of divisions inside U. */
    private static Set<Instruction> feeding(BasicBlock u, List<Instruction> divisions) {
        Set<Instruction> seen = new HashSet<>(), phis = new HashSet<>();
        ArrayDeque<Instruction> work = new ArrayDeque<>();
        for (Instruction d : divisions) {
            if (d.op(0) instanceof Instruction x && x.block == u && seen.add(x)) work.add(x);
        }
        while (!work.isEmpty()) {
            Instruction i = work.poll();
            if (i.op == Op.PHI) {
                phis.add(i);
                continue;
            }
            for (Value v : i.operands()) {
                if (v instanceof Instruction x && x.block == u && seen.add(x)) work.add(x);
            }
        }
        return phis;
    }

    private static Value lookup(Map<Value, Value> map, Value v) {
        Value mapped = map.get(v);
        return mapped == null ? v : mapped;
    }
}
