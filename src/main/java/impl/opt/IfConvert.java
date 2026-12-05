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
import java.util.Map;
import java.util.Set;

/**
 * If-conversion: a short conditional arm is executed unconditionally and its
 * effect selected, which removes a branch (expensive when the condition is
 * data dependent, as in a sort's compare-and-swap) and merges blocks.
 *
 *   A: br c, X, J      X: ...; br J      (triangle; or a diamond A -> X, Y -> J)
 *
 * X must be safe to run when c is false:
 * - arithmetic that cannot trap (no division by a variable);
 * - loads and stores only at addresses that A itself already accessed, so
 *   they are known to be valid; such an address is computed outside the arm.
 * A store "*p = v" becomes "*p = select(c, v, *p)": when the arm would not
 * have run, memory keeps its value. A phi in J becomes a select in A.
 */
public final class IfConvert {
    private static final int MAX_ARM = 16;

    private IfConvert() {}

    public static boolean run(Function f) {
        boolean changed = false;
        boolean progress = true;
        while (progress) {
            progress = false;
            for (BasicBlock a : new ArrayList<>(f.blocks)) {
                if (f.blocks.contains(a) && convert(f, a)) {
                    progress = true;
                    changed = true;
                }
            }
        }
        return changed;
    }

    private static boolean isArm(BasicBlock x, BasicBlock a, Map<BasicBlock, List<BasicBlock>> preds) {
        if (x == a || preds.get(x).size() != 1 || preds.get(x).get(0) != a) return false;
        Instruction t = x.terminator();
        return t != null && t.op == Op.BR && x.phis().isEmpty() && x.insts.size() - 1 <= MAX_ARM;
    }

    private static boolean convert(Function f, BasicBlock a) {
        Instruction term = a.terminator();
        if (term == null || term.op != Op.CONDBR) return false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        BasicBlock t = term.targets.get(0);
        BasicBlock e = term.targets.get(1);
        if (t == e) return false;
        BasicBlock armTrue = null;
        BasicBlock armFalse = null;
        BasicBlock join;
        if (isArm(t, a, preds) && t.successors().get(0) == e) {
            armTrue = t;
            join = e;
        } else if (isArm(e, a, preds) && e.successors().get(0) == t) {
            armFalse = e;
            join = t;
        } else if (isArm(t, a, preds) && isArm(e, a, preds) && t.successors().get(0) == e.successors().get(0)) {
            armTrue = t;
            armFalse = e;
            join = t.successors().get(0);
        } else {
            return false;
        }
        if (join == a) return false;

        Set<Value> accessed = new HashSet<>();
        for (Instruction i : a.insts) {
            if (i.op == Op.LOAD) accessed.add(i.op(0));
            if (i.op == Op.STORE) accessed.add(i.op(1));
        }
        if (!safe(armTrue, accessed) || !safe(armFalse, accessed)) return false;

        Value c = term.op(0);
        hoist(a, term, armTrue, c, true);
        hoist(a, term, armFalse, c, false);
        for (Instruction phi : join.phis()) {
            Value whenTrue = phi.incoming(armTrue != null ? armTrue : a);
            Value whenFalse = phi.incoming(armFalse != null ? armFalse : a);
            Value merged = Simplify.same(whenTrue, whenFalse)
                    ? whenTrue : insert(a, term, Instruction.select(c, whenTrue, whenFalse));
            if (armTrue != null) phi.removeIncoming(armTrue);
            if (armFalse != null) phi.removeIncoming(armFalse);
            phi.removeIncoming(a);
            phi.addIncoming(merged, a);
        }
        term.erase();
        a.append(Instruction.br(join));
        for (BasicBlock arm : new BasicBlock[] {armTrue, armFalse}) {
            if (arm == null) continue;
            arm.terminator().erase();
            f.blocks.remove(arm);
        }
        return true;
    }

    private static boolean safe(BasicBlock arm, Set<Value> accessed) {
        if (arm == null) return true;
        Set<Instruction> inArm = new HashSet<>(arm.insts);
        for (Instruction i : arm.insts) {
            if (i.isTerminator()) continue;
            switch (i.op) {
                case LOAD -> {
                    if (!accessed.contains(i.op(0)) || inArm.contains(i.op(0))) return false;
                }
                case STORE -> {
                    if (!accessed.contains(i.op(1)) || inArm.contains(i.op(1)) || i.op(0).ty != Ty.I32) return false;
                }
                case SDIV, SREM -> {
                    if (!(i.op(1) instanceof Const d) || d.value == 0 || d.value == -1) return false;
                }
                default -> {
                    if (!i.isPureValue() || i.op == Op.CALL) return false;
                }
            }
        }
        return true;
    }

    private static Instruction insert(BasicBlock a, Instruction before, Instruction i) {
        a.insertBefore(before, i);
        return i;
    }

    private static void hoist(BasicBlock a, Instruction term, BasicBlock arm, Value c, boolean onTrue) {
        if (arm == null) return;
        for (Instruction i : new ArrayList<>(arm.insts)) {
            if (i.isTerminator()) continue;
            arm.insts.remove(i);
            if (i.op == Op.STORE) {
                Value p = i.op(1);
                Instruction old = insert(a, term, Instruction.load(Ty.I32, p));
                Instruction chosen = onTrue
                        ? Instruction.select(c, i.op(0), old) : Instruction.select(c, old, i.op(0));
                insert(a, term, chosen);
                i.setOperand(0, chosen);
            }
            a.insertBefore(term, i);
        }
    }
}
