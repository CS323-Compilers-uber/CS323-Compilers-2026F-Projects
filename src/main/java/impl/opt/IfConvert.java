package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/** If-conversion: a short conditional arm is executed unconditionally and its
 * effect selected, which removes a branch (expensive when the condition is
 * data dependent, as in a sort's compare-and-swap) and merges blocks.
 *
 *   A: br c, X, J      X: ...; br J      (triangle; or a diamond A -> X, Y -> J)
 *
 * Never move a call or a potentially trapping division. A speculative
 * array load must use a valid address even when its arm is skipped.
 * A conditional store to a previously accessed location selects the
 * new or old value. A pair of final stores can share a single address. */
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

    private static boolean isArm(
        BasicBlock x,
        BasicBlock a,
        Map<BasicBlock, List<BasicBlock>> preds
    ) {
        if (
            x == a || preds.get(x).size() != 1 || preds.get(x).get(0) != a
        ) return false;
        Instruction t = x.terminator();
        return (
            t != null &&
            t.op == Op.BR &&
            x.phis().isEmpty() &&
            x.insts.size() - 1 <= MAX_ARM
        );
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
        } else if (
            isArm(t, a, preds) &&
            isArm(e, a, preds) &&
            t.successors().get(0) == e.successors().get(0)
        ) {
            armTrue = t;
            armFalse = e;
            join = t.successors().get(0);
        } else {
            return false;
        }
        if (join == a) return false;

        Set<Value> accessed = accessed(a);
        Instruction x = finalStore(armTrue),
            y = finalStore(armFalse);
        boolean pair =
            x != null &&
            y != null &&
            Gvn.key((Instruction) x.op(1)).equals(
                Gvn.key((Instruction) y.op(1))
            );
        if (
            !safe(armTrue, accessed, pair ? x : null) ||
            !safe(armFalse, accessed, pair ? y : null)
        ) return false;
        Value c = term.op(0);
        hoist(a, term, armTrue, c, true, accessed, pair ? x : null);
        hoist(a, term, armFalse, c, false, accessed, pair ? y : null);
        if (pair) {
            Value v = insert(a, term, Instruction.select(c, x.op(0), y.op(0)));
            insert(a, term, Instruction.store(v, x.op(1)));
            x.erase();
            y.erase();
        }
        for (Instruction phi : join.phis()) {
            Value whenTrue = phi.incoming(armTrue != null ? armTrue : a);
            Value whenFalse = phi.incoming(armFalse != null ? armFalse : a);
            Value merged = Simplify.same(whenTrue, whenFalse)
                ? whenTrue
                : insert(a, term, Instruction.select(c, whenTrue, whenFalse));
            if (armTrue != null) phi.removeIncoming(armTrue);
            if (armFalse != null) phi.removeIncoming(armFalse);
            phi.removeIncoming(a);
            phi.addIncoming(merged, a);
        }
        term.erase();
        a.append(Instruction.br(join));
        for (BasicBlock arm : new BasicBlock[] { armTrue, armFalse }) {
            if (arm == null) continue;
            arm.terminator().erase();
            f.blocks.remove(arm);
        }
        return true;
    }

    private static Set<Value> accessed(BasicBlock a) {
        Set<Value> accessed = new HashSet<>();
        for (Instruction i : a.insts) {
            if (i.op == Op.LOAD) accessed.add(i.op(0));
            if (i.op == Op.STORE) accessed.add(i.op(1));
        }
        return accessed;
    }

    /** The only store must be last. Both arms must compute the same element address. */
    private static Instruction finalStore(BasicBlock b) {
        if (b == null || b.insts.size() < 2) return null;
        Instruction i = b.insts.get(b.insts.size() - 2);
        return i.op == Op.STORE && i.op(0).ty == Ty.I32 && arrayElement(i.op(1))
            ? i
            : null;
    }

    private static boolean safe(
        BasicBlock arm,
        Set<Value> accessed,
        Instruction paired
    ) {
        if (arm == null) return true;
        for (Instruction i : arm.insts) {
            if (i.isTerminator()) continue;
            switch (i.op) {
                case LOAD -> {
                    Value p = i.op(0);
                    if (
                        !accessed.contains(p) &&
                        !Alias.isObject(p) &&
                        !arrayElement(p) &&
                        matrixRow(p) == null
                    ) return false;
                }
                case STORE -> {
                    if (paired != null) {
                        if (i != paired) return false;
                    } else if (
                        !accessed.contains(i.op(1)) ||
                        arm.insts.contains(i.op(1)) ||
                        i.op(0).ty != Ty.I32
                    ) return false;
                }
                case SDIV, SREM -> {
                    if (
                        !(i.op(1) instanceof Const d) ||
                        d.value == 0 ||
                        d.value == -1
                    ) return false;
                }
                default -> {
                    if (!i.isPureValue() || i.op == Op.CALL) return false;
                }
            }
        }
        return true;
    }

    // A scan may evaluate later tests only if they cannot trap or write.
    // Recognize both guards emitted by hoist: a mask or a selected address.
    static long scanLimit(BasicBlock b, Instruction cmp, Instruction step) {
        long limit = Integer.MAX_VALUE;
        for (Instruction i : b.insts) {
            if (i.op == Op.PHI || i.isTerminator()) continue;
            if (i.op != Op.LOAD) {
                if (
                    (i.op == Op.SDIV || i.op == Op.SREM) &&
                    i.op(1) instanceof Const d &&
                    d.value != 0 &&
                    d.value != -1
                ) continue;
                if (
                    !i.isPureValue() ||
                    i.op == Op.CALL ||
                    i.op == Op.SDIV ||
                    i.op == Op.SREM ||
                    i.op == Op.SHL ||
                    i.op == Op.ASHR ||
                    i.op == Op.LSHR
                ) return 0;
                continue;
            }
            Value p = i.op(0);
            if (
                p instanceof Instruction q &&
                q.op == Op.SELECT &&
                q.op(0) == cmp
            ) p = q.op(1);
            if (!arrayElement(p)) return 0;
            Instruction g = (Instruction) p;
            long n = Long.parseLong(
                g.typeText.substring(1, g.typeText.indexOf(" x "))
            );
            if (
                g.op(2) != step &&
                !(
                    g.op(2) instanceof Instruction mask &&
                    mask.op == Op.AND &&
                    mask.op(0) == step &&
                    Simplify.isConst(mask.op(1), n - 1)
                )
            ) return 0;
            limit = Math.min(n, limit);
        }
        return limit == Integer.MAX_VALUE ? 0 : limit;
    }

    private static boolean arrayElement(Value p) {
        return (
            p instanceof Instruction g &&
            g.op == Op.GEP &&
            g.op(0) instanceof Global a &&
            g.numOps() == 3 &&
            Simplify.isConst(g.op(1), 0) &&
            g.op(2).ty == Ty.I32 &&
            g.typeText.equals(a.typeText) &&
            a.typeText.matches("\\[[1-9][0-9]* x i(8|32)\\]")
        );
    }

    /** The row address m[i] if p is the element m[i][j] of a global int matrix, else null. */
    private static Instruction matrixRow(Value p) {
        return (
            p instanceof Instruction g &&
            g.op == Op.GEP &&
            g.numOps() == 3 &&
            Simplify.isConst(g.op(1), 0) &&
            g.op(2).ty == Ty.I32 &&
            g.op(0) instanceof Instruction row &&
            row.op == Op.GEP &&
            row.op(0) instanceof Global a &&
            row.numOps() == 3 &&
            Simplify.isConst(row.op(1), 0) &&
            row.op(2).ty == Ty.I32 &&
            row.typeText.equals(a.typeText) &&
            a.typeText.matches("\\[[1-9][0-9]* x \\[[1-9][0-9]* x i32\\]\\]") &&
            a.typeText.endsWith(" x " + g.typeText + "]")
        ) ? row : null;
    }

    /** index <u length, for the outer dimension of an array type. */
    private static Instruction inRange(Instruction address) {
        String type = address.typeText;
        long n = Long.parseLong(type.substring(1, type.indexOf(" x ")));
        return Instruction.icmp("ult", address.op(2), Const.i32(n));
    }

    private static Instruction insert(
        BasicBlock a,
        Instruction before,
        Instruction i
    ) {
        a.insertBefore(before, i);
        return i;
    }

    private static void hoist(
        BasicBlock a,
        Instruction term,
        BasicBlock arm,
        Value c,
        boolean onTrue,
        Set<Value> accessed,
        Instruction paired
    ) {
        if (arm == null) return;
        for (Instruction i : new ArrayList<>(arm.insts)) {
            if (i.isTerminator()) continue;
            if (i == paired) continue;
            arm.insts.remove(i);
            if (i.op == Op.STORE) {
                Value p = i.op(1);
                Instruction old = insert(a, term, Instruction.load(Ty.I32, p));
                Instruction chosen = onTrue
                    ? Instruction.select(c, i.op(0), old)
                    : Instruction.select(c, old, i.op(0));
                insert(a, term, chosen);
                i.setOperand(0, chosen);
            }
            if (
                i.op == Op.LOAD &&
                arrayElement(i.op(0)) &&
                !accessed.contains(i.op(0))
            ) {
                Instruction g = (Instruction) i.op(0);
                // Power-of-two lengths allow a mask, independent of the branch.
                long n = Long.parseLong(
                    g.typeText.substring(1, g.typeText.indexOf(" x "))
                );
                if (Long.bitCount(n) == 1) {
                    Value index = insert(
                        a,
                        term,
                        Instruction.binary(Op.AND, g.op(2), Const.i32(n - 1))
                    );
                    i.setOperand(
                        0,
                        insert(
                            a,
                            term,
                            Instruction.gep(
                                g.typeText,
                                g.op(0),
                                List.of(g.op(1), index)
                            )
                        )
                    );
                } else if (
                    paired == null &&
                    c instanceof Instruction q &&
                    q.op == Op.ICMP &&
                    q.op(0) == g.op(2)
                ) {
                    // The branch tests this index. Any other condition would make the load wait for it.
                    Instruction p = onTrue
                        ? Instruction.select(c, g, g.op(0))
                        : Instruction.select(c, g.op(0), g);
                    i.setOperand(0, insert(a, term, p));
                } else {
                    // An in-bounds address is safe even on the skipped arm.
                    Value valid = insert(
                        a,
                        term,
                        Instruction.icmp("ult", g.op(2), Const.i32(n))
                    );
                    Instruction p = Instruction.select(valid, g, g.op(0));
                    i.setOperand(0, insert(a, term, p));
                }
            }
            Instruction row = i.op == Op.LOAD ? matrixRow(i.op(0)) : null;
            if (row != null && !accessed.contains(i.op(0))) {
                // Both indices in range make the address valid on the skipped path too.
                Instruction g = (Instruction) i.op(0);
                Value valid = insert(
                    a,
                    term,
                    Instruction.binary(
                        Op.AND,
                        insert(a, term, inRange(row)),
                        insert(a, term, inRange(g))
                    )
                );
                i.setOperand(
                    0,
                    insert(a, term, Instruction.select(valid, g, row.op(0)))
                );
            }
            a.insertBefore(term, i);
        }
    }
}
