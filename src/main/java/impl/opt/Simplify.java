package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;

/** Local rewriting to a fixpoint: constant folding, algebraic identities,
 * boolean clean-up, trivial phis; followed by dead code elimination.
 * The boolean rules undo the int round trip of SPL conditions:
 * icmp ne (zext c), 0 is c itself, so a branch tests the comparison directly
 * and clang -O0 can fuse compare and jump. */
public final class Simplify {

    private boolean mutated;

    private Simplify() {}

    public static boolean run(Function f) {
        Simplify s = new Simplify();
        boolean any = false;
        do {
            s.mutated = false;
            for (BasicBlock b : f.blocks) {
                for (Instruction i : new ArrayList<>(b.insts)) {
                    if (i.block == null) continue;
                    Value r = s.simplify(i);
                    if (r != null && r != i) {
                        i.replaceAllUsesWith(r);
                        if (!i.hasSideEffects()) i.erase();
                        s.mutated = true;
                    }
                }
            }
            s.mutated |= Dce.run(f);
            any |= s.mutated;
        } while (s.mutated);
        return any;
    }

    static boolean same(Value a, Value b) {
        if (a == b) return true;
        return (
            a instanceof Const x &&
            b instanceof Const y &&
            x.ty == y.ty &&
            x.value == y.value
        );
    }

    static boolean isConst(Value v, long value) {
        return v instanceof Const c && c.value == value;
    }

    private Instruction insertBefore(Instruction at, Instruction created) {
        at.block.insertBefore(at, created);
        return created;
    }

    Value simplify(Instruction i) {
        if (i.op.isBinary()) return binary(i);
        return switch (i.op) {
            case ICMP -> icmp(i);
            case ZEXT, SEXT, TRUNC -> cast(i);
            case SELECT -> select(i);
            case PHI -> phi(i);
            case CALL -> call(i);
            case CONDBR -> condbr(i);
            default -> null;
        };
    }

    private Value binary(Instruction i) {
        Value a = i.op(0);
        Value b = i.op(1);
        if (a instanceof Const ca && b instanceof Const cb) return Fold.binary(
            i.op,
            i.ty,
            ca.value,
            cb.value
        );
        // 将常量统一放到右边
        if (
            i.op.isCommutative() && a instanceof Const && !(b instanceof Const)
        ) {
            i.setOperand(0, b);
            i.setOperand(1, a);
            mutated = true;
            a = i.op(0);
            b = i.op(1);
        }
        long ones = i.ty == Ty.I1 ? 1 : -1;
        switch (i.op) {
            case ADD -> {
                if (isConst(b, 0)) return a;
                // (x + c1) + c2 -> x + (c1 + c2)
                if (
                    b instanceof Const cb &&
                    a instanceof Instruction ai &&
                    ai.op == Op.ADD &&
                    ai.op(1) instanceof Const c1
                ) {
                    i.setOperand(0, ai.op(0));
                    i.setOperand(1, Const.of(i.ty, c1.value + cb.value));
                    mutated = true;
                }
            }
            case SUB -> {
                if (isConst(b, 0)) return a;
                if (a == b) return Const.of(i.ty, 0);
                if (b instanceof Const cb) {
                    // x - c -> x + (-c), so additions of constants combine
                    return insertBefore(
                        i,
                        Instruction.binary(Op.ADD, a, Const.of(i.ty, -cb.value))
                    );
                }
            }
            case MUL -> {
                if (isConst(b, 0)) return b;
                if (isConst(b, 1)) return a;
            }
            case SDIV -> {
                if (isConst(b, 1)) return a;
                if (
                    i.ty == Ty.I32 &&
                    b instanceof Const d &&
                    d.value > 1 &&
                    a instanceof Instruction q &&
                    q.op == Op.SDIV &&
                    q.op(1) instanceof Const c &&
                    c.value > 1 &&
                    // Let StrengthReduce reuse q/d for q%d before composing divisions.
                    q.users
                        .stream()
                        .noneMatch(
                            u ->
                                u.op == Op.SREM &&
                                u.op(0) == q &&
                                same(u.op(1), d)
                        )
                ) {
                    long product = c.value * d.value;
                    if (product > 1L << 31) return Const.i32(0);
                    if (product <= Integer.MAX_VALUE) return insertBefore(
                        i,
                        Instruction.binary(Op.SDIV, q.op(0), Const.i32(product))
                    );
                }
            }
            case SREM -> {
                if (isConst(b, 1) || isConst(b, -1)) return Const.of(i.ty, 0);
            }
            case SHL, ASHR, LSHR -> {
                if (isConst(b, 0)) return a;
            }
            case AND -> {
                if (isConst(b, 0)) return b;
                if (isConst(b, ones) || a == b) return a;
            }
            case OR -> {
                if (isConst(b, 0) || a == b) return a;
                if (isConst(b, ones)) return b;
            }
            case XOR -> {
                if (isConst(b, 0)) return a;
                if (a == b) return Const.of(i.ty, 0);
                if (
                    i.ty == Ty.I1 &&
                    isConst(b, 1) &&
                    a instanceof Instruction ai
                ) {
                    // !!c -> c ; !(x < y) -> x >= y
                    if (ai.op == Op.XOR && isConst(ai.op(1), 1)) return ai.op(
                        0
                    );
                    if (ai.op == Op.ICMP && ai.users.size() == 1) {
                        return insertBefore(
                            i,
                            Instruction.icmp(
                                Fold.inverse(ai.pred),
                                ai.op(0),
                                ai.op(1)
                            )
                        );
                    }
                }
            }
            default -> {
            }
        }
        return null;
    }

    private Value icmp(Instruction i) {
        Value a = i.op(0);
        Value b = i.op(1);
        if (a instanceof Const ca && b instanceof Const cb) {
            return Const.i1(Fold.compare(i.pred, a.ty, ca.value, cb.value));
        }
        if (a instanceof Const && !(b instanceof Const)) {
            i.pred = Fold.swapped(i.pred);
            i.setOperand(0, b);
            i.setOperand(1, a);
            mutated = true;
            a = i.op(0);
            b = i.op(1);
        }
        if (a == b) return Const.i1(Fold.compare(i.pred, a.ty, 0, 0));
        // A signed constant outside [-bound,bound] compares like it does with zero.
        if (
            a.ty == Ty.I32 &&
            b instanceof Const c &&
            !i.pred.startsWith("u") &&
            Math.abs(c.value) > StrengthReduce.magnitude(a)
        ) return Const.i1(Fold.compare(i.pred, a.ty, 0, c.value));
        // A zero-extended boolean has only two possible comparison outcomes.
        if (
            a instanceof Instruction z &&
            z.op == Op.ZEXT &&
            z.op(0).ty == Ty.I1 &&
            b instanceof Const cb
        ) {
            boolean zero = Fold.compare(i.pred, a.ty, 0, cb.value);
            boolean one = Fold.compare(i.pred, a.ty, 1, cb.value);
            if (zero == one) return Const.i1(zero);
            return one
                ? z.op(0)
                : insertBefore(
                      i,
                      Instruction.binary(Op.XOR, z.op(0), Const.i1(true))
                  );
        }
        // x % 2^k == 0 (or != 0): a remainder is zero exactly when the low k bits are,
        // whatever the sign of x, so the remainder's sign fix-up is not needed.
        if (
            (i.pred.equals("eq") || i.pred.equals("ne")) &&
            isConst(b, 0) &&
            a instanceof Instruction r &&
            r.op == Op.SREM &&
            r.op(1) instanceof Const d &&
            d.value > 1 &&
            Long.bitCount(d.value) == 1
        ) {
            Instruction low = insertBefore(
                i,
                Instruction.binary(Op.AND, r.op(0), Const.of(r.ty, d.value - 1))
            );
            i.setOperand(0, low);
            mutated = true;
        }
        return null;
    }

    private Value cast(Instruction i) {
        if (!(i.op(0) instanceof Const c)) return null;
        Ty from = c.ty;
        return switch (i.op) {
            case ZEXT -> Const.of(i.ty, Fold.unsigned(from, c.value));
            case SEXT -> Const.of(i.ty, from == Ty.I1 ? -c.value : c.value);
            default -> Const.of(i.ty, c.value);
        };
    }

    private Value select(Instruction i) {
        if (i.op(0) instanceof Const c) return c.value != 0 ? i.op(1) : i.op(2);
        if (same(i.op(1), i.op(2))) return i.op(1);
        // Two short-circuited zero tests can share a comparison.
        boolean both = isConst(i.op(2), 0);
        // (x == 0) && (y == 0) => (x | y) == 0
        // (x != 0) || (y != 0) => (x | y) != 0
        if (
            i.ty == Ty.I1 &&
            (both || isConst(i.op(1), 1)) &&
            i.op(0) instanceof Instruction x &&
            x.op == Op.ICMP &&
            isConst(x.op(1), 0) &&
            i.op(both ? 1 : 2) instanceof Instruction y &&
            y.op == Op.ICMP &&
            isConst(y.op(1), 0) &&
            x.pred.equals(both ? "eq" : "ne") &&
            y.pred.equals(x.pred) &&
            x.op(0).ty == y.op(0).ty &&
            x.users.size() == 1 &&
            y.users.size() == 1
        ) {
            Value bits = insertBefore(
                i,
                Instruction.binary(Op.OR, x.op(0), y.op(0))
            );
            return insertBefore(i, Instruction.icmp(x.pred, bits, x.op(1)));
        }
        // Choose the increment independently of the running count.
        // The old count must be used only by this select and its increment.
        if (
            i.ty == Ty.I32 &&
            i.op(1) instanceof Instruction a &&
            a.op == Op.ADD &&
            a.users.size() == 1 &&
            a.op(0) == i.op(2) &&
            isConst(a.op(1), 1) &&
            i.op(2).users.size() == 2
        ) {
            Value bit = insertBefore(
                i,
                Instruction.select(i.op(0), Const.i32(1), Const.i32(0))
            );
            return insertBefore(i, Instruction.binary(Op.ADD, i.op(2), bit));
        }
        return null;
    }

    private Value phi(Instruction i) {
        Value unique = null;
        for (Value v : i.operands()) {
            if (v == i) continue;
            if (unique == null) {
                unique = v;
            } else if (!same(unique, v)) {
                //  消除冗余 PHI
                return null;
            }
        }
        return unique;
    }

    private Value call(Instruction i) {
        if (
            i.callee.name.equals("__spl_pow") &&
            i.op(0) instanceof Const base &&
            i.op(1) instanceof Const exp
        ) {
            return Const.i32(Fold.pow((int) base.value, (int) exp.value));
        }
        return null;
    }

    // 消除分支条件取反
    private Value condbr(Instruction i) {
        // br (!c), T, F -> br c, F, T
        if (
            i.op(0) instanceof Instruction x &&
            x.op == Op.XOR &&
            isConst(x.op(1), 1)
        ) {
            i.setOperand(0, x.op(0));
            java.util.Collections.swap(i.targets, 0, 1);
            mutated = true;
        }
        return null;
    }
}
