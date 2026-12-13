package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import impl.opt.Ranges.Interval;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;

/**
 * Removes work that integer ranges (see Ranges) show to be unnecessary
 * (run before StrengthReduce, while srem and sdiv still say what they
 * compute: once expanded, x - q * d has lost the bound |x % d| < |d|).
 *
 * - An integer instruction whose interval is a single value becomes that
 *   constant. This decides compares: a bounds test of an index known to be
 *   in range, the in-object guard of a speculated load, a branch on such a
 *   test.
 * - Compare a positive threshold against a quotient via a wide product.
 * - x srem y with 0 <= x < y becomes x.
 * - Division by a constant of a non-negative x is expanded without the
 *   sign corrections (StrengthReduce.divide with nonNegative): x % 2^k
 *   becomes x & (2^k - 1), and the magic quotient loses its - (x >>s 31).
 * - x srem d (d constant) with -4|d| < x < 4|d| becomes at most three
 *   conditional subtractions (compare, subtract, select: two cycles each
 *   on the critical path, against about ten for the magic sequence):
 *   x - 2|d| if x >= 2|d|, then - |d| if >= |d|; the same with additions
 *   for negative x, which keeps the sign of the dividend.
 * - Division by a constant of x = c * a + b that provably does not wrap is
 *   expanded with c folded into the magic multiplier
 *   (StrengthReduce.divideLinear): one multiply and one add fewer on the
 *   path from a, which matters when a is the previous step of a chain such
 *   as x = (x * 17 + y) % p.
 */
public final class RangeFold {
    private RangeFold() {}

    /** At most this many conditional subtractions replace a remainder. */
    private static final int MAX_STAGES = 3;

    private enum Kind { PRODUCT_TEST, CONSTANT, DIVIDEND, NON_NEGATIVE_DIVISION, REDUCTION, LINEAR_DIVISION }

    /**
     * Replace at by a product test, the constant, by its first operand, by a division without
     * sign corrections, by conditional subtractions (range is the dividend's
     * interval), or by a division of the linear dividend fold.
     */
    private record Rewrite(Instruction at, Kind kind, Const constant, Interval range, boolean nonNegative) {}

    /** A dividend x = c * a + b (b possibly the constant 0). */
    private record Linear(Instruction x, Value a, long c, Value b) {}

    /**
     * Without divisions only constants and x srem y -> x are rewritten;
     * divisions by constants are left for a later run (after unrolling, so
     * that each unrolled step's remainder bounds the next step's dividend).
     */
    public static boolean run(Function f, boolean divisions) {
        return run(f, divisions, Set.of());
    }

    /** As run(f, divisions), but the remainders in plain are not given the linear division (see ModFold). */
    public static boolean run(Function f, boolean divisions, Set<Instruction> plain) {
        Ranges r = Ranges.of(f);
        // Decide everything first: the analysis refers to the compares that
        // the rewrites remove.
        List<Rewrite> rewrites = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            if (!r.isReachable(b)) continue;
            for (Instruction i : b.insts) {
                Rewrite w = decide(i, r, divisions, plain.contains(i));
                if (w != null) rewrites.add(w);
            }
        }
        boolean changed = false;
        for (Rewrite w : rewrites) {
            Instruction i = w.at();
            if (i.block == null) continue;
            // Operands are read now: earlier rewrites may have replaced them.
            Value v = switch (w.kind()) {
                case PRODUCT_TEST -> productTest(i);
                case CONSTANT -> w.constant();
                case DIVIDEND -> i.op(0);
                case NON_NEGATIVE_DIVISION -> StrengthReduce.divide(i, i.op(0), ((Const) i.op(1)).value, i.op == Op.SREM, true);
                case REDUCTION -> reduce(i, i.op(0), ((Const) i.op(1)).value, w.range());
                case LINEAR_DIVISION -> linearDivide(i, w.nonNegative());
            };
            if (v == null) continue;
            i.replaceAllUsesWith(v);
            i.erase();
            changed = true;
        }
        return changed;
    }

    // For a,d > 0, a <= x / d iff a*d <= x. For x < 0 both are false.
    // Widen before multiplying so even the product of two INT_MAXs fits.
    private static Value productTest(Instruction i) {
        int side = i.pred.equals("sle") ? 0 : 1;
        if (!(i.op(1 - side) instanceof Instruction q) || q.op != Op.SDIV) return null;
        Instruction a = Instruction.cast(Op.SEXT, i.op(side), Ty.I64);
        Instruction d = Instruction.cast(Op.SEXT, q.op(1), Ty.I64);
        Instruction x = Instruction.cast(Op.SEXT, q.op(0), Ty.I64);
        Instruction product = Instruction.binary(Op.MUL, a, d);
        Instruction test = Instruction.icmp("sle", product, x);
        for (Instruction t : List.of(a, d, x, product, test)) i.block.insertBefore(i, t);
        return test;
    }

    private static Rewrite decide(Instruction i, Ranges r, boolean divisions, boolean plain) {
        if (!Ranges.isInt(i.ty) || !(i.op == Op.PHI || i.isPureValue()) || i.op == Op.CALL) return null;
        Interval v = r.range(i);
        if (v == null) return null;
        if (v.isConstant()) return new Rewrite(i, Kind.CONSTANT, Const.of(i.ty, v.lo()), null, false);
        if (i.op == Op.ICMP && (i.pred.equals("sle") || i.pred.equals("sge"))) {
            int side = i.pred.equals("sle") ? 0 : 1;
            if (i.op(1 - side) instanceof Instruction q && q.op == Op.SDIV && q.ty == Ty.I32
                    && q.block == i.block && q.users.size() == 1 && !(q.op(1) instanceof Const)) {
                Interval a = r.at(i.op(side), i.block), d = r.at(q.op(1), i.block);
                if (a != null && a.lo() > 0 && d != null && d.lo() > 0) {
                    return new Rewrite(i, Kind.PRODUCT_TEST, null, null, false);
                }
            }
        }
        if (i.op != Op.SREM && i.op != Op.SDIV) return null;
        Interval x = r.at(i.op(0), i.block), y = r.at(i.op(1), i.block);
        if (x == null || y == null) return null;
        if (i.op == Op.SREM && x.lo() >= 0 && x.hi() < y.lo()) return new Rewrite(i, Kind.DIVIDEND, null, null, false);
        if (!divisions || i.ty != Ty.I32 || !(i.op(1) instanceof Const d)) return null;
        if (i.op == Op.SREM && stages(x, d.value) != null) return new Rewrite(i, Kind.REDUCTION, null, x, false);
        Interval fold = plain ? null : linearRange(linear(i.op(0), true), r, i.block);
        if (fold != null) return new Rewrite(i, Kind.LINEAR_DIVISION, null, null, fold.lo() >= 0);
        if (x.lo() >= 0) return new Rewrite(i, Kind.NON_NEGATIVE_DIVISION, null, null, false);
        return null;
    }

    /**
     * Thresholds of the conditional subtractions (positive) and additions
     * (negative) that bring x srem d into |r| < |d|; null if more than
     * MAX_STAGES are needed.
     */
    private static List<Long> stages(Interval x, long d) {
        long a = Math.abs(d);
        if (a < 2 || a > 1L << 29) return null;
        List<Long> out = new ArrayList<>();
        int up = side(x.hi(), a, out, 1), down = side(-x.lo(), a, out, -1);
        return up < 0 || down < 0 || up + down > MAX_STAGES ? null : out;
    }

    /** Stages for values up to bound (2a then a, as needed), signed by sign. */
    private static int side(long bound, long a, List<Long> out, int sign) {
        if (bound < a) return 0;
        if (bound >= 4 * a) return -1;
        if (bound >= 2 * a) out.add(sign * 2 * a);
        out.add(sign * a);
        return bound >= 2 * a ? 2 : 1;
    }

    private static Value reduce(Instruction at, Value x, long d, Interval range) {
        List<Long> thresholds = stages(range, d);
        if (thresholds == null) return null;
        Value r = x;
        for (long t : thresholds) {
            Instruction test = Instruction.icmp(t > 0 ? "sge" : "sle", r, Const.i32(t));
            Instruction moved = Instruction.binary(Op.SUB, r, Const.i32(t));
            Instruction picked = Instruction.select(test, moved, r);
            at.block.insertBefore(at, test);
            at.block.insertBefore(at, moved);
            at.block.insertBefore(at, picked);
            r = picked;
        }
        return r;
    }

    /**
     * v as c * a + b (or c * a) where a is the previous value of a
     * recurrence (a phi, a select of such values, or a remainder/quotient):
     * only on such a chain does the shorter path from a pay for the extra
     * multiply (b * M) and add; elsewhere the fold only adds instructions.
     * Without recurrence any a is accepted (when applying a decided rewrite,
     * a may already have been replaced by its expansion).
     */
    private static Linear linear(Value v, boolean recurrence) {
        if (!(v instanceof Instruction x)) return null;
        Instruction m;
        Value b;
        if (x.op == Op.MUL) {
            m = x;
            b = Const.i32(0);
        } else if (x.op == Op.ADD && x.op(0) instanceof Instruction l && l.op == Op.MUL) {
            m = l;
            b = x.op(1);
        } else if (x.op == Op.ADD && x.op(1) instanceof Instruction l && l.op == Op.MUL) {
            m = l;
            b = x.op(0);
        } else {
            return null;
        }
        int k = m.op(1) instanceof Const ? 1 : m.op(0) instanceof Const ? 0 : -1;
        if (k < 0 || !(m.op(1 - k) instanceof Instruction a)) return null;
        if (recurrence && a.op != Op.PHI && a.op != Op.SELECT && a.op != Op.SREM && a.op != Op.SDIV) return null;
        return new Linear(x, a, ((Const) m.op(k)).value, b);
    }

    /** The exact interval of c * a + b where block uses it; null unless it lies within i32 (no wrap). */
    private static Interval linearRange(Linear f, Ranges r, BasicBlock where) {
        if (f == null) return null;
        Interval ia = r.at(f.a(), where);
        Interval ib = f.b() instanceof Const kb ? new Interval(kb.value, kb.value) : r.at(f.b(), where);
        if (ia == null || ib == null) return null;
        // |c|, |a| <= 2^31 and |b| <= 2^31: no long overflow below.
        long c = f.c();
        long lo = Math.min(c * ia.lo(), c * ia.hi()) + ib.lo();
        long hi = Math.max(c * ia.lo(), c * ia.hi()) + ib.hi();
        return lo < Integer.MIN_VALUE || hi > Integer.MAX_VALUE ? null : new Interval(lo, hi);
    }

    /**
     * Operands are read again: an earlier rewrite may have replaced a or b
     * by an equal value (the mul and add themselves are never rewritten).
     */
    private static Value linearDivide(Instruction at, boolean nonNegative) {
        Linear f = linear(at.op(0), false);
        if (f == null) return null;
        long d = ((Const) at.op(1)).value;
        return StrengthReduce.divideLinear(at, f.x(), f.a(), f.c(), f.b(), d, at.op == Op.SREM, nonNegative);
    }
}
