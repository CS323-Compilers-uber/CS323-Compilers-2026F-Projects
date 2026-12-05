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

/**
 * Removes work that integer ranges (see Ranges) show to be unnecessary
 * (run before StrengthReduce, while srem and sdiv still say what they
 * compute: once expanded, x - q * d has lost the bound |x % d| < |d|).
 *
 * - An integer instruction whose interval is a single value becomes that
 *   constant. This decides compares: a bounds test of an index known to be
 *   in range, the in-object guard of a speculated load, a branch on such a
 *   test.
 * - x srem y with 0 <= x < y becomes x.
 * - Division by a constant of a non-negative x is expanded without the
 *   sign corrections (StrengthReduce.divide with nonNegative): x % 2^k
 *   becomes x & (2^k - 1), and the magic quotient loses its - (x >>s 31).
 */
public final class RangeFold {
    private RangeFold() {}

    private enum Kind { CONSTANT, DIVIDEND, NON_NEGATIVE_DIVISION }

    /** Replace at by the constant, by its first operand, or by a division without sign corrections. */
    private record Rewrite(Instruction at, Kind kind, Const constant) {}

    public static boolean run(Function f) {
        Ranges r = Ranges.of(f);
        // Decide everything first: the analysis refers to the compares that
        // the rewrites remove.
        List<Rewrite> rewrites = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            if (!r.isReachable(b)) continue;
            for (Instruction i : b.insts) {
                Rewrite w = decide(i, r);
                if (w != null) rewrites.add(w);
            }
        }
        boolean changed = false;
        for (Rewrite w : rewrites) {
            Instruction i = w.at();
            if (i.block == null) continue;
            // Operands are read now: earlier rewrites may have replaced them.
            Value v = switch (w.kind()) {
                case CONSTANT -> w.constant();
                case DIVIDEND -> i.op(0);
                case NON_NEGATIVE_DIVISION -> StrengthReduce.divide(i, i.op(0), ((Const) i.op(1)).value, i.op == Op.SREM, true);
            };
            if (v == null) continue;
            i.replaceAllUsesWith(v);
            i.erase();
            changed = true;
        }
        return changed;
    }

    private static Rewrite decide(Instruction i, Ranges r) {
        if (!Ranges.isInt(i.ty) || !(i.op == Op.PHI || i.isPureValue()) || i.op == Op.CALL) return null;
        Interval v = r.range(i);
        if (v == null) return null;
        if (v.isConstant()) return new Rewrite(i, Kind.CONSTANT, Const.of(i.ty, v.lo()));
        if (i.op != Op.SREM && i.op != Op.SDIV) return null;
        Interval x = r.at(i.op(0), i.block), y = r.at(i.op(1), i.block);
        if (x == null || y == null || x.lo() < 0) return null;
        if (i.op == Op.SREM && x.hi() < y.lo()) return new Rewrite(i, Kind.DIVIDEND, null);
        if (i.ty == Ty.I32 && i.op(1) instanceof Const) return new Rewrite(i, Kind.NON_NEGATIVE_DIVISION, null);
        return null;
    }
}
