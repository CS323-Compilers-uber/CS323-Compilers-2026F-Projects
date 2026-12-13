package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;

/**
 * Replaces expensive operations by cheap equivalent sequences. clang -O0
 * keeps every sdiv/srem as an idiv instruction (tens of cycles of latency),
 * even for a constant divisor, and calls __spl_pow for every ^.
 *
 * Division by a constant d (signed, truncating; Hacker's Delight ch. 10):
 *   |d| = 2^k:  q = (x + ((x >>s 31) >>u (32-k))) >>s k
 *   otherwise:  s = 32 + floor(log2 |d|),  M = floor(2^s / |d|) + 1,
 *               q = ((sext x) * M) >>s s, plus 1 when x < 0.
 * With e = M|d| - 2^s we have 1 <= e <= |d| < 2^(s-31), so e|x| < 2^s for
 * every 32-bit x: the error term never reaches the next integer and q is
 * exactly trunc(x / |d|). The product fits in i64 since M <= 2^32.
 * A negative d negates q; x % d = x - q * |d| (C/LLVM sign rule).
 *
 * Also: x * 2^k -> x << k;  x ^ c (c constant) -> square-and-multiply;
 * 2 ^ x -> (x <u 32) ? 1 << x : 0.
 */
public final class StrengthReduce {
    private static final int MAX_POW_EXPONENT = 1 << 16;

    private StrengthReduce() {}

    public static boolean run(Function f) {
        return run(f, true);
    }

    /** Without divisions, sdiv/srem by constants are left for a later run (see RangeFold.run). */
    public static boolean run(Function f, boolean divisions) {
        boolean changed = false;
        for (BasicBlock b : f.blocks) {
            for (Instruction i : new ArrayList<>(b.insts)) {
                if (i.block == null) continue;
                Value r = rewrite(i, divisions);
                if (r != null) {
                    i.replaceAllUsesWith(r);
                    i.erase();
                    changed = true;
                }
            }
        }
        return changed;
    }

    /**
     * x * (2^k + 1) -> (x << k) + x and x * (2^k - 1) -> (x << k) - x: two
     * one-cycle operations instead of a three-cycle multiply, which runs on
     * a single port. Run after RangeFold and ModFold, which read linear forms
     * from the multiplies.
     */
    public static boolean multiplies(Function f) {
        boolean changed = false;
        for (BasicBlock b : f.blocks) {
            for (Instruction i : new ArrayList<>(b.insts)) {
                if (i.op != Op.MUL || i.ty != Ty.I32 || !(i.op(1) instanceof Const c) || c.value < 3) continue;
                Op op = Long.bitCount(c.value - 1) == 1 ? Op.ADD : Long.bitCount(c.value + 1) == 1 ? Op.SUB : null;
                if (op == null) continue;
                long k = Long.numberOfTrailingZeros(op == Op.ADD ? c.value - 1 : c.value + 1);
                Value shifted = bin(i, Op.SHL, i.op(0), Const.i32(k));
                i.replaceAllUsesWith(bin(i, op, shifted, i.op(0)));
                i.erase();
                changed = true;
            }
        }
        return changed;
    }

    private static Value rewrite(Instruction i, boolean divisions) {
        if (i.ty != Ty.I32) return null;
        if (divisions && (i.op == Op.SDIV || i.op == Op.SREM) && i.op(1) instanceof Const c) {
            return divide(i, i.op(0), c.value, i.op == Op.SREM);
        }
        if (i.op == Op.MUL && i.op(1) instanceof Const c && c.value > 1 && Long.bitCount(c.value) == 1) {
            return emit(i, Instruction.binary(Op.SHL, i.op(0), Const.i32(Long.numberOfTrailingZeros(c.value))));
        }
        if (i.op == Op.CALL && i.callee.name.equals("__spl_pow")) return pow(i);
        return null;
    }

    private static Instruction emit(Instruction at, Instruction created) {
        at.block.insertBefore(at, created);
        return created;
    }

    private static Instruction bin(Instruction at, Op op, Value a, Value b) {
        return emit(at, Instruction.binary(op, a, b));
    }

    private static Value divide(Instruction at, Value x, long d, boolean remainder) {
        return divide(at, x, d, remainder, false);
    }

    /**
     * With nonNegative (x >= 0 is known, see RangeFold) the sign corrections
     * are left out: q = x >>s k, x % 2^k = x & (2^k - 1), and the magic
     * quotient needs no + 1.
     */
    static Value divide(Instruction at, Value x, long d, boolean remainder, boolean nonNegative) {
        if (d == 0 || d == Integer.MIN_VALUE || d == 1 || d == -1) return null;
        long abs = Math.abs(d);
        Value q;
        if (Long.bitCount(abs) == 1 && nonNegative) {
            int k = Long.numberOfTrailingZeros(abs);
            if (remainder) return bin(at, Op.AND, x, Const.i32(abs - 1));
            q = bin(at, Op.ASHR, x, Const.i32(k));
        } else if (Long.bitCount(abs) == 1) {
            int k = Long.numberOfTrailingZeros(abs);
            Value sign = bin(at, Op.ASHR, x, Const.i32(31));
            Value bias = bin(at, Op.LSHR, sign, Const.i32(32 - k));
            Value biased = bin(at, Op.ADD, x, bias);
            if (remainder) {
                // x - (biased & -2^k)
                Value rounded = bin(at, Op.AND, biased, Const.i32(-abs));
                return bin(at, Op.SUB, x, rounded);
            }
            q = bin(at, Op.ASHR, biased, Const.i32(k));
        } else {
            int s = 32 + 63 - Long.numberOfLeadingZeros(abs);
            long magic = (1L << s) / abs + 1;
            Value wide = emit(at, Instruction.cast(Op.SEXT, x, Ty.I64));
            Value product = bin(at, Op.MUL, wide, Const.of(Ty.I64, magic));
            Value shifted = bin(at, Op.ASHR, product, Const.of(Ty.I64, s));
            Value low = emit(at, Instruction.cast(Op.TRUNC, shifted, Ty.I32));
            if (nonNegative) {
                q = low;
            } else {
                Value sign = bin(at, Op.ASHR, x, Const.i32(31));
                q = bin(at, Op.SUB, low, sign);
            }
        }
        if (remainder) {
            Value back = bin(at, Op.MUL, q, Const.i32(abs));
            return bin(at, Op.SUB, x, back);
        }
        return d < 0 ? bin(at, Op.SUB, Const.i32(0), q) : q;
    }

    /**
     * Division by a constant d (|d| not a power of two) of x = c * a + b,
     * where the caller has shown that c * a + b does not wrap in i32. The
     * magic product x * M is computed as a * (c * M) + b * M: modulo 2^64
     * this equals x * M, which fits in i64, so the i64 arithmetic gives it
     * exactly even if a partial product wraps. The path from a then has one
     * multiply instead of the multiply by c, the add, and the multiply by M.
     */
    static Value divideLinear(Instruction at, Value x, Value a, long c, Value b, long d, boolean remainder,
            boolean nonNegative) {
        long abs = Math.abs(d);
        if (d == Integer.MIN_VALUE || abs <= 1 || Long.bitCount(abs) == 1) return null;
        int s = 32 + 63 - Long.numberOfLeadingZeros(abs);
        long magic = (1L << s) / abs + 1;
        Value wa = emit(at, Instruction.cast(Op.SEXT, a, Ty.I64));
        Value product = bin(at, Op.MUL, wa, Const.of(Ty.I64, c * magic));
        if (!(b instanceof Const k)) {
            Value wb = emit(at, Instruction.cast(Op.SEXT, b, Ty.I64));
            product = bin(at, Op.ADD, product, bin(at, Op.MUL, wb, Const.of(Ty.I64, magic)));
        } else if (k.value != 0) {
            product = bin(at, Op.ADD, product, Const.of(Ty.I64, k.value * magic));
        }
        Value shifted = bin(at, Op.ASHR, product, Const.of(Ty.I64, s));
        Value q = emit(at, Instruction.cast(Op.TRUNC, shifted, Ty.I32));
        if (!nonNegative) q = bin(at, Op.SUB, q, bin(at, Op.ASHR, x, Const.i32(31)));
        if (remainder) return bin(at, Op.SUB, x, bin(at, Op.MUL, q, Const.i32(abs)));
        return d < 0 ? bin(at, Op.SUB, Const.i32(0), q) : q;
    }

    private static Value pow(Instruction at) {
        Value base = at.op(0);
        if (at.op(1) instanceof Const c) {
            long e = c.value;
            if (e < 0) return Const.i32(0);
            if (e == 0) return Const.i32(1);
            if (e > MAX_POW_EXPONENT) return null;
            Value result = null;
            Value square = base;
            while (true) {
                if ((e & 1) != 0) result = result == null ? square : bin(at, Op.MUL, result, square);
                e >>= 1;
                if (e == 0) break;
                square = bin(at, Op.MUL, square, square);
            }
            return result;
        }
        if (base instanceof Const b && b.value == 2) {
            Value exponent = at.op(1);
            Value inRange = emit(at, Instruction.icmp("ult", exponent, Const.i32(32)));
            Value shifted = bin(at, Op.SHL, Const.i32(1), exponent);
            return emit(at, Instruction.select(inRange, shifted, Const.i32(0)));
        }
        return null;
    }
}
