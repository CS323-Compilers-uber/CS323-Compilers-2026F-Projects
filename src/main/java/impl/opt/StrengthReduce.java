package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;

/** Replaces expensive operations by cheap equivalent sequences. clang -O0
 * keeps every sdiv/srem as an idiv instruction (tens of cycles of latency),
 * even for a constant divisor, and calls __spl_pow for every ^.
 * Division by a constant d (signed, truncating; Hacker's Delight ch. 10):
 *   |d| = 2^k:  q = (x + ((x >>s 31) >>u (32-k))) >>s k
 *   otherwise:  choose the smallest s with 2^s > bound(|x|) * |d|.
 *               M = floor(2^s / |d|) + 1.
 *               q = (x * M) >>s s, plus 1 when x < 0.
 * With e = M|d| - 2^s we have 1 <= e <= |d|, so e|x| < 2^s.
 * The error cannot cross the next integer. Narrow the product only if it fits.
 * A negative d negates q; x % d = x - q * |d| (C/LLVM sign rule).
 * Also: x * 2^k -> x << k;  x ^ c (c constant) -> square-and-multiply;
 * 2 ^ x -> (x <u 32) ? 1 << x : 0. */
public final class StrengthReduce {

    private static final int MAX_POW_EXPONENT = 1 << 16;
    static final java.util.Map<Value, Long> KNOWN = new java.util.HashMap<>(); // lowered x % d: < |d|; Unroll's counters
    private static DomTree dom;

    private StrengthReduce() {}

    /** Share quotients and exploit bounds before unrolling. Lower other divisions afterwards. */
    public static boolean run(Function f, boolean divisions) {
        boolean changed = false;
        dom = new DomTree(f);
        for (BasicBlock b : f.blocks) {
            // Work backwards so the users still see the bounds of a preceding remainder.
            var instructions = new ArrayList<>(b.insts);
            java.util.Collections.reverse(instructions);
            for (Instruction i : instructions) {
                if (i.block == null) continue;
                Value r = rewrite(i, divisions);
                if (
                    r instanceof Instruction &&
                    i.op == Op.SREM &&
                    i.op(1) instanceof Const d
                ) KNOWN.put(r, Math.abs(d.value) - 1);
                if (r != null) {
                    i.replaceAllUsesWith(r);
                    i.erase();
                    changed = true;
                }
            }
        }
        return changed;
    }

    private static Value rewrite(Instruction i, boolean divisions) {
        // For i > 0, i <= trunc(x/i) is equivalent to i*i <= x, even for x < 0.
        if (i.op == Op.ICMP && (i.pred.equals("sle") || i.pred.equals("sge"))) {
            int side = i.pred.equals("sle") ? 0 : 1;
            Value v = i.op(side);
            if (
                i.op(1 - side) instanceof Instruction div &&
                div.op == Op.SDIV &&
                div.op(1) == v &&
                div.users.size() == 1 &&
                Bounds.counter(v, 1) >= 0
            ) {
                Value wide = emit(i, Instruction.cast(Op.SEXT, v, Ty.I64));
                Value x = emit(i, Instruction.cast(Op.SEXT, div.op(0), Ty.I64));
                return emit(
                    i,
                    Instruction.icmp("sle", bin(i, Op.MUL, wide, wide), x)
                );
            }
        }
        if (i.ty != Ty.I32) return null;
        if (
            divisions &&
            i.op == Op.ZEXT &&
            i.op(0) instanceof Instruction t &&
            t.op == Op.TRUNC &&
            t.ty == Ty.I8 &&
            t.op(0).ty == Ty.I32 &&
            Long.compareUnsigned(Bounds.upper(t.op(0), 4), 255) <= 0
        ) return t.op(0);
        if (
            !divisions &&
            (i.op == Op.SDIV || i.op == Op.SREM) &&
            i.op(1) instanceof Const d &&
            d.value > 1 &&
            Long.bitCount(d.value) == 1 &&
            guarded(i.op(0), i.block, Bounds.upper(i.op(0), 6)) >= 0
        ) {
            if (i.op == Op.SREM) return bin(
                i,
                Op.AND,
                i.op(0),
                Const.i32(d.value - 1)
            );
            return bin(
                i,
                Op.ASHR,
                i.op(0),
                Const.i32(Long.numberOfTrailingZeros(d.value))
            );
        }
        if (
            !divisions &&
            i.op == Op.SREM &&
            i.op(1) instanceof Const d &&
            d.value > 1 &&
            i.op(0) instanceof Instruction add &&
            add.op == Op.ADD &&
            add.op(1) instanceof Const c
        ) {
            long m = d.value;
            // Reduce (a+b+m)%m before rewriting the remainders that bound a and b.
            if (
                c.value == m &&
                3 * m <= Integer.MAX_VALUE &&
                add.op(0) instanceof Instruction a &&
                a.op == Op.ADD &&
                magnitude(a.op(0)) + magnitude(a.op(1)) < 2 * m
            ) return divide(i, add, m, true, Bounds.upper(add, 5));
            // For -2m < x+c < m, only x+c <= -m needs a correction.
            long hi = Bounds.upper(add.op(0), 6);
            if (hi >= 0 && hi + c.value <= Integer.MAX_VALUE) {
                if (c.value > -m && hi + c.value < m) return add;
                if (c.value <= -m && c.value > -2 * m && hi + c.value < m) {
                    Value low = emit(
                        i,
                        Instruction.icmp("sle", add, Const.i32(-m))
                    );
                    return emit(
                        i,
                        Instruction.select(low, bin(i, Op.ADD, add, d), add)
                    );
                }
            }
        }
        // Merge constant pairs early. Keep variable pairs visible until after unrolling.
        if (
            i.op == Op.SREM &&
            divisions != i.op(1) instanceof Const &&
            i
                .op(0)
                .users.stream()
                .anyMatch(
                    q ->
                        q.op == Op.SDIV &&
                        q.block == i.block &&
                        Simplify.same(q.op(1), i.op(1))
                )
        ) {
            Value q = bin(i, Op.SDIV, i.op(0), i.op(1));
            return bin(i, Op.SUB, i.op(0), bin(i, Op.MUL, q, i.op(1)));
        }
        if (
            divisions &&
            (i.op == Op.SDIV || i.op == Op.SREM) &&
            i.op(1) instanceof Const c
        ) return divide(
            i,
            i.op(0),
            c.value,
            i.op == Op.SREM,
            guarded(i.op(0), i.block, Bounds.upper(i.op(0), 5))
        );
        if (
            i.op == Op.MUL &&
            i.op(1) instanceof Const c &&
            c.value > 1 &&
            Long.bitCount(c.value) == 1
        ) {
            return bin(
                i,
                Op.SHL,
                i.op(0),
                Const.i32(Long.numberOfTrailingZeros(c.value))
            );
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

    /** Bound |x|. During unrolling a phi with just its initial input still lacks the backedge. */
    static long magnitude(Value v) {
        return magnitude(v, 3);
    }

    private static long magnitude(Value v, int depth) {
        if (v instanceof Const c) return Math.abs(c.value);
        if (KNOWN.containsKey(v)) return KNOWN.get(v);
        if (
            v instanceof Instruction p &&
            p.op == Op.PHI &&
            p.numOps() > 1 &&
            depth > 0
        ) return Bounds.counter(p, 0) >= 0
            ? Bounds.counter(p, 0)
            : p
                  .operands()
                  .stream()
                  .mapToLong(in -> in == p ? 0 : magnitude(in, depth - 1))
                  .max()
                  .orElse(0);
        if (v instanceof Instruction i) {
            if (
                depth > 0 && (i.op == Op.ADD || i.op == Op.SUB)
            ) return Math.min(
                1L << 31,
                magnitude(i.op(0), depth - 1) + magnitude(i.op(1), depth - 1)
            );
            if (
                i.op == Op.SREM && i.op(1) instanceof Const d && d.value != 0
            ) return Math.abs(d.value) - 1;
            if (i.op == Op.SELECT && depth > 0) return Math.max(
                magnitude(i.op(1), depth - 1),
                magnitude(i.op(2), depth - 1)
            );
            if (i.op == Op.SEXT && i.op(0).ty == Ty.I8) return 128;
            if (i.op == Op.ZEXT && i.op(0).ty == Ty.I8) return 255;
        }
        return 1L << 31;
    }

    static Value divide(
        Instruction at,
        Value x,
        long d,
        boolean remainder,
        long hi
    ) {
        if (d == 0 || d == Integer.MIN_VALUE || d == 1 || d == -1) return null;
        long abs = Math.abs(d);
        // For 0 <= x < 4m subtract 2m and m conditionally, largest first.
        if (remainder && hi >= 0 && hi < 4 * abs) {
            for (long m = 2 * abs; m >= abs; m /= 2) if (hi >= m) {
                Value c = Const.i32(m);
                Value less = emit(at, Instruction.icmp("slt", x, c));
                x = emit(
                    at,
                    Instruction.select(less, x, bin(at, Op.SUB, x, c))
                );
            }
            return x;
        }
        // For m = |d| and |v| < 2m, reduce either v or v+m. With the bias,
        // any negative v needs +m. Without it only v <= -m does.
        boolean biasedSum =
            x instanceof Instruction add &&
            add.op == Op.ADD &&
            Simplify.isConst(add.op(1), abs) &&
            3 * abs <= Integer.MAX_VALUE &&
            add.op(0) instanceof Instruction a &&
            (a.op == Op.ADD || a.op == Op.SUB);
        Value v = biasedSum ? ((Instruction) x).op(0) : x;
        if (
            remainder &&
            abs <= 1 << 30 &&
            v instanceof Instruction a &&
            (a.op == Op.ADD || a.op == Op.SUB) &&
            magnitude(a.op(0)) + magnitude(a.op(1)) < 2 * abs
        ) {
            Value high = emit(at, Instruction.icmp("sge", v, Const.i32(abs)));
            // A nonnegative increment cannot push a previous remainder below -m.
            if (
                !biasedSum &&
                a.op == Op.ADD &&
                magnitude(a.op(0)) < abs &&
                Bounds.upper(a.op(1), 4) >= 0
            ) return emit(
                at,
                Instruction.select(high, bin(at, Op.SUB, v, Const.i32(abs)), v)
            );
            Value low = emit(
                at,
                Instruction.icmp("sle", v, Const.i32(biasedSum ? -1 : -abs))
            );
            Value up = emit(
                at,
                Instruction.select(low, bin(at, Op.ADD, v, Const.i32(abs)), v)
            );
            return emit(
                at,
                Instruction.select(high, bin(at, Op.SUB, v, Const.i32(abs)), up)
            );
        }
        if (hi >= 0 && hi < abs) return remainder ? x : Const.i32(0);
        Value q;
        if (Long.bitCount(abs) == 1) {
            int k = Long.numberOfTrailingZeros(abs);
            Value sign =
                hi >= 0 ? Const.i32(0) : bin(at, Op.ASHR, x, Const.i32(31));
            Value bias = bin(at, Op.LSHR, sign, Const.i32(32 - k));
            Value biased = bin(at, Op.ADD, x, bias);
            if (remainder) return bin(
                at,
                Op.SUB,
                x,
                bin(at, Op.AND, biased, Const.i32(-abs))
            );
            q = bin(at, Op.ASHR, biased, Const.i32(k));
        } else {
            // If |x| is small, the same reciprocal division fits entirely in i32.
            long max = hi >= 0 ? Math.min(hi, magnitude(x)) : magnitude(x);
            int s = 64 - Long.numberOfLeadingZeros(max * abs);
            long magic = (1L << s) / abs + 1;
            // Distribute the wide multiply only if a*c+b cannot wrap.
            Value product;
            if (s < 31 && max * magic <= Integer.MAX_VALUE) product = bin(
                at,
                Op.MUL,
                x,
                Const.i32(magic)
            );
            else if (
                x instanceof Instruction add &&
                add.op == Op.ADD &&
                add.op(0) instanceof Instruction mul &&
                mul.op == Op.MUL &&
                mul.op(1) instanceof Const c &&
                magnitude(mul.op(0)) * Math.abs(c.value) +
                    magnitude(add.op(1)) <=
                    Integer.MAX_VALUE
            ) product = bin(
                at,
                Op.ADD,
                scaled(at, mul.op(0), c.value * magic),
                scaled(at, add.op(1), magic)
            );
            else product = scaled(at, x, magic);
            Value low = bin(at, Op.ASHR, product, Const.of(product.ty, s));
            if (low.ty == Ty.I64) low = emit(
                at,
                Instruction.cast(Op.TRUNC, low, Ty.I32)
            );
            Value sign =
                hi >= 0 ? Const.i32(0) : bin(at, Op.ASHR, x, Const.i32(31));
            if (remainder) {
                // Compute x + (sign & -abs) in parallel with low * abs.
                Value adjusted = bin(
                    at,
                    Op.ADD,
                    x,
                    bin(at, Op.AND, sign, Const.i32(-abs))
                );
                return bin(
                    at,
                    Op.SUB,
                    adjusted,
                    bin(at, Op.MUL, low, Const.i32(abs))
                );
            }
            q = bin(at, Op.SUB, low, sign);
        }
        return d < 0 ? bin(at, Op.SUB, Const.i32(0), q) : q;
    }

    /** Without a bound, x >= 0 still holds below a dominating edge x < c (false) or x > c (true) with c >= 0. */
    private static long guarded(Value x, BasicBlock b, long hi) {
        for (
            BasicBlock p;
            hi < 0 && dom.isReachable(b) && (p = dom.idom.get(b)) != b;
            b = p
        ) {
            Instruction t = p.terminator();
            if (
                dom.preds.get(b).size() == 1 &&
                t.op == Op.CONDBR &&
                t.op(0) instanceof Instruction c &&
                c.op == Op.ICMP &&
                c.op(0) == x &&
                c.op(1) instanceof Const k &&
                k.value >= 0 &&
                c.pred.startsWith(t.targets.get(1) == b ? "sl" : "sg")
            ) return Integer.MAX_VALUE;
        }
        return hi;
    }

    private static Value scaled(Instruction at, Value x, long factor) {
        return bin(
            at,
            Op.MUL,
            emit(at, Instruction.cast(Op.SEXT, x, Ty.I64)),
            Const.of(Ty.I64, factor)
        );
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
                if ((e & 1) != 0) result =
                    result == null ? square : bin(at, Op.MUL, result, square);
                e >>= 1;
                if (e == 0) break;
                square = bin(at, Op.MUL, square, square);
            }
            return result;
        }
        if (base instanceof Const b && b.value == 2) {
            Value exponent = at.op(1);
            Value inRange = emit(
                at,
                Instruction.icmp("ult", exponent, Const.i32(32))
            );
            Value shifted = bin(at, Op.SHL, Const.i32(1), exponent);
            return emit(at, Instruction.select(inRange, shifted, Const.i32(0)));
        }
        return null;
    }
}
