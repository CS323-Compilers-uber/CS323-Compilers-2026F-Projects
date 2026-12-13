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
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Folds a remainder into another remainder by the same divisor. For d > 0,
 *   (c * (y % d) + b) % d == (c * y + b) % d
 * whenever both dividends are exact (no wrap) and non-negative: they are
 * congruent modulo d, and truncating remainders of congruent non-negative
 * integers agree.
 *
 * The dividend of each z = D % d is expanded into a linear form
 * sum c_i * a_i + k through add, sub, and mul and shl by constants. When
 * the form's range lies within i32 it is exactly D: the i32 operations
 * agree with integer arithmetic modulo 2^32. Replace y % d with y inside
 * the same block or recurrence, even if the inner remainder is an independent
 * summand. Both outer dividends must stay non-negative and within i32.
 * In a loop unrolled k times (x = (x * 17 + y) % p, see Unroll and
 * SignVersion), step j + 1 then depends on step j - 2 instead of step j,
 * and only one remainder in three lies on the loop-carried path.
 *
 * The new dividend adds the atoms of the recurrence last, as c * a + rest,
 * so that the other atoms are summed off the loop-carried path.
 *
 * Also, a remainder whose dividend exceeds that of an earlier remainder of
 * the block by a constant is computed from it (see sibling).
 */
public final class ModFold {
    private static final int MAX_TERMS = 8;
    private static final int MAX_VISITS = 64;
    private static final long MAX_COEFFICIENT = Integer.MAX_VALUE;

    private ModFold() {}

    /** sum c * atom + k. */
    private static final class Form {
        final Map<Value, Long> terms = new LinkedHashMap<>();
        long k;
        int visits;

        void add(Value atom, long c) {
            long sum = Math.addExact(terms.getOrDefault(atom, 0L), c);
            if (sum == 0) terms.remove(atom);
            else terms.put(atom, sum);
        }
    }

    /**
     * Folded remainders whose dividend can reach 4d are added to plain: with
     * few remainders left on the loop-carried path, the body's length bounds
     * the loop rather than that path, so RangeFold should expand them with
     * the plain magic multiply, not its linear division (one i64 multiply
     * more for a shorter path from the recurrence's atom).
     */
    public static boolean run(Function f, Set<Instruction> plain) {
        Ranges r = Ranges.of(f);
        List<Instruction> olds = new ArrayList<>(), news = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            if (!r.isReachable(b)) continue;
            Map<Instruction, Form> earlier = new LinkedHashMap<>();
            for (Instruction z : new ArrayList<>(b.insts)) {
                if (z.op != Op.SREM || z.ty != Ty.I32 || !(z.op(1) instanceof Const d) || d.value < 2) continue;
                Form form = expand(z.op(0));
                if (form == null || !nonNegative(range(form, r, b))) continue;
                Instruction s = sibling(d.value, form, earlier);
                earlier.put(z, form);
                Instruction w;
                if (s != null) {
                    long delta = form.k - earlier.get(s).k;
                    Value dividend = delta == 0 ? s : insert(z, Instruction.binary(Op.ADD, s, Const.i32(delta)));
                    w = insert(z, Instruction.binary(Op.SREM, dividend, d));
                } else {
                    Set<Instruction> later = dependents(z);
                    Form folded = fold(form, d.value, later, r, b);
                    if (folded == null) continue;
                    w = insert(z, Instruction.binary(Op.SREM, emit(z, folded, later), d));
                    if (range(folded, r, b).hi() >= 4 * d.value) plain.add(w);
                }
                olds.add(z);
                news.add(w);
            }
        }
        // The new dividends refer to the old remainders; replace those only now.
        for (int i = 0; i < olds.size(); i++) {
            olds.get(i).replaceAllUsesWith(news.get(i));
            olds.get(i).erase();
        }
        if (olds.isEmpty()) return false;
        Dce.run(f);
        return true;
    }

    /**
     * An earlier remainder w = D' % d of the block whose dividend differs from
     * z's by a constant 0 <= delta < d (both non-negative), or null: then
     * z = (w + delta) % d, which RangeFold reduces by one conditional
     * subtraction. In an unrolled loop, (i + 1) % d, (i + 2) % d, ... thus
     * follow from i % d.
     */
    private static Instruction sibling(long d, Form form, Map<Instruction, Form> earlier) {
        for (Map.Entry<Instruction, Form> e : earlier.entrySet()) {
            long delta = form.k - e.getValue().k;
            if (((Const) e.getKey().op(1)).value == d && delta >= 0 && delta < d
                    && e.getValue().terms.equals(form.terms)) {
                return e.getKey();
            }
        }
        return null;
    }

    /**
     * Substitute same-block or loop-carried remainders one at a time, as
     * long as the result stays non-negative and within MAX_TERMS terms; null
     * if no atom could be replaced.
     */
    private static Form fold(Form form, long d, Set<Instruction> later, Ranges r, BasicBlock b) {
        Set<Value> tried = new HashSet<>();
        boolean folded = false;
        while (true) {
            Instruction a = null;
            for (Value v : form.terms.keySet()) {
                if (v instanceof Instruction x && x.op == Op.SREM && x.op(1) instanceof Const e
                        && e.value == d && (x.block == b || later.contains(x)) && tried.add(x)) {
                    a = x;
                    break;
                }
            }
            if (a == null) return folded ? form : null;
            Form y = expand(a.op(0));
            if (y == null || !exact(range(y, r, b))) continue;
            Form next = substitute(form, a, y);
            if (next == null || next.terms.size() > MAX_TERMS || !nonNegative(range(next, r, b))) continue;
            form = next;
            folded = true;
        }
    }

    private static Form expand(Value v) {
        Form f = new Form();
        try {
            return add(f, v, 1) ? f : null;
        } catch (ArithmeticException e) {
            return null;
        }
    }

    private static boolean add(Form f, Value v, long c) {
        if (++f.visits > MAX_VISITS || Math.abs(c) > MAX_COEFFICIENT) return false;
        if (v instanceof Const k) {
            f.k = Math.addExact(f.k, Math.multiplyExact(c, k.value));
            return true;
        }
        if (v instanceof Instruction i && i.ty == Ty.I32) {
            switch (i.op) {
                case ADD -> {
                    return add(f, i.op(0), c) && add(f, i.op(1), c);
                }
                case SUB -> {
                    return add(f, i.op(0), c) && add(f, i.op(1), -c);
                }
                case MUL -> {
                    if (i.op(1) instanceof Const m) return add(f, i.op(0), Math.multiplyExact(c, m.value));
                    if (i.op(0) instanceof Const m) return add(f, i.op(1), Math.multiplyExact(c, m.value));
                }
                case SHL -> {
                    if (i.op(1) instanceof Const s && s.value >= 0 && s.value < 31) {
                        return add(f, i.op(0), Math.multiplyExact(c, 1L << s.value));
                    }
                }
                default -> {}
            }
        }
        if (v.ty != Ty.I32) return false;
        f.add(v, c);
        return true;
    }

    /** form with atom a replaced by y. */
    private static Form substitute(Form form, Value a, Form y) {
        try {
            Form out = new Form();
            long c = form.terms.get(a);
            out.k = Math.addExact(form.k, Math.multiplyExact(c, y.k));
            for (Map.Entry<Value, Long> e : form.terms.entrySet()) {
                if (e.getKey() != a) out.add(e.getKey(), e.getValue());
            }
            for (Map.Entry<Value, Long> e : y.terms.entrySet()) {
                long t = Math.multiplyExact(c, e.getValue());
                if (Math.abs(t) > MAX_COEFFICIENT) return null;
                out.add(e.getKey(), t);
            }
            return out;
        } catch (ArithmeticException e) {
            return null;
        }
    }

    /** The integer values the form takes where block b uses its atoms; null if unknown. */
    private static Interval range(Form f, Ranges r, BasicBlock b) {
        try {
            long lo = f.k, hi = f.k;
            for (Map.Entry<Value, Long> e : f.terms.entrySet()) {
                Interval x = r.at(e.getKey(), b);
                if (x == null) return null;
                long c = e.getValue();
                long p = Math.multiplyExact(c, x.lo()), q = Math.multiplyExact(c, x.hi());
                lo = Math.addExact(lo, Math.min(p, q));
                hi = Math.addExact(hi, Math.max(p, q));
            }
            return new Interval(lo, hi);
        } catch (ArithmeticException e) {
            return null;
        }
    }

    private static boolean exact(Interval x) {
        return x != null && x.lo() >= Integer.MIN_VALUE && x.hi() <= Integer.MAX_VALUE;
    }

    private static boolean nonNegative(Interval x) {
        return x != null && x.lo() >= 0 && x.hi() <= Integer.MAX_VALUE;
    }

    /** The instructions that use z, directly or through other instructions and phis. */
    private static Set<Instruction> dependents(Instruction z) {
        Set<Instruction> seen = new HashSet<>();
        ArrayDeque<Instruction> work = new ArrayDeque<>();
        work.add(z);
        while (!work.isEmpty()) {
            for (Instruction u : work.poll().users) {
                if (seen.add(u)) work.add(u);
            }
        }
        return seen;
    }

    /** The form as i32 instructions before z: other atoms first, then c * a for atoms a of the recurrence. */
    private static Value emit(Instruction z, Form form, Set<Instruction> recurrence) {
        List<Map.Entry<Value, Long>> last = new ArrayList<>();
        Value acc = null;
        for (Map.Entry<Value, Long> e : form.terms.entrySet()) {
            if (e.getKey() instanceof Instruction a && recurrence.contains(a)) {
                last.add(e);
                continue;
            }
            acc = plus(z, acc, term(z, e.getKey(), e.getValue()));
        }
        if (form.k != 0) acc = plus(z, acc, Const.i32(form.k));
        for (Map.Entry<Value, Long> e : last) {
            Value t = term(z, e.getKey(), e.getValue());
            acc = acc == null ? t : insert(z, Instruction.binary(Op.ADD, t, acc));
        }
        return acc == null ? Const.i32(0) : acc;
    }

    private static Value term(Instruction z, Value atom, long c) {
        return c == 1 ? atom : insert(z, Instruction.binary(Op.MUL, atom, Const.i32(c)));
    }

    private static Value plus(Instruction z, Value acc, Value t) {
        return acc == null ? t : insert(z, Instruction.binary(Op.ADD, acc, t));
    }

    private static Instruction insert(Instruction z, Instruction i) {
        z.block.insertBefore(z, i);
        return i;
    }
}
