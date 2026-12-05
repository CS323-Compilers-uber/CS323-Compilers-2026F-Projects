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
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/**
 * Integer range analysis: an interval [lo, hi] (signed) for every integer
 * SSA value, containing every value it takes in an execution. Arithmetic
 * wraps as in LLVM (an interval that would leave the type becomes the whole
 * type); as elsewhere, programs are assumed free of division by zero.
 *
 * Abstract interpretation over intervals. The ascending phase starts from
 * "never computed" and joins until a sweep changes nothing; a bound of a phi
 * that keeps growing is widened to the next constant of the function, or
 * to what the conditions of its incoming edges allow, and finally to the
 * type's bound (see widen), so the phase ends. Every transfer function is
 * sound for operands inside their intervals, so the resulting post-fixpoint
 * is sound (induction over the execution). Descending sweeps then recompute
 * each interval from the current ones and intersect, which stays sound and
 * recovers bounds that widening gave up.
 *
 * Branch conditions refine operands. A block B with a single predecessor P
 * that ends in br (icmp ...) knows the outcome of that icmp (also through
 * and/or/not of compares), and so does every block B dominates: SSA values
 * do not change. The incoming value of a phi from P also satisfies the
 * condition of the edge from P, and the arms of a select that of its
 * condition. A fact about sext v is a fact about v.
 */
public final class Ranges {
    /** The values v with lo <= v <= hi; i1 true is 1. */
    public record Interval(long lo, long hi) {
        public boolean isConstant() {
            return lo == hi;
        }
    }

    /** The compare cmp evaluates to holds. */
    private record Fact(Instruction cmp, boolean holds) {}

    private static final int WIDEN_AFTER = 2;
    private static final int NARROW_SWEEPS = 3;
    private static final int MAX_SWEEPS = 1000;
    private static final int MAX_FACT_DEPTH = 8;

    private final DomTree dom;
    private final Map<Instruction, Interval> ranges = new HashMap<>();
    private final Map<BasicBlock, List<Fact>> entryFacts = new HashMap<>();
    private final Map<Instruction, Integer> growth = new HashMap<>();
    private final TreeSet<Long> thresholds = new TreeSet<>();
    private boolean failed;

    private Ranges(Function f) {
        dom = new DomTree(f);
    }

    public static Ranges of(Function f) {
        Ranges r = new Ranges(f);
        r.collectFacts();
        r.collectThresholds();
        r.solve();
        return r;
    }

    public static boolean isInt(Ty t) {
        return t == Ty.I1 || t == Ty.I8 || t == Ty.I32 || t == Ty.I64;
    }

    public boolean isReachable(BasicBlock b) {
        return dom.isReachable(b);
    }

    /** The interval of an integer value; null if it is never computed. */
    public Interval range(Value v) {
        if (v instanceof Const c) return new Interval(c.value, c.value);
        if (!isInt(v.ty)) return null;
        if (v instanceof Instruction i) return failed ? full(i.ty) : ranges.get(i);
        return full(v.ty);
    }

    /** The interval of v where block b uses it (refined by the conditions known in b). */
    public Interval at(Value v, BasicBlock b) {
        return refined(range(v), v, entryFacts.get(b));
    }

    // ------------------------------------------------------------ facts

    private void collectFacts() {
        for (BasicBlock b : dom.rpo) {
            BasicBlock up = dom.idom(b);
            List<Fact> fs = up == null ? new ArrayList<>() : new ArrayList<>(entryFacts.get(up));
            Set<BasicBlock> ps = new LinkedHashSet<>();
            for (BasicBlock p : dom.preds.get(b)) if (dom.isReachable(p)) ps.add(p);
            if (ps.size() == 1) edgeFacts(ps.iterator().next(), b, fs);
            entryFacts.put(b, fs);
        }
    }

    /** The conditions known on the edge p -> b. */
    private static void edgeFacts(BasicBlock p, BasicBlock b, List<Fact> out) {
        Instruction t = p.terminator();
        if (t == null || t.op != Op.CONDBR || t.targets.get(0) == t.targets.get(1)) return;
        collect(t.op(0), t.targets.get(0) == b, out, 0);
    }

    private static void collect(Value c, boolean holds, List<Fact> out, int depth) {
        if (!(c instanceof Instruction i) || depth > MAX_FACT_DEPTH) return;
        switch (i.op) {
            case ICMP -> {
                Ty t = i.op(0).ty;
                if (isInt(t) && t != Ty.I1) out.add(new Fact(i, holds));
            }
            case AND -> {
                if (i.ty == Ty.I1 && holds) {
                    collect(i.op(0), true, out, depth + 1);
                    collect(i.op(1), true, out, depth + 1);
                }
            }
            case OR -> {
                if (i.ty == Ty.I1 && !holds) {
                    collect(i.op(0), false, out, depth + 1);
                    collect(i.op(1), false, out, depth + 1);
                }
            }
            case XOR -> {
                if (i.ty != Ty.I1) return;
                if (i.op(1) instanceof Const k && k.value == 1) collect(i.op(0), !holds, out, depth + 1);
                else if (i.op(0) instanceof Const k && k.value == 1) collect(i.op(1), !holds, out, depth + 1);
            }
            default -> {}
        }
    }

    private Interval refined(Interval r, Value v, List<Fact> fs) {
        if (r == null || fs == null) return r;
        for (Fact f : fs) {
            r = refine(r, v, f);
            if (r == null) return null;
        }
        return r;
    }

    private Interval refine(Interval r, Value v, Fact f) {
        Instruction cmp = f.cmp();
        if (cmp.block == null) return r;
        String pred = f.holds() ? cmp.pred : Fold.inverse(cmp.pred);
        if (denotes(cmp.op(0), v)) {
            Interval o = range(cmp.op(1));
            if (o != null) r = constrain(r, pred, o);
        }
        if (r != null && denotes(cmp.op(1), v)) {
            Interval o = range(cmp.op(0));
            if (o != null) r = constrain(r, Fold.swapped(pred), o);
        }
        return r;
    }

    /** a has the numeric value of v. */
    private static boolean denotes(Value a, Value v) {
        return a == v || (a instanceof Instruction i && i.op == Op.SEXT && i.op(0) == v && v.ty != Ty.I1);
    }

    /** r restricted to the values x with x pred y for some y in o; null if none. */
    private static Interval constrain(Interval r, String pred, Interval o) {
        long lo = r.lo(), hi = r.hi();
        switch (pred) {
            case "slt" -> {
                if (o.hi() == Long.MIN_VALUE) return null;
                hi = Math.min(hi, o.hi() - 1);
            }
            case "sle" -> hi = Math.min(hi, o.hi());
            case "sgt" -> {
                if (o.lo() == Long.MAX_VALUE) return null;
                lo = Math.max(lo, o.lo() + 1);
            }
            case "sge" -> lo = Math.max(lo, o.lo());
            case "eq" -> {
                lo = Math.max(lo, o.lo());
                hi = Math.min(hi, o.hi());
            }
            case "ne" -> {
                if (o.isConstant()) {
                    if (lo == o.lo()) lo++;
                    if (hi == o.lo()) hi--;
                }
            }
            // Against a non-negative bound, unsigned order is signed order on
            // non-negative values, and x <u y forces x >= 0.
            case "ult" -> {
                if (o.lo() >= 0) {
                    lo = Math.max(lo, 0);
                    hi = Math.min(hi, o.hi() - 1);
                }
            }
            case "ule" -> {
                if (o.lo() >= 0) {
                    lo = Math.max(lo, 0);
                    hi = Math.min(hi, o.hi());
                }
            }
            case "ugt" -> {
                if (lo >= 0 && o.lo() >= 0) lo = Math.max(lo, o.lo() + 1);
            }
            case "uge" -> {
                if (lo >= 0 && o.lo() >= 0) lo = Math.max(lo, o.lo());
            }
            default -> {}
        }
        return lo > hi ? null : new Interval(lo, hi);
    }

    // ------------------------------------------------------------ solving

    private void solve() {
        boolean changed = true;
        int sweeps = 0;
        while (changed) {
            if (++sweeps > MAX_SWEEPS) {
                failed = true;
                ranges.clear();
                return;
            }
            changed = false;
            for (BasicBlock b : dom.rpo) {
                for (Instruction i : b.insts) {
                    if (!isInt(i.ty)) continue;
                    Interval old = ranges.get(i);
                    Interval now = join(old, eval(i));
                    if (now == null || now.equals(old)) continue;
                    if (old != null && i.op == Op.PHI) {
                        int n = growth.merge(i, 1, Integer::sum);
                        if (n > WIDEN_AFTER) now = widen(i, old, now, n);
                    }
                    ranges.put(i, now);
                    changed = true;
                }
            }
        }
        for (int s = 0; s < NARROW_SWEEPS; s++) {
            for (BasicBlock b : dom.rpo) {
                for (Instruction i : b.insts) {
                    if (!isInt(i.ty) || !ranges.containsKey(i)) continue;
                    Interval now = meet(ranges.get(i), eval(i));
                    if (now == null) ranges.remove(i);
                    else ranges.put(i, now);
                }
            }
        }
    }

    private Interval eval(Instruction i) {
        BasicBlock b = i.block;
        Ty t = i.ty;
        switch (i.op) {
            case PHI -> {
                Interval r = null;
                for (int k = 0; k < i.numOps(); k++) {
                    BasicBlock p = i.targets.get(k);
                    if (!dom.isReachable(p)) continue;
                    List<Fact> edge = new ArrayList<>();
                    edgeFacts(p, b, edge);
                    r = join(r, refined(at(i.op(k), p), i.op(k), edge));
                }
                return r;
            }
            case ICMP -> {
                Interval x = at(i.op(0), b), y = at(i.op(1), b);
                if (x == null || y == null) return null;
                Boolean known = compare(i.pred, i.op(0).ty, x, y);
                if (known == null) return new Interval(0, 1);
                return known ? new Interval(1, 1) : new Interval(0, 0);
            }
            case SELECT -> {
                Interval c = at(i.op(0), b);
                if (c == null) return null;
                Interval r = null;
                if (c.hi() == 1) {
                    List<Fact> yes = new ArrayList<>();
                    collect(i.op(0), true, yes, 0);
                    r = refined(at(i.op(1), b), i.op(1), yes);
                }
                if (c.lo() == 0) {
                    List<Fact> no = new ArrayList<>();
                    collect(i.op(0), false, no, 0);
                    r = join(r, refined(at(i.op(2), b), i.op(2), no));
                }
                return r;
            }
            case ZEXT -> {
                Interval x = at(i.op(0), b);
                if (x == null) return null;
                return x.lo() >= 0 ? x : new Interval(0, Fold.unsigned(i.op(0).ty, -1));
            }
            case SEXT -> {
                Interval x = at(i.op(0), b);
                if (x == null) return null;
                return i.op(0).ty == Ty.I1 ? new Interval(-x.hi(), -x.lo()) : x;
            }
            case TRUNC -> {
                Interval x = at(i.op(0), b);
                if (x == null) return null;
                return x.lo() >= min(t) && x.hi() <= max(t) ? x : full(t);
            }
            case CALL -> {
                if (!i.callee.name.equals("__spl_pow") || t != Ty.I32) return full(t);
                Interval x = at(i.op(0), b), e = at(i.op(1), b);
                if (x == null || e == null) return null;
                return e.isConstant() ? power(x, e.lo()) : full(t);
            }
            default -> {
                if (!i.op.isBinary()) return full(t);
                Interval x = at(i.op(0), b), y = at(i.op(1), b);
                if (x == null || y == null) return null;
                return binary(i.op, t, x, y);
            }
        }
    }

    // ------------------------------------------------------------ transfer functions

    private static Interval binary(Op op, Ty t, Interval x, Interval y) {
        if (x.isConstant() && y.isConstant()) {
            Const c = Fold.binary(op, t, x.lo(), y.lo());
            return c == null ? full(t) : new Interval(c.value, c.value);
        }
        if (t == Ty.I1) return bool(op, x, y);
        try {
            return switch (op) {
                case ADD -> bounded(t, Math.addExact(x.lo(), y.lo()), Math.addExact(x.hi(), y.hi()));
                case SUB -> bounded(t, Math.subtractExact(x.lo(), y.hi()), Math.subtractExact(x.hi(), y.lo()));
                case MUL -> {
                    long a = Math.multiplyExact(x.lo(), y.lo()), b = Math.multiplyExact(x.lo(), y.hi());
                    long c = Math.multiplyExact(x.hi(), y.lo()), d = Math.multiplyExact(x.hi(), y.hi());
                    yield bounded(t, Math.min(Math.min(a, b), Math.min(c, d)), Math.max(Math.max(a, b), Math.max(c, d)));
                }
                case SDIV -> divide(t, x, y);
                case SREM -> remainder(t, x, y);
                case SHL -> {
                    if (!y.isConstant() || y.lo() < 0 || y.lo() >= Math.min(t.bits(), 62)) yield full(t);
                    long m = 1L << y.lo();
                    yield bounded(t, Math.multiplyExact(x.lo(), m), Math.multiplyExact(x.hi(), m));
                }
                case ASHR -> {
                    if (y.isConstant() && y.lo() >= 0 && y.lo() < t.bits()) {
                        yield new Interval(x.lo() >> y.lo(), x.hi() >> y.lo());
                    }
                    yield new Interval(Math.min(x.lo(), 0), Math.max(x.hi(), -1));
                }
                case LSHR -> {
                    if (!y.isConstant() || y.lo() < 0 || y.lo() >= t.bits()) yield x.lo() >= 0 ? new Interval(0, x.hi()) : full(t);
                    int k = (int) y.lo();
                    if (x.lo() >= 0) yield new Interval(x.lo() >>> k, x.hi() >>> k);
                    yield k == 0 ? x : new Interval(0, Fold.unsigned(t, -1) >>> k);
                }
                case AND -> {
                    if (x.lo() >= 0 && y.lo() >= 0) yield new Interval(0, Math.min(x.hi(), y.hi()));
                    if (x.lo() >= 0) yield new Interval(0, x.hi());
                    if (y.lo() >= 0) yield new Interval(0, y.hi());
                    yield full(t);
                }
                case OR -> {
                    if (x.lo() >= 0 && y.lo() >= 0) yield new Interval(Math.max(x.lo(), y.lo()), ones(Math.max(x.hi(), y.hi())));
                    yield full(t);
                }
                case XOR -> {
                    if (x.lo() >= 0 && y.lo() >= 0) yield new Interval(0, ones(Math.max(x.hi(), y.hi())));
                    yield full(t);
                }
                default -> full(t);
            };
        } catch (ArithmeticException e) {
            return full(t);
        }
    }

    private static Interval bool(Op op, Interval x, Interval y) {
        return switch (op) {
            case AND -> x.hi() == 0 || y.hi() == 0 ? new Interval(0, 0)
                    : x.lo() == 1 && y.lo() == 1 ? new Interval(1, 1) : new Interval(0, 1);
            case OR -> x.lo() == 1 || y.lo() == 1 ? new Interval(1, 1)
                    : x.hi() == 0 && y.hi() == 0 ? new Interval(0, 0) : new Interval(0, 1);
            default -> new Interval(0, 1);
        };
    }

    /** Truncating division; a divisor interval is split around 0, which it never takes. */
    private static Interval divide(Ty t, Interval x, Interval y) {
        Interval r = null;
        if (y.lo() < 0) r = join(r, quotients(x, y.lo(), Math.min(y.hi(), -1)));
        if (y.hi() > 0) r = join(r, quotients(x, Math.max(y.lo(), 1), y.hi()));
        return r == null ? full(t) : bounded(t, r.lo(), r.hi());
    }

    /** For a divisor of one sign, the quotient is monotone in each operand. */
    private static Interval quotients(Interval x, long ylo, long yhi) {
        if (x.lo() == Long.MIN_VALUE && ylo <= -1 && -1 <= yhi) throw new ArithmeticException();
        long a = x.lo() / ylo, b = x.lo() / yhi, c = x.hi() / ylo, d = x.hi() / yhi;
        return new Interval(Math.min(Math.min(a, b), Math.min(c, d)), Math.max(Math.max(a, b), Math.max(c, d)));
    }

    /** x % y has the sign of x and |x % y| < |y|; it is x itself when |x| < |y|. */
    private static Interval remainder(Ty t, Interval x, Interval y) {
        if (y.lo() == 0 && y.hi() == 0) return full(t);
        long most = Math.max(abs(y.lo()), abs(y.hi())) - 1;
        long least = y.lo() > 0 ? y.lo() : y.hi() < 0 ? abs(y.hi()) : 1;
        if (x.lo() > -least && x.hi() < least) return x;
        long lo = x.lo() >= 0 ? 0 : Math.max(x.lo(), -most);
        long hi = x.hi() <= 0 ? 0 : Math.min(x.hi(), most);
        return new Interval(lo, hi);
    }

    /**
     * x ^ e for the runtime's __spl_pow (i32, wrapping; 0 for e < 0). Without
     * wrapping, x^e is monotone in x for odd e and in |x| for even e.
     */
    private static Interval power(Interval x, long e) {
        if (e < 0) return new Interval(0, 0);
        if (e == 0) return new Interval(1, 1);
        if (e > 64) return full(Ty.I32);
        try {
            long a = 1, b = 1;
            for (long k = 0; k < e; k++) {
                a = Math.multiplyExact(a, x.lo());
                b = Math.multiplyExact(b, x.hi());
            }
            long lo = Math.min(a, b), hi = Math.max(a, b);
            if (e % 2 == 0 && x.lo() < 0 && x.hi() > 0) lo = 0;
            return bounded(Ty.I32, lo, hi);
        } catch (ArithmeticException ex) {
            return full(Ty.I32);
        }
    }

    /** a op b for some a in x, b in y; null if unknown. */
    private static Boolean compare(String pred, Ty t, Interval x, Interval y) {
        if (x.isConstant() && y.isConstant()) return Fold.compare(pred, t, x.lo(), y.lo());
        if (t == Ty.I1) return null;
        switch (pred) {
            case "eq":
                return x.hi() < y.lo() || y.hi() < x.lo() ? Boolean.FALSE : null;
            case "ne":
                return x.hi() < y.lo() || y.hi() < x.lo() ? Boolean.TRUE : null;
            case "slt":
                return x.hi() < y.lo() ? Boolean.TRUE : x.lo() >= y.hi() ? Boolean.FALSE : null;
            case "sle":
                return x.hi() <= y.lo() ? Boolean.TRUE : x.lo() > y.hi() ? Boolean.FALSE : null;
            case "sgt":
                return compare("slt", t, y, x);
            case "sge":
                return compare("sle", t, y, x);
            default:
                break;
        }
        // Unsigned: on operands of one sign it agrees with signed order;
        // a negative operand is above every non-negative one.
        boolean less = pred.equals("ult") || pred.equals("ule");
        if ((x.lo() >= 0 && y.lo() >= 0) || (x.hi() < 0 && y.hi() < 0)) {
            String signed = switch (pred) {
                case "ult" -> "slt";
                case "ule" -> "sle";
                case "ugt" -> "sgt";
                default -> "sge";
            };
            return compare(signed, t, x, y);
        }
        if (x.lo() >= 0 && y.hi() < 0) return less;
        if (x.hi() < 0 && y.lo() >= 0) return !less;
        return null;
    }

    // ------------------------------------------------------------ lattice

    private static Interval join(Interval a, Interval b) {
        if (a == null) return b;
        if (b == null) return a;
        return new Interval(Math.min(a.lo(), b.lo()), Math.max(a.hi(), b.hi()));
    }

    private static Interval meet(Interval a, Interval b) {
        if (a == null || b == null) return null;
        long lo = Math.max(a.lo(), b.lo()), hi = Math.min(a.hi(), b.hi());
        return lo > hi ? null : new Interval(lo, hi);
    }

    /**
     * Widening with thresholds: a bound of the phi that grew moves to the
     * nearest constant of the function (c - 1, c or c + 1) beyond it, as
     * long as that stays within what the incoming edges allow (caps), and
     * else to that limit. A sum kept below a modulus, total = (total + y) % m,
     * so stops at m - 1 instead of wrapping around INT_MAX. Each step passes
     * a threshold, so this ends; after enough steps the type's bound is used.
     */
    private Interval widen(Instruction phi, Interval old, Interval now, int steps) {
        Interval limit = steps > WIDEN_AFTER + 2 * thresholds.size() + 4 ? full(phi.ty) : caps(phi, old);
        long lo = old.lo(), hi = old.hi();
        if (now.hi() > old.hi()) {
            Long t = thresholds.ceiling(now.hi());
            hi = t != null && t <= limit.hi() ? t : limit.hi();
        }
        if (now.lo() < old.lo()) {
            Long t = thresholds.floor(now.lo());
            lo = t != null && t >= limit.lo() ? t : limit.lo();
        }
        return new Interval(Math.min(lo, now.lo()), Math.max(hi, now.hi()));
    }

    private void collectThresholds() {
        for (BasicBlock b : dom.rpo) {
            for (Instruction i : b.insts) {
                for (Value v : i.operands()) {
                    if (!(v instanceof Const c) || (c.ty != Ty.I32 && c.ty != Ty.I64)) continue;
                    if (c.value > Long.MIN_VALUE) thresholds.add(c.value - 1);
                    thresholds.add(c.value);
                    if (c.value < Long.MAX_VALUE) thresholds.add(c.value + 1);
                }
            }
        }
    }

    /**
     * Bounds for widening a phi: an incoming value inside old keeps its
     * interval, one outside it is bounded only by the conditions of its
     * edge. A counter i = phi [0, pre], [i + 1, latch] with latch condition
     * i + 1 < n is then widened to INT_MAX - 1, not INT_MAX, so that i + 1
     * does not wrap and i keeps its lower bound.
     */
    private Interval caps(Instruction phi, Interval old) {
        Interval r = null;
        for (int k = 0; k < phi.numOps(); k++) {
            BasicBlock p = phi.targets.get(k);
            if (!dom.isReachable(p)) continue;
            Value v = phi.op(k);
            List<Fact> fs = new ArrayList<>(entryFacts.get(p));
            edgeFacts(p, phi.block, fs);
            Interval now = refined(range(v), v, fs);
            if (now == null) continue;
            if (now.lo() < old.lo() || now.hi() > old.hi()) {
                Interval capped = refined(full(phi.ty), v, fs);
                if (capped == null) continue;
                now = new Interval(now.lo() < old.lo() ? capped.lo() : now.lo(), now.hi() > old.hi() ? capped.hi() : now.hi());
            }
            r = join(r, now);
        }
        return r == null ? full(phi.ty) : r;
    }

    private static Interval bounded(Ty t, long lo, long hi) {
        return lo < min(t) || hi > max(t) ? full(t) : new Interval(lo, hi);
    }

    private static Interval full(Ty t) {
        return new Interval(min(t), max(t));
    }

    private static long min(Ty t) {
        return t == Ty.I1 ? 0 : t == Ty.I64 ? Long.MIN_VALUE : -(1L << (t.bits() - 1));
    }

    private static long max(Ty t) {
        return t == Ty.I1 ? 1 : t == Ty.I64 ? Long.MAX_VALUE : (1L << (t.bits() - 1)) - 1;
    }

    private static long abs(long v) {
        return v == Long.MIN_VALUE ? Long.MAX_VALUE : Math.abs(v);
    }

    /** The least 2^k - 1 >= v, for v >= 0. */
    private static long ones(long v) {
        return v == 0 ? 0 : (Long.highestOneBit(v) << 1) - 1;
    }
}
