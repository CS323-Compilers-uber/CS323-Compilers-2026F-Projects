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
import java.util.List;
import java.util.Map;

/** Unroll single-block loops and prune redundant remainder tests in two-block searches.
 * At -O0 a loop-carried value normally crosses a stack slot on every iteration.
 * Group k copies behind an i64 guard i + (k-1)*step < bound (or its mirror).
 * The last step still tests the original bound. Leftovers run in the original loop. */
public final class Unroll {

    // Maximum body size for each unroll factor.
    private static final int SIXTEEN = 20,
        EIGHT = 32,
        FOUR = 40,
        TWO = 100;

    private Unroll() {}

    public static boolean run(Function f) {
        boolean changed = false;
        for (BasicBlock b : new ArrayList<>(f.blocks))
            changed |= unroll(f, b, false);
        return changed;
    }

    // scanLimit and the batch guard prove all 16 indices are in range.
    private static Value vectorMiss(
        BasicBlock loop,
        BasicBlock b,
        Instruction cond,
        Map<Value, Value> next
    ) {
        if (
            !(cond.op(1) instanceof Instruction check) ||
            check.block != b ||
            check.op != Op.ICMP ||
            !check.pred.equals("ne") ||
            !(check.op(0) instanceof Instruction load) ||
            load.block != b ||
            load.op != Op.LOAD ||
            load.ty != Ty.I32 ||
            (check.op(1) instanceof Instruction val && val.block == b)
        ) return null;
        return append(
            loop,
            Instruction.kernel(
                Ty.I1,
                """
                %.a = load <16 x i32>, ptr {0}, align 4
                %.seed = insertelement <16 x i32> poison, i32 {1}, i32 0
                %.key = shufflevector <16 x i32> %.seed, <16 x i32> poison, <16 x i32> zeroinitializer
                %.hit = icmp eq <16 x i32> %.a, %.key
                %.bits = bitcast <16 x i1> %.hit to i16
                %= = icmp eq i16 %.bits, 0""",
                List.of(lookup(next, load.op(0)), check.op(1))
            )
        );
    }

    // After x % 2 != r, no positive even divisor can yield r either (|r| < 2).
    // Keep both continuation tests when their arithmetic can wrap.
    private static boolean skipEven(BasicBlock head) {
        if (head.insts.size() != 4 || head.firstNonPhi() != 1) return false;
        Instruction d = head.insts.get(0),
            rem = head.insts.get(1),
            eq = head.insts.get(2);
        if (
            d.ty != Ty.I32 ||
            d.numOps() != 2 ||
            rem.op != Op.SREM ||
            rem.op(1) != d ||
            rem.op(0) == d ||
            eq.op != Op.ICMP ||
            !eq.pred.equals("eq") ||
            eq.op(0) != rem ||
            head.terminator().op(0) != eq ||
            !(eq.op(1) instanceof Const r) ||
            Math.abs(r.value) >= 2
        ) return false;
        BasicBlock latch = head.successors().get(1);
        int back = d.targets.indexOf(latch);
        if (
            back < 0 ||
            !Simplify.isConst(d.op(1 - back), 2) ||
            latch.terminator().op != Op.CONDBR ||
            latch.successors().get(0) != head ||
            head.parent.predecessors().get(latch).size() != 1
        ) return false;
        Instruction inc = latch.insts.get(0),
            branch = latch.terminator();
        if (
            inc.op != Op.ADD ||
            inc.op(0) != d ||
            !Simplify.isConst(inc.op(1), 1) ||
            d.op(back) != inc
        ) return false;
        // Skipping the last miss must not change any observable value.
        BasicBlock exit = latch.successors().get(1);
        if (
            exit.insts.size() != 1 ||
            exit.terminator().op != Op.RET ||
            exit
                .terminator()
                .operands()
                .stream()
                .anyMatch(v -> v instanceof Instruction)
        ) return false;
        List<Instruction> test = List.copyOf(
            latch.insts.subList(1, latch.insts.size() - 1)
        );
        if (test.size() > 3 || !test.contains(branch.op(0))) return false;
        // Only duplicate nontrapping arithmetic on the counter and loop invariants.
        for (Instruction i : test) {
            if (
                i.op != Op.ICMP &&
                i.op != Op.MUL &&
                i.op != Op.ADD &&
                i.op != Op.SUB
            ) return false;
            if (
                i.operands().contains(rem) || i.operands().contains(eq)
            ) return false;
        }
        latch.insts.remove(branch);
        // Round a positive even candidate up by one. Leave zero and wrapped values alone.
        Value odd = append(latch, Instruction.binary(Op.OR, inc, Const.i32(1)));
        Value positive = append(
            latch,
            Instruction.icmp("sgt", inc, Const.i32(0))
        );
        Value next = append(latch, Instruction.select(positive, odd, inc));
        Map<Value, Value> copy = new HashMap<>();
        // Simplification may have expressed the bound using d instead of inc.
        copy.put(
            d,
            append(latch, Instruction.binary(Op.SUB, next, Const.i32(1)))
        );
        copy.put(inc, next);
        for (Instruction i : test)
            copy.put(i, append(latch, cloneWith(i, copy)));
        branch.setOperand(
            0,
            append(
                latch,
                Instruction.binary(Op.AND, branch.op(0), copy.get(branch.op(0)))
            )
        );
        latch.append(branch);
        d.setOperand(back, next);
        return true;
    }

    // Only a proven nonnegative unit counter can pass this fact to the fallback.
    private static boolean unroll(Function f, BasicBlock b, boolean unitTail) {
        Instruction term = b.terminator();
        if (term == null || term.op != Op.CONDBR) return false;
        if (skipEven(b)) return true;
        boolean loopOnTrue = term.targets.get(0) == b;
        if (loopOnTrue == (term.targets.get(1) == b)) return false;
        BasicBlock exit = term.targets.get(loopOnTrue ? 1 : 0);
        if (
            !(term.op(0) instanceof Instruction cond) || cond.block != b
        ) return false;
        boolean scan =
            loopOnTrue &&
            cond.op == Op.SELECT &&
            Simplify.isConst(cond.op(2), 0);
        Value test = scan ? cond.op(0) : cond;
        if (
            !(test instanceof Instruction cmp) ||
            cmp.op != Op.ICMP ||
            cmp.block != b
        ) return false;
        String pred = loopOnTrue ? cmp.pred : Fold.inverse(cmp.pred);
        // The stepped value may stand on either side of the comparison (i' < n or n > i').
        int stepSide = defined(cmp.op(0), Op.ADD, b) ? 0 : 1;
        if (stepSide == 1) pred = Fold.swapped(pred);
        boolean up = pred.equals("slt") || pred.equals("sle");
        if (!up && !pred.equals("sgt") && !pred.equals("sge")) return false;
        if (
            !(cmp.op(stepSide) instanceof Instruction step) ||
            !defined(step, Op.ADD, b)
        ) return false;
        Instruction iv = defined(step.op(0), Op.PHI, b)
            ? (Instruction) step.op(0)
            : defined(step.op(1), Op.PHI, b)
              ? (Instruction) step.op(1)
              : null;
        if (iv == null || iv.ty != Ty.I32) return false;
        Value s = step.op(0) == iv ? step.op(1) : step.op(0);
        if (s instanceof Const c) {
            if (
                up
                    ? c.value <= 0 || c.value > 1 << 16
                    : c.value >= 0 || c.value < -(1 << 16)
            ) return false;
        } else if (
            s.ty != Ty.I32 || (s instanceof Instruction si && si.block == b)
        ) {
            return false;
        }
        Value bound = cmp.op(1 - stepSide);
        if (bound instanceof Instruction bi && bi.block == b) return false;
        List<BasicBlock> preds = f.predecessors().get(b);
        if (preds.size() != 2 || preds.contains(exit)) return false;
        BasicBlock pre = preds.get(0) == b ? preds.get(1) : preds.get(0);
        if (pre == b || iv.incoming(b) != step) return false;

        long length = scan ? IfConvert.scanLimit(b, cmp, step) : 0;
        if (scan && (length == 0 || !pred.equals("slt"))) return false;
        closeValues(f, b, exit);
        List<Instruction> phis = b.phis();
        List<Instruction> body = new ArrayList<>();
        for (Instruction i : b.insts) {
            if (i.op == Op.ALLOCA || i.op == Op.CALL) return false;
            if (i.op != Op.PHI && i != term) body.add(i);
            // Values of B may leave B only through phis of exit, on the edge from B.
            for (Instruction u : i.users) {
                if (u.block == b) continue;
                if (u.block != exit || u.op != Op.PHI) return false;
                for (int k = 0; k < u.numOps(); k++) {
                    if (u.op(k) == i && u.targets.get(k) != b) return false;
                }
            }
        }
        int k =
            body.size() <= SIXTEEN
                ? 16
                : body.size() <= EIGHT
                  ? 8
                  : body.size() <= FOUR
                    ? 4
                    : body.size() <= TWO
                      ? 2
                      : 0;
        if (k == 0) return false;
        // A division expands into many instructions after copying.
        if (
            k == 8 &&
            body.size() > 24 &&
            body.stream().anyMatch(i -> i.op == Op.SREM || i.op == Op.SDIV)
        ) k = 4;
        // A divisor too small for the main batch can still serve two consecutive indices.
        boolean retry =
            unitTail &&
            body
                .stream()
                .anyMatch(
                    i ->
                        (i.op == Op.SDIV || i.op == Op.SREM) &&
                        i.op(0) == iv &&
                        !(i.op(1) instanceof Const)
                );
        if (retry) k = 2;
        // Repeat a whole number of periods, so a counter remainder is constant in each lane.
        for (Instruction i : body)
            if (
                i.op == Op.SREM &&
                i.op(0) == iv &&
                i.op(1) instanceof Const d &&
                d.value > 1 &&
                d.value <= k
            ) {
                k -= k % d.value;
                break;
            }
        Chain chain = Bounds.upper(iv, 1) >= 0 ? chain(phis, b, pre, k) : null;
        Map<Value, Long> hi =
            !scan &&
            (chain == null || chain.total == null) &&
            pred.equals("slt") &&
            Simplify.isConst(s, 1) &&
            iv.incoming(pre) instanceof Const
                ? Bounds.residues(b)
                : Map.of();
        if (!hi.isEmpty()) chain = null;
        // Finish each unrolled group on a reduced state.
        if (chain != null) k -= k % chain.period;

        BasicBlock guard = f.newBlock(b.name + ".unroll.guard");
        BasicBlock loop = f.newBlock(b.name + ".unroll");
        BasicBlock rest = f.newBlock(b.name + ".unroll.rest");
        f.blocks.addAll(f.blocks.indexOf(b), List.of(guard, loop, rest));

        // pre -> guard -> (loop | B)
        pre.terminator().targets.replaceAll(t -> t == b ? guard : t);
        b.replacePhiIncomingBlock(pre, guard);
        // Reaching guard implies at least one trip. Move only invariant values.
        if (!scan && hi.isEmpty()) for (Instruction i : List.copyOf(body)) {
            if (
                i
                    .operands()
                    .stream()
                    .anyMatch(v -> v instanceof Instruction op && op.block == b)
            ) continue;
            if (i.op == Op.LOAD) {
                if (
                    body
                        .stream()
                        .anyMatch(
                            u ->
                                u.op == Op.STORE &&
                                Alias.mayAlias(i.op(0), u.op(1))
                        )
                ) continue;
            } else if (!i.isPureValue()) continue;
            b.insts.remove(i);
            guard.append(i);
            body.remove(i);
        }
        // Carry additive states without reduction. Each original remainder is
        // still formed for readers, but later increments need not wait for it.
        Map<Instruction, Instruction> raw = new HashMap<>();
        for (Instruction p : phis) {
            if (!hi.containsKey(p) || p.users.size() != 1) continue;
            Instruction r = (Instruction) p.incoming(b);
            Value v = r.op(0);
            if (
                !(v instanceof Instruction) || k * hi.get(v) > Integer.MAX_VALUE
            ) continue;
            while (
                    v instanceof Instruction a &&
                    a.op == Op.ADD &&
                    a.users.size() == 1
                )
                v = a.op(0);
            if (v == p && r.op(0) != p) raw.put(p, r);
        }
        // A short scalar prefix catches early hits and lets negative seeds
        // reach the nonnegative range. Every copy keeps its original exit.
        int prefix =
            scan || !hi.isEmpty() ? Math.min(raw.isEmpty() ? 8 : 16, k) : 0;
        for (int iter = 0; iter < prefix; iter++) {
            BasicBlock first = f.newBlock(b.name + ".first");
            f.blocks.add(f.blocks.indexOf(guard), first);
            pre.terminator().targets.replaceAll(t -> t == guard ? first : t);
            Map<Value, Value> seed = new HashMap<>();
            for (Instruction p : phis) seed.put(p, p.incoming(guard));
            for (Instruction i : body)
                seed.put(i, append(first, cloneWith(i, seed)));
            first.append(
                loopOnTrue
                    ? Instruction.condbr(seed.get(cond), guard, exit)
                    : Instruction.condbr(seed.get(cond), exit, guard)
            );
            pre = first;
            for (Instruction p : phis)
                p.setOperand(
                    p.targets.indexOf(guard),
                    lookup(seed, p.incoming(b))
                );
            for (Instruction p : exit.phis())
                if (p.incoming(b) != null) p.addIncoming(
                    lookup(seed, p.incoming(b)),
                    first
                );
        }
        Value wideStep = append(guard, Instruction.cast(Op.SEXT, s, Ty.I64));
        Value distance = append(
            guard,
            Instruction.binary(
                Op.MUL,
                wideStep,
                Const.of(Ty.I64, scan ? k : k - 1)
            )
        );
        Instruction wideBound = append(
            guard,
            Instruction.cast(Op.SEXT, bound, Ty.I64)
        );
        Instruction lim = append(
            guard,
            Instruction.binary(Op.SUB, wideBound, distance)
        );
        Instruction enter = test(guard, iv.incoming(guard), pred, lim);
        if (scan) {
            Value start = append(
                guard,
                Instruction.icmp("sge", iv.incoming(guard), Const.i32(0))
            );
            Value fits = append(
                guard,
                Instruction.icmp("sle", bound, Const.i32(length))
            );
            Value safe = append(guard, Instruction.binary(Op.AND, start, fits));
            enter = append(guard, Instruction.binary(Op.AND, enter, safe));
        }
        for (Instruction p : phis)
            if (hi.containsKey(p)) {
                Value valid = append(
                    guard,
                    Instruction.icmp(
                        "ule",
                        p.incoming(guard),
                        Const.i32(hi.get(p))
                    )
                );
                enter = append(guard, Instruction.binary(Op.AND, enter, valid));
            }
        if (!(s instanceof Const)) {
            // A variable step must move i toward n, or i would not be monotonic.
            Instruction direction = append(
                guard,
                Instruction.icmp(up ? "sgt" : "slt", s, Const.i32(0))
            );
            enter = append(guard, Instruction.binary(Op.AND, direction, enter));
        }
        // Consecutive indices cross at most one multiple of d when d >= k.
        boolean unit = Bounds.counter(iv, 0) >= 0;
        Value divisor = null,
            cutoff = null;
        Instruction shifted = null;
        if (unit || retry) for (Instruction i : body) {
            Value safe;
            if (
                (i.op == Op.SDIV || i.op == Op.SREM) &&
                i.op(0) == iv &&
                !(i.op(1) instanceof Const) &&
                !(i.op(1) instanceof Instruction v && v.block == b)
            ) {
                divisor = i.op(1);
                safe = append(
                    guard,
                    Instruction.icmp("sge", divisor, Const.i32(k))
                );
            } else if (
                i.op == Op.SREM &&
                i.op(1) instanceof Const d &&
                d.value >= k &&
                d.value <= Integer.MAX_VALUE - k &&
                i.op(0) instanceof Instruction x &&
                (x.op == Op.ADD || x.op == Op.SUB) &&
                x.op(0) == iv &&
                !(x.op(1) instanceof Instruction v && v.block == b)
            ) {
                shifted = i;
                Value shift = x.op(1);
                if (x.op == Op.SUB) shift = append(
                    guard,
                    Instruction.binary(Op.SUB, Const.i32(0), shift)
                );
                Value space = append(
                    guard,
                    Instruction.binary(
                        Op.SUB,
                        Const.i32(Integer.MAX_VALUE),
                        bound
                    )
                );
                safe = append(guard, Instruction.icmp("sle", shift, space));
            } else continue;
            enter = append(guard, Instruction.binary(Op.AND, enter, safe));
            break;
        }
        // Reduce a nonnegative seed only if its original first multiply-add cannot overflow.
        Value reducedSeed = null;
        if (chain != null) {
            Value seed = chain.state.incoming(guard);
            Value safe = append(
                guard,
                Instruction.icmp("ule", seed, Const.i32(chain.maxSeed))
            );
            reducedSeed = append(
                guard,
                Instruction.binary(Op.SREM, seed, chain.update.op(1))
            );
            enter = append(guard, Instruction.binary(Op.AND, enter, safe));
        }
        // For a private sum, delay % to the last copy.
        Sum plan = null;
        Instruction rem = null;
        long room = 0;
        if (
            !scan &&
            chain == null &&
            pred.equals("slt") &&
            Simplify.isConst(s, 1) &&
            iv.incoming(guard) instanceof Const start
        ) {
            for (Instruction p : phis) {
                if (
                    !(p.incoming(b) instanceof Instruction r) ||
                    r.block != b ||
                    r.op != Op.SREM ||
                    !(r.op(1) instanceof Const d) ||
                    d.value <= 0
                ) continue;
                if (start.value >= 0) plan = privateSum(p, r, d, guard, k);
                if (plan == null) {
                    // For signed terms, skip % only while |sum| + k*max|term| < d.
                    if (
                        !(bound instanceof Const end) ||
                        end.value <= start.value ||
                        !(r.op(0) instanceof Instruction add) ||
                        add.op != Op.ADD ||
                        add.op(0) != p
                    ) continue;
                    long delta = StrengthReduce.magnitude(add.op(1));
                    if (
                        (end.value - start.value) * delta >= d.value ||
                        k * delta >= d.value
                    ) continue;
                    room = d.value - k * delta;
                    enter = within(guard, enter, p.incoming(guard), room);
                } else if (!(p.incoming(guard) instanceof Const)) {
                    Value small = append(
                        guard,
                        Instruction.icmp("ult", p.incoming(guard), d)
                    );
                    enter = append(
                        guard,
                        Instruction.binary(Op.AND, enter, small)
                    );
                }
                rem = r;
                break;
            }
        }
        guard.append(Instruction.condbr(enter, loop, b));

        // loop: phis, then k copies of the body.
        Map<Instruction, Instruction> heads = new HashMap<>();
        for (Instruction p : phis) {
            Instruction q = Instruction.phi(p.ty);
            q.addIncoming(
                chain != null && p == chain.state
                    ? reducedSeed
                    : p.incoming(guard),
                guard
            );
            loop.append(q);
            heads.put(p, q);
        }
        // In U an increasing i from a nonnegative start stays below n (a scan: below the array length).
        long n = scan
            ? length
            : bound instanceof Const e &&
                iv.incoming(guard) instanceof Const st &&
                st.value >= 0
              ? e.value
              : -1;
        if (
            pred.equals("slt") && s instanceof Const c && c.value > 0 && n > 0
        ) StrengthReduce.KNOWN.put(heads.get(iv), n);
        // For a unit counter use (i % d + j % d) % d, with at most one correction.
        Map<Instruction, Value> firstRem = new HashMap<>();
        // In a group compute x_j = a^j * x_0 + offset_j, where
        // offset_j = a * offset_(j-1) + term_j. Only x_0 depends on the previous group.
        Value startValue = null,
            offset = null;
        long factor = 1;
        // Keep two independent sums until the final copy.
        Value even = plan == null ? null : heads.get(plan.state);
        if (plan != null && plan.wide) even = append(
            loop,
            Instruction.cast(Op.ZEXT, even, Ty.I64)
        );
        Value odd = plan == null ? null : Const.of(even.ty, 0);
        // Independent AND chains keep the loads in a scan parallel.
        Value[] parts = scan ? new Value[Math.min(8, k)] : null;
        Value quotient = null,
            remainder = null;
        if (divisor != null) {
            quotient = append(
                loop,
                Instruction.binary(Op.SDIV, heads.get(iv), divisor)
            );
            Value product = append(
                loop,
                Instruction.binary(Op.MUL, quotient, divisor)
            );
            remainder = append(
                loop,
                Instruction.binary(Op.SUB, heads.get(iv), product)
            );
            // d >= k >= 2. Keep the nonnegative bound visible to later division lowering.
            quotient = append(
                loop,
                Instruction.binary(
                    Op.AND,
                    quotient,
                    Const.i32(Integer.MAX_VALUE / 2)
                )
            );
        }
        Value missBatch = null;
        Map<Value, Value> copy = null;
        for (int j = 0; j < k; j++) {
            Map<Value, Value> next = new HashMap<>();
            for (Instruction p : phis) {
                Value carried =
                    j == 0 ? heads.get(p) : lookup(copy, p.incoming(b));
                if (
                    chain != null && p == chain.state && j % chain.period == 0
                ) {
                    startValue = carried;
                    factor = 1;
                    offset = null;
                }
                if (j > 0 && raw.containsKey(p)) carried = copy.get(
                    raw.get(p).op(0)
                );
                next.put(p, carried);
            }
            for (Instruction i : body) {
                if (
                    (i == rem && plan == null) ||
                    (chain != null && i == chain.total && j + 1 < k)
                ) {
                    next.put(i, lookup(next, i.op(0)));
                    continue;
                }
                if (i == rem) {
                    Value piece = lookup(next, plan.terms.get(0));
                    for (int t = 1; t < plan.terms.size(); t++) {
                        Value extra = lookup(next, plan.terms.get(t));
                        piece = append(
                            loop,
                            Instruction.binary(Op.ADD, piece, extra)
                        );
                    }
                    if (plan.wide) piece = append(
                        loop,
                        Instruction.cast(Op.ZEXT, piece, Ty.I64)
                    );
                    if ((j & 1) == 0) even = append(
                        loop,
                        Instruction.binary(Op.ADD, even, piece)
                    );
                    else odd = append(
                        loop,
                        Instruction.binary(Op.ADD, odd, piece)
                    );
                    // Intermediate results are private. Keep the original phi input
                    // for the dead addition chain until the post-unroll cleanup.
                    Value result = heads.get(plan.state);
                    if (j + 1 == k) {
                        Value x = append(
                            loop,
                            Instruction.binary(Op.ADD, even, odd)
                        );
                        Const d = Const.of(x.ty, ((Const) i.op(1)).value);
                        result = plan.once
                            ? reduceOnce(loop, x, d, d)
                            : append(loop, Instruction.binary(Op.SREM, x, d));
                        if (plan.wide) result = append(
                            loop,
                            Instruction.cast(Op.TRUNC, result, Ty.I32)
                        );
                    }
                    next.put(i, result);
                    continue;
                }
                // For x*d < 2^32 the low product x*ceil(2^32/d) orders nonnegative
                // residues exactly: rounding moves x/d forward by less than 1/d.
                if (
                    i.op == Op.ICMP &&
                    i.pred.equals("slt") &&
                    i.op(1) instanceof Const c &&
                    i.op(0) instanceof Instruction r &&
                    r.op == Op.SREM &&
                    r.op(1) instanceof Const d &&
                    r.users.size() == 1 &&
                    c.value > 0 &&
                    c.value < d.value &&
                    hi.getOrDefault(r.op(0), -1L) >= d.value &&
                    hi.get(r.op(0)) * d.value < 1L << 32
                ) {
                    long magic = ((1L << 32) + d.value - 1) / d.value;
                    Value arg = lookup(next, r.op(0));
                    // Drop inner %d in a difference. Add a multiple of d large enough to stay nonnegative.
                    if (
                        r.op(0) instanceof Instruction a &&
                        a.op == Op.ADD &&
                        Simplify.same(a.op(1), d) &&
                        a.op(0) instanceof Instruction z &&
                        z.op == Op.SUB &&
                        z.op(0) instanceof Instruction left &&
                        left.op == Op.SREM &&
                        Simplify.same(left.op(1), d) &&
                        z.op(1) instanceof Instruction right &&
                        right.op == Op.SREM &&
                        Simplify.same(right.op(1), d) &&
                        left.users.size() == 1 &&
                        right.users.size() == 1 &&
                        hi.containsKey(left.op(0)) &&
                        hi.containsKey(right.op(0)) &&
                        hi.get(left.op(0)) + hi.get(right.op(0)) + d.value <
                            (1L << 32) / d.value
                    ) {
                        Value diff = append(
                            loop,
                            Instruction.binary(
                                Op.SUB,
                                lookup(next, left.op(0)),
                                lookup(next, right.op(0))
                            )
                        );
                        arg = append(
                            loop,
                            Instruction.binary(
                                Op.ADD,
                                diff,
                                Const.i32(
                                    (hi.get(right.op(0)) / d.value + 1) *
                                        d.value
                                )
                            )
                        );
                    }
                    Value x = append(
                        loop,
                        Instruction.binary(Op.MUL, arg, Const.i32(magic))
                    );
                    next.put(
                        i,
                        append(
                            loop,
                            Instruction.icmp(
                                "ult",
                                x,
                                Const.i32(c.value * magic)
                            )
                        )
                    );
                    continue;
                }
                if (
                    i.op == Op.SREM &&
                    i.op(1) instanceof Const m &&
                    m.value > 1 &&
                    hi.containsKey(i.op(0))
                ) {
                    Value x = lookup(next, i.op(0));
                    long top = hi.get(i.op(0));
                    if (raw.containsValue(i)) top += j * (top - m.value + 1);
                    next.put(i, residue(loop, i, m, x, top, heads, j + 1));
                    continue;
                }
                if (
                    divisor != null &&
                    (i.op == Op.SDIV || i.op == Op.SREM) &&
                    i.op(0) == iv &&
                    i.op(1) == divisor
                ) {
                    Value x = append(
                        loop,
                        Instruction.binary(Op.ADD, remainder, Const.i32(j))
                    );
                    if (j == 0) next.put(
                        i,
                        i.op == Op.SREM ? remainder : quotient
                    );
                    else if (i.op == Op.SREM) next.put(
                        i,
                        reduceOnce(loop, x, divisor, divisor)
                    );
                    else {
                        Value carry = append(
                            loop,
                            Instruction.icmp("sge", x, divisor)
                        );
                        Value more = append(
                            loop,
                            Instruction.binary(Op.ADD, quotient, Const.i32(1))
                        );
                        next.put(
                            i,
                            append(
                                loop,
                                Instruction.select(carry, more, quotient)
                            )
                        );
                    }
                    continue;
                }
                // (i+j)%d == 0 iff i%d == (-j mod d) for a nonnegative unit counter.
                if (
                    i.op == Op.ICMP &&
                    (i.pred.equals("eq") || i.pred.equals("ne")) &&
                    Simplify.isConst(i.op(1), 0) &&
                    i.op(0) instanceof Instruction r &&
                    firstRem.containsKey(r) &&
                    r.op(0) == iv
                ) {
                    long d = ((Const) r.op(1)).value;
                    next.put(
                        i,
                        append(
                            loop,
                            Instruction.icmp(
                                i.pred,
                                firstRem.get(r),
                                Const.i32(Math.floorMod(-j, d))
                            )
                        )
                    );
                    continue;
                }
                // For x <= -d, the signed remainder crosses its boundary at 1.
                // For -d < x < 0, x%d is x itself, so crossing zero needs no correction.
                if (
                    i.op == Op.SREM &&
                    i.op(1) instanceof Const d &&
                    d.value > 1 &&
                    d.value <= Integer.MAX_VALUE - k &&
                    (i == shifted ||
                        (i.op(0) == iv &&
                            (unit ||
                                unitTail ||
                                (scan && Simplify.isConst(s, 1)))))
                ) {
                    if (j == 0) {
                        Value x = lookup(next, i.op(0));
                        if (i == shifted) {
                            Value low = append(
                                loop,
                                Instruction.icmp("sle", x, Const.i32(-d.value))
                            );
                            cutoff = append(
                                loop,
                                Instruction.select(low, Const.i32(1), d)
                            );
                        }
                        if (unit && i.op(0) == iv && k % d.value == 0) x =
                            iv.incoming(guard);
                        firstRem.put(
                            i,
                            append(loop, Instruction.binary(Op.SREM, x, d))
                        );
                        next.put(i, firstRem.get(i));
                    } else {
                        Value x = append(
                            loop,
                            Instruction.binary(
                                Op.ADD,
                                firstRem.get(i),
                                Const.i32(j % d.value)
                            )
                        );
                        next.put(
                            i,
                            reduceOnce(loop, x, d, i == shifted ? cutoff : d)
                        );
                    }
                    continue;
                }
                if (chain != null && i == chain.update.op(0)) {
                    Const a = (Const) ((Instruction) i.op(0)).op(1);
                    factor *= a.value;
                    Value termValue = lookup(next, i.op(1));
                    if (offset == null) offset = termValue;
                    else {
                        Value scaled = append(
                            loop,
                            Instruction.binary(Op.MUL, offset, a)
                        );
                        offset = append(
                            loop,
                            Instruction.binary(Op.ADD, scaled, termValue)
                        );
                    }
                    Value x = append(
                        loop,
                        Instruction.binary(
                            Op.MUL,
                            startValue,
                            Const.i32(factor)
                        )
                    );
                    next.put(
                        i,
                        append(loop, Instruction.binary(Op.ADD, x, offset))
                    );
                    continue;
                }
                // Inside a full batch every index is in [0, bound).
                if (scan && i == cmp) {
                    next.put(i, Const.i1(true));
                    continue;
                }
                if (
                    scan &&
                    i.op == Op.AND &&
                    i.op(0) == step &&
                    i.op(1) instanceof Const mask &&
                    mask.value >= length - 1 &&
                    Long.bitCount(mask.value + 1) == 1
                ) {
                    next.put(i, lookup(next, step));
                    continue;
                }
                Instruction clone = cloneWith(i, next);
                if (
                    chain != null &&
                    chain.total != null &&
                    i == chain.total.op(0) &&
                    (j + 1) % chain.period != 0
                ) {
                    clone.setOperand(1, lookup(next, chain.update.op(0)));
                }
                loop.append(clone);
                next.put(i, clone);
            }
            if (scan && j == 0 && k == 16 && Simplify.isConst(s, 1)) missBatch =
                vectorMiss(loop, b, cond, next);
            if (scan && missBatch == null) {
                int lane = j % parts.length;
                Value miss = lookup(next, cond.op(1));
                parts[lane] =
                    parts[lane] == null
                        ? miss
                        : append(
                              loop,
                              Instruction.binary(Op.AND, parts[lane], miss)
                          );
            }
            copy = next;
        }
        for (Instruction p : phis)
            heads.get(p).addIncoming(lookup(copy, p.incoming(b)), loop);
        Instruction again = test(loop, copy.get(step), pred, lim);
        if (scan) {
            // Skip only complete batches of misses. Replay the first uncertain
            // batch from its starting index so the first hit always wins.
            if (missBatch != null) parts = new Value[] { missBatch };
            for (Value part : parts)
                again = append(loop, Instruction.binary(Op.AND, again, part));
            loop.append(Instruction.condbr(again, loop, rest));
            // Reconstruct the batch start on replay so the old index need not stay live.
            for (Instruction p : phis) {
                if (p != iv || missBatch == null) p.addIncoming(
                    heads.get(p),
                    rest
                );
                else {
                    Instruction start = Instruction.kernel(
                        Ty.I32,
                        "%= = sub i32 {0}, 16",
                        List.of(copy.get(step))
                    );
                    rest.append(start);
                    p.addIncoming(start, rest);
                }
            }
            rest.append(Instruction.br(b));
            return true;
        }
        if (room > 0) again = within(loop, again, copy.get(rem), room);
        loop.append(Instruction.condbr(again, loop, rest));

        // rest: the original exit test after the last copy.
        Value last = copy.get(cmp);
        rest.append(
            loopOnTrue
                ? Instruction.condbr(last, b, exit)
                : Instruction.condbr(last, exit, b)
        );
        for (Instruction p : phis)
            p.addIncoming(lookup(copy, p.incoming(b)), rest);
        for (Instruction e : exit.phis()) {
            Value v = e.incoming(b);
            if (v != null) e.addIncoming(lookup(copy, v), rest);
        }
        // Join the failed guard and tail before B, so ordinary unrolling
        // still applies to long loops with a negative or oversized seed.
        if (
            !retry &&
            (divisor != null ||
                shifted != null ||
                !hi.isEmpty() ||
                chain != null ||
                (rem != null &&
                    (plan == null ||
                        !(plan.state.incoming(guard) instanceof Const))))
        ) {
            BasicBlock slow = f.newBlock(b.name + ".fallback");
            f.blocks.add(f.blocks.indexOf(b), slow);
            guard.terminator().targets.replaceAll(t -> t == b ? slow : t);
            rest.terminator().targets.replaceAll(t -> t == b ? slow : t);
            for (Instruction p : phis) {
                Instruction merged = Instruction.phi(p.ty);
                merged.addIncoming(p.incoming(guard), guard);
                merged.addIncoming(p.incoming(rest), rest);
                slow.append(merged);
                p.removeIncoming(guard);
                p.removeIncoming(rest);
                p.addIncoming(merged, slow);
            }
            slow.append(Instruction.br(b));
            // Only these two guards proved a nonnegative unit step. Retry at most once.
            unroll(f, b, divisor != null || shifted != null);
        }
        return true;
    }

    /** Reduce a dividend already proven to be in [0, high] on this path. */
    private static Value residue(
        BasicBlock loop,
        Instruction rem,
        Const m,
        Value x,
        long high,
        Map<Instruction, Instruction> heads,
        int copies
    ) {
        // Compose repeated (a*p+c)%m at compile time. Each copy can then
        // read the same seed instead of waiting for the previous remainder.
        if (rem.op(0) instanceof Instruction add) {
            boolean hasBias = add.op == Op.ADD && add.op(1) instanceof Const;
            Value base = hasBias ? add.op(0) : add;
            long inc = hasBias ? ((Const) add.op(1)).value : 0;
            long a = 1;
            if (
                base instanceof Instruction mul &&
                (mul.op == Op.MUL || mul.op == Op.SHL) &&
                mul.op(1) instanceof Const c
            ) {
                base = mul.op(0);
                a = mul.op == Op.MUL ? c.value : 1L << c.value;
            }
            if (
                base instanceof Instruction p &&
                heads.containsKey(p) &&
                p.incoming(p.block) == rem
            ) {
                long scale = 1,
                    bias = 0;
                for (int t = 0; t < copies; t++) {
                    scale = (scale * a) % m.value;
                    bias = (bias * a + inc) % m.value;
                }
                if (a != 1 && m.value <= 1L << 21) {
                    // Keep the fractional part of (seed*scale+bias)/m. The two upward
                    // roundings add less than m/2^bits <= 1/m, so floor(frac*m) is exact.
                    int bits = Math.max(
                        32,
                        2 * (64 - Long.numberOfLeadingZeros(m.value - 1))
                    );
                    long u = ((scale << bits) + m.value - 1) / m.value;
                    long v = ((bias << bits) + m.value - 1) / m.value;
                    Value seed = heads.get(p);
                    if (bits > 32) seed = append(
                        loop,
                        Instruction.cast(Op.ZEXT, seed, Ty.I64)
                    );
                    Value prod = append(
                        loop,
                        Instruction.binary(Op.MUL, seed, Const.of(seed.ty, u))
                    );
                    Value y = append(
                        loop,
                        Instruction.binary(Op.ADD, prod, Const.of(seed.ty, v))
                    );
                    Value frac =
                        bits == 32
                            ? append(loop, Instruction.cast(Op.ZEXT, y, Ty.I64))
                            : append(
                                  loop,
                                  Instruction.binary(
                                      Op.AND,
                                      y,
                                      Const.of(Ty.I64, (1L << bits) - 1)
                                  )
                              );
                    Value scaled = append(
                        loop,
                        Instruction.binary(
                            Op.MUL,
                            frac,
                            Const.of(Ty.I64, m.value)
                        )
                    );
                    Value r = append(
                        loop,
                        Instruction.binary(
                            Op.LSHR,
                            scaled,
                            Const.of(Ty.I64, bits)
                        )
                    );
                    return append(loop, Instruction.cast(Op.TRUNC, r, Ty.I32));
                }
                if (a == 1 && m.value <= 1L << 30) {
                    x = append(
                        loop,
                        Instruction.binary(
                            Op.ADD,
                            heads.get(p),
                            Const.i32(bias)
                        )
                    );
                    high = m.value - 1 + bias;
                }
            }
        }
        Instruction r = append(loop, Instruction.binary(Op.SREM, x, m));
        Value result = StrengthReduce.divide(r, x, m.value, true, high);
        r.erase();
        return result;
    }

    /** When B dominates its only exit, route escaping uses through exit phis. */
    private static void closeValues(Function f, BasicBlock b, BasicBlock exit) {
        if (f.predecessors().get(exit).size() != 1) return;
        for (Instruction i : b.insts) {
            List<Instruction> outside = i.users
                .stream()
                .filter(
                    u -> u.block != b && !(u.block == exit && u.op == Op.PHI)
                )
                .toList();
            if (outside.isEmpty()) continue;
            Instruction phi = Instruction.phi(i.ty);
            exit.insert(0, phi);
            phi.addIncoming(i, b);
            for (Instruction u : outside) u.replaceOperand(i, phi);
        }
    }

    /** Only the final remainder can escape a group. First prove each original
     * sum exact, then bound the new sum independently. For non-negative values
     * (s + x % d) % d equals (s + x) % d. Widen if k copies need more bits. */
    private record Sum(
        Instruction state,
        List<Value> terms,
        boolean wide,
        boolean once
    ) {}

    private static Sum privateSum(
        Instruction p,
        Instruction r,
        Const d,
        BasicBlock guard,
        int k
    ) {
        if (p.users.size() != 1 || r.op(0) == p) return null;
        if (
            p.incoming(guard) instanceof Const init &&
            (init.value < 0 || init.value >= d.value)
        ) return null;
        if (
            r.users
                .stream()
                .anyMatch(user -> user.block == p.block && user != p)
        ) return null;
        List<Value> terms = new ArrayList<>();
        long original = d.value - 1,
            increment = 0;
        Value v = r.op(0);
        while (v != p) {
            if (
                !(v instanceof Instruction a) ||
                a.op != Op.ADD ||
                a.users.size() != 1
            ) return null;
            Value term = a.op(1);
            long high = Bounds.upper(term, 6);
            if (high < 0 || (original += high) > Integer.MAX_VALUE) return null;
            if (
                term instanceof Instruction inner &&
                inner.op == Op.SREM &&
                Simplify.same(inner.op(1), d)
            ) {
                term = inner.op(0);
                high = Bounds.upper(term, 6);
            }
            // Combine the terms of one iteration in i32 before widening.
            if (
                high < 0 || (increment += high) > Integer.MAX_VALUE
            ) return null;
            terms.add(term);
            v = a.op(0);
        }
        long max = d.value - 1 + k * increment;
        boolean wide = max > Integer.MAX_VALUE;
        return new Sum(p, terms, wide, !wide && max < 2 * d.value);
    }

    /** A single subtraction at cutoff corrects the remainder of a bounded sum. */
    private static Value reduceOnce(
        BasicBlock b,
        Value x,
        Value d,
        Value cutoff
    ) {
        Value less = append(b, Instruction.icmp("slt", x, cutoff));
        Value sub = append(b, Instruction.binary(Op.SUB, x, d));
        return append(b, Instruction.select(less, x, sub));
    }

    /** Carry the dividend of x = (a*x + t) % d across a few steps.
     * We may also carry s += x when only s % d is observed. All other
     * consumers must see the actual remainder. */
    private record Chain(
        Instruction state,
        Instruction update,
        Instruction total,
        int period,
        long maxSeed
    ) {}

    private static Chain chain(
        List<Instruction> phis,
        BasicBlock b,
        BasicBlock guard,
        int k
    ) {
        for (Instruction p : phis) {
            if (
                !(p.incoming(b) instanceof Instruction r) ||
                r.block != b ||
                r.op != Op.SREM ||
                !(r.op(1) instanceof Const d) ||
                d.value < 2 ||
                p.users.size() != 1 ||
                !(r.op(0) instanceof Instruction add) ||
                add.op != Op.ADD ||
                add.users.size() != 1 ||
                !(add.op(0) instanceof Instruction mul) ||
                mul.op != Op.MUL ||
                mul.op(0) != p ||
                !(mul.op(1) instanceof Const a) ||
                a.value <= 1 ||
                mul.users.size() != 1
            ) continue;
            long term = Bounds.upper(add.op(1), 6);
            if (term < 0) continue;
            // Before each retained reduction x < d. Every skipped value
            // must fit even if all k copies contribute it to another sum.
            long high = d.value - 1;
            int period = 0;
            while (
                period < k &&
                (high = a.value * high + term) <= Integer.MAX_VALUE
            ) {
                period++;
                if (k * high + d.value - 1 > Integer.MAX_VALUE) break;
            }
            if (
                period < 2 ||
                k * (d.value - 1) + d.value - 1 > Integer.MAX_VALUE
            ) continue;
            Instruction other = null;
            for (Instruction s : phis) {
                if (
                    !(s.incoming(guard) instanceof Const init) ||
                    init.value < 0 ||
                    init.value >= d.value ||
                    s.users.size() != 1 ||
                    !(s.incoming(b) instanceof Instruction rem) ||
                    rem.block != b ||
                    rem.op != Op.SREM ||
                    !Simplify.same(rem.op(1), d) ||
                    !(rem.op(0) instanceof Instruction plus) ||
                    plus.op != Op.ADD ||
                    plus.op(0) != s ||
                    plus.op(1) != r ||
                    plus.users.size() != 1 ||
                    rem.users.stream().anyMatch(u -> u.block == b && u != s)
                ) continue;
                other = rem;
                break;
            }
            return new Chain(
                p,
                r,
                other,
                period,
                (Integer.MAX_VALUE - term) / a.value
            );
        }
        return null;
    }

    private static Instruction within(
        BasicBlock b,
        Value allowed,
        Value sum,
        long room
    ) {
        // Translate (-room, room) to a single unsigned interval starting at zero.
        Value biased = append(
            b,
            Instruction.binary(Op.ADD, sum, Const.i32(room - 1))
        );
        Value fits = append(
            b,
            Instruction.icmp("ult", biased, Const.i32(2 * room - 1))
        );
        return append(b, Instruction.binary(Op.AND, allowed, fits));
    }

    /** icmp pred (sext i), lim in i64, appended to block. */
    private static Instruction test(
        BasicBlock block,
        Value i,
        String pred,
        Value lim
    ) {
        Instruction wide = append(block, Instruction.cast(Op.SEXT, i, Ty.I64));
        return append(block, Instruction.icmp(pred, wide, lim));
    }

    private static Instruction append(BasicBlock block, Instruction i) {
        block.append(i);
        return i;
    }

    private static boolean defined(Value v, Op op, BasicBlock b) {
        return v instanceof Instruction i && i.op == op && i.block == b;
    }

    private static Instruction cloneWith(Instruction i, Map<Value, Value> map) {
        Instruction c = i.copy();
        if (
            i.op == Op.SELECT && StrengthReduce.KNOWN.containsKey(i)
        ) StrengthReduce.KNOWN.put(c, StrengthReduce.KNOWN.get(i));
        for (int j = 0; j < i.numOps(); j++) c.setOperand(
            j,
            lookup(map, i.op(j))
        );
        return c;
    }

    private static Value lookup(Map<Value, Value> map, Value v) {
        return map.getOrDefault(v, v);
    }
}
