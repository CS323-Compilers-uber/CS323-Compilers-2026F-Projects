package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.HashMap;
import java.util.Map;

/** Small non-negative bounds shared by array narrowing and loop arithmetic.
 * A negative answer means unknown. Never assume a read() result is positive. */
final class Bounds {

    private Bounds() {}

    // i starts at a constant. The backedge requires i+1 < n, so i never
    // reaches INT_MAX and its next increment cannot wrap.
    static long counter(Value v, int minimum) {
        if (
            !(v instanceof Instruction p) ||
            p.op != Op.PHI ||
            p.ty != Ty.I32 ||
            p.numOps() != 2
        ) return -1;
        BasicBlock b = p.block;
        int back = p.op(0) instanceof Const ? 1 : 0;
        if (
            p.targets.get(1 - back) == b ||
            !(p.op(1 - back) instanceof Const start) ||
            start.value < minimum ||
            start.value == Integer.MAX_VALUE
        ) return -1;
        if (
            !(p.op(back) instanceof Instruction next) ||
            next.op != Op.ADD ||
            next.op(0) != p ||
            !Simplify.isConst(next.op(1), 1)
        ) return -1;
        Instruction t = p.targets.get(back).terminator();
        if (
            t.op != Op.CONDBR ||
            t.targets.get(0) != b ||
            t.targets.get(1) == b ||
            !(t.op(0) instanceof Instruction cmp) ||
            cmp.op != Op.ICMP ||
            !cmp.pred.equals("slt") ||
            cmp.op(0) != next
        ) return -1;
        long end = cmp.op(1) instanceof Const n ? n.value : Integer.MAX_VALUE;
        return Math.max(start.value, end - 1);
    }

    // Try 0 <= p < m for each state p updated by %m. A guard checks the
    // initial values. Keep the bounds only if a whole iteration preserves them.
    static Map<Value, Long> residues(BasicBlock b) {
        Map<Value, Long> hi = new HashMap<>();
        for (Instruction p : b.phis())
            if (
                p.ty == Ty.I32 &&
                p.incoming(b) instanceof Instruction r &&
                r.op == Op.SREM &&
                r.op(1) instanceof Const m &&
                m.value > 1
            ) hi.put(p, m.value - 1);
        // A lone state is worthwhile when repeated scaling can be composed.
        if (
            hi.size() < 2 &&
            b.insts
                .stream()
                .noneMatch(
                    i ->
                        (i.op == Op.MUL || i.op == Op.SHL) &&
                        i.op(1) instanceof Const &&
                        hi.getOrDefault(i.op(0), Long.MAX_VALUE) < 1 << 21
                )
        ) return Map.of();
        for (Instruction i : b.insts) {
            if (
                i.ty != Ty.I32 ||
                (i.op != Op.ADD &&
                    i.op != Op.SREM &&
                    i.op != Op.MUL &&
                    i.op != Op.SHL)
            ) continue;
            long x =
                i.op(0) instanceof Const c
                    ? c.value
                    : hi.getOrDefault(i.op(0), -1L);
            long y =
                i.op(1) instanceof Const c
                    ? c.value
                    : hi.getOrDefault(i.op(1), -1L);
            long h = arithmetic(i, x, y);
            // Two residues in [0,m) give 0 < a-b+m < 2m.
            if (
                i.op == Op.ADD &&
                i.op(1) instanceof Const &&
                y > 0 &&
                y <= 1L << 30 &&
                i.op(0) instanceof Instruction d &&
                d.op == Op.SUB &&
                hi.getOrDefault(d.op(0), y) < y &&
                hi.getOrDefault(d.op(1), y) < y
            ) h = 2 * y - 1;
            if (h >= 0) hi.put(i, h);
        }
        for (Instruction p : b.phis())
            if (
                hi.containsKey(p) && !hi.containsKey(p.incoming(b))
            ) return Map.of();
        return hi;
    }

    static long upper(Value v, int depth, Value... byteArray) {
        if (v instanceof Const c) return c.value;
        if (
            depth == 0 || !(v instanceof Instruction i) || i.ty != Ty.I32
        ) return -1;
        if (
            i.op == Op.LOAD &&
            byteArray.length == 1 &&
            Alias.root(i.op(0)) == byteArray[0]
        ) return 255;
        if (i.op == Op.PHI && i.numOps() == 2) {
            // Division by a positive constant preserves a nonnegative seed.
            for (int j = 0; j < 2; j++) if (
                i.op(j) instanceof Instruction next &&
                next.op == Op.SDIV &&
                next.op(0) == i &&
                next.op(1) instanceof Const divisor &&
                divisor.value > 0
            ) return upper(i.op(1 - j), depth - 1, byteArray);
            return counter(v, 0);
        }
        if (i.op == Op.ZEXT) return Fold.unsigned(i.op(0).ty, -1);
        if (
            i.op == Op.SELECT &&
            Simplify.isConst(i.op(1), 1) &&
            Simplify.isConst(i.op(2), 0)
        ) return 1;
        if (i.op == Op.AND && i.op(1) instanceof Const mask) return mask.value;
        if (
            i.op != Op.ADD &&
            i.op != Op.MUL &&
            i.op != Op.SHL &&
            i.op != Op.SREM
        ) return -1;
        long x = upper(i.op(0), depth - 1, byteArray),
            y = upper(i.op(1), depth - 1, byteArray);
        return arithmetic(i, x, y);
    }

    private static long arithmetic(Instruction i, long x, long y) {
        if (x < 0 || y < 0) return -1;
        long hi = switch (i.op) {
            case ADD -> x + y;
            case MUL -> x * y;
            case SHL -> y < 31 ? x << y : -1;
            case SREM -> Math.min(x, y - 1);
            default -> -1;
        };
        return hi <= Integer.MAX_VALUE ? hi : -1;
    }
}
