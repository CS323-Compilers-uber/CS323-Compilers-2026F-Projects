package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;

/** Small non-negative bounds shared by array narrowing and loop arithmetic.
 * A negative answer means unknown. Never assume a read() result is positive. */
final class Bounds {
    private Bounds() {}

    // i starts at a constant. The backedge requires i+1 < n, so i never
    // reaches INT_MAX and its next increment cannot wrap.
    private static long counter(Value v, int minimum) {
        if (!(v instanceof Instruction p) || p.op != Op.PHI || p.ty != Ty.I32 || p.numOps() != 2) return -1;
        BasicBlock b = p.block;
        int back = p.targets.indexOf(b);
        if (back < 0 || p.targets.get(1 - back) == b || !(p.op(1 - back) instanceof Const start)
                || start.value < minimum || start.value == Integer.MAX_VALUE) return -1;
        if (!(p.op(back) instanceof Instruction next) || next.op != Op.ADD
                || next.op(0) != p || !Simplify.isConst(next.op(1), 1)) return -1;
        Instruction t = b.terminator();
        if (t.op != Op.CONDBR || t.targets.get(0) != b || t.targets.get(1) == b
                || !(t.op(0) instanceof Instruction cmp) || cmp.op != Op.ICMP
                || !cmp.pred.equals("slt") || cmp.op(0) != next) return -1;
        long end = cmp.op(1) instanceof Const n ? n.value : Integer.MAX_VALUE;
        return Math.max(start.value, end - 1);
    }

    static long upper(Value v, int depth) {
        if (v instanceof Const c) return c.value;
        if (depth == 0 || !(v instanceof Instruction i) || i.ty != Ty.I32) return -1;
        if (i.op == Op.PHI) return counter(v, 0);
        if (i.op == Op.ZEXT && i.op(0).ty == Ty.I1) return 1;
        if (i.op == Op.ZEXT && i.op(0).ty == Ty.I8) return 255;
        if (i.op == Op.AND && i.op(1) instanceof Const mask) return mask.value;
        if (i.op != Op.ADD && i.op != Op.MUL && i.op != Op.SREM) return -1;
        long x = upper(i.op(0), depth - 1), y = upper(i.op(1), depth - 1);
        if (x < 0 || y < 0) return -1;
        long hi = switch (i.op) {
            case ADD -> x + y;
            case MUL -> x * y;
            default -> Math.min(x, y - 1);
        };
        return hi <= Integer.MAX_VALUE ? hi : -1;
    }

    /** For i > 0, i <= trunc(x/i) iff i*i <= x, including negative x.
     * Widen before multiplying and keep the comparison signed. */
    static void run(Function f) {
        for (BasicBlock b : f.blocks) {
            for (Instruction test : new ArrayList<>(b.insts)) {
                if (test.op != Op.ICMP || !(test.pred.equals("sle") || test.pred.equals("sge"))) continue;
                int side = test.pred.equals("sle") ? 0 : 1;
                Value i = test.op(side);
                if (!(test.op(1 - side) instanceof Instruction div) || div.op != Op.SDIV
                        || div.op(1) != i || div.users.size() != 1 || counter(i, 1) < 0) continue;
                Instruction wide = Instruction.cast(Op.SEXT, i, Ty.I64);
                Instruction square = Instruction.binary(Op.MUL, wide, wide);
                Instruction x = Instruction.cast(Op.SEXT, div.op(0), Ty.I64);
                Instruction result = Instruction.icmp("sle", square, x);
                for (Instruction op : List.of(wide, square, x, result)) b.insertBefore(test, op);
                test.replaceAllUsesWith(result);
                test.erase();
                div.erase();
            }
        }
    }
}
