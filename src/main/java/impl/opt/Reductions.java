package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Module;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;

/** Shorten loop-carried sums once unrolled addresses have constant offsets. */
final class Reductions {

    private Reductions() {}

    private static final String REDUCE = "llvm.vector.reduce.add.v16i32";

    static void run(Module module, Function f) {
        boolean folded = false;
        for (BasicBlock b : f.blocks) {
            for (Instruction p : b.phis()) folded |= dot(b, p);
        }
        if (folded) {
            Dce.run(f);
            if (
                module.externals.stream().noneMatch(e -> REDUCE.equals(e.name))
            ) module.declare(REDUCE, Ty.I32, Ty.V16I32);
        }
        for (BasicBlock b : f.blocks) {
            for (Instruction p : b.phis()) split(b, p);
        }
    }

    // Match a full unrolled dot product, after address offsets are canonical.
    private static boolean dot(BasicBlock b, Instruction sum) {
        if (
            sum.ty != Ty.I32 ||
            !(sum.incoming(b) instanceof Instruction last) ||
            b.insts.stream().anyMatch(i -> i.op == Op.STORE || i.op == Op.CALL)
        ) return false;
        Value[] base = new Value[2];
        Value cur = last;
        for (int k = 15; k >= 0; k--) {
            if (
                !(cur instanceof Instruction add) ||
                add.op != Op.ADD ||
                add.block != b ||
                !(add.op(1) instanceof Instruction mul) ||
                mul.op != Op.MUL ||
                mul.block != b
            ) return false;
            for (int j = 0; j < 2; j++) {
                if (
                    !(mul.op(j) instanceof Instruction load) ||
                    load.op != Op.LOAD ||
                    load.block != b
                ) return false;
                Value addr = load.op(0);
                if (k != 0) {
                    if (
                        !(addr instanceof Instruction g) ||
                        g.op != Op.GEP ||
                        !"i32".equals(g.typeText) ||
                        g.numOps() != 2 ||
                        !Simplify.isConst(g.op(1), k)
                    ) return false;
                    addr = g.op(0);
                }
                if (k == 15) base[j] = addr;
                if (addr != base[j]) return false;
            }
            cur = add.op(0);
        }
        if (cur != sum) return false;
        // Unroll keeps a scalar tail. These loads cover exactly the original 16 pairs.
        Instruction folded = Instruction.kernel(
            Ty.I32,
            """
            %.a = load <16 x i32>, ptr {0}, align 4
            %.b = load <16 x i32>, ptr {1}, align 4
            %.v = mul <16 x i32> %.a, %.b
            %.s = call i32 @%s(<16 x i32> %.v)
            %= = add i32 {2}, %.s""".replace("%s", REDUCE),
            List.of(base[0], base[1], sum)
        );
        b.insertBefore(last, folded);
        last.replaceAllUsesWith(folded);
        return true;
    }

    // Reassociate an unobserved chain of wrapping integer additions.
    private static void split(BasicBlock b, Instruction p) {
        if (
            p.ty != Ty.I32 || !(p.incoming(b) instanceof Instruction last)
        ) return;
        List<Instruction> adds = new ArrayList<>();
        Value cur = last;
        while (
            cur instanceof Instruction i &&
            i.op == Op.ADD &&
            i.block == b &&
            (i == last || i.users.size() == 1)
        ) {
            adds.add(i);
            cur = i.op(0);
        }
        if (cur != p || adds.size() < 4) return;
        // Alternate chains in program order. Only the final sum is observable.
        Value even = p,
            odd = Const.i32(0);
        for (int j = adds.size() - 1; j >= 0; j--) {
            Instruction i = adds.get(j);
            i.setOperand(0, even);
            even = odd;
            odd = i;
        }
        Instruction join = Instruction.binary(Op.ADD, even, last);
        b.insert(b.insts.indexOf(last) + 1, join);
        for (Instruction u : List.copyOf(last.users))
            if (u != join) u.replaceOperand(last, join);
    }
}
