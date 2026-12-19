package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Module;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.List;

/** Cache small nonnegative inputs of pure, single-argument branching recursion. */
final class Memoize {

    private Memoize() {}

    static void run(Module module, Function f) {
        if (
            f.retTy != Ty.I32 ||
            f.params.size() != 1 ||
            f.params.get(0).ty != Ty.I32 ||
            !f.entry().phis().isEmpty()
        ) return;
        int calls = 0;
        for (BasicBlock b : f.blocks)
            for (Instruction i : b.insts) {
                if (i.op == Op.CALL && i.callee == f) calls++;
                else if (
                    !i.isTerminator() && i.op != Op.PHI && !i.isPureValue()
                ) return;
            }
        if (calls < 2) return;
        // Slot 1024 can only miss. Bit 32 distinguishes cached zero from an empty slot.
        Global table = new Global(
            "memo." + f.name,
            "[1025 x i64]",
            "zeroinitializer"
        );
        module.globals.add(table);
        BasicBlock check = f.newBlock("memo"),
            hit = f.newBlock("hit");
        Value n = f.params.get(0);
        Instruction small = Instruction.icmp("ult", n, Const.i32(1024));
        Instruction slot = Instruction.select(small, n, Const.i32(1024));
        Instruction ptr = Instruction.gep(
            table.typeText,
            table,
            List.of(Const.i32(0), slot)
        );
        Instruction cached = Instruction.load(Ty.I64, ptr);
        Instruction ready = Instruction.icmp("ne", cached, Const.of(Ty.I64, 0));
        Instruction found = Instruction.binary(Op.AND, small, ready);
        for (Instruction i : List.of(small, slot, ptr, cached, ready, found))
            check.append(i);
        check.append(Instruction.condbr(found, hit, f.entry()));
        Instruction value = Instruction.cast(Op.TRUNC, cached, Ty.I32);
        hit.append(value);
        hit.append(Instruction.ret(value));
        for (BasicBlock b : f.blocks) {
            if (b.terminator().op != Op.RET) continue;
            Instruction ret = b.terminator();
            Instruction ext = Instruction.cast(Op.ZEXT, ret.op(0), Ty.I64);
            Instruction tagged = Instruction.binary(
                Op.OR,
                ext,
                Const.of(Ty.I64, 1L << 32)
            );
            b.insertBefore(ret, ext);
            b.insertBefore(ret, tagged);
            b.insertBefore(ret, Instruction.store(tagged, ptr));
        }
        // Add the hit block only after instrumenting the original returns.
        f.blocks.addAll(0, List.of(check, hit));
    }
}
