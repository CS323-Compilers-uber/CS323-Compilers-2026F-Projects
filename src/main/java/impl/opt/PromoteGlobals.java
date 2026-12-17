package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * Cache a scalar global in a local slot. Only SPL calls and returns expose
 * changes outside this function. Mem2Reg will promote the slot to SSA.
 */
public final class PromoteGlobals {

    private PromoteGlobals() {}

    public static void run(Function f) {
        Map<Global, List<Instruction>> accesses = new LinkedHashMap<>();
        List<Instruction> barriers = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            for (Instruction i : b.insts) {
                if (
                    i.op == Op.RET || (i.op == Op.CALL && !i.callee.external)
                ) barriers.add(i);
                for (int k = 0; k < i.numOps(); k++) {
                    if (
                        !(i.op(k) instanceof Global g) ||
                        !g.typeText.equals("i32")
                    ) continue;
                    if (
                        !(
                            (i.op == Op.LOAD && k == 0) ||
                            (i.op == Op.STORE && k == 1)
                        )
                    ) return;
                    accesses
                        .computeIfAbsent(g, key -> new ArrayList<>())
                        .add(i);
                }
            }
        }
        for (var entry : accesses.entrySet()) {
            if (
                entry
                    .getValue()
                    .stream()
                    .noneMatch(i -> i.op == Op.STORE)
            ) continue;
            Global g = entry.getKey();
            Instruction slot = Instruction.alloca("i32");
            f.entry().insert(0, slot);
            reload(f.entry(), 1, g, slot);
            for (Instruction access : entry.getValue()) {
                access.setOperand(access.op == Op.LOAD ? 0 : 1, slot);
            }
            for (Instruction exit : barriers) {
                BasicBlock b = exit.block;
                Instruction value = Instruction.load(Ty.I32, slot);
                b.insertBefore(exit, value);
                b.insertBefore(exit, Instruction.store(value, g));
                // Recursive calls can also have changed the global.
                if (exit.op == Op.CALL) reload(
                    b,
                    b.insts.indexOf(exit) + 1,
                    g,
                    slot
                );
            }
        }
    }

    private static void reload(
        BasicBlock b,
        int pos,
        Global g,
        Instruction slot
    ) {
        Instruction value = Instruction.load(Ty.I32, g);
        b.insert(pos, value);
        b.insert(pos + 1, Instruction.store(value, slot));
    }
}
