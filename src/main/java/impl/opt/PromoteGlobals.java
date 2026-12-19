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
        // 全局变量 → 当前函数中所有直接访问它的指令
        Map<Global, List<Instruction>> accesses = new LinkedHashMap<>();
        // 同步全局变量状态的位置
        List<Instruction> barriers = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            for (Instruction i : b.insts) {
                // 收集同步点
                if (
                    i.op == Op.RET || (i.op == Op.CALL && !i.callee.external)
                ) barriers.add(i);
                for (int k = 0; k < i.numOps(); k++) {
                    if (
                        !(i.op(k) instanceof Global g) ||
                        !g.typeText.equals("i32")
                    ) continue;
                    // 发现任何一个 i32 全局变量存在不支持的使用方式，就放弃当前函数的全部全局变量提升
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
            // 跳过只读全局变量
            if (
                entry
                    .getValue()
                    .stream()
                    .noneMatch(i -> i.op == Op.STORE)
            ) continue;
            // 创建局部缓存 slot
            Global g = entry.getKey();
            Instruction slot = Instruction.alloca("i32");
            f.entry().insert(0, slot);
            // 从全局内存重新加载
            reload(f.entry(), 1, g, slot);
            for (Instruction access : entry.getValue()) {
                // 将原来的全局变量访问替换为局部访问
                access.setOperand(access.op == Op.LOAD ? 0 : 1, slot);
            }
            // 在同步点写回全局变量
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
