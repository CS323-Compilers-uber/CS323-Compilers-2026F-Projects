package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

/**
 * Dead code elimination by marking: instructions with side effects are live,
 * and so is every instruction a live one uses. Everything else (including
 * cycles of phis that only feed each other) is deleted.
 */
public final class Dce {

    private Dce() {}

    public static boolean run(Function f) {
        Set<Instruction> live = new HashSet<>();
        Deque<Instruction> work = new ArrayDeque<>();
        // 找到所有有副作用的指令
        for (BasicBlock b : f.blocks) {
            for (Instruction i : b.insts) {
                if (i.hasSideEffects() && live.add(i)) work.push(i);
            }
        }
        // 反向遍历操作数，标记活指令
        while (!work.isEmpty()) {
            for (Value v : work.pop().operands()) {
                if (v instanceof Instruction i && live.add(i)) work.push(i);
            }
        }
        List<Instruction> dead = new ArrayList<>();
        // 收集所有未标记的死指令
        for (BasicBlock b : f.blocks) {
            for (Instruction i : b.insts) {
                if (!live.contains(i)) dead.add(i);
            }
        }
        if (dead.isEmpty()) return false;
        // 解除引用并删除死指令
        for (Instruction i : dead) i.dropOperands();
        for (Instruction i : dead) {
            i.users.clear();
            i.block.insts.remove(i);
            i.block = null;
        }
        return true;
    }
}
