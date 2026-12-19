package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Promotes int locals from memory to SSA values (Cytron et al.).
 *
 * An alloca of i32 whose address is only loaded from and stored to (never
 * passed on) is promotable. Phis are placed at the iterated dominance frontier
 * of the blocks that store to it; a walk over the dominator tree then replaces
 * every load by the value of the nearest preceding store and fills in the phi
 * operands. The value before any store is 0, which is what SPL's
 * zero-initialization would give anyway (and every load in a valid SPL program
 * follows the declaration's own store).
 *
 * Requires: no unreachable blocks.
 */
public final class Mem2Reg {

    private final Function function;
    private final DomTree dom;
    private final Map<Instruction, Instruction> phiAlloca = new HashMap<>();
    private final Set<Instruction> promoted;

    private Mem2Reg(Function function, List<Instruction> allocas) {
        this.function = function;
        this.dom = new DomTree(function);
        this.promoted = new HashSet<>(allocas);
    }

    public static boolean run(Function f) {
        List<Instruction> allocas = f
            // 只遍历 entry 基本块
            .entry()
            .insts.stream()
            .filter(i -> i.op == Op.ALLOCA && isPromotable(i))
            .toList();
        if (allocas.isEmpty()) return false;
        new Mem2Reg(f, allocas).promote(allocas);
        return true;
    }

    static boolean isPromotable(Instruction alloca) {
        // 分配的是 i32 类型。
        if (!alloca.typeText.equals("i32")) return false;
        for (Instruction user : alloca.users) {
            if (user.op == Op.LOAD) continue;
            if (
                user.op == Op.STORE &&
                user.op(1) == alloca &&
                user.op(0) != alloca
            ) continue;
            return false;
        }
        return true;
    }

    private void promote(List<Instruction> allocas) {
        // 计算支配边界
        Map<BasicBlock, Set<BasicBlock>> df = dom.frontiers();
        for (Instruction alloca : allocas) {
            Set<BasicBlock> defs = new HashSet<>();
            // 寻找变量的定义块
            for (Instruction user : alloca.users) {
                if (user.op == Op.STORE) defs.add(user.block);
            }
            Set<BasicBlock> hasPhi = new HashSet<>();
            Deque<BasicBlock> work = new ArrayDeque<>(defs);
            while (!work.isEmpty()) {
                BasicBlock b = work.pop();
                for (BasicBlock d : df.get(b)) {
                    if (!hasPhi.add(d)) continue;
                    Instruction phi = Instruction.phi(Ty.I32);
                    d.insert(0, phi);
                    phiAlloca.put(phi, alloca);
                    // 新插入的 PHI 带来新定义
                    if (!defs.contains(d)) work.push(d);
                }
            }
        }
        Map<Instruction, Value> initial = new HashMap<>();
        for (Instruction alloca : allocas) initial.put(alloca, Const.i32(0));
        rename(initial);
        for (Instruction alloca : allocas) alloca.erase();
    }

    /**
     * Walks the dominator tree with an explicit stack; each block sees the values
     * live at its idom's end.
     */
    private void rename(Map<Instruction, Value> initial) {
        Deque<BasicBlock> blocks = new ArrayDeque<>();
        Deque<Map<Instruction, Value>> states = new ArrayDeque<>();
        // 等待处理的基本块
        blocks.push(function.entry());
        states.push(initial);
        while (!blocks.isEmpty()) {
            BasicBlock b = blocks.pop();
            // 复制 current
            Map<Instruction, Value> current = new HashMap<>(states.pop());
            for (Instruction i : new ArrayList<>(b.insts)) {
                if (i.op == Op.PHI && phiAlloca.containsKey(i)) {
                    current.put(phiAlloca.get(i), i);
                } else if (i.op == Op.LOAD && promoted.contains(i.op(0))) {
                    // 直接替换为当前值
                    i.replaceAllUsesWith(current.get((Instruction) i.op(0)));
                    i.erase();
                } else if (i.op == Op.STORE && promoted.contains(i.op(1))) {
                    // 更新当前值
                    current.put((Instruction) i.op(1), i.op(0));
                    i.erase();
                }
            }
            for (BasicBlock s : b.successors()) {
                for (Instruction phi : s.phis()) {
                    Instruction alloca = phiAlloca.get(phi);
                    if (alloca != null) phi.addIncoming(current.get(alloca), b);
                }
            }
            for (BasicBlock c : dom.children(b)) {
                blocks.push(c);
                states.push(current);
            }
        }
    }

    // 双块循环中，若 PHI 在循环头和回边块各用一次，回边块可以直接
    // 从同一栈槽重读，避免 -O0 为跨块传递的值再分配一个临时栈槽。
    private static Instruction latchUse(
        Instruction phi,
        Map<BasicBlock, List<BasicBlock>> preds
    ) {
        if (phi.numOps() != 2 || phi.users.size() != 2) return null;
        BasicBlock head = phi.block;
        Instruction first = phi.users.get(0),
            second = phi.users.get(1);
        Instruction use = first.block == head ? second : first;
        BasicBlock latch = use.block;
        if (
            (first.block != head && second.block != head) ||
            latch == head ||
            use.op == Op.PHI ||
            !phi.targets.contains(latch)
        ) return null;
        // 只有从循环头直接进入时，才能保证栈槽仍保存本轮的值。
        List<BasicBlock> incoming = preds.get(latch);
        return incoming.size() == 1 && incoming.get(0) == head ? use : null;
    }

    /**
     * At -O0, lower a single phi to avoid edge copies without adding many slots.
     * Skip fully speculative stores except for self-loops and two-block loops
     * where the latch can reload the value directly.
     */
    static void lowerPhis(Function f) {
        // With only forward edges the private slot cannot be overwritten before a later
        // use.
        // 判断是否只有前向边
        Set<BasicBlock> seen = new HashSet<>();
        boolean forward = true;
        for (BasicBlock b : f.blocks) {
            seen.add(b);
            if (b.successors().stream().anyMatch(seen::contains)) forward =
                false;
        }
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock b : f.blocks) {
            // 只处理一个 PHI 的基本块
            // 限制额外创建的栈槽数量和内存访问开销
            if (b.firstNonPhi() != 1) continue;
            Instruction p = b.insts.get(0);
            if (p.ty != Ty.I32 && p.ty != Ty.PTR) continue;
            Instruction reloadUser = null;
            if (
                !p.targets.contains(b) &&
                p.targets.stream().allMatch(t -> t.terminator().op == Op.CONDBR)
            ) {
                reloadUser = latchUse(p, preds);
                if (reloadUser == null) continue;
            }
            // 创建栈槽与 LOAD
            Instruction slot = Instruction.alloca(p.ty.text);
            f.entry().insert(0, slot);
            Instruction load = Instruction.load(p.ty, slot);
            // 如果整个函数只有前向边，且该 PHI 只有一个非 PHI 使用位置
            // 就将 LOAD 尽可能放在使用它的位置之前。
            // 否则放在原 PHI 区域之后
            Instruction user = p.users.size() == 1 ? p.users.get(0) : null;
            if (
                forward && user != null && user.op != Op.PHI
            ) user.block.insertBefore(user, load);
            else b.insert(b.firstNonPhi(), load);
            if (reloadUser != null) {
                Instruction reload = Instruction.load(p.ty, slot);
                reloadUser.block.insertBefore(reloadUser, reload);
                reloadUser.replaceOperand(p, reload);
            }
            p.replaceAllUsesWith(load);
            // 在前驱块插入 STORE
            // %x = phi i32 [10, %A], [20, %B]
            // =>
            // store i32 10, ptr %slot
            // store i32 20, ptr %slot
            for (int k = 0; k < p.numOps(); k++) {
                BasicBlock pred = p.targets.get(k);
                pred.insertBefore(
                    pred.terminator(),
                    Instruction.store(p.op(k), slot)
                );
            }
            p.erase();
        }
    }
}
