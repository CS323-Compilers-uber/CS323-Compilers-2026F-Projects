package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Control-flow cleanup. Under clang -O0 every value live across a block
 * boundary is spilled to the stack and reloaded, so fewer, larger blocks are
 * directly cheaper: - a branch on a constant becomes a jump; a branch whose two
 * targets are the same block becomes a jump; - unreachable blocks are deleted;
 * - a block with a single predecessor that jumps to it is merged into it; - an
 * empty block that only jumps on is bypassed.
 */
public final class Cfg {

    private Cfg() {}

    public static void simplify(Function f) {
        boolean changed = true;
        while (changed) {
            changed = foldBranches(f);
            changed |= removeUnreachable(f);
            changed |= mergeBlocks(f);
            changed |= bypassEmptyBlocks(f);
        }
    }

    /**
     * Replaces the terminator of b by a jump to target; phis of dropped successors
     * lose b's entry.
     */
    static void jumpTo(BasicBlock b, BasicBlock target) {
        Instruction term = b.terminator();
        boolean kept = false;
        for (BasicBlock s : term.targets) {
            if (s == target && !kept) {
                kept = true;
                continue;
            }
            for (Instruction phi : s.phis()) phi.removeIncoming(b);
        }
        term.erase();
        b.append(Instruction.br(target));
    }

    static boolean foldBranches(Function f) {
        boolean changed = false;
        for (BasicBlock b : f.blocks) {
            Instruction term = b.terminator();
            if (term == null || term.op != Op.CONDBR) continue;
            if (term.targets.get(0) == term.targets.get(1)) {
                // 两个跳转目标相同
                jumpTo(b, term.targets.get(0));
                changed = true;
            } else if (term.op(0) instanceof Const c) {
                // 条件是常量
                jumpTo(b, term.targets.get(c.value != 0 ? 0 : 1));
                changed = true;
            }
        }
        return changed;
    }

    public static boolean removeUnreachable(Function f) {
        Set<BasicBlock> reachable = new HashSet<>();
        Deque<BasicBlock> work = new ArrayDeque<>();
        reachable.add(f.entry());
        work.push(f.entry());
        while (!work.isEmpty()) {
            for (BasicBlock s : work.pop().successors()) {
                if (reachable.add(s)) work.push(s);
            }
        }
        if (reachable.size() == f.blocks.size()) return false;
        List<BasicBlock> dead = f.blocks
            .stream()
            .filter(b -> !reachable.contains(b))
            .toList();
        for (BasicBlock b : dead) {
            for (BasicBlock s : b.successors()) {
                if (reachable.contains(s)) {
                    for (Instruction phi : s.phis()) {
                        while (phi.incoming(b) != null) phi.removeIncoming(b);
                    }
                }
            }
            // 解除死代码块中的对其他的引用
            for (Instruction i : b.insts) i.dropOperands();
        }
        f.blocks.removeAll(dead);
        return true;
    }

    static boolean mergeBlocks(Function f) {
        boolean changed = false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock b : new ArrayList<>(f.blocks)) {
            // B 不是入口块
            if (b == f.entry()) continue;
            List<BasicBlock> ps = preds.get(b);
            // B 只有一个前驱边
            if (ps == null || ps.size() != 1) continue;
            BasicBlock p = ps.get(0);
            // 不能是自环
            if (p == b) continue;
            Instruction term = p.terminator();
            // P 必须无条件跳转到 B
            if (term.op != Op.BR) continue;
            for (Instruction phi : b.phis()) {
                phi.replaceAllUsesWith(phi.op(0));
                phi.erase();
            }
            term.erase();
            for (Instruction i : b.insts) p.append(i);
            b.insts.clear();
            /*
            P          C
            │          │
            ▼          │
            B          │
             \        /
              ▼      ▼
                  D

                  becomes

                  P          C
                   \        /
                    ▼      ▼
                        D

            修改 D 的phi
            */
            for (BasicBlock s : p.successors()) s.replacePhiIncomingBlock(b, p);
            f.blocks.remove(b);
            preds = f.predecessors();
            changed = true;
        }
        return changed;
    }

    // 绕过空基本块
    static boolean bypassEmptyBlocks(Function f) {
        boolean changed = false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock b : new ArrayList<>(f.blocks)) {
            // b 不能是入口块。b 只包含一条指令。
            if (b == f.entry() || b.insts.size() != 1) continue;
            Instruction term = b.terminator();
            // 这条指令必须是无条件跳转。
            if (term == null || term.op != Op.BR) continue;
            BasicBlock target = term.targets.get(0);
            // 不能是跳转到自己的自环。
            if (target == b) continue;
            List<BasicBlock> ps = preds.get(b);
            if (ps == null || ps.isEmpty()) continue;
            boolean safe = true;
            Set<BasicBlock> distinct = new HashSet<>(ps);
            if (distinct.size() != ps.size()) safe = false;
            // 如果空块的某个前驱已经能够直接跳转到目标块，并且目标块存在 PHI，就放弃这次绕过。
            /*
                    A
                   / \
                  ▼   │
                  B   │
                  │   │
                  ▼   ▼
                    D
            */
            if (!target.phis().isEmpty()) {
                List<BasicBlock> targetPreds = preds.get(target);
                for (BasicBlock p : ps) {
                    if (targetPreds.contains(p)) safe = false;
                }
            }
            if (!safe) continue;
            // 展开目标基本块的 PHI
            for (Instruction phi : target.phis()) {
                var v = phi.incoming(b);
                for (BasicBlock p : ps) phi.addIncoming(v, p);
                phi.removeIncoming(b);
            }
            // 如果原来的跳转目标是 b，就替换为 target。
            for (BasicBlock p : ps) {
                p.terminator().targets.replaceAll(t -> t == b ? target : t);
            }
            // 删除空基本块
            term.erase();
            f.blocks.remove(b);
            preds = f.predecessors();
            changed = true;
        }
        return changed;
    }
}
