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
import java.util.Map;

/**
 * Pointer induction variables (run late, for clang -O0).
 *
 * FastISel folds an address of its own block into every load and store that
 * uses it, computing it again each time. For a global array the base cannot
 * share the addressing mode with an index register (rip-relative), so each
 * access to &A[i + c] costs a lea of A and a sign extension of i besides the
 * access itself: in an unrolled loop, most of the instructions.
 *
 * In a block B that is its own latch, with induction variable i (a phi of B, i'
 * = i + s, s constant) and preheader P, an address g = gep T, base, ..., i + c
 * (all other operands defined outside B) with at least two uses becomes a
 * pointer phi of B: p = phi [gep T, base, ..., i0 + c, P], [p', B], p' = gep E,
 * p, s where E is the type the last index steps over. The other addresses of B
 * are already constant steps from g (OffsetGeps), so every access becomes p
 * plus a constant displacement, and B computes one address per iteration. For a
 * fixed column A[i+c][j], the initial pointer includes j. Its step is still s
 * entire rows, since j is invariant and each row has the same size.
 *
 * Exactness: p = g in every iteration unless i + c wraps in i32 within the
 * loop; g is used by a load or store of B, which runs every iteration, so its
 * index stays within its object and never wraps.
 */
public final class PointerIv {

    private PointerIv() {}

    public static boolean run(Function f) {
        boolean changed = false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock b : f.blocks) {
            // 找到单基本块循环
            Instruction term = b.terminator();
            // 当前基本块有终结指令。
            // 终结指令是条件跳转。
            // 跳转目标包含当前基本块自己。
            if (
                term == null ||
                term.op != Op.CONDBR ||
                !term.targets.contains(b)
            ) continue;
            // 找到循环外的前驱
            List<BasicBlock> ps = preds.get(b);
            if (ps.size() != 2) continue;
            BasicBlock pre = ps.get(0) == b ? ps.get(1) : ps.get(0);
            if (pre == b || pre.terminator() == null) continue;
            // Cache invariant row addresses before the loop. Loads and stores stay in
            // order.
            // This also makes the row base available to pointer induction below.
            // 提取循环不变的行地址
            for (Instruction g : new ArrayList<>(b.insts)) {
                if (g.op != Op.GEP || !g.typeText.contains(" x [")) continue;
                if (
                    g
                        .operands()
                        .stream()
                        .anyMatch(
                            v -> v instanceof Instruction i && i.block == b
                        )
                ) continue;
                b.insts.remove(g);
                pre.insertBefore(pre.terminator(), g);
            }
            for (Instruction iv : b.phis()) {
                Long step = iv.ty == Ty.I32 ? offset(iv.incoming(b), iv) : null;
                if (step == null || step == 0) continue;
                // 识别归纳变量
                for (Instruction g : new ArrayList<>(b.insts)) {
                    if (g.block == b && g.op == Op.GEP) changed |= rewrite(
                        b,
                        pre,
                        iv,
                        step,
                        g
                    );
                }
            }
        }
        return changed;
    }

    private static boolean rewrite(
        BasicBlock b,
        BasicBlock pre,
        Instruction iv,
        long step,
        Instruction g
    ) {
        //  判断地址是否依赖归纳变量
        int last = g.numOps() - 1;
        Long c = last < 1 ? null : offset(g.op(last), iv);
        if (c == null) return false;
        // 检查其他操作数是否循环不变
        for (int o = 0; o < last; o++) {
            if (g.op(o) instanceof Instruction x && x.block == b) return false;
        }
        String stride = stride(g.typeText, last);
        if (stride == null) return false;
        // For A[i+c][j] with invariant j, start at the element in the first
        // row, then step by whole rows. A single row use may feed many loads.
        Instruction address = g;
        if (g.users.size() == 1 && stride.startsWith("[")) {
            Instruction cell = g.users.get(0);
            if (
                cell.block == b &&
                cell.op == Op.GEP &&
                cell.op(0) == g &&
                stride.equals(cell.typeText) &&
                cell.numOps() == 3 &&
                Simplify.isConst(cell.op(1), 0) &&
                !(cell.op(2) instanceof Instruction col && col.block == b)
            ) address = cell;
        }
        // 至少有两个使用者
        // 地址确实被访问
        if (address.users.size() < 2 || !accessed(address, b)) return false;

        Instruction at = pre.terminator();
        Value start = iv.incoming(pre);
        if (c != 0) {
            Instruction sum = Instruction.binary(Op.ADD, start, Const.i32(c));
            pre.insertBefore(at, sum);
            start = sum;
        }
        // 复制原来的 GEP，将索引替换成初始下标，然后放在循环外
        Instruction first = g.copy();
        first.setOperand(last, start);
        pre.insertBefore(at, first);
        // 固定列访问
        if (address != g) {
            Instruction cell = address.copy();
            cell.setOperand(0, first);
            pre.insertBefore(at, cell);
            first = cell;
        }
        Instruction p = Instruction.phi(g.ty);
        b.insert(0, p);
        // 创建指针更新指令
        Instruction next = Instruction.gep(
            stride,
            p,
            List.of(Const.of(Ty.I64, step))
        );
        // 指针更新放在循环跳转之前
        b.insertBefore(b.terminator(), next);
        // 补充 phi 的两个来源
        p.addIncoming(first, pre);
        p.addIncoming(next, b);
        address.replaceAllUsesWith(p);
        if (address != g) address.erase();
        g.erase();
        return true;
    }

    /** c if v is i + c for a constant c (0 if v is i itself), else null. */
    private static Long offset(Value v, Instruction i) {
        if (v == i) return 0L;
        if (!(v instanceof Instruction a) || a.op != Op.ADD) return null;
        Value c = a.op(0) == i ? a.op(1) : a.op(1) == i ? a.op(0) : null;
        return c instanceof Const k ? k.value : null;
    }

    /**
     * g, or an address at a constant step from it, is the address of a load or
     * store of b.
     */
    private static boolean accessed(Instruction g, BasicBlock b) {
        for (Instruction u : g.users) {
            if (u.block != b) continue;
            if (
                (u.op == Op.LOAD && u.op(0) == g) ||
                (u.op == Op.STORE && u.op(1) == g)
            ) return true;
            if (
                u.op == Op.GEP &&
                u.op(0) == g &&
                u.numOps() == 2 &&
                u.op(1) instanceof Const &&
                accessed(u, b)
            ) return true;
        }
        return false;
    }

    /**
     * The type the index at position last (1 = first index) of a gep over type
     * steps over; null if unknown.
     */
    private static String stride(String type, int last) {
        String t = type;
        for (int k = 1; k < last; k++) {
            if (
                t == null || !t.startsWith("[") || !t.endsWith("]")
            ) return null;
            int x = t.indexOf(" x ");
            if (x < 0) return null;
            t = t.substring(x + 3, t.length() - 1);
        }
        return t;
    }
}
