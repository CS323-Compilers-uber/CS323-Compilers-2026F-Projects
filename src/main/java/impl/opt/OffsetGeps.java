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

/**
 * Addresses as constant steps from a nearby address (run late, for clang -O0).
 *
 * clang -O0 computes every getelementptr in full: sign extension, scaling and
 * adding of each index, even when an earlier address of the same block differs
 * only by a constant, as in the k copies of an unrolled body (&a[i][k],
 * &a[i][k+1], ..., or &b[k][j], &b[k+1][j], ...). Such an address g is
 * rewritten as a step from the earlier address h:
 *
 * g = A[..][x + c1][..], h = A[..][x + c2][..] (same root and the same indices
 * except at one array level [N x E]) g = gep E, h, c1 - c2
 *
 * which FastISel folds into the displacement of the load or store.
 *
 * Exactness: the two agree unless x + c1 or x + c2 wraps in i32. Offsets are
 * limited to |c| <= 2^16 and the array level to N <= 2^30. If g is used for an
 * access inside the array, x + c1 lies in [0, N) without wrapping (no wrapped
 * sum of an i32 and such a c lands there), so x + c2 lies in (-2^17, 2^30 +
 * 2^17), which does not wrap either.
 */
public final class OffsetGeps {

    private static final long MAX_OFFSET = 1 << 16;
    private static final long MAX_LENGTH = 1L << 30;
    private static final int MAX_DEPTH = 8;

    private OffsetGeps() {}

    public static boolean run(Function f) {
        boolean changed = false;
        // 遍历每个基本块
        for (BasicBlock b : f.blocks) {
            // Last address first: a final address is matched while the
            // addresses it is built from still have their original shape.
            // 倒序遍历 GEP
            for (int at = b.insts.size() - 1; at > 0; at--) {
                if (at >= b.insts.size()) continue;
                Instruction g = b.insts.get(at);
                if (g.op != Op.GEP || g.users.isEmpty()) continue;
                for (int k = 0; k < at; k++) {
                    Instruction h = b.insts.get(k);
                    // An unused h would have to be computed again only for g.
                    if (h.op != Op.GEP || h.users.isEmpty()) continue;
                    Step step = step(g, h);
                    if (step == null) continue;
                    // 创建新的 GEP
                    Instruction n = Instruction.gep(
                        step.element,
                        h,
                        List.of(Const.of(Ty.I64, step.delta))
                    );
                    // 替换旧指令
                    b.insertBefore(g, n);
                    g.replaceAllUsesWith(n);
                    g.erase();
                    changed = true;
                    break;
                }
            }
        }
        if (changed) Dce.run(f);
        return changed;
    }

    // Reuse the same proof before rewriting addresses. A nonzero step
    // between two accesses to array elements makes their locations distinct.
    static boolean separated(Value a, Value b) {
        return (
            a instanceof Instruction x &&
            b instanceof Instruction y &&
            step(x, y) != null
        );
    }

    /** g = h + delta elements of type element, or null. */
    private record Step(String element, long delta) {}

    private static Step step(Instruction g, Instruction h) {
        Step found = null;
        Value p = g;
        Value q = h;
        // 沿着 GEP 链向上寻找
        for (int depth = 0; depth < MAX_DEPTH; depth++) {
            // 判断是否到达共同基地址
            if (p == q) return found;
            if (!isShaped(p) || !isShaped(q)) return null;
            Instruction x = (Instruction) p;
            Instruction y = (Instruction) q;
            if (!x.typeText.equals(y.typeText)) return null;
            Value i = x.op(2);
            Value j = y.op(2);
            // 比较当前层的下标
            if (!Simplify.same(i, j)) {
                // Indices x + c1 and x + c2 over the same non-constant x.
                Value base = base(i);
                // 判断两个下标是否共享同一个变量部分
                if (base == null || base != base(j)) return null;
                long c1 = offset(i);
                long c2 = offset(j);
                // 计算偏移量
                if (c1 != c2) {
                    String element = element(x.typeText);
                    if (
                        found != null ||
                        element == null ||
                        Math.abs(c1) > MAX_OFFSET ||
                        Math.abs(c2) > MAX_OFFSET
                    ) return null;
                    found = new Step(element, c1 - c2);
                }
            }
            p = x.op(0);
            q = y.op(0);
        }
        return null;
    }

    /** gep T, base, 0, index with an i32 index. */
    private static boolean isShaped(Value v) {
        return (
            v instanceof Instruction i &&
            i.op == Op.GEP &&
            i.numOps() == 3 &&
            Simplify.isConst(i.op(1), 0) &&
            i.op(2).ty == Ty.I32
        );
    }

    /**
     * x of an index x + c (x itself if there is no constant term); null for a
     * constant.
     */
    private static Value base(Value v) {
        if (v instanceof Const) return null;
        if (v instanceof Instruction a && a.op == Op.ADD) {
            if (a.op(1) instanceof Const) return a.op(0);
            if (a.op(0) instanceof Const) return a.op(1);
        }
        if (
            v instanceof Instruction s &&
            s.op == Op.SUB &&
            s.op(1) instanceof Const
        ) return s.op(0);
        return v;
    }

    private static long offset(Value v) {
        if (v instanceof Instruction a && a.op == Op.ADD) {
            if (a.op(1) instanceof Const c) return c.value;
            if (a.op(0) instanceof Const c) return c.value;
        }
        if (
            v instanceof Instruction s &&
            s.op == Op.SUB &&
            s.op(1) instanceof Const c
        ) return -c.value;
        return 0;
    }

    /** E of the array type "[N x E]" with N <= MAX_LENGTH, else null. */
    private static String element(String type) {
        if (!type.startsWith("[")) return null;
        int x = type.indexOf(" x ");
        if (x < 0) return null;
        long n;
        try {
            n = Long.parseLong(type.substring(1, x));
        } catch (NumberFormatException e) {
            return null;
        }
        if (n > MAX_LENGTH) return null;
        return type.substring(x + 3, type.length() - 1);
    }
}
