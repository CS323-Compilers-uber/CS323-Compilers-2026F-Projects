package impl.opt;

import impl.ir.Argument;
import impl.ir.Const;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;

/**
 * May two addresses refer to overlapping memory? Every address is a chain of
 * GEPs (each "gep T, base, 0, k") over a root object: a global, an alloca of
 * this function, or a pointer parameter (an array or struct of the caller).
 *
 * - Distinct globals/allocas never overlap. - A pointer parameter never points
 * into this function's own allocas (they did not exist when the call was made),
 * but may point to any global. - Over the same root, two paths that step
 * through the same types and whose indices are constants that differ at some
 * level (different struct fields, a[0] vs a[1]) do not overlap. - Identical
 * paths except for one pair of indices i+c and i+k with different offsets also
 * name separate elements (see OffsetGeps). Anything else may overlap.
 */
public final class Alias {

    private Alias() {}

    public static Value root(Value v) {
        while (v instanceof Instruction i && i.op == Op.GEP) v = i.op(0);
        return v;
    }

    /**
     * The GEPs below the root, outermost first; null if one is not of the shape
     * "gep T, p, 0, k".
     */
    static List<Instruction> path(Value v) {
        List<Instruction> reversed = new ArrayList<>();
        while (v instanceof Instruction i && i.op == Op.GEP) {
            if (
                i.numOps() != 3 ||
                !(i.op(1) instanceof Const zero) ||
                zero.value != 0
            ) return null;
            reversed.add(i);
            v = i.op(0);
        }
        List<Instruction> path = new ArrayList<>();
        for (int k = reversed.size() - 1; k >= 0; k--) path.add(
            reversed.get(k)
        );
        return path;
    }

    static boolean isAlloca(Value root) {
        return root instanceof Instruction i && i.op == Op.ALLOCA;
    }

    static boolean isObject(Value root) {
        return root instanceof Global || isAlloca(root);
    }

    public static boolean mayAlias(Value p, Value q) {
        // p 和 q 是否相同
        if (p == q) return true;
        Value rp = root(p);
        Value rq = root(q);
        // root 是否不同
        if (rp != rq) {
            // 两个不同的 Global 或 ALLOCA
            if (isObject(rp) && isObject(rq)) return false;
            // Argument 和当前函数的 ALLOCA
            if (rp instanceof Argument && isAlloca(rq)) return false;
            if (rq instanceof Argument && isAlloca(rp)) return false;
            return true;
        }
        if (OffsetGeps.separated(p, q)) return false;
        List<Instruction> a = path(p);
        List<Instruction> b = path(q);
        if (a == null || b == null || a.size() != b.size()) return true;
        for (int k = 0; k < a.size(); k++) {
            // Indices are comparable only when they step through the same type
            // (a struct seen as [n x i32] words has different index meanings).
            // 只有在两条路径当前层的类型相同时，才继续直接比较索引
            if (!a.get(k).typeText.equals(b.get(k).typeText)) return true;
            // 判断某一层的常量索引是否不同
            if (
                a.get(k).op(2) instanceof Const x &&
                b.get(k).op(2) instanceof Const y &&
                x.value != y.value
            ) {
                return false;
            }
        }
        return true;
    }
}
