package impl.opt;

import impl.ir.Const;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Module;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.Set;

/** Store one-dimensional, zero-initialized global arrays as signed bytes
 * only when every access is a direct element load or store. */
public final class NarrowArrays {
    private NarrowArrays() {}

    public static void run(Module m) {
        for (int k = 0; k < m.globals.size(); k++) {
            Global g = m.globals.get(k);
            if (!"zeroinitializer".equals(g.initializer) || !g.typeText.matches("\\[\\d+ x i32\\]")) continue;
            Set<Instruction> addresses = new LinkedHashSet<>(g.users);
            if (addresses.isEmpty() || !safe(g, addresses)) continue;
            Global small = new Global(g.name, g.typeText.replace("i32", "i8"), g.initializer);
            m.globals.set(k, small);
            g.replaceAllUsesWith(small);
            for (Instruction p : addresses) {
                p.typeText = small.typeText;
                for (Instruction i : new ArrayList<>(p.users)) {
                    if (i.op == Op.LOAD) {
                        Instruction load = Instruction.load(Ty.I8, p);
                        Instruction wide = Instruction.cast(Op.SEXT, load, Ty.I32);
                        i.block.insertBefore(i, load);
                        i.block.insertBefore(i, wide);
                        i.replaceAllUsesWith(wide);
                    } else {
                        Instruction low = Instruction.cast(Op.TRUNC, i.op(0), Ty.I8);
                        i.block.insertBefore(i, low);
                        i.block.insertBefore(i, Instruction.store(low, p));
                    }
                    i.erase();
                }
            }
        }
    }

    private static boolean safe(Global g, Set<Instruction> addresses) {
        for (Instruction p : addresses) {
            if (p.op != Op.GEP || p.op(0) != g || p.numOps() != 3 || !g.typeText.equals(p.typeText)
                    || !Simplify.isConst(p.op(1), 0) || p.op(2).ty != Ty.I32) return false;
            for (Instruction u : p.users) {
                if (u.op == Op.LOAD && u.ty == Ty.I32) continue;
                if (u.op != Op.STORE || u.op(1) != p || u.op(0).ty != Ty.I32) return false;
                Value v = u.op(0);
                if (v instanceof Const c && c.value >= -128 && c.value <= 127) continue;
                // Signed remainder has magnitude strictly less than the divisor's.
                if (v instanceof Instruction r && r.op == Op.SREM && r.op(1) instanceof Const d
                        && d.value != 0 && Math.abs(d.value) <= 128) continue;
                return false;
            }
        }
        return true;
    }
}
