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

/**
 * Store one-dimensional, zero-initialized global arrays as bytes only when
 * every access is a direct element load or store.
 */
public final class NarrowArrays {

    private NarrowArrays() {}

    public static void run(Module m) {
        for (int k = 0; k < m.globals.size(); k++) {
            Global g = m.globals.get(k);
            if (
                !"zeroinitializer".equals(g.initializer) ||
                !g.typeText.matches("\\[\\d+ x i32\\]")
            ) continue;
            Set<Instruction> addresses = new LinkedHashSet<>(g.users);
            // A single extension must recover every stored value, including zero.
            Op extension = extension(g, addresses);
            if (extension == null || addresses.isEmpty()) continue;
            Global small = new Global(
                g.name,
                g.typeText.replace("i32", "i8"),
                g.initializer
            );
            m.globals.set(k, small);
            g.replaceAllUsesWith(small);
            for (Instruction p : addresses) {
                p.typeText = small.typeText;
                for (Instruction i : new ArrayList<>(p.users)) {
                    if (i.op == Op.LOAD) {
                        Instruction load = Instruction.load(Ty.I8, p);
                        Instruction wide = Instruction.cast(
                            extension,
                            load,
                            Ty.I32
                        );
                        i.block.insertBefore(i, load);
                        i.block.insertBefore(i, wide);
                        i.replaceAllUsesWith(wide);
                    } else {
                        Instruction low = Instruction.cast(
                            Op.TRUNC,
                            i.op(0),
                            Ty.I8
                        );
                        i.block.insertBefore(i, low);
                        i.block.insertBefore(i, Instruction.store(low, p));
                    }
                    i.erase();
                }
            }
        }
    }

    private static Op extension(Global g, Set<Instruction> addresses) {
        boolean signed = true,
            unsigned = true;
        for (Instruction p : addresses) {
            if (
                p.op != Op.GEP ||
                p.op(0) != g ||
                p.numOps() != 3 ||
                !g.typeText.equals(p.typeText) ||
                !Simplify.isConst(p.op(1), 0) ||
                p.op(2).ty != Ty.I32
            ) return null;
            for (Instruction u : p.users) {
                if (u.op == Op.LOAD && u.ty == Ty.I32) continue;
                if (
                    u.op != Op.STORE || u.op(1) != p || u.op(0).ty != Ty.I32
                ) return null;
                Value v = u.op(0);
                long high = Bounds.upper(v, 6);
                unsigned &= high >= 0 && high <= 255;
                signed &=
                    v instanceof Const c
                        ? c.value >= -128 && c.value <= 127
                        : StrengthReduce.magnitude(v) <= 127;
                if (!signed && !unsigned) return null;
            }
        }
        return signed ? Op.SEXT : Op.ZEXT;
    }
}
