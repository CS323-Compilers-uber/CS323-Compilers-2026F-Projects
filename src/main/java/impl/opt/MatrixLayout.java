package impl.opt;

import impl.ir.Const;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Module;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.regex.Pattern;

/** Improve locality of column reads before unrolling and address rewriting. */
final class MatrixLayout {

    private MatrixLayout() {}

    private static final Pattern MATRIX = Pattern.compile(
        "\\[(\\d+) x \\[(\\d+) x i32\\]\\]"
    );

    static void run(Module module) {
        for (int i = 0; i < module.globals.size(); i++) {
            Global g = module.globals.get(i);
            if (!"zeroinitializer".equals(g.initializer)) continue;
            var dims = MATRIX.matcher(g.typeText);
            if (!dims.matches()) continue;
            int cols = Integer.parseInt(dims.group(2));
            boolean square = dims.group(1).equals(dims.group(2));
            if (
                !square && (cols < 256 || cols > 65536 || cols % 256 != 0)
            ) continue;
            if (!hasPrivateColumnRead(g)) continue;
            if (square) transpose(g);
            else module.globals.set(i, pad(g, dims.group(1), cols));
        }
    }

    // Every access must go through two direct indices. An escaping row would
    // expose the new layout to a caller that still uses the old one.
    private static boolean hasPrivateColumnRead(Global g) {
        boolean columnRead = false;
        for (Instruction row : g.users) {
            if (
                row.op != Op.GEP ||
                row.op(0) != g ||
                row.numOps() != 3 ||
                !g.typeText.equals(row.typeText) ||
                !Simplify.isConst(row.op(1), 0) ||
                row.users.size() != 1
            ) return false;
            Instruction cell = row.users.get(0);
            // The new row index must already be available at the first GEP.
            if (
                cell.op != Op.GEP ||
                cell.op(0) != row ||
                cell.numOps() != 3 ||
                !Simplify.isConst(cell.op(1), 0) ||
                cell.block != row.block ||
                (cell.op(2) instanceof Instruction x &&
                    x.block == row.block &&
                    x.op != Op.PHI)
            ) return false;
            for (Instruction u : cell.users) {
                if (
                    u.op == Op.STORE && u.op(1) == cell && u.op(0).ty == Ty.I32
                ) continue;
                if (u.op != Op.LOAD || u.ty != Ty.I32) return false;
                if (
                    row.op(2) instanceof Instruction iv &&
                    iv.op == Op.PHI &&
                    iv.block == row.block &&
                    iv.targets.contains(row.block) &&
                    !(
                        cell.op(2) instanceof Instruction j &&
                        j.block == row.block
                    )
                ) columnRead = true;
            }
        }
        return columnRead;
    }

    // Swapping every read and write avoids copying the matrix at runtime.
    private static void transpose(Global g) {
        for (Instruction row : g.users) {
            Instruction cell = row.users.get(0);
            Value i = row.op(2);
            row.setOperand(2, cell.op(2));
            cell.setOperand(2, i);
        }
    }

    // For rectangular arrays, break up power-of-two strides with 64 extra bytes per row.
    private static Global pad(Global g, String rows, int cols) {
        String type = "[" + (cols + 16) + " x i32]";
        Global padded = new Global(
            g.name,
            "[" + rows + " x " + type + "]",
            g.initializer
        );
        for (Instruction row : g.users) {
            row.typeText = padded.typeText;
            row.users.get(0).typeText = type;
        }
        g.replaceAllUsesWith(padded);
        return padded;
    }
}
