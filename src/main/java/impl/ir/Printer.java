package impl.ir;

import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * LLVM IR text of a module. Local names are assigned per function at print
 * time.
 */
public final class Printer {

    private final StringBuilder out = new StringBuilder();
    private final Map<Value, String> names = new HashMap<>();
    private final Map<BasicBlock, String> labels = new HashMap<>();

    public static String print(Module module) {
        return new Printer().module(module);
    }

    private String module(Module m) {
        out.append("; SPL -> LLVM IR\n");
        if (!m.typeDefinitions.isEmpty()) {
            out.append('\n');
            for (String line : m.typeDefinitions) out.append(line).append('\n');
        }
        if (!m.globals.isEmpty()) {
            out.append('\n');
            for (Global g : m.globals) {
                // internal: addressed directly, not through the GOT of the PIE executable
                out.append('@')
                    .append(g.name)
                    .append(" = internal global ")
                    .append(g.typeText)
                    .append(' ')
                    .append(g.initializer)
                    .append('\n');
            }
        }
        out.append('\n');
        for (Function f : m.externals) {
            out.append("declare ")
                .append(f.retTy.text)
                .append(" @")
                .append(f.name)
                .append('(');
            for (int i = 0; i < f.params.size(); i++) {
                if (i > 0) out.append(", ");
                out.append(f.params.get(i).ty.text);
            }
            out.append(")\n");
        }
        for (Function f : m.functions) function(f);
        return out.toString();
    }

    private void function(Function f) {
        names.clear();
        labels.clear();
        Set<String> used = new HashSet<>();
        for (int i = 0; i < f.params.size(); i++) {
            Argument a = f.params.get(i);
            names.put(a, "%" + a.name + "." + i);
        }
        int counter = 0;
        for (BasicBlock b : f.blocks) {
            String label = b.name;
            while (!used.add(label)) label = b.name + "." + ++counter;
            labels.put(b, label);
            for (Instruction i : b.insts) {
                if (i.ty != Ty.VOID) names.put(i, "%t" + ++counter);
            }
        }
        // Only main0 is called from outside (by the runtime's main).
        out.append(f.name.equals("main0") ? "\ndefine " : "\ndefine internal ")
            .append(f.retTy.text)
            .append(" @")
            .append(f.name)
            .append('(');
        for (int i = 0; i < f.params.size(); i++) {
            if (i > 0) out.append(", ");
            Argument a = f.params.get(i);
            out.append(a.ty.text).append(' ').append(names.get(a));
        }
        // Same frame layout as clang gives C at -O0. Without it, llc reserves an
        // 8-byte frame with push, spills 4-byte values into it, and the 8-byte pop
        // in the epilogue then reads two separate stores: a store-forwarding stall
        // on every call.
        out.append(") \"frame-pointer\"=\"all\" {\n");
        for (BasicBlock b : f.blocks) {
            out.append(labels.get(b)).append(":\n");
            for (Instruction i : b.insts) {
                out.append("  ");
                instruction(i);
                out.append('\n');
            }
        }
        out.append("}\n");
    }

    private String ref(Value v) {
        if (v instanceof Const c) return c.text();
        if (v instanceof Global g) return "@" + g.name;
        if (v instanceof Function f) return "@" + f.name;
        String name = names.get(v);
        if (name == null) throw new IllegalStateException(
            "operand not defined in this function"
        );
        return name;
    }

    private String typed(Value v) {
        return v.ty.text + " " + ref(v);
    }

    private String label(BasicBlock b) {
        String label = labels.get(b);
        if (label == null) throw new IllegalStateException(
            "branch to a block outside the function: " + b
        );
        return "%" + label;
    }

    private void instruction(Instruction i) {
        if (i.op == Instruction.Op.KERNEL) {
            kernel(i);
            return;
        }
        if (i.ty != Ty.VOID) out.append(ref(i)).append(" = ");
        List<Value> ops = i.operands();
        switch (i.op) {
            case ICMP -> out.append("icmp ")
                .append(i.pred)
                .append(' ')
                .append(typed(ops.get(0)))
                .append(", ")
                .append(ref(ops.get(1)));
            case ZEXT, SEXT, TRUNC -> out.append(i.op.text)
                .append(' ')
                .append(typed(ops.get(0)))
                .append(" to ")
                .append(i.ty.text);
            case SELECT -> out.append("select ")
                .append(typed(ops.get(0)))
                .append(", ")
                .append(typed(ops.get(1)))
                .append(", ")
                .append(typed(ops.get(2)));
            case PHI -> {
                out.append("phi ").append(i.ty.text).append(' ');
                for (int k = 0; k < ops.size(); k++) {
                    if (k > 0) out.append(", ");
                    out.append("[ ")
                        .append(ref(ops.get(k)))
                        .append(", ")
                        .append(label(i.targets.get(k)))
                        .append(" ]");
                }
            }
            case ALLOCA -> out.append("alloca ").append(i.typeText);
            case LOAD -> out.append("load ")
                .append(i.ty.text)
                .append(", ")
                .append(typed(ops.get(0)));
            case STORE -> out.append("store ")
                .append(typed(ops.get(0)))
                .append(", ")
                .append(typed(ops.get(1)));
            case GEP -> {
                out.append("getelementptr ").append(i.typeText);
                for (Value v : ops) out.append(", ").append(typed(v));
            }
            case CALL -> {
                out.append("call ")
                    .append(i.ty.text)
                    .append(" @")
                    .append(i.callee.name)
                    .append('(');
                for (int k = 0; k < ops.size(); k++) {
                    if (k > 0) out.append(", ");
                    out.append(typed(ops.get(k)));
                }
                out.append(')');
            }
            case BR -> out.append("br label ").append(label(i.targets.get(0)));
            case CONDBR -> out.append("br ")
                .append(typed(ops.get(0)))
                .append(", label ")
                .append(label(i.targets.get(0)))
                .append(", label ")
                .append(label(i.targets.get(1)));
            case RET -> out.append(
                ops.isEmpty() ? "ret void" : "ret " + typed(ops.get(0))
            );
            default -> out.append(i.op.text)
                .append(' ')
                .append(typed(ops.get(0)))
                .append(", ")
                .append(ref(ops.get(1)));
        }
    }

    private void kernel(Instruction i) {
        String self = ref(i);
        String text = i.kernel.replace("%=", self).replace("%.", self + ".");
        for (int k = 0; k < i.numOps(); k++) text = text.replace(
            "{" + k + "}",
            ref(i.op(k))
        );
        out.append(text.replace("\n", "\n  "));
    }
}
