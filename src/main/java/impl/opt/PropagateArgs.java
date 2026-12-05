package impl.opt;

import impl.ir.Argument;
import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Module;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.HashMap;
import java.util.Map;

/**
 * Pointer parameters that always receive the same global.
 *
 * If every call in the module passes, as the k-th argument of f, one global g
 * or a parameter that itself always receives g (f's own parameter in a
 * recursive call, say), the parameter is g in every activation of f, and its
 * uses become g. Accesses through it then have a known object: its bounds,
 * and no overlap with other objects. Calls still pass the argument.
 *
 * The values are found optimistically: a parameter with no known value yet
 * is skipped as a source, so a cycle of calls that only pass the parameter
 * around keeps the value that enters it. A parameter whose function is never
 * reached from a call keeps no value and is left alone; main0, called by the
 * runtime, has no parameters.
 */
public final class PropagateArgs {
    /** Two different values, or a value that is not a global. */
    private static final Value MIXED = new Argument(Ty.PTR, "mixed");

    private PropagateArgs() {}

    public static boolean run(Module m) {
        Map<Argument, Value> known = new HashMap<>();
        boolean changed = true;
        while (changed) {
            changed = false;
            for (Function f : m.functions) {
                for (BasicBlock b : f.blocks) {
                    for (Instruction call : b.insts) {
                        if (call.op != Op.CALL || call.callee.external) continue;
                        for (int k = 0; k < call.callee.params.size() && k < call.numOps(); k++) {
                            Argument p = call.callee.params.get(k);
                            if (p.ty != Ty.PTR) continue;
                            Value v = call.op(k);
                            Value source = v instanceof Global ? v : v instanceof Argument a ? known.get(a) : MIXED;
                            if (source == null) continue;
                            Value old = known.get(p);
                            Value merged = old == null || old == source ? source : MIXED;
                            if (merged != old) {
                                known.put(p, merged);
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        boolean replaced = false;
        for (Map.Entry<Argument, Value> e : known.entrySet()) {
            if (e.getValue() instanceof Global g && !e.getKey().users.isEmpty()) {
                e.getKey().replaceAllUsesWith(g);
                replaced = true;
            }
        }
        return replaced;
    }
}
