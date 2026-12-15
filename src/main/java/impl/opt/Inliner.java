package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Module;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/** SPL declares callees before callers. Inline small functions bottom-up.
 * For recursion, copy all sites from the same snapshot before changing any. */
public final class Inliner {
    private Inliner() {}

    public static void run(Module module) {
        for (Function f : module.functions) {
            for (Instruction call : calls(f)) {
                Function g = call.callee;
                // Include small branching helpers without loop-carried values.
                if (f == g || g.name.equals("main0") || g.blocks.size() > 5
                        || g.blocks.stream().anyMatch(b -> !b.phis().isEmpty())
                        || g.instructionCount() > 60 || f.instructionCount() > 4000) continue;
                if (calls(g).stream().noneMatch(i -> i.callee == g)) inline(f, call, copy(f, call));
            }
        }
        for (Function f : module.functions) {
            // Do not multiply local array space in a recursive frame.
            if (f.name.equals("main0") || f.params.size() > 2
                    || f.entry().insts.stream().anyMatch(i -> i.op == Op.ALLOCA)) continue;
            // Two rounds cover four levels. Limit branching and frame size.
            for (int round = 0; round < 2 && f.instructionCount() <= 120; round++) {
                List<Instruction> sites = calls(f).stream().filter(i -> i.callee == f).toList();
                if (sites.isEmpty() || sites.size() > 4) break;
                List<List<BasicBlock>> bodies = sites.stream().map(site -> copy(f, site)).toList();
                for (int k = 0; k < sites.size(); k++) inline(f, sites.get(k), bodies.get(k));
            }
        }
    }

    private static List<Instruction> calls(Function f) {
        return f.blocks.stream().flatMap(b -> b.insts.stream())
                .filter(i -> i.op == Op.CALL && !i.callee.external).toList();
    }

    /** Clone all definitions first, then reconnect uses (including phi backedges). */
    private static List<BasicBlock> copy(Function caller, Instruction call) {
        Function g = call.callee;
        Map<Value, Value> values = new HashMap<>();
        Map<BasicBlock, BasicBlock> blocks = new HashMap<>();
        List<BasicBlock> body = new ArrayList<>();
        for (int k = 0; k < g.params.size(); k++) values.put(g.params.get(k), call.op(k));
        for (BasicBlock b : g.blocks) {
            BasicBlock c = caller.newBlock(g.name + "." + b.name);
            blocks.put(b, c);
            body.add(c);
            for (Instruction i : b.insts) {
                Instruction clone = i.copy();
                values.put(i, clone);
                c.append(clone);
            }
        }
        for (BasicBlock b : body) {
            for (Instruction i : b.insts) {
                for (int k = 0; k < i.numOps(); k++) {
                    Value v = values.get(i.op(k));
                    if (v != null) i.setOperand(k, v);
                }
                i.targets.replaceAll(blocks::get);
            }
        }
        return body;
    }

    /** Split at the call. Each return jumps to rest and supplies its result. */
    private static void inline(Function f, Instruction call, List<BasicBlock> body) {
        BasicBlock site = call.block;
        // For return self(...), the copy can return directly to the caller.
        if (call.callee == f && call.ty != Ty.VOID && site.insts.indexOf(call) == site.insts.size() - 2
                && site.terminator().op == Op.RET && site.terminator().op(0) == call) {
            site.terminator().erase();
            call.erase();
            site.append(Instruction.br(body.get(0)));
            f.blocks.addAll(f.blocks.indexOf(site) + 1, body);
            return;
        }
        BasicBlock rest = f.newBlock("cont");
        List<Instruction> tail = site.insts.subList(site.insts.indexOf(call) + 1, site.insts.size());
        for (Instruction i : tail) rest.append(i);
        tail.clear();
        for (BasicBlock s : rest.successors()) s.replacePhiIncomingBlock(site, rest);

        Instruction result = call.ty == Ty.VOID ? null : Instruction.phi(call.ty);
        for (BasicBlock b : body) {
            // Fixed-size slots live in the caller frame. Initialization stays in the body.
            for (Instruction i : new ArrayList<>(b.insts)) {
                if (i.op != Op.ALLOCA) continue;
                b.insts.remove(i);
                f.entry().insert(0, i);
            }
            Instruction ret = b.terminator();
            if (ret.op != Op.RET) continue;
            if (result != null) result.addIncoming(ret.op(0), b);
            ret.erase();
            b.append(Instruction.br(rest));
        }
        if (result != null) {
            rest.insert(0, result);
            call.replaceAllUsesWith(result);
        }
        call.erase();
        site.append(Instruction.br(body.get(0)));
        int pos = f.blocks.indexOf(site) + 1;
        f.blocks.addAll(pos, body);
        f.blocks.add(pos + body.size(), rest);
    }
}
