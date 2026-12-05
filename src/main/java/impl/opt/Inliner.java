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

/**
 * Replaces calls to small non-recursive functions by a copy of the callee's
 * body. Under clang -O0 a call costs a frame setup, argument spills and
 * reloads; inlining removes that and lets the caller's passes see through
 * the call (constants, common subexpressions, loop-invariant code).
 *
 * SPL only calls functions defined earlier (or itself), so source order is a
 * bottom-up order: when f is processed, its callees are already final.
 *
 * At a call site the block is split after the call; the cloned body is
 * placed in between, its parameters replaced by the arguments, each
 * "ret v" by a jump to the continuation, where a phi collects the result.
 * The callee's allocas (struct/array locals, already zeroed at their
 * declarations) move to the caller's entry block.
 */
public final class Inliner {
    private static final int SMALL = 60;
    private static final int SINGLE_CALLER = 400;
    private static final int CALLER_LIMIT = 4000;
    private static final int RECURSIVE_SMALL = 120;
    private static final int RECURSIVE_LEVELS = 8;

    private Inliner() {}

    public static void run(Module module) {
        Map<Function, Integer> callSites = new HashMap<>();
        for (Function f : module.functions) {
            for (BasicBlock b : f.blocks) {
                for (Instruction i : b.insts) {
                    if (i.op == Op.CALL && !i.callee.external) callSites.merge(i.callee, 1, Integer::sum);
                }
            }
        }
        for (Function f : module.functions) {
            boolean changed = true;
            while (changed) {
                changed = false;
                for (BasicBlock b : new ArrayList<>(f.blocks)) {
                    for (Instruction i : new ArrayList<>(b.insts)) {
                        if (i.block != b || i.op != Op.CALL || !worthInlining(f, i.callee, callSites)) continue;
                        inline(f, i, i.callee);
                        changed = true;
                        break;
                    }
                    if (changed) break;
                }
            }
        }
        for (Function f : module.functions) unrollRecursion(f);
        module.functions.removeIf(g -> !g.name.equals("main0") && !isCalled(module, g));
    }

    /**
     * Recursion unrolling: each self-call of a small recursive function is
     * replaced once by a copy of the original body (whose own self-calls stay
     * calls). The recursion then advances two levels per call, which halves
     * the number of calls, each a full frame setup under clang -O0.
     *
     * A function left with one self-call (a tail-recursion loop around a
     * single call, as fib after TailRecursion) grows linearly, so it is
     * unrolled again while it stays small, up to RECURSIVE_LEVELS levels per
     * call (GCC's max-inline-recursive-depth is 8 by default).
     */
    private static void unrollRecursion(Function f) {
        unrollRecursionOnce(f);
        for (int levels = 2; levels < RECURSIVE_LEVELS && selfCalls(f) == 1; levels *= 2) {
            if (!unrollRecursionOnce(f)) break;
        }
    }

    private static int selfCalls(Function f) {
        int n = 0;
        for (BasicBlock b : f.blocks) {
            for (Instruction i : b.insts) {
                if (i.op == Op.CALL && i.callee == f) n++;
            }
        }
        return n;
    }

    private static boolean unrollRecursionOnce(Function f) {
        if (f.name.equals("main0") || !isRecursive(f) || f.instructionCount() > RECURSIVE_SMALL) return false;
        // Snapshot of the body: a wrapper that calls f, with that call inlined.
        Function snapshot = new Function(f.name, f.retTy, false);
        List<Value> args = new ArrayList<>();
        for (var p : f.params) args.add(snapshot.addParam(p.ty, p.name));
        BasicBlock entry = new BasicBlock("entry");
        entry.parent = snapshot;
        snapshot.blocks.add(entry);
        Instruction wrapped = Instruction.call(f, args);
        entry.append(wrapped);
        entry.append(Instruction.ret(f.retTy == Ty.VOID ? null : wrapped));
        inline(snapshot, wrapped, f);
        List<Instruction> sites = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            for (Instruction i : b.insts) {
                if (i.op == Op.CALL && i.callee == f) sites.add(i);
            }
        }
        for (Instruction site : sites) inline(f, site, snapshot);
        return true;
    }

    private static boolean isCalled(Module module, Function g) {
        for (Function f : module.functions) {
            for (BasicBlock b : f.blocks) {
                for (Instruction i : b.insts) {
                    if (i.op == Op.CALL && i.callee == g) return true;
                }
            }
        }
        return false;
    }

    private static boolean worthInlining(Function caller, Function callee, Map<Function, Integer> callSites) {
        if (callee.external || callee == caller || callee.name.equals("main0")) return false;
        if (isRecursive(callee)) return false;
        int size = callee.instructionCount();
        if (caller.instructionCount() + size > CALLER_LIMIT) return false;
        return size <= SMALL || callSites.getOrDefault(callee, 0) == 1 && size <= SINGLE_CALLER;
    }

    private static boolean isRecursive(Function g) {
        for (BasicBlock b : g.blocks) {
            for (Instruction i : b.insts) {
                if (i.op == Op.CALL && i.callee == g) return true;
            }
        }
        return false;
    }

    /** Replaces call by a copy of source's body (source is the callee or a snapshot of it). */
    private static void inline(Function caller, Instruction call, Function callee) {
        BasicBlock site = call.block;

        // Split the block after the call.
        BasicBlock rest = caller.newBlock(site.name + ".cont");
        int at = site.insts.indexOf(call);
        List<Instruction> tail = new ArrayList<>(site.insts.subList(at + 1, site.insts.size()));
        site.insts.subList(at + 1, site.insts.size()).clear();
        for (Instruction i : tail) rest.append(i);
        for (BasicBlock s : rest.successors()) s.replacePhiIncomingBlock(site, rest);

        // Clone the callee.
        Map<Value, Value> values = new HashMap<>();
        Map<BasicBlock, BasicBlock> blocks = new HashMap<>();
        for (int k = 0; k < callee.params.size(); k++) values.put(callee.params.get(k), call.op(k));
        List<BasicBlock> clones = new ArrayList<>();
        for (BasicBlock b : callee.blocks) {
            BasicBlock c = caller.newBlock(callee.name + "." + b.name);
            blocks.put(b, c);
            clones.add(c);
        }
        List<Instruction> created = new ArrayList<>();
        List<Instruction> allocas = new ArrayList<>();
        List<Value> results = new ArrayList<>();
        List<BasicBlock> resultBlocks = new ArrayList<>();
        for (BasicBlock b : callee.blocks) {
            BasicBlock c = blocks.get(b);
            for (Instruction i : b.insts) {
                Instruction copy = i.copy();
                values.put(i, copy);
                created.add(copy);
                if (i.op == Op.ALLOCA) {
                    allocas.add(copy);
                } else {
                    c.append(copy);
                }
            }
        }
        for (Instruction copy : created) {
            for (int k = 0; k < copy.numOps(); k++) {
                Value mapped = values.get(copy.op(k));
                if (mapped != null) copy.setOperand(k, mapped);
            }
            for (int k = 0; k < copy.targets.size(); k++) copy.targets.set(k, blocks.get(copy.targets.get(k)));
        }
        for (BasicBlock c : clones) {
            Instruction term = c.terminator();
            if (term.op != Op.RET) continue;
            if (term.numOps() > 0) {
                results.add(term.op(0));
                resultBlocks.add(c);
            }
            term.erase();
            c.append(Instruction.br(rest));
        }
        BasicBlock entry = caller.entry();
        for (int k = allocas.size() - 1; k >= 0; k--) entry.insert(0, allocas.get(k));

        if (call.ty != Ty.VOID && !call.users.isEmpty()) {
            if (results.size() == 1) {
                call.replaceAllUsesWith(results.get(0));
            } else {
                Instruction phi = Instruction.phi(call.ty);
                rest.insert(0, phi);
                for (int k = 0; k < results.size(); k++) phi.addIncoming(results.get(k), resultBlocks.get(k));
                call.replaceAllUsesWith(phi);
            }
        }
        call.erase();
        site.append(Instruction.br(clones.get(0)));

        int position = caller.blocks.indexOf(site) + 1;
        caller.blocks.addAll(position, clones);
        caller.blocks.add(position + clones.size(), rest);
    }
}
