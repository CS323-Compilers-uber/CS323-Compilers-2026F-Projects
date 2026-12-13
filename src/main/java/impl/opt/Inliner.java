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
        for (Function f : module.functions) {
            for (int round = 0; round < 2; round++) unrollRecursion(f);
            guardBaseCase(f);
        }
        module.functions.removeIf(g -> !g.name.equals("main0") && !isCalled(module, g));
    }

    /**
     * Recursion unrolling: each self-call of a small recursive function is
     * replaced by a snapshot of the body. Two rounds cover up to four
     * levels. Limit both the body size and the number of copies, since
     * branching recursion can grow exponentially.
     */
    private static void unrollRecursion(Function f) {
        if (f.name.equals("main0") || f.instructionCount() > RECURSIVE_SMALL) return;
        List<Instruction> sites = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            for (Instruction i : b.insts) {
                if (i.op == Op.CALL && i.callee == f) sites.add(i);
            }
        }
        if (sites.isEmpty() || sites.size() > 4) return;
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
        for (Instruction site : sites) inline(f, site, snapshot);
    }

    // A recursive base case of the form "if (a < c) return b" can be
    // checked at the call site. Only arguments and constants are available
    // there. The entry and return must contain no other work or effects.
    private static void guardBaseCase(Function f) {
        BasicBlock entry = f.entry();
        if (f.name.equals("main0") || f.retTy != Ty.I32) return;
        if (entry.insts.size() != 2 || entry.terminator().op != Op.CONDBR) return;
        Instruction cmp = entry.insts.get(0);
        if (cmp.op != Op.ICMP || entry.terminator().op(0) != cmp) return;
        BasicBlock base = entry.successors().get(0);
        if (base.insts.size() != 1 || base.terminator().op != Op.RET) return;
        Value result = base.terminator().op(0);
        if (result instanceof Instruction) return;
        for (BasicBlock b : new ArrayList<>(f.blocks)) {
            for (Instruction call : new ArrayList<>(b.insts)) {
                if (call.op != Op.CALL || call.callee != f) continue;
                BasicBlock site = call.block;
                BasicBlock rest = splitAfter(f, call);
                BasicBlock recur = f.newBlock("recur");
                site.insts.remove(call);
                Instruction test = Instruction.icmp(cmp.pred, actual(call, cmp.op(0)), actual(call, cmp.op(1)));
                site.append(test);
                site.append(Instruction.condbr(test, rest, recur));
                recur.append(call);
                recur.append(Instruction.br(rest));
                Instruction phi = Instruction.phi(Ty.I32);
                call.replaceAllUsesWith(phi);
                phi.addIncoming(actual(call, result), site);
                phi.addIncoming(call, recur);
                rest.insert(0, phi);
                f.blocks.addAll(f.blocks.indexOf(site) + 1, List.of(recur, rest));
            }
        }
    }

    private static Value actual(Instruction call, Value v) {
        int index = call.callee.params.indexOf(v);
        return index < 0 ? v : call.op(index);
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

    private static BasicBlock splitAfter(Function caller, Instruction call) {
        BasicBlock site = call.block;
        BasicBlock rest = caller.newBlock(site.name + ".cont");
        int at = site.insts.indexOf(call);
        List<Instruction> tail = new ArrayList<>(site.insts.subList(at + 1, site.insts.size()));
        site.insts.subList(at + 1, site.insts.size()).clear();
        for (Instruction i : tail) rest.append(i);
        for (BasicBlock s : rest.successors()) s.replacePhiIncomingBlock(site, rest);

        return rest;
    }

    /** Replaces call by a copy of the callee or its snapshot. */
    private static void inline(Function caller, Instruction call, Function callee) {
        BasicBlock site = call.block;
        BasicBlock rest = splitAfter(caller, call);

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
