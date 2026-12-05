package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Out-of-SSA for clang -O0 (run last): int phis that can share one stack
 * slot are replaced by that slot.
 *
 * clang -O0 keeps every value that crosses a block boundary in a stack slot
 * anyway, but a phi costs more than a variable in memory: a copy (load and
 * store) on every incoming edge, also where the value passes through
 * unchanged, and one more spill of the phi itself when it is used beyond its
 * block. A counter updated in a rarely taken branch thus costs several
 * memory operations per iteration; in a slot it costs nothing on the other
 * paths.
 *
 * A web is a set of phis connected through incoming values. It gets one slot
 * s if no two members are live at the same time: for each incoming edge
 * (v, p) of a member, the members live at the end of p are none (then
 * "store v, s" is placed at the end of p) or only v itself, a member (s holds
 * it already). Each block also gets at most one store per web. Then s always
 * holds the one live member, so every use of a member may load s.
 */
public final class DemotePhis {
    private DemotePhis() {}

    public static boolean run(Function f) {
        List<Instruction> phis = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            for (Instruction i : b.phis()) {
                if (i.ty == Ty.I32) phis.add(i);
            }
        }
        if (phis.isEmpty()) return false;
        Map<Instruction, Instruction> parent = new HashMap<>();
        for (Instruction p : phis) parent.put(p, p);
        for (Instruction p : phis) {
            for (Value v : p.operands()) {
                if (v instanceof Instruction q && parent.containsKey(q)) union(parent, p, q);
            }
        }
        Map<Instruction, List<Instruction>> webs = new LinkedHashMap<>();
        for (Instruction p : phis) webs.computeIfAbsent(find(parent, p), k -> new ArrayList<>()).add(p);
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        boolean changed = false;
        for (List<Instruction> web : webs.values()) {
            Map<BasicBlock, Value> stores = plan(web, preds);
            if (stores == null) continue;
            demote(f, web, stores);
            changed = true;
        }
        if (changed) bypassEmptyBlocks(f);
        return changed;
    }

    /** The store to place at the end of each block, or null if the web's members interfere. */
    private static Map<BasicBlock, Value> plan(List<Instruction> web, Map<BasicBlock, List<BasicBlock>> preds) {
        Set<Instruction> members = new HashSet<>(web);
        Set<BasicBlock> homes = new HashSet<>();
        Map<Instruction, Set<BasicBlock>> liveOut = new HashMap<>();
        for (Instruction p : web) {
            if (!homes.add(p.block)) return null;
            liveOut.put(p, liveOut(p, preds));
        }
        Map<BasicBlock, Value> stores = new LinkedHashMap<>();
        for (Instruction p : web) {
            for (int k = 0; k < p.numOps(); k++) {
                Value v = p.op(k);
                BasicBlock from = p.targets.get(k);
                for (Instruction q : web) {
                    if (q != v && liveOut.get(q).contains(from)) return null;
                }
                if (members.contains(v)) continue;
                Value previous = stores.putIfAbsent(from, v);
                if (previous != null && !Simplify.same(previous, v)) return null;
            }
        }
        return stores;
    }

    /** Blocks at whose end the phi is live (SSA liveness; a phi use counts at the end of its edge's source). */
    private static Set<BasicBlock> liveOut(Instruction phi, Map<BasicBlock, List<BasicBlock>> preds) {
        BasicBlock home = phi.block;
        Set<BasicBlock> in = new HashSet<>();
        Set<BasicBlock> out = new HashSet<>();
        Deque<BasicBlock> work = new ArrayDeque<>();
        for (Instruction u : new LinkedHashSet<>(phi.users)) {
            if (u.op == Op.PHI) {
                for (int k = 0; k < u.numOps(); k++) {
                    if (u.op(k) == phi && out.add(u.targets.get(k)) && u.targets.get(k) != home) work.push(u.targets.get(k));
                }
            } else if (u.block != home && in.add(u.block)) {
                for (BasicBlock q : preds.get(u.block)) {
                    if (out.add(q) && q != home) work.push(q);
                }
            }
        }
        while (!work.isEmpty()) {
            BasicBlock b = work.pop();
            if (!in.add(b)) continue;
            for (BasicBlock q : preds.get(b)) {
                if (out.add(q) && q != home) work.push(q);
            }
        }
        return out;
    }

    private static void demote(Function f, List<Instruction> web, Map<BasicBlock, Value> stores) {
        Instruction slot = Instruction.alloca("i32");
        f.entry().insert(0, slot);
        for (Map.Entry<BasicBlock, Value> e : stores.entrySet()) {
            BasicBlock b = e.getKey();
            b.insertBefore(b.terminator(), Instruction.store(e.getValue(), slot));
        }
        Set<Instruction> members = new HashSet<>(web);
        for (Instruction p : web) {
            Map<BasicBlock, List<Instruction>> uses = new LinkedHashMap<>();
            for (Instruction u : new LinkedHashSet<>(p.users)) {
                if (!members.contains(u)) uses.computeIfAbsent(u.block, k -> new ArrayList<>()).add(u);
            }
            for (Map.Entry<BasicBlock, List<Instruction>> e : uses.entrySet()) {
                BasicBlock b = e.getKey();
                Instruction first = null;
                for (Instruction u : e.getValue()) {
                    if (first == null || b.insts.indexOf(u) < b.insts.indexOf(first)) first = u;
                }
                Instruction load = Instruction.load(Ty.I32, slot);
                b.insertBefore(first, load);
                for (Instruction u : e.getValue()) u.replaceOperand(p, load);
            }
        }
        for (Instruction p : web) p.erase();
    }

    /** Removes blocks left holding only a jump, where the target has no phis. */
    private static void bypassEmptyBlocks(Function f) {
        for (BasicBlock e : new ArrayList<>(f.blocks)) {
            if (e == f.entry() || e.insts.size() != 1 || e.terminator().op != Op.BR) continue;
            BasicBlock target = e.terminator().targets.get(0);
            if (target == e || !target.phis().isEmpty()) continue;
            for (BasicBlock b : f.blocks) {
                Instruction t = b.terminator();
                if (t == null) continue;
                for (int k = 0; k < t.targets.size(); k++) {
                    if (t.targets.get(k) == e) t.targets.set(k, target);
                }
            }
            f.blocks.remove(e);
        }
        Cfg.foldBranches(f);
    }

    private static Instruction find(Map<Instruction, Instruction> parent, Instruction x) {
        while (parent.get(x) != x) {
            parent.put(x, parent.get(parent.get(x)));
            x = parent.get(x);
        }
        return x;
    }

    private static void union(Map<Instruction, Instruction> parent, Instruction a, Instruction b) {
        parent.put(find(parent, a), find(parent, b));
    }
}
