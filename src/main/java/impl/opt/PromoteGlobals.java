package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Scalar promotion of int globals in loops. A global such as a counter or
 * a running sum, read and written on every iteration, otherwise costs a
 * store and a reload per iteration on the loop's critical path.
 *
 * Legal when the loop calls no SPL function (which might access the global)
 * and touches the global only by plain loads and stores of its address; an
 * int global cannot be reached through an array or struct pointer. Then the
 * global's value is loaded once before the loop into a local slot, the loop
 * works on the slot, and the slot is written back on every edge that leaves
 * the loop. Mem2Reg then turns the slot into SSA values.
 */
public final class PromoteGlobals {
    private PromoteGlobals() {}

    public static boolean run(Function f) {
        DomTree dom = new DomTree(f);
        Map<BasicBlock, Set<BasicBlock>> loops = new LinkedHashMap<>();
        for (BasicBlock b : dom.rpo) {
            for (BasicBlock h : b.successors()) {
                if (!dom.dominates(h, b)) continue;
                Set<BasicBlock> body = loops.computeIfAbsent(h, k -> new LinkedHashSet<>(List.of(h)));
                Deque<BasicBlock> work = new ArrayDeque<>();
                if (body.add(b)) work.push(b);
                while (!work.isEmpty()) {
                    for (BasicBlock p : dom.preds.get(work.pop())) {
                        if (dom.isReachable(p) && body.add(p)) work.push(p);
                    }
                }
            }
        }
        // Outermost loops first: a global promoted there is promoted in its inner loops too.
        List<BasicBlock> headers = new ArrayList<>(loops.keySet());
        headers.sort(Comparator.comparingInt((BasicBlock h) -> loops.get(h).size()).reversed());
        Set<Global> done = new HashSet<>();
        boolean changed = false;
        for (BasicBlock h : headers) {
            Set<BasicBlock> body = loops.get(h);
            Map<Global, List<Instruction>> uses = candidates(body);
            uses.keySet().removeAll(done);
            if (uses.isEmpty()) continue;
            BasicBlock ph = preheader(f, h, body);
            if (ph == null) continue;
            List<BasicBlock[]> exits = new ArrayList<>();
            for (BasicBlock b : f.blocks) {
                if (!body.contains(b)) continue;
                for (BasicBlock s : b.successors()) {
                    if (!body.contains(s)) exits.add(new BasicBlock[] {b, s});
                }
            }
            List<BasicBlock> exitBlocks = new ArrayList<>();
            for (BasicBlock[] edge : exits) exitBlocks.add(split(f, edge[0], edge[1]));
            for (Map.Entry<Global, List<Instruction>> entry : uses.entrySet()) {
                Global g = entry.getKey();
                Instruction slot = Instruction.alloca("i32");
                f.entry().insert(0, slot);
                Instruction initial = Instruction.load(Ty.I32, g);
                ph.insert(ph.insts.size() - 1, initial);
                ph.insert(ph.insts.size() - 1, Instruction.store(initial, slot));
                for (Instruction access : entry.getValue()) {
                    access.setOperand(access.op == Op.LOAD ? 0 : 1, slot);
                }
                for (BasicBlock e : exitBlocks) {
                    Instruction value = Instruction.load(Ty.I32, slot);
                    e.insert(0, value);
                    e.insert(1, Instruction.store(value, g));
                }
                done.add(g);
            }
            changed = true;
        }
        if (changed) Mem2Reg.run(f);
        return changed;
    }

    /** int globals accessed in the loop only by plain loads/stores; empty if the loop calls SPL code. */
    private static Map<Global, List<Instruction>> candidates(Set<BasicBlock> body) {
        Map<Global, List<Instruction>> uses = new LinkedHashMap<>();
        Set<Global> rejected = new HashSet<>();
        for (BasicBlock b : body) {
            for (Instruction i : b.insts) {
                if (i.op == Op.CALL && !i.callee.external) return new LinkedHashMap<>();
                for (int k = 0; k < i.numOps(); k++) {
                    if (!(i.op(k) instanceof Global g)) continue;
                    boolean plain = g.typeText.equals("i32")
                            && (i.op == Op.LOAD && k == 0 || i.op == Op.STORE && k == 1);
                    if (plain) {
                        uses.computeIfAbsent(g, x -> new ArrayList<>()).add(i);
                    } else {
                        rejected.add(g);
                    }
                }
            }
        }
        uses.keySet().removeAll(rejected);
        // Worth it only if the loop writes the global (a read-only one is hoisted by Licm).
        uses.values().removeIf(list -> list.stream().noneMatch(i -> i.op == Op.STORE));
        return uses;
    }

    private static BasicBlock preheader(Function f, BasicBlock header, Set<BasicBlock> body) {
        List<BasicBlock> outside = new ArrayList<>();
        for (BasicBlock p : f.predecessors().get(header)) {
            if (!body.contains(p)) outside.add(p);
        }
        if (outside.size() != 1) return null;
        BasicBlock p = outside.get(0);
        if (p.successors().size() == 1) return p;
        return split(f, p, header);
    }

    /** A new block on the edge from -> to. */
    private static BasicBlock split(Function f, BasicBlock from, BasicBlock to) {
        BasicBlock e = f.newBlock(from.name + ".to." + to.name);
        e.append(Instruction.br(to));
        f.blocks.add(f.blocks.indexOf(to), e);
        List<BasicBlock> targets = from.terminator().targets;
        for (int k = 0; k < targets.size(); k++) {
            if (targets.get(k) == to) targets.set(k, e);
        }
        to.replacePhiIncomingBlock(from, e);
        return e;
    }
}
