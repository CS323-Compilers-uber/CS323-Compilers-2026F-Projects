package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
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
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Promotes int locals from memory to SSA values (Cytron et al.).
 *
 * An alloca of i32 whose address is only loaded from and stored to (never
 * passed on) is promotable. Phis are placed at the iterated dominance
 * frontier of the blocks that store to it; a walk over the dominator tree
 * then replaces every load by the value of the nearest preceding store and
 * fills in the phi operands. The value before any store is 0, which is what
 * SPL's zero-initialization would give anyway (and every load in a valid SPL
 * program follows the declaration's own store).
 *
 * Requires: no unreachable blocks.
 */
public final class Mem2Reg {
    private final Function function;
    private final DomTree dom;
    private final Map<Instruction, Instruction> phiAlloca = new HashMap<>();
    private final Set<Instruction> promoted;

    private Mem2Reg(Function function, List<Instruction> allocas) {
        this.function = function;
        this.dom = new DomTree(function);
        this.promoted = new HashSet<>(allocas);
    }

    public static boolean run(Function f) {
        List<Instruction> allocas = f.entry().insts.stream()
                .filter(i -> i.op == Op.ALLOCA && isPromotable(i)).toList();
        if (allocas.isEmpty()) return false;
        new Mem2Reg(f, allocas).promote(allocas);
        return true;
    }

    static boolean isPromotable(Instruction alloca) {
        if (!alloca.typeText.equals("i32")) return false;
        for (Instruction user : alloca.users) {
            if (user.op == Op.LOAD) continue;
            if (user.op == Op.STORE && user.op(1) == alloca && user.op(0) != alloca) continue;
            return false;
        }
        return true;
    }

    private void promote(List<Instruction> allocas) {
        Map<BasicBlock, Set<BasicBlock>> df = dom.frontiers();
        for (Instruction alloca : allocas) {
            Set<BasicBlock> defs = new HashSet<>();
            for (Instruction user : alloca.users) {
                if (user.op == Op.STORE) defs.add(user.block);
            }
            Set<BasicBlock> hasPhi = new HashSet<>();
            Deque<BasicBlock> work = new ArrayDeque<>(defs);
            while (!work.isEmpty()) {
                BasicBlock b = work.pop();
                for (BasicBlock d : df.get(b)) {
                    if (!hasPhi.add(d)) continue;
                    Instruction phi = Instruction.phi(Ty.I32);
                    d.insert(0, phi);
                    phiAlloca.put(phi, alloca);
                    if (!defs.contains(d)) work.push(d);
                }
            }
        }
        Map<Instruction, Value> initial = new HashMap<>();
        for (Instruction alloca : allocas) initial.put(alloca, Const.i32(0));
        rename(initial);
        for (Instruction alloca : allocas) alloca.erase();
    }

    /** Walks the dominator tree with an explicit stack; each block sees the values live at its idom's end. */
    private void rename(Map<Instruction, Value> initial) {
        Deque<BasicBlock> blocks = new ArrayDeque<>();
        Deque<Map<Instruction, Value>> states = new ArrayDeque<>();
        blocks.push(function.entry());
        states.push(initial);
        while (!blocks.isEmpty()) {
            BasicBlock b = blocks.pop();
            Map<Instruction, Value> current = new HashMap<>(states.pop());
            for (Instruction i : new ArrayList<>(b.insts)) {
                if (i.op == Op.PHI && phiAlloca.containsKey(i)) {
                    current.put(phiAlloca.get(i), i);
                } else if (i.op == Op.LOAD && promoted.contains(i.op(0))) {
                    i.replaceAllUsesWith(current.get((Instruction) i.op(0)));
                    i.erase();
                } else if (i.op == Op.STORE && promoted.contains(i.op(1))) {
                    current.put((Instruction) i.op(1), i.op(0));
                    i.erase();
                }
            }
            for (BasicBlock s : b.successors()) {
                for (Instruction phi : s.phis()) {
                    Instruction alloca = phiAlloca.get(phi);
                    if (alloca != null) phi.addIncoming(current.get(alloca), b);
                }
            }
            for (BasicBlock c : dom.children(b)) {
                blocks.push(c);
                states.push(current);
            }
        }
    }

    /** At -O0, lower a single phi to avoid edge copies without adding many slots.
     * Each incoming edge overwrites the slot before its next read.
     * Outside self-loops, skip joins where every store would be speculative. */
    static void lowerPhis(Function f) {
        // With only forward edges the private slot cannot be overwritten before a later use.
        Set<BasicBlock> seen = new HashSet<>();
        boolean forward = true;
        for (BasicBlock b : f.blocks) {
            seen.add(b);
            if (b.successors().stream().anyMatch(seen::contains)) forward = false;
        }
        var preds = f.predecessors();
        for (BasicBlock b : f.blocks) {
            // With two phis, only spill an accumulator used directly in
            // single-entry successors. Each read then precedes the next store.
            boolean delayed = b.firstNonPhi() == 2;
            if (!delayed && b.firstNonPhi() != 1) continue;
            Instruction p = b.insts.get(delayed ? 1 : 0);
            if (delayed && (p.targets.contains(b) || p.users.size() != 2
                    || p.users.stream().anyMatch(u -> u.op.isTerminator() || u.op == Op.PHI
                            || !b.successors().contains(u.block) || preds.get(u.block).size() != 1))) continue;
            if (!p.targets.contains(b) && p.targets.stream().allMatch(t -> t.terminator().op == Op.CONDBR)) continue;
            if (p.ty != Ty.I32 && p.ty != Ty.PTR) continue;
            Instruction slot = Instruction.alloca(p.ty.text);
            f.entry().insert(0, slot);
            if (delayed || (forward && p.users.size() == 1 && p.users.get(0).op != Op.PHI)) {
                for (Instruction user : new HashSet<>(p.users)) {
                    Instruction read = Instruction.load(p.ty, slot);
                    user.block.insertBefore(user, read);
                    user.replaceOperand(p, read);
                }
            } else {
                Instruction load = Instruction.load(p.ty, slot);
                b.insert(b.firstNonPhi(), load);
                p.replaceAllUsesWith(load);
            }
            // Both successors receive the same value from each predecessor.
            // Read it from the loop's slot on exit instead of making a second edge copy.
            if (p.targets.contains(b) && p.numOps() == 2) {
                for (BasicBlock out : b.successors()) {
                    if (out == b || out.firstNonPhi() != 1) continue;
                    Instruction q = out.insts.get(0);
                    if (q.ty != p.ty || q.numOps() != 2 || q.users.size() != 1
                            || !q.targets.containsAll(p.targets)
                            || p.targets.stream().anyMatch(t -> !Simplify.same(p.incoming(t), q.incoming(t)))) continue;
                    Instruction last = Instruction.load(q.ty, slot);
                    out.insert(1, last);
                    q.replaceAllUsesWith(last);
                    q.erase();
                }
            }
            for (int k = 0; k < p.numOps(); k++) {
                BasicBlock pred = p.targets.get(k);
                pred.insertBefore(pred.terminator(), Instruction.store(p.op(k), slot));
            }
            p.erase();
        }
    }
}
