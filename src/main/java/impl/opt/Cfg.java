package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Control-flow cleanup. Under clang -O0 every value live across a block
 * boundary is spilled to the stack and reloaded, so fewer, larger blocks are
 * directly cheaper:
 * - a branch on a constant becomes a jump; a branch whose two targets are
 *   the same block becomes a jump;
 * - unreachable blocks are deleted;
 * - a block with a single predecessor that jumps to it is merged into it;
 * - an empty block that only jumps on is bypassed.
 */
public final class Cfg {
    private Cfg() {}

    public static boolean simplify(Function f) {
        boolean any = false;
        boolean changed = true;
        while (changed) {
            changed = foldBranches(f);
            changed |= threadBranches(f);
            changed |= removeUnreachable(f);
            changed |= mergeBlocks(f);
            changed |= bypassEmptyBlocks(f);
            any |= changed;
        }
        return any;
    }

    /** Replaces the terminator of b by a jump to target; phis of dropped successors lose b's entry. */
    static void jumpTo(BasicBlock b, BasicBlock target) {
        Instruction term = b.terminator();
        boolean kept = false;
        for (BasicBlock s : term.targets) {
            if (s == target && !kept) {
                kept = true;
                continue;
            }
            for (Instruction phi : s.phis()) phi.removeIncoming(b);
        }
        term.erase();
        b.append(Instruction.br(target));
    }

    static boolean foldBranches(Function f) {
        boolean changed = false;
        for (BasicBlock b : f.blocks) {
            Instruction term = b.terminator();
            if (term == null || term.op != Op.CONDBR) continue;
            if (term.targets.get(0) == term.targets.get(1)) {
                jumpTo(b, term.targets.get(0));
                changed = true;
            } else if (term.op(0) instanceof Const c) {
                jumpTo(b, term.targets.get(c.value != 0 ? 0 : 1));
                changed = true;
            }
        }
        return changed;
    }

    public static boolean removeUnreachable(Function f) {
        Set<BasicBlock> reachable = new HashSet<>();
        Deque<BasicBlock> work = new ArrayDeque<>();
        reachable.add(f.entry());
        work.push(f.entry());
        while (!work.isEmpty()) {
            for (BasicBlock s : work.pop().successors()) {
                if (reachable.add(s)) work.push(s);
            }
        }
        if (reachable.size() == f.blocks.size()) return false;
        List<BasicBlock> dead = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            if (!reachable.contains(b)) dead.add(b);
        }
        for (BasicBlock b : dead) {
            for (BasicBlock s : b.successors()) {
                if (reachable.contains(s)) {
                    for (Instruction phi : s.phis()) {
                        while (phi.incoming(b) != null) phi.removeIncoming(b);
                    }
                }
            }
        }
        for (BasicBlock b : dead) {
            for (Instruction i : b.insts) i.dropOperands();
        }
        for (BasicBlock b : dead) {
            for (Instruction i : b.insts) {
                // A value of dead code can only be used by dead code.
                i.users.clear();
            }
            b.insts.clear();
        }
        f.blocks.removeAll(dead);
        return true;
    }

    /**
     * Jump threading for the join block of && and ||: a block X holding only
     * "c = phi [..]" and "br c, T, F". A predecessor that brings a constant
     * goes straight to T or F; a predecessor that jumps to X with a value v
     * branches on v itself. X disappears once no predecessor is left, so a
     * chain of && in a condition becomes a chain of direct branches.
     */
    static boolean threadBranches(Function f) {
        boolean changed = false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock x : new ArrayList<>(f.blocks)) {
            if (x == f.entry() || x.insts.size() != 2 || !preds.containsKey(x)) continue;
            Instruction phi = x.insts.get(0);
            Instruction term = x.insts.get(1);
            if (phi.op != Op.PHI || term.op != Op.CONDBR || term.op(0) != phi || phi.users.size() != 1) continue;
            BasicBlock ifTrue = term.targets.get(0);
            BasicBlock ifFalse = term.targets.get(1);
            if (ifTrue == x || ifFalse == x || ifTrue == ifFalse) continue;
            boolean threaded = false;
            for (BasicBlock p : new ArrayList<>(new java.util.LinkedHashSet<>(preds.get(x)))) {
                Instruction pt = p.terminator();
                if (java.util.Collections.frequency(pt.targets, x) != 1) continue;
                impl.ir.Value v = phi.incoming(p);
                if (v instanceof Const c) {
                    BasicBlock target = c.value != 0 ? ifTrue : ifFalse;
                    if (preds.get(target).contains(p)) continue;
                    pt.targets.set(pt.targets.indexOf(x), target);
                    copyPhiEntries(target, x, p);
                } else if (pt.op == Op.BR) {
                    pt.erase();
                    p.append(Instruction.condbr(v, ifTrue, ifFalse));
                    copyPhiEntries(ifTrue, x, p);
                    copyPhiEntries(ifFalse, x, p);
                } else {
                    continue;
                }
                phi.removeIncoming(p);
                threaded = true;
            }
            if (threaded) {
                changed = true;
                preds = f.predecessors();
            }
        }
        return changed;
    }

    /** The new edge p -> target carries the same phi values as the edge x -> target. */
    private static void copyPhiEntries(BasicBlock target, BasicBlock x, BasicBlock p) {
        for (Instruction phi : target.phis()) phi.addIncoming(phi.incoming(x), p);
    }

    static boolean mergeBlocks(Function f) {
        boolean changed = false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock b : new ArrayList<>(f.blocks)) {
            if (b == f.entry()) continue;
            List<BasicBlock> ps = preds.get(b);
            if (ps == null || ps.size() != 1) continue;
            BasicBlock p = ps.get(0);
            if (p == b) continue;
            Instruction term = p.terminator();
            if (term.op != Op.BR) continue;
            for (Instruction phi : b.phis()) {
                phi.replaceAllUsesWith(phi.op(0));
                phi.erase();
            }
            term.erase();
            for (Instruction i : b.insts) p.append(i);
            b.insts.clear();
            for (BasicBlock s : p.successors()) s.replacePhiIncomingBlock(b, p);
            f.blocks.remove(b);
            preds = f.predecessors();
            changed = true;
        }
        return changed;
    }

    static boolean bypassEmptyBlocks(Function f) {
        boolean changed = false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock b : new ArrayList<>(f.blocks)) {
            if (b == f.entry() || b.insts.size() != 1) continue;
            Instruction term = b.terminator();
            if (term == null || term.op != Op.BR) continue;
            BasicBlock target = term.targets.get(0);
            if (target == b) continue;
            List<BasicBlock> ps = preds.get(b);
            if (ps == null || ps.isEmpty()) continue;
            boolean safe = true;
            Set<BasicBlock> distinct = new HashSet<>(ps);
            if (distinct.size() != ps.size()) safe = false;
            if (!target.phis().isEmpty()) {
                List<BasicBlock> targetPreds = preds.get(target);
                for (BasicBlock p : ps) {
                    if (targetPreds.contains(p)) safe = false;
                }
            }
            if (!safe) continue;
            for (Instruction phi : target.phis()) {
                var v = phi.incoming(b);
                for (BasicBlock p : ps) phi.addIncoming(v, p);
                phi.removeIncoming(b);
            }
            for (BasicBlock p : ps) {
                List<BasicBlock> ts = p.terminator().targets;
                for (int k = 0; k < ts.size(); k++) {
                    if (ts.get(k) == b) ts.set(k, target);
                }
            }
            term.erase();
            f.blocks.remove(b);
            preds = f.predecessors();
            changed = true;
        }
        return changed;
    }
}
