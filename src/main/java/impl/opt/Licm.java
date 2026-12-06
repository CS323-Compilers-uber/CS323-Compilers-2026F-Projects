package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Loop-invariant code motion. A natural loop is the set of blocks that reach
 * a back edge (latch -> header, header dominating latch) without passing the
 * header. An instruction whose operands are all defined outside the loop is
 * computed once in the preheader instead of on every iteration.
 *
 * Moved: arithmetic (division only by a constant other than 0 and -1, which
 * cannot trap), address computations, __spl_pow, and loads that run on every
 * iteration from memory the loop never writes (no possibly-aliasing store, no
 * call to an SPL function). Not moved: compares and other one-instruction
 * operations, which under clang -O0 would only turn into a spill and a reload,
 * and addresses with constant indices only (a field of a local struct), which
 * clang -O0 folds into the load or store in their own block at no cost; moved
 * out, each would be a pointer spilled and reloaded at every access.
 * Inner loops are processed first, so a value can move out several levels.
 */
public final class Licm {
    private final Function function;
    private final Map<BasicBlock, Set<BasicBlock>> loops = new LinkedHashMap<>();

    private Licm(Function f) {
        function = f;
    }

    public static boolean run(Function f) {
        return new Licm(f).hoistAll();
    }

    private boolean hoistAll() {
        DomTree dom = new DomTree(function);
        Map<BasicBlock, List<BasicBlock>> latches = new LinkedHashMap<>();
        for (BasicBlock b : dom.rpo) {
            for (BasicBlock h : b.successors()) {
                if (!dom.dominates(h, b)) continue;
                latches.computeIfAbsent(h, k -> new ArrayList<>()).add(b);
                Set<BasicBlock> body = loops.computeIfAbsent(h, k -> new HashSet<>(List.of(h)));
                Deque<BasicBlock> work = new ArrayDeque<>();
                if (body.add(b)) work.push(b);
                while (!work.isEmpty()) {
                    for (BasicBlock p : dom.preds.get(work.pop())) {
                        if (dom.isReachable(p) && body.add(p)) work.push(p);
                    }
                }
            }
        }
        List<BasicBlock> headers = new ArrayList<>(loops.keySet());
        headers.sort(Comparator.comparingInt(h -> loops.get(h).size()));
        boolean changed = false;
        for (BasicBlock h : headers) {
            changed |= hoist(h, loops.get(h), latches.get(h), dom);
        }
        return changed;
    }

    private BasicBlock preheader(BasicBlock header, Set<BasicBlock> body) {
        List<BasicBlock> outside = new ArrayList<>();
        for (BasicBlock p : function.predecessors().get(header)) {
            if (!body.contains(p)) outside.add(p);
        }
        if (outside.size() != 1) return null;
        BasicBlock p = outside.get(0);
        if (p.successors().size() == 1) return p;
        BasicBlock ph = function.newBlock(header.name + ".ph");
        ph.append(Instruction.br(header));
        // The new block lies on the edge p -> header: it belongs to every
        // enclosing loop that contains p.
        for (Set<BasicBlock> other : loops.values()) {
            if (other != body && other.contains(p)) other.add(ph);
        }
        function.blocks.add(function.blocks.indexOf(header), ph);
        List<BasicBlock> targets = p.terminator().targets;
        for (int k = 0; k < targets.size(); k++) {
            if (targets.get(k) == header) targets.set(k, ph);
        }
        header.replacePhiIncomingBlock(p, ph);
        return ph;
    }

    private boolean hoist(BasicBlock header, Set<BasicBlock> body, List<BasicBlock> latches, DomTree dom) {
        List<Instruction> candidates = new ArrayList<>();
        List<Value> stored = new ArrayList<>();
        boolean callsSpl = false;
        for (BasicBlock b : function.blocks) {
            if (!body.contains(b)) continue;
            for (Instruction i : b.insts) {
                if (i.op == Op.STORE) stored.add(i.op(1));
                if (i.op == Op.CALL && i.callee.name.startsWith("llvm.mem")) stored.add(i.op(0));
                if (i.op == Op.CALL && !i.callee.external) callsSpl = true;
                if (worthMoving(i)) candidates.add(i);
            }
        }
        if (candidates.isEmpty()) return false;
        BasicBlock ph = null;
        boolean changed = false;
        boolean progress = true;
        while (progress) {
            progress = false;
            for (Instruction i : candidates) {
                if (i.block == null || !body.contains(i.block)) continue;
                if (!invariantOperands(i, body)) continue;
                if (i.op == Op.LOAD && !safeLoad(i, stored, callsSpl, latches, dom)) continue;
                if (ph == null) {
                    ph = preheader(header, body);
                    if (ph == null) return changed;
                }
                i.block.insts.remove(i);
                ph.insert(ph.insts.size() - 1, i);
                progress = true;
                changed = true;
            }
        }
        return changed;
    }

    private static boolean worthMoving(Instruction i) {
        return switch (i.op) {
            case ADD, SUB, MUL, SHL, ASHR, LSHR, AND, OR, XOR, SEXT, LOAD -> true;
            case GEP -> !constantIndices(i);
            case SDIV, SREM -> i.op(1) instanceof Const c && c.value != 0 && c.value != -1;
            case CALL -> i.callee.pure;
            default -> false;
        };
    }

    private static boolean constantIndices(Instruction gep) {
        for (int k = 1; k < gep.numOps(); k++) {
            if (!(gep.op(k) instanceof Const)) return false;
        }
        return true;
    }

    private static boolean invariantOperands(Instruction i, Set<BasicBlock> body) {
        for (Value v : i.operands()) {
            if (v instanceof Instruction d && body.contains(d.block)) return false;
        }
        return true;
    }

    private static boolean safeLoad(Instruction load, List<Value> stored, boolean callsSpl,
                                    List<BasicBlock> latches, DomTree dom) {
        if (callsSpl || !dom.isReachable(load.block)) return false;
        for (BasicBlock latch : latches) {
            if (!dom.dominates(load.block, latch)) return false;
        }
        for (Value address : stored) {
            if (Alias.mayAlias(address, load.op(0))) return false;
        }
        return true;
    }
}
