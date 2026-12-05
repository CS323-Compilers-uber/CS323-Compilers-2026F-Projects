package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.EnumSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Rematerialization of addresses (run late, for clang -O0).
 *
 * Under -O0 a value used in another block is computed into a register,
 * spilled at its definition and reloaded at the use, while an address used
 * only in its own block is folded into the addressing mode of the load or
 * store. GVN shares an address such as &a[i] between the test in a loop
 * body and the stores in a rarely taken branch, which makes the hot block
 * pay for computing and spilling a pointer it otherwise folds for free.
 *
 * For each getelementptr used in another block, the address computation
 * (with the cheap integer arithmetic of its index, from the same block) is
 * cloned into that block before its first use there. Uses in blocks of a
 * deeper loop are left alone, so addresses hoisted by Licm stay hoisted.
 */
public final class Remat {
    private static final int MAX_LEVEL = 4;
    private static final Set<Op> CHEAP = EnumSet.of(Op.GEP, Op.ADD, Op.SUB, Op.MUL, Op.SHL, Op.ASHR,
            Op.LSHR, Op.AND, Op.OR, Op.XOR, Op.SEXT, Op.ZEXT, Op.TRUNC);

    private Remat() {}

    public static boolean run(Function f) {
        Map<BasicBlock, Integer> depth = loopDepth(f);
        boolean changed = false;
        for (BasicBlock b : new ArrayList<>(f.blocks)) {
            for (Instruction gep : new ArrayList<>(b.insts)) {
                if (gep.op != Op.GEP || gep.block != b) continue;
                Map<BasicBlock, List<Instruction>> foreign = new LinkedHashMap<>();
                for (Instruction u : new LinkedHashSet<>(gep.users)) {
                    if (u.op == Op.PHI || u.block == null || u.block == b) continue;
                    if (depth.getOrDefault(u.block, 0) > depth.getOrDefault(b, 0)) continue;
                    foreign.computeIfAbsent(u.block, k -> new ArrayList<>()).add(u);
                }
                for (Map.Entry<BasicBlock, List<Instruction>> e : foreign.entrySet()) {
                    BasicBlock target = e.getKey();
                    Instruction first = null;
                    for (Instruction u : e.getValue()) {
                        if (first == null || target.insts.indexOf(u) < target.insts.indexOf(first)) first = u;
                    }
                    Value clone = cloneInto(gep, b, target, first, new HashMap<>(), 0);
                    for (Instruction u : e.getValue()) u.replaceOperand(gep, clone);
                    changed = true;
                }
            }
        }
        if (changed) Dce.run(f);
        return changed;
    }

    /** Copies v, and its cheap operands defined in block home, into target before 'before'. */
    private static Value cloneInto(Value v, BasicBlock home, BasicBlock target, Instruction before,
            Map<Value, Value> memo, int level) {
        if (!(v instanceof Instruction x) || x.block != home || !CHEAP.contains(x.op) || level > MAX_LEVEL) return v;
        Value done = memo.get(v);
        if (done != null) return done;
        Instruction c = x.copy();
        for (int k = 0; k < c.numOps(); k++) {
            c.setOperand(k, cloneInto(x.op(k), home, target, before, memo, level + 1));
        }
        target.insertBefore(before, c);
        memo.put(v, c);
        return c;
    }

    /** Number of natural loops containing each block. */
    static Map<BasicBlock, Integer> loopDepth(Function f) {
        DomTree dom = new DomTree(f);
        Map<BasicBlock, Set<BasicBlock>> loops = new HashMap<>();
        for (BasicBlock b : dom.rpo) {
            for (BasicBlock h : b.successors()) {
                if (!dom.dominates(h, b)) continue;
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
        Map<BasicBlock, Integer> depth = new HashMap<>();
        for (Set<BasicBlock> body : loops.values()) {
            for (BasicBlock b : body) depth.merge(b, 1, Integer::sum);
        }
        return depth;
    }
}
