package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * Sinks a store that every predecessor of a block makes to the same address
 * (run before IfConvert).
 *
 *   P1: ...; store v1, p; br J    ...    Pk: ...; store vk, p; br J
 * becomes
 *   J:  v = phi [v1, P1], ..., [vk, Pk]; store v, p; ...
 *
 * The addresses must be equal: one value, or getelementptr chains with the
 * same types and operands, each computed in its own predecessor (as
 * "x[j] = a" and "x[j] = b" in the two arms of an if). Nothing runs between
 * a store at the end of Pi and the start of J, so memory is the same. The
 * arms then no longer write memory, and IfConvert can turn
 *   if (c) x[j] = a; else x[j] = b;
 * into x[j] = select(c, a, b), whether or not the condition block itself
 * accesses x[j].
 *
 * Everything the address uses must be defined in a block that strictly
 * dominates J (a phi of J would denote the value of the next visit of J).
 */
public final class SinkStores {
    private static final int MAX_CHAIN = 8;

    private SinkStores() {}

    public static boolean run(Function f) {
        boolean changed = false;
        DomTree dom = new DomTree(f);
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock j : new ArrayList<>(f.blocks)) {
            if (j == f.entry() || !dom.isReachable(j)) continue;
            List<BasicBlock> ps = preds.get(j);
            if (ps.size() < 2 || ps.contains(j) || ps.size() != ps.stream().distinct().count()) continue;
            List<Instruction> stores = new ArrayList<>();
            for (BasicBlock p : ps) {
                Instruction s = finalStore(p, j);
                if (s == null || !sameAddress(stores.isEmpty() ? s.op(1) : stores.get(0).op(1), s.op(1), 0)) break;
                stores.add(s);
            }
            if (stores.size() != ps.size()) continue;
            if (!available(stores.get(0).op(1), j, dom, 0)) continue;
            sink(j, ps, stores, dom);
            changed = true;
        }
        if (changed) Dce.run(f);
        return changed;
    }

    /** The i32 store just before p's jump to j, or null. */
    private static Instruction finalStore(BasicBlock p, BasicBlock j) {
        Instruction t = p.terminator();
        if (t == null || t.op != Op.BR || t.targets.get(0) != j || p.insts.size() < 2) return null;
        Instruction s = p.insts.get(p.insts.size() - 2);
        return s.op == Op.STORE && s.op(0).ty == Ty.I32 ? s : null;
    }

    /** Equal addresses: the same value, or equal getelementptr chains. */
    private static boolean sameAddress(Value a, Value b, int depth) {
        if (Simplify.same(a, b)) return true;
        if (depth > MAX_CHAIN || !(a instanceof Instruction x) || !(b instanceof Instruction y)) return false;
        if (x.op != Op.GEP || y.op != Op.GEP || !x.typeText.equals(y.typeText) || x.numOps() != y.numOps()) {
            return false;
        }
        if (!sameAddress(x.op(0), y.op(0), depth + 1)) return false;
        for (int k = 1; k < x.numOps(); k++) {
            if (!Simplify.same(x.op(k), y.op(k))) return false;
        }
        return true;
    }

    /** The address can be computed at the start of j: GEPs may be copied, everything else must dominate j. */
    private static boolean available(Value v, BasicBlock j, DomTree dom, int depth) {
        if (!(v instanceof Instruction i)) return true;
        if (i.block != j && dom.dominates(i.block, j)) return true;
        if (i.op != Op.GEP || depth > MAX_CHAIN) return false;
        for (Value o : i.operands()) {
            if (!available(o, j, dom, depth + 1)) return false;
        }
        return true;
    }

    private static void sink(BasicBlock j, List<BasicBlock> ps, List<Instruction> stores, DomTree dom) {
        int at = j.firstNonPhi();
        Value value = stores.get(0).op(0);
        boolean uniform = true;
        for (Instruction s : stores) uniform &= Simplify.same(s.op(0), value);
        if (!uniform) {
            Instruction phi = Instruction.phi(Ty.I32);
            for (int k = 0; k < ps.size(); k++) phi.addIncoming(stores.get(k).op(0), ps.get(k));
            j.insert(at++, phi);
            value = phi;
        }
        List<Instruction> copies = new ArrayList<>();
        Value address = materialize(stores.get(0).op(1), j, dom, copies, new HashMap<>());
        for (Instruction c : copies) j.insert(at++, c);
        j.insert(at, Instruction.store(value, address));
        for (Instruction s : stores) s.erase();
    }

    /** v itself if it dominates j, else a copy of its GEP chain (appended to copies in order). */
    private static Value materialize(Value v, BasicBlock j, DomTree dom, List<Instruction> copies,
                                     Map<Value, Value> done) {
        if (!(v instanceof Instruction i) || i.block != j && dom.dominates(i.block, j)) return v;
        Value known = done.get(v);
        if (known != null) return known;
        Instruction c = i.copy();
        for (int k = 0; k < c.numOps(); k++) c.setOperand(k, materialize(i.op(k), j, dom, copies, done));
        copies.add(c);
        done.put(v, c);
        return c;
    }
}
