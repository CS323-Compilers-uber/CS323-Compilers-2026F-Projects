package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * Global value numbering over the dominator tree, plus redundant load
 * elimination.
 *
 * Pure instructions (arithmetic, compares, casts, address computations) are
 * keyed by opcode and operands; an instruction equal to one in a dominating
 * position is replaced by it. The table is scoped: entries made in a block
 * are visible only in the blocks it dominates.
 *
 * Loads: within a block, a load from an address that was loaded from or
 * stored to before, with no possibly-aliasing store or call in between,
 * reuses that value. The known contents flow into a child of the dominator
 * tree only when the child's single predecessor is its parent, so no other
 * path can have changed memory. Within a block the last store can also
 * be removed if a full overwrite comes before any possible observation.
 */
public final class Gvn {
    private final Function function;
    private final DomTree dom;
    private final Map<List<Object>, Instruction> table = new HashMap<>();
    private boolean changed;

    private Gvn(Function f) {
        function = f;
        dom = new DomTree(f);
    }

    public static boolean run(Function f) {
        Gvn g = new Gvn(f);
        g.walk();
        return g.changed;
    }

    private static Object operandKey(Value v) {
        if (v instanceof Const c) return c.ty + ":" + c.value;
        return v;
    }

    private static List<Object> key(Instruction i) {
        List<Object> k = new ArrayList<>();
        k.add(i.op);
        k.add(i.ty);
        k.add(i.pred);
        k.add(i.typeText);
        k.add(i.callee);
        List<Object> ops = new ArrayList<>();
        for (Value v : i.operands()) ops.add(operandKey(v));
        if (i.op.isCommutative() && ops.size() == 2) {
            int h0 = System.identityHashCode(ops.get(0)) ^ ops.get(0).hashCode();
            int h1 = System.identityHashCode(ops.get(1)) ^ ops.get(1).hashCode();
            if (h0 > h1) ops.add(ops.remove(0));
        }
        k.addAll(ops);
        return k;
    }

    private void walk() {
        Deque<BasicBlock> blocks = new ArrayDeque<>();
        Deque<Map<Value, Value>> inherited = new ArrayDeque<>();
        Deque<List<List<Object>>> undo = new ArrayDeque<>();
        Deque<Boolean> exiting = new ArrayDeque<>();
        blocks.push(function.entry());
        inherited.push(new HashMap<>());
        exiting.push(false);
        undo.push(List.of());
        while (!blocks.isEmpty()) {
            BasicBlock b = blocks.pop();
            Map<Value, Value> memory = inherited.pop();
            List<List<Object>> added = undo.pop();
            if (exiting.pop()) {
                for (List<Object> k : added) table.remove(k);
                continue;
            }
            List<List<Object>> mine = new ArrayList<>();
            visit(b, memory, mine);
            blocks.push(b);
            inherited.push(memory);
            undo.push(mine);
            exiting.push(true);
            for (BasicBlock c : dom.children(b)) {
                List<BasicBlock> ps = dom.preds.get(c);
                boolean single = ps.size() == 1 && ps.get(0) == b;
                blocks.push(c);
                inherited.push(single ? new HashMap<>(memory) : new HashMap<>());
                undo.push(List.of());
                exiting.push(false);
            }
        }
    }

    private void visit(BasicBlock b, Map<Value, Value> memory, List<List<Object>> added) {
        Instruction lastStore = null;
        for (Instruction i : new ArrayList<>(b.insts)) {
            if (i.isPureValue()) {
                List<Object> k = key(i);
                Instruction existing = table.get(k);
                // With a dominating division on the same SSA operands,
                // x % d = x - (x / d) * d. Constants are handled later.
                if (existing == null && i.op == Op.SREM && !(i.op(1) instanceof Const)) {
                    List<Object> division = new ArrayList<>(k);
                    division.set(0, Op.SDIV);
                    Instruction q = table.get(division);
                    if (q != null) {
                        Instruction product = Instruction.binary(Op.MUL, q, i.op(1));
                        existing = Instruction.binary(Op.SUB, i.op(0), product);
                        b.insertBefore(i, product);
                        b.insertBefore(i, existing);
                        table.put(k, existing);
                        added.add(k);
                    }
                }
                if (existing != null) {
                    i.replaceAllUsesWith(existing);
                    i.erase();
                    changed = true;
                } else {
                    table.put(k, i);
                    added.add(k);
                }
            } else if (i.op == Op.LOAD) {
                Value known = memory.get(i.op(0));
                if (known != null && known.ty == i.ty) {
                    i.replaceAllUsesWith(known);
                    i.erase();
                    changed = true;
                } else {
                    if (lastStore != null && Alias.mayAlias(lastStore.op(1), i.op(0))) lastStore = null;
                    memory.put(i.op(0), i);
                }
            } else if (i.op == Op.STORE) {
                // A forwarded read uses the SSA value directly. An actual
                // read of this location or a call would have cleared lastStore.
                if (lastStore != null && lastStore.op(1) == i.op(1) && lastStore.op(0).ty == i.op(0).ty) {
                    lastStore.erase();
                    changed = true;
                }
                lastStore = i;
                clobber(memory, i.op(1));
                memory.put(i.op(1), i.op(0));
            } else if (i.op == Op.CALL) {
                lastStore = null;
                String name = i.callee.name;
                if (name.startsWith("llvm.mem")) {
                    clobber(memory, i.op(0));
                } else if (!i.callee.external) {
                    memory.clear();
                }
                // read, write and __spl_pow do not touch SPL memory.
            }
        }
    }

    private static void clobber(Map<Value, Value> memory, Value address) {
        memory.keySet().removeIf(q -> Alias.mayAlias(address, q));
    }
}
