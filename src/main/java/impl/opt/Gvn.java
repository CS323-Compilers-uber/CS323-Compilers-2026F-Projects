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
 * position is replaced by it. The table is scoped: entries made in a block are
 * visible only in the blocks it dominates.
 *
 * Loads: within a block, a load from an address that was loaded from or stored
 * to before, with no possibly-aliasing store or call in between, reuses that
 * value. The known contents flow into a child of the dominator tree only when
 * the child's single predecessor is its parent, so no other path can have
 * changed memory.
 */
public final class Gvn {

    private final DomTree dom;
    private final Map<List<Object>, Instruction> table = new HashMap<>();

    private Gvn(Function f) {
        dom = new DomTree(f);
    }

    public static void run(Function f) {
        new Gvn(f).walk();
    }

    private static Object operandKey(Value v) {
        if (v instanceof Const c) return c.ty + ":" + c.value;
        return v;
    }

    static List<Object> key(Instruction i) {
        List<Object> k = new ArrayList<>();
        java.util.Collections.addAll(
            k,
            i.op,
            i.ty,
            i.pred,
            i.typeText,
            i.callee
        );
        for (Value v : i.operands()) k.add(operandKey(v));
        return k;
    }

    private void walk() {
        // An exit frame undoes just the entries added in this block.
        record Frame(
            BasicBlock block,
            Map<Value, Value> memory,
            List<List<Object>> undo
        ) {}
        Deque<Frame> stack = new ArrayDeque<>();
        stack.push(new Frame(dom.function.entry(), new HashMap<>(), null));
        while (!stack.isEmpty()) {
            Frame frame = stack.pop();
            if (frame.undo() != null) {
                for (List<Object> k : frame.undo()) table.remove(k);
                continue;
            }
            BasicBlock b = frame.block();
            List<List<Object>> added = new ArrayList<>();
            visit(b, frame.memory(), added);
            stack.push(new Frame(b, frame.memory(), added));
            for (BasicBlock c : dom.children(b)) {
                List<BasicBlock> ps = dom.preds.get(c);
                boolean single = ps.size() == 1 && ps.get(0) == b;
                stack.push(
                    new Frame(
                        c,
                        single
                            ? new HashMap<>(frame.memory())
                            : new HashMap<>(),
                        null
                    )
                );
            }
        }
    }

    private void visit(
        BasicBlock b,
        Map<Value, Value> memory,
        List<List<Object>> added
    ) {
        // Keep store addresses local to call-containing blocks to limit spills.
        boolean calls = b.insts.stream().anyMatch(u -> u.op == Op.CALL);
        Instruction lastStore = null;
        for (Instruction i : new ArrayList<>(b.insts)) {
            if (i.isPureValue()) {
                List<Object> k = key(i);
                if (
                    calls &&
                    i.op == Op.GEP &&
                    i.users.stream().anyMatch(u -> u.op == Op.STORE)
                ) k.add(b);
                Instruction existing = table.get(k);
                if (existing != null) {
                    i.replaceAllUsesWith(existing);
                    i.erase();
                } else {
                    table.put(k, i);
                    added.add(k);
                }
            } else if (i.op == Op.LOAD) {
                Value known = memory.get(i.op(0));
                if (known != null && known.ty == i.ty) {
                    i.replaceAllUsesWith(known);
                    i.erase();
                } else {
                    if (
                        lastStore != null &&
                        Alias.mayAlias(lastStore.op(1), i.op(0))
                    ) lastStore = null;
                    memory.put(i.op(0), i);
                }
            } else if (i.op == Op.STORE) {
                // A real read that may overlap, or any call, ends this opportunity.
                if (
                    lastStore != null &&
                    lastStore.op(1) == i.op(1) &&
                    lastStore.op(0).ty == i.op(0).ty
                ) {
                    lastStore.erase();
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
