package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * If-conversion: a short conditional arm is executed unconditionally and its
 * effect selected, which removes a branch (expensive when the condition is
 * data dependent, as in a sort's compare-and-swap) and merges blocks.
 *
 *   A: br c, X, J      X: ...; br J      (triangle; or a diamond A -> X, Y -> J)
 *
 * X must be safe to run when c is false:
 * - arithmetic that cannot trap (no division by a variable);
 * - loads and stores only at addresses that A itself already accessed, so
 *   they are known to be valid; such an address is computed outside the arm
 *   (or both arms of a diamond end with a store to one address, see pairedStores).
 * A store "*p = v" becomes "*p = select(c, v, *p)": when the arm would not
 * have run, memory keeps its value. A phi in J becomes a select in A.
 * An arm may also load an array element that A did not access (at most
 * MAX_GUARDED such loads per conversion); the load is guarded like a load
 * of a flattened condition block (see below), so it stays inside its object.
 *
 * Short-circuit chains (a && b, a || b) are flattened the same way:
 *
 *   A: br c0, B, S      B: ...; br c1, X, S      (either branch polarity)
 *
 * B (reached only from A) runs at the end of A, which then branches once:
 * to X when A would have gone to B and B to X, otherwise to S. This pays
 * off for data-dependent conditions, which mispredict; a chain that ends a
 * loop iteration (X or S dominates A) is left alone. B may load
 * from an array element that A did not access, as "a[j]" in "j >= 0 &&
 * a[j] > x": such a load reads its address only if the address lies inside
 * the array's object (global or alloca), else the object's first word (for
 * a one-level array of power-of-two length N: a[j & (N-1)]). An
 * address the original program loads is inside its object, so it reads the
 * same value; on the other paths the value is not used.
 */
public final class IfConvert {
    private static final int MAX_ARM = 16;
    private static final int MAX_CHAIN = 8;
    private static final int MAX_GUARDED = 4;

    private IfConvert() {}

    public static boolean run(Function f) {
        boolean changed = false;
        boolean progress = true;
        while (progress) {
            progress = false;
            for (BasicBlock a : new ArrayList<>(f.blocks)) {
                if (f.blocks.contains(a) && (convert(f, a) || flatten(f, a))) {
                    progress = true;
                    changed = true;
                }
            }
        }
        return changed;
    }

    private static boolean isArm(BasicBlock x, BasicBlock a, Map<BasicBlock, List<BasicBlock>> preds) {
        if (x == a || preds.get(x).size() != 1 || preds.get(x).get(0) != a) return false;
        Instruction t = x.terminator();
        return t != null && t.op == Op.BR && x.phis().isEmpty() && x.insts.size() - 1 <= MAX_ARM;
    }

    private static boolean convert(Function f, BasicBlock a) {
        Instruction term = a.terminator();
        if (term == null || term.op != Op.CONDBR) return false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        BasicBlock t = term.targets.get(0);
        BasicBlock e = term.targets.get(1);
        if (t == e) return false;
        BasicBlock armTrue = null;
        BasicBlock armFalse = null;
        BasicBlock join;
        if (isArm(t, a, preds) && t.successors().get(0) == e) {
            armTrue = t;
            join = e;
        } else if (isArm(e, a, preds) && e.successors().get(0) == t) {
            armFalse = e;
            join = t;
        } else if (isArm(t, a, preds) && isArm(e, a, preds) && t.successors().get(0) == e.successors().get(0)) {
            armTrue = t;
            armFalse = e;
            join = t.successors().get(0);
        } else {
            return false;
        }
        if (join == a) return false;

        Set<Value> accessed = accessed(a);
        List<Instruction> pair = armTrue != null && armFalse != null ? pairedStores(armTrue, armFalse) : List.of();
        if (!safe(armTrue, accessed, pair) || !safe(armFalse, accessed, pair)) return false;
        if (guarded(armTrue, accessed) + guarded(armFalse, accessed) > MAX_GUARDED) return false;

        Value c = term.op(0);
        hoist(a, term, armTrue, c, true, accessed, pair);
        hoist(a, term, armFalse, c, false, accessed, pair);
        if (!pair.isEmpty()) {
            Instruction v = insert(a, term, Instruction.select(c, pair.get(0).op(0), pair.get(1).op(0)));
            insert(a, term, Instruction.store(v, pair.get(0).op(1)));
            for (Instruction s : pair) s.dropOperands();
        }
        for (Instruction phi : join.phis()) {
            Value whenTrue = phi.incoming(armTrue != null ? armTrue : a);
            Value whenFalse = phi.incoming(armFalse != null ? armFalse : a);
            Value merged = Simplify.same(whenTrue, whenFalse)
                    ? whenTrue : insert(a, term, Instruction.select(c, whenTrue, whenFalse));
            if (armTrue != null) phi.removeIncoming(armTrue);
            if (armFalse != null) phi.removeIncoming(armFalse);
            phi.removeIncoming(a);
            phi.addIncoming(merged, a);
        }
        term.erase();
        a.append(Instruction.br(join));
        for (BasicBlock arm : new BasicBlock[] {armTrue, armFalse}) {
            if (arm == null) continue;
            arm.terminator().erase();
            f.blocks.remove(arm);
        }
        return true;
    }

    private static Set<Value> accessed(BasicBlock a) {
        Set<Value> accessed = new HashSet<>();
        for (Instruction i : a.insts) {
            if (i.op == Op.LOAD) accessed.add(i.op(0));
            if (i.op == Op.STORE) accessed.add(i.op(1));
        }
        return accessed;
    }

    /** Merges a condition block B into its only predecessor A (see the class comment). */
    private static boolean flatten(Function f, BasicBlock a) {
        Instruction term = a.terminator();
        if (term == null || term.op != Op.CONDBR || term.targets.get(0) == term.targets.get(1)) return false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (int side = 0; side < 2; side++) {
            BasicBlock b = term.targets.get(side);
            BasicBlock s = term.targets.get(1 - side);
            if (b == a || preds.get(b).size() != 1 || !b.phis().isEmpty() || b.insts.size() - 1 > MAX_CHAIN) continue;
            Instruction bt = b.terminator();
            if (bt == null || bt.op != Op.CONDBR) continue;
            int toS = bt.targets.indexOf(s);
            if (toS < 0) continue;
            BasicBlock x = bt.targets.get(1 - toS);
            if (x == s || x == b) continue;
            // A loop test (an edge back to a block dominating A) is predicted well,
            // so merging it would only add work to every iteration.
            DomTree dom = new DomTree(f);
            if (dom.dominates(x, a) || dom.dominates(s, a)) continue;
            Set<Value> accessed = accessed(a);
            if (!speculatable(b, accessed)) continue;

            Value c0 = term.op(0);
            Value c1 = bt.op(0);
            for (Instruction i : new ArrayList<>(b.insts)) {
                if (i == bt) continue;
                b.insts.remove(i);
                a.insertBefore(term, i);
                if (i.op == Op.LOAD && !accessed.contains(i.op(0)) && !Alias.isObject(i.op(0))) {
                    i.setOperand(0, guard(i.op(0), a, i));
                }
            }
            // A goes to B when c0 is (side == 0); B goes to X when c1 is (toS == 1).
            boolean notC0 = side == 1;
            boolean notC1 = toS == 0;
            Instruction cond;
            if (notC0 && notC1) {
                cond = insert(a, term, Instruction.binary(Op.OR, c0, c1));
            } else {
                Value p0 = notC0 ? insert(a, term, Instruction.binary(Op.XOR, c0, Const.i1(true))) : c0;
                Value p1 = notC1 ? insert(a, term, Instruction.binary(Op.XOR, c1, Const.i1(true))) : c1;
                cond = insert(a, term, Instruction.binary(Op.AND, p0, p1));
            }
            for (Instruction phi : s.phis()) {
                Value fromA = phi.incoming(a);
                Value fromB = phi.incoming(b);
                Value merged = Simplify.same(fromA, fromB) ? fromA : insert(a, term,
                        side == 0 ? Instruction.select(c0, fromB, fromA) : Instruction.select(c0, fromA, fromB));
                phi.removeIncoming(a);
                phi.removeIncoming(b);
                phi.addIncoming(merged, a);
            }
            x.replacePhiIncomingBlock(b, a);
            term.erase();
            bt.erase();
            f.blocks.remove(b);
            a.append(notC0 && notC1 ? Instruction.condbr(cond, s, x) : Instruction.condbr(cond, x, s));
            return true;
        }
        return false;
    }

    /** B's instructions may run whenever A runs: no stores, calls or trapping division; loads guardable. */
    private static boolean speculatable(BasicBlock b, Set<Value> accessed) {
        for (Instruction i : b.insts) {
            if (i.isTerminator()) continue;
            switch (i.op) {
                case LOAD -> {
                    Value p = i.op(0);
                    if (!accessed.contains(p) && !Alias.isObject(p) && arrayLevels(p) == null) return false;
                }
                case SDIV, SREM -> {
                    if (!(i.op(1) instanceof Const d) || d.value == 0 || d.value == -1) return false;
                }
                default -> {
                    if (!i.isPureValue() || i.op == Op.CALL) return false;
                }
            }
        }
        return true;
    }

    /**
     * For an address p = gep ... over a global or alloca: the GEPs that index
     * the object as nested arrays, from the root down ("[N1 x [N2 x T]]" with
     * indices i1, i2). Any further level (a struct field, a word of a struct)
     * must have a constant index in range. Null if p has another shape.
     */
    private static List<Instruction> arrayLevels(Value p) {
        List<Instruction> path = Alias.path(p);
        Value root = Alias.root(p);
        if (path == null || !Alias.isObject(root)) return null;
        String type = root instanceof Global g ? g.typeText : ((Instruction) root).typeText;
        List<Instruction> levels = new ArrayList<>();
        for (Instruction gep : path) {
            Value index = gep.op(2);
            if (type != null && gep.typeText.equals(type) && type.startsWith("[")) {
                if (index.ty != Ty.I32) return null;
                levels.add(gep);
                type = element(type);
                continue;
            }
            type = null;
            if (!(index instanceof Const k) || k.value < 0) return null;
            if (gep.typeText.startsWith("[") && k.value >= length(gep.typeText)) return null;
        }
        return levels;
    }

    /**
     * select(flat <u N1*N2*..., p, root), where flat = (i1*N2 + i2)*N3 + ... is
     * the element number of p in the object: p itself exactly when p lies
     * inside the object. Inserted before the load 'before' in block a.
     */
    private static Value guard(Value p, BasicBlock a, Instruction before) {
        List<Instruction> levels = arrayLevels(p);
        if (levels.size() == 1 && levels.get(0) == p && p instanceof Instruction gep && gep.numOps() == 3) {
            long n = length(gep.typeText);
            if (Long.bitCount(n) == 1) {
                // A power-of-two length: a[i & (N-1)] is inside the object for every i
                // and is a[i] when i is in range; one and instead of compare and select.
                Value masked = insert(a, before, Instruction.binary(Op.AND, gep.op(2), Const.i32(n - 1)));
                return insert(a, before, Instruction.gep(gep.typeText, gep.op(0), List.of(gep.op(1), masked)));
            }
        }
        Value flat = null;
        long total = 1;
        for (Instruction gep : levels) {
            long n = length(gep.typeText);
            Value index = gep.op(2);
            if (levels.size() > 1) {
                index = insert(a, before, Instruction.cast(Op.SEXT, index, Ty.I64));
                if (flat != null) {
                    Value scaled = insert(a, before, Instruction.binary(Op.MUL, flat, Const.of(Ty.I64, n)));
                    index = insert(a, before, Instruction.binary(Op.ADD, scaled, index));
                }
            }
            flat = index;
            total *= n;
        }
        if (flat == null) return p;
        Instruction inside = insert(a, before, Instruction.icmp("ult", flat, Const.of(flat.ty, total)));
        return insert(a, before, Instruction.select(inside, p, Alias.root(p)));
    }

    /** N of the array type text "[N x T]". */
    private static long length(String arrayType) {
        return Long.parseLong(arrayType.substring(1, arrayType.indexOf(" x ")));
    }

    /** T of the array type text "[N x T]". */
    private static String element(String arrayType) {
        return arrayType.substring(arrayType.indexOf(" x ") + 3, arrayType.length() - 1);
    }

    /**
     * The two stores of a diamond whose arms each end their memory accesses
     * with one store to the same address (tmp[k] = a[i] / tmp[k] = a[j] in a
     * merge). One of them runs whichever way A branches, so the address is
     * valid, and they become one store of select(c, vTrue, vFalse) in A.
     * Empty if the arms have another shape.
     */
    private static List<Instruction> pairedStores(BasicBlock x, BasicBlock y) {
        Instruction sx = lastStore(x);
        Instruction sy = lastStore(y);
        if (sx == null || sy == null || sx.op(0).ty != Ty.I32 || sy.op(0).ty != Ty.I32) return List.of();
        return SinkStores.sameAddress(sx.op(1), sy.op(1), 0) ? List.of(sx, sy) : List.of();
    }

    /** The only store of the arm, if no load follows it; else null. */
    private static Instruction lastStore(BasicBlock arm) {
        Instruction store = null;
        for (Instruction i : arm.insts) {
            if ((i.op == Op.STORE || i.op == Op.LOAD) && store != null) return null;
            if (i.op == Op.STORE) store = i;
        }
        return store;
    }

    private static boolean safe(BasicBlock arm, Set<Value> accessed, List<Instruction> pair) {
        if (arm == null) return true;
        Set<Instruction> inArm = new HashSet<>(arm.insts);
        for (Instruction i : arm.insts) {
            if (i.isTerminator()) continue;
            switch (i.op) {
                case LOAD -> {
                    Value p = i.op(0);
                    if (!accessed.contains(p) && !Alias.isObject(p) && arrayLevels(p) == null) return false;
                }
                case STORE -> {
                    if (pair.contains(i)) continue;
                    if (!accessed.contains(i.op(1)) || inArm.contains(i.op(1)) || i.op(0).ty != Ty.I32) return false;
                }
                case SDIV, SREM -> {
                    if (!(i.op(1) instanceof Const d) || d.value == 0 || d.value == -1) return false;
                }
                default -> {
                    if (!i.isPureValue() || i.op == Op.CALL) return false;
                }
            }
        }
        return true;
    }

    private static Instruction insert(BasicBlock a, Instruction before, Instruction i) {
        a.insertBefore(before, i);
        return i;
    }

    /** Loads of the arm that need a guard: A did not access their address, and it is not a whole object. */
    private static int guarded(BasicBlock arm, Set<Value> accessed) {
        int n = 0;
        if (arm == null) return n;
        for (Instruction i : arm.insts) {
            if (i.op == Op.LOAD && !accessed.contains(i.op(0)) && !Alias.isObject(i.op(0))) n++;
        }
        return n;
    }

    private static void hoist(BasicBlock a, Instruction term, BasicBlock arm, Value c, boolean onTrue,
                              Set<Value> accessed, List<Instruction> pair) {
        if (arm == null) return;
        for (Instruction i : new ArrayList<>(arm.insts)) {
            if (i.isTerminator()) continue;
            arm.insts.remove(i);
            if (pair.contains(i)) continue;
            if (i.op == Op.STORE) {
                Value p = i.op(1);
                Instruction old = insert(a, term, Instruction.load(Ty.I32, p));
                Instruction chosen = onTrue
                        ? Instruction.select(c, i.op(0), old) : Instruction.select(c, old, i.op(0));
                insert(a, term, chosen);
                i.setOperand(0, chosen);
            }
            a.insertBefore(term, i);
            if (i.op == Op.LOAD && !accessed.contains(i.op(0)) && !Alias.isObject(i.op(0))) {
                i.setOperand(0, guard(i.op(0), a, i));
            }
        }
    }
}
