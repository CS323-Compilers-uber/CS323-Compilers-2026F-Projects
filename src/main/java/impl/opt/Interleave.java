package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Lane interleaving of an outer counted loop around a pure inner while loop
 * that divides by a variable (unroll-and-jam, Callahan, Cocke and Kennedy
 * 1988, with the inner loop run in lockstep under masks as for divergent
 * loops in whole-function vectorization, Karrenberg and Hack, CGO 2011):
 *
 *   H: j = phi [j0, P], [j + s, M];  r = phi [r0, P], [r + x, M] ...
 *      pure;  br g, L, M  (or br L)
 *   L: phis from H and L;  pure, with sdiv/srem by a variable;  br c, L, M
 *   M: phis from H and L;  pure;  r + x;  j + s;  br test(j + s, n), H, E
 *
 * An iteration of the outer loop depends on the one before only through j
 * and the sums r (wrapping adds, which may be reordered); the rest is pure.
 * The inner loop is a chain of divisions: a 32-bit idiv takes about 12-15
 * cycles, but the divider starts a new one every few cycles. A new loop in
 * front of H therefore runs the iterations j, j + s, ..., j + (K-1)s at once:
 * H and M once per lane, and L in lockstep until all lanes have left it. A
 * lane's state freezes in the step in which it leaves (and stays as it was
 * if it never enters), and its divisions then divide by 1, so it cannot
 * trap; its activity is updated with selects, never with and/or, so that no
 * poison of a finished lane reaches a branch. M then reads L's phis from the
 * frozen state; a value computed in L that M reads gets a phi of its own, set
 * in the step in which the lane leaves. A lane that never entered L takes
 * what M gets from H.
 *
 * The new loop runs only while the iteration after the K lanes, j + Ks, would
 * run too (the latch test evaluated in i64 on j + Ks; the test must bound j
 * from above, so all iterations before it run as well, without overflow).
 * Then the original loop always runs the last iterations, so every value
 * used after the loop still comes from it, and the exits are unchanged.
 */
public final class Interleave {
    private static final int LANES = 4;
    private static final int MAX_SIZE = 48;

    private final Function f;
    private final BasicBlock h, l, m, p;
    private final boolean guarded;
    private final Instruction iv, next, test;
    private final long step;
    private final Value bound;
    private final boolean continueOnTrue;
    private final List<Instruction> sums = new ArrayList<>();
    private final List<Instruction> adds = new ArrayList<>();
    private final List<Value> terms = new ArrayList<>();

    private Interleave(Function f, BasicBlock h, BasicBlock l, BasicBlock m, BasicBlock p, boolean guarded,
            Instruction iv, Instruction next, Instruction test, long step, Value bound, boolean continueOnTrue) {
        this.f = f;
        this.h = h;
        this.l = l;
        this.m = m;
        this.p = p;
        this.guarded = guarded;
        this.iv = iv;
        this.next = next;
        this.test = test;
        this.step = step;
        this.bound = bound;
        this.continueOnTrue = continueOnTrue;
    }

    public static boolean run(Function f) {
        boolean changed = false;
        for (BasicBlock h : new ArrayList<>(f.blocks)) {
            Interleave il = match(f, h);
            if (il != null) {
                il.apply();
                changed = true;
            }
        }
        return changed;
    }

    // ------------------------------------------------------------ matching

    private static Interleave match(Function f, BasicBlock h) {
        Instruction term = h.terminator();
        if (term == null) return null;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        BasicBlock l, m;
        boolean guarded;
        if (term.op == Op.BR) {
            l = term.targets.get(0);
            m = exitOf(l);
            guarded = false;
        } else if (term.op == Op.CONDBR) {
            BasicBlock a = term.targets.get(0), b = term.targets.get(1);
            if (exitOf(a) == b) {
                l = a;
                m = b;
            } else if (exitOf(b) == a) {
                l = b;
                m = a;
            } else {
                return null;
            }
            guarded = true;
        } else {
            return null;
        }
        if (m == null || l == h || m == h || l == m) return null;
        if (!sameSet(preds.get(l), List.of(h, l))) return null;
        if (!sameSet(preds.get(m), guarded ? List.of(h, l) : List.of(l))) return null;
        List<BasicBlock> hp = preds.get(h);
        if (hp.size() != 2 || !hp.contains(m)) return null;
        BasicBlock p = hp.get(0) == m ? hp.get(1) : hp.get(0);
        if (p == h || p == l || p == m) return null;
        Instruction mt = m.terminator();
        if (mt == null || mt.op != Op.CONDBR || !mt.targets.contains(h)) return null;
        BasicBlock e = mt.targets.get(0) == h ? mt.targets.get(1) : mt.targets.get(0);
        if (e == h || e == l || e == m) return null;
        Set<BasicBlock> region = Set.of(h, l, m);

        // Every instruction pure and lane-safe; the inner loop divides by a variable.
        int size = 0;
        boolean divides = false;
        for (BasicBlock b : region) {
            for (Instruction i : b.insts) {
                if (i.op == Op.PHI || i.isTerminator()) continue;
                if (!(i.op.isBinary() || i.op.isCast() || i.op == Op.ICMP || i.op == Op.SELECT)) return null;
                if (b == l && (i.op == Op.SDIV || i.op == Op.SREM) && !(i.op(1) instanceof Const)) divides = true;
                size++;
            }
        }
        if (!divides || size > MAX_SIZE) return null;
        for (Instruction q : l.phis()) {
            if (q.numOps() != 2) return null;
        }

        // The latch test bounds j + s from above; n is defined before the loop.
        if (!(mt.op(0) instanceof Instruction test) || test.op != Op.ICMP || !region.contains(test.block)) return null;
        boolean continueOnTrue = mt.targets.get(0) == h;
        Instruction iv = null, next = null;
        long step = 0;
        Value bound = null;
        for (Instruction q : h.phis()) {
            Value back = q.incoming(m);
            if (q.ty != Ty.I32 || !(back instanceof Instruction add) || add.op != Op.ADD || !region.contains(add.block)) continue;
            Value other = add.op(0) == q ? add.op(1) : add.op(1) == q ? add.op(0) : null;
            if (!(other instanceof Const c) || c.value <= 0 || c.value > 1 << 20) continue;
            String pred = test.op(0) == add ? test.pred : test.op(1) == add ? swap(test.pred) : null;
            Value n = test.op(0) == add ? test.op(1) : test.op(0);
            if (pred == null || n.ty != Ty.I32 || definedIn(n, region)) continue;
            boolean upper = continueOnTrue ? pred.equals("slt") || pred.equals("sle") : pred.equals("sgt") || pred.equals("sge");
            if (!upper) continue;
            iv = q;
            next = add;
            step = c.value;
            bound = n;
            break;
        }
        if (iv == null) return null;
        Interleave il = new Interleave(f, h, l, m, p, guarded, iv, next, test, step, bound, continueOnTrue);

        // The other phis of H: sums r = phi [r0, P], [r + x, M], r used in the loop only by r + x,
        // and r + x used in the loop only by r.
        for (Instruction q : h.phis()) {
            if (q == iv) continue;
            if (!(q.incoming(m) instanceof Instruction add) || add.op != Op.ADD || add.block != m) return null;
            Value x = add.op(0) == q ? add.op(1) : add.op(1) == q ? add.op(0) : null;
            if (x == null || x == q) return null;
            for (Instruction u : q.users) {
                if (u != add && region.contains(u.block)) return null;
            }
            for (Instruction u : add.users) {
                if (u != q && region.contains(u.block)) return null;
            }
            il.sums.add(q);
            il.adds.add(add);
            il.terms.add(x);
        }
        return il;
    }

    /** The other target of a block that ends in "br c, b, X" or "br c, X, b" (a one-block loop), or null. */
    private static BasicBlock exitOf(BasicBlock b) {
        Instruction t = b.terminator();
        if (t == null || t.op != Op.CONDBR) return null;
        if (t.targets.get(0) == b && t.targets.get(1) != b) return t.targets.get(1);
        if (t.targets.get(1) == b && t.targets.get(0) != b) return t.targets.get(0);
        return null;
    }

    private static boolean sameSet(List<BasicBlock> a, List<BasicBlock> b) {
        return a.size() == b.size() && new HashSet<>(a).equals(new HashSet<>(b));
    }

    private static boolean definedIn(Value v, Set<BasicBlock> region) {
        return v instanceof Instruction i && region.contains(i.block);
    }

    private static String swap(String pred) {
        return switch (pred) {
            case "slt" -> "sgt";
            case "sle" -> "sge";
            case "sgt" -> "slt";
            case "sge" -> "sle";
            default -> pred;
        };
    }

    // ------------------------------------------------------------ rewriting

    private void apply() {
        BasicBlock lh = block(h.name + ".il.head"), lb = block(h.name + ".il.body");
        BasicBlock ll = block(h.name + ".il.loop"), le = block(h.name + ".il.end");
        int at = f.blocks.indexOf(h);
        f.blocks.addAll(at, List.of(lh, lb, ll, le));

        // Head: j and the sums; run K lanes if the iteration after them would run too.
        Instruction jj = Instruction.phi(Ty.I32);
        lh.append(jj);
        List<Instruction> rr = new ArrayList<>();
        for (Instruction r : sums) {
            Instruction q = Instruction.phi(r.ty);
            lh.append(q);
            rr.add(q);
        }
        Instruction wide = append(lh, Instruction.cast(Op.SEXT, jj, Ty.I64));
        Instruction after = append(lh, Instruction.binary(Op.ADD, wide, Const.of(Ty.I64, LANES * step)));
        Instruction n64 = append(lh, Instruction.cast(Op.SEXT, bound, Ty.I64));
        boolean nextFirst = test.op(0) == next;
        Instruction go = append(lh, Instruction.icmp(test.pred, nextFirst ? after : n64, nextFirst ? n64 : after));
        lh.append(continueOnTrue ? Instruction.condbr(go, lb, h) : Instruction.condbr(go, h, lb));

        // P enters the head; H is entered from the head with its j and sums.
        Instruction pt = p.terminator();
        for (int k = 0; k < pt.targets.size(); k++) {
            if (pt.targets.get(k) == h) pt.targets.set(k, lh);
        }
        jj.addIncoming(iv.incoming(p), p);
        for (int k = 0; k < sums.size(); k++) rr.get(k).addIncoming(sums.get(k).incoming(p), p);
        iv.removeIncoming(p);
        iv.addIncoming(jj, lh);
        for (int k = 0; k < sums.size(); k++) {
            sums.get(k).removeIncoming(p);
            sums.get(k).addIncoming(rr.get(k), lh);
        }

        // Body: H once per lane.
        List<Map<Value, Value>> maps = new ArrayList<>();
        List<Value> active0 = new ArrayList<>();
        Instruction hterm = h.terminator();
        for (int lane = 0; lane < LANES; lane++) {
            Map<Value, Value> map = new HashMap<>();
            map.put(iv, lane == 0 ? jj : append(lb, Instruction.binary(Op.ADD, jj, Const.i32(lane * step))));
            cloneInto(lb, h, map, Set.of());
            if (guarded) {
                Value g = lookup(map, hterm.op(0));
                active0.add(hterm.targets.get(0) == l ? g : append(lb, not(g)));
            } else {
                active0.add(Const.i1(true));
            }
            maps.add(map);
        }
        lb.append(Instruction.br(ll));

        // Loop: L in lockstep.
        List<Instruction> lphis = l.phis(), mphis = m.phis();
        Instruction lterm = l.terminator();
        // L's values that M reads, through its phis or (when L dominates M) directly.
        Set<Instruction> fromL = new LinkedHashSet<>();
        for (Instruction i : m.insts) {
            for (Value v : i.operands()) {
                if (v instanceof Instruction d && d.block == l) fromL.add(d);
            }
        }
        List<Instruction> anyOf = new ArrayList<>();
        List<Map<Instruction, Value>> exits = new ArrayList<>();
        for (int lane = 0; lane < LANES; lane++) {
            Map<Value, Value> map = maps.get(lane);
            Map<Value, Value> lmap = new HashMap<>(map);
            Instruction act = Instruction.phi(Ty.I1);
            ll.insert(ll.firstNonPhi(), act);
            act.addIncoming(active0.get(lane), lb);
            Map<Instruction, Instruction> state = new HashMap<>();
            for (Instruction q : lphis) {
                Instruction s = Instruction.phi(q.ty);
                ll.insert(ll.firstNonPhi(), s);
                s.addIncoming(lookup(map, q.incoming(h)), lb);
                state.put(q, s);
                lmap.put(q, s);
            }
            // A lane's state freezes in the step in which it leaves, so L's phis that M reads are
            // that state. Only values computed in L need a phi of their own, set in the step in
            // which the lane leaves.
            Map<Instruction, Instruction> res = new LinkedHashMap<>();
            for (Instruction d : fromL) {
                if (d.op == Op.PHI) continue;
                Instruction s = Instruction.phi(d.ty);
                ll.insert(ll.firstNonPhi(), s);
                s.addIncoming(Const.of(d.ty, 0), lb);
                res.put(d, s);
            }
            Map<Instruction, Value> exit = new HashMap<>();
            exits.add(exit);
            for (Instruction i : l.insts) {
                if (i.op == Op.PHI || i.isTerminator()) continue;
                Instruction c = i.copy();
                for (int k = 0; k < c.numOps(); k++) c.setOperand(k, lookup(lmap, i.op(k)));
                if ((i.op == Op.SDIV || i.op == Op.SREM) && !safeDivisor(i.op(1))) {
                    c.setOperand(1, append(ll, Instruction.select(act, c.op(1), Const.of(c.ty, 1))));
                }
                ll.append(c);
                lmap.put(i, c);
            }
            Value cond = lookup(lmap, lterm.op(0));
            Value stay = lterm.targets.get(0) == l ? cond : append(ll, not(cond));
            Instruction nact = append(ll, Instruction.select(act, stay, Const.i1(false)));
            act.addIncoming(nact, ll);
            for (Instruction q : lphis) {
                Instruction s = state.get(q);
                Instruction n = append(ll, Instruction.select(nact, lookup(lmap, q.incoming(l)), s));
                s.addIncoming(n, ll);
                if (fromL.contains(q)) exit.put(q, n);
            }
            if (!res.isEmpty()) {
                Instruction leave = append(ll, Instruction.select(act, append(ll, not(stay)), Const.i1(false)));
                for (Map.Entry<Instruction, Instruction> e : res.entrySet()) {
                    Instruction s = e.getValue();
                    Instruction kept = append(ll, Instruction.select(leave, lookup(lmap, e.getKey()), s));
                    s.addIncoming(kept, ll);
                    exit.put(e.getKey(), kept);
                }
            }
            anyOf.add(nact);
        }
        Instruction any = anyOf.get(0);
        for (int k = 1; k < anyOf.size(); k++) any = append(ll, Instruction.binary(Op.OR, any, anyOf.get(k)));
        ll.append(Instruction.condbr(any, ll, le));

        // End: M once per lane (but the sums), the sums added up, next j.
        List<Value> total = new ArrayList<>(rr);
        Set<Instruction> skip = new HashSet<>(adds);
        for (int lane = 0; lane < LANES; lane++) {
            Map<Value, Value> map = new HashMap<>(maps.get(lane));
            map.putAll(exits.get(lane));
            for (Instruction q : mphis) {
                Value v = lookup(map, q.incoming(l));
                // A lane that never entered L (guard) takes what M gets from H.
                if (guarded) v = append(le, Instruction.select(active0.get(lane), v, lookup(maps.get(lane), q.incoming(h))));
                map.put(q, v);
            }
            cloneInto(le, m, map, skip);
            for (int k = 0; k < sums.size(); k++) {
                total.set(k, append(le, Instruction.binary(Op.ADD, total.get(k), lookup(map, terms.get(k)))));
            }
        }
        Instruction jn = append(le, Instruction.binary(Op.ADD, jj, Const.i32(LANES * step)));
        le.append(Instruction.br(lh));
        jj.addIncoming(jn, le);
        for (int k = 0; k < sums.size(); k++) rr.get(k).addIncoming(total.get(k), le);
    }

    private BasicBlock block(String name) {
        BasicBlock b = new BasicBlock(name);
        b.parent = f;
        return b;
    }

    /** Copies b's instructions but phis, terminator and skip to the end of to, operands through map. */
    private static void cloneInto(BasicBlock to, BasicBlock b, Map<Value, Value> map, Set<Instruction> skip) {
        for (Instruction i : b.insts) {
            if (i.op == Op.PHI || i.isTerminator() || skip.contains(i)) continue;
            Instruction c = i.copy();
            for (int k = 0; k < c.numOps(); k++) c.setOperand(k, lookup(map, i.op(k)));
            to.append(c);
            map.put(i, c);
        }
    }

    /** A divisor that can never trap (a constant other than 0 and -1). */
    private static boolean safeDivisor(Value d) {
        return d instanceof Const c && !c.is(0) && !c.is(-1);
    }

    private static Instruction not(Value v) {
        return Instruction.binary(Op.XOR, v, Const.i1(true));
    }

    private static Instruction append(BasicBlock b, Instruction i) {
        b.append(i);
        return i;
    }

    private static Value lookup(Map<Value, Value> map, Value v) {
        Value mapped = map.get(v);
        return mapped == null ? v : mapped;
    }
}
