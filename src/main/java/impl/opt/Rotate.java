package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/**
 * Loop rotation (loop inversion) of loops whose header only tests:
 *
 *   H: phis; a few pure instructions; br c, In, Out     latches: ...; br H
 *
 * Each latch gets a copy of H's instructions (H's phis read as the values
 * the latch passes to them) and branches to In or Out itself. An iteration
 * then ends in one conditional branch instead of a jump back to a test at
 * the top, and H runs once, as the guard of the first iteration. Under
 * clang -O0 this also saves the reload of the loop-carried values that the
 * separate header block needs.
 *
 * The front end emits while loops in this form already; the loops that
 * TailRecursion creates (test at the top: if (n < 2) return ...) are not.
 *
 * In and Out must have H as their only predecessor. A value v of H used
 * beyond H gets a phi in In and one in Out (v from H; from a latch, the
 * latch's copy of v); a use dominated by In reads the first, one dominated
 * by Out the second. Uses dominated by neither (a block also reached from
 * another loop exit) are not handled: no rotation then.
 */
public final class Rotate {
    private static final int MAX_TEST = 8;

    private Rotate() {}

    public static boolean run(Function f) {
        boolean changed = false;
        for (BasicBlock h : new ArrayList<>(f.blocks)) changed |= rotate(f, h);
        return changed;
    }

    private static boolean rotate(Function f, BasicBlock h) {
        Instruction term = h.terminator();
        if (term == null || term.op != Op.CONDBR) return false;
        BasicBlock t0 = term.targets.get(0), t1 = term.targets.get(1);
        if (t0 == t1 || t0 == h || t1 == h) return false;
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        DomTree dom = new DomTree(f);
        if (!dom.isReachable(h)) return false;
        List<BasicBlock> latches = new ArrayList<>();
        int outside = 0;
        for (BasicBlock p : preds.get(h)) {
            if (dom.dominates(h, p)) {
                Instruction pt = p.terminator();
                if (pt == null || pt.op != Op.BR || latches.contains(p)) return false;
                latches.add(p);
            } else {
                outside++;
            }
        }
        if (latches.isEmpty() || outside == 0) return false;
        boolean inFirst = dominatesAll(dom, t0, latches) && !dominatesAny(dom, t1, latches);
        boolean inSecond = dominatesAll(dom, t1, latches) && !dominatesAny(dom, t0, latches);
        if (inFirst == inSecond) return false;
        BasicBlock in = inFirst ? t0 : t1, out = inFirst ? t1 : t0;
        if (preds.get(in).size() != 1 || preds.get(out).size() != 1) return false;

        List<Instruction> phis = h.phis();
        List<Instruction> test = new ArrayList<>();
        for (Instruction i : h.insts) {
            if (i.op == Op.PHI || i == term) continue;
            if (!i.isPureValue() || i.op == Op.CALL || i.op == Op.SDIV || i.op == Op.SREM) return false;
            test.add(i);
        }
        if (test.size() > MAX_TEST) return false;
        List<Instruction> values = new ArrayList<>(phis);
        values.addAll(test);
        // Every use beyond H must be dominated by In or Out (or be a phi edge from H).
        for (Instruction v : values) {
            for (Instruction u : v.users) {
                for (BasicBlock at : useBlocks(u, v)) {
                    if (at != h && !dom.dominates(in, at) && !dom.dominates(out, at)) return false;
                }
            }
        }

        // Copy the test into each latch.
        List<Map<Value, Value>> copies = new ArrayList<>();
        for (BasicBlock lt : latches) {
            Map<Value, Value> map = new HashMap<>();
            for (Instruction p : phis) map.put(p, p.incoming(lt));
            Instruction br = lt.terminator();
            for (Instruction i : test) {
                Instruction c = i.copy();
                for (int k = 0; k < c.numOps(); k++) c.setOperand(k, lookup(map, i.op(k)));
                lt.insertBefore(br, c);
                map.put(i, c);
            }
            br.erase();
            lt.append(Instruction.condbr(lookup(map, term.op(0)), t0, t1));
            copies.add(map);
        }
        for (Instruction p : phis) {
            for (BasicBlock lt : latches) p.removeIncoming(lt);
        }
        // Phis already in In and Out (single-entry ones) take the latches' values.
        for (BasicBlock b : new BasicBlock[] {in, out}) {
            for (Instruction p : b.phis()) {
                Value x = p.incoming(h);
                for (int k = 0; k < latches.size(); k++) p.addIncoming(lookup(copies.get(k), x), latches.get(k));
            }
        }
        // Phis for all of H's values (a latch may pass one of them on, as in
        // a swap of two phis; unused phis are removed by later cleanup), then
        // uses rewired by dominance.
        Map<Instruction, Instruction> inPhis = new HashMap<>(), outPhis = new HashMap<>();
        for (Instruction v : values) {
            Instruction pi = Instruction.phi(v.ty), po = Instruction.phi(v.ty);
            pi.addIncoming(v, h);
            po.addIncoming(v, h);
            for (int k = 0; k < latches.size(); k++) {
                pi.addIncoming(lookup(copies.get(k), v), latches.get(k));
                po.addIncoming(lookup(copies.get(k), v), latches.get(k));
            }
            in.insert(0, pi);
            out.insert(0, po);
            inPhis.put(v, pi);
            outPhis.put(v, po);
        }
        for (Instruction v : values) {
            Instruction pi = inPhis.get(v);
            Instruction po = outPhis.get(v);
            for (Instruction u : new ArrayList<>(v.users)) {
                if (u.block == h) continue;
                for (int k = 0; k < u.numOps(); k++) {
                    if (u.op(k) != v) continue;
                    BasicBlock at = u.op == Op.PHI ? u.targets.get(k) : u.block;
                    if (at == h) continue;
                    u.setOperand(k, dom.dominates(in, at) ? pi : po);
                }
            }
        }
        // Layout (clang -O0 keeps the block order): Out after the last latch,
        // so an iteration ends in one taken branch back to In and falls
        // through to the exit, instead of a jcc and a jmp.
        f.blocks.remove(out);
        int last = 0;
        for (BasicBlock lt : latches) last = Math.max(last, f.blocks.indexOf(lt));
        f.blocks.add(last + 1, out);
        return true;
    }

    /** Blocks where u uses v: u's block, or for a phi the incoming blocks of v. */
    private static List<BasicBlock> useBlocks(Instruction u, Value v) {
        List<BasicBlock> at = new ArrayList<>();
        if (u.op != Op.PHI) {
            at.add(u.block);
        } else {
            for (int k = 0; k < u.numOps(); k++) {
                if (u.op(k) == v) at.add(u.targets.get(k));
            }
        }
        return at;
    }

    private static boolean dominatesAll(DomTree dom, BasicBlock a, List<BasicBlock> bs) {
        for (BasicBlock b : bs) {
            if (!dom.dominates(a, b)) return false;
        }
        return true;
    }

    private static boolean dominatesAny(DomTree dom, BasicBlock a, List<BasicBlock> bs) {
        for (BasicBlock b : bs) {
            if (dom.dominates(a, b)) return true;
        }
        return false;
    }

    private static Value lookup(Map<Value, Value> map, Value v) {
        Value mapped = map.get(v);
        return mapped == null ? v : mapped;
    }
}
