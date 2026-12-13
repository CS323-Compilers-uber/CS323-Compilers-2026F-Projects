package impl.opt;

import impl.ir.Argument;
import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.List;

/**
 * Turns self-recursion in tail position into a loop.
 *
 *   return f(a1, .., an);        ->  p1..pn := a1..an; jump to the top
 *   return f(a1, .., an) + x;    ->  acc := acc + x;   p1..pn := a1..an; jump
 *   return v;  (any other)       ->  return acc + v
 *
 * (likewise with *, accumulator starting at 1). Wrapping int addition and
 * multiplication are associative and commutative, so regrouping the
 * pending operations into acc does not change the result. The parameters
 * and acc become phis at a new loop header after the entry block.
 *
 * Not applied when an argument points into this function's own stack
 * (the next iteration would reuse that storage), or to functions returning
 * a struct.
 */
public final class TailRecursion {
    private TailRecursion() {}

    private record Site(BasicBlock block, Instruction call, Instruction combine) {}

    public static boolean run(Function f) {
        if (f.retTy != Ty.I32) return false;
        List<Site> sites = new ArrayList<>();
        Op accOp = null;
        for (BasicBlock b : f.blocks) {
            Instruction ret = b.terminator();
            if (ret == null || ret.op != Op.RET || b.insts.size() < 2) continue;
            Value returned = ret.op(0);
            Instruction prev = b.insts.get(b.insts.size() - 2);
            if (prev == returned && isSelfCall(prev, f) && prev.users.size() == 1) {
                if (argsSafe(prev)) sites.add(new Site(b, prev, null));
                continue;
            }
            if (b.insts.size() < 3 || prev != returned || (prev.op != Op.ADD && prev.op != Op.MUL)) continue;
            Instruction call = b.insts.get(b.insts.size() - 3);
            if (!isSelfCall(call, f) || call.users.size() != 1 || prev.users.size() != 1 || !argsSafe(call)) continue;
            Value other;
            if (prev.op(0) == call && prev.op(1) != call) {
                other = prev.op(1);
            } else if (prev.op(1) == call && prev.op(0) != call) {
                other = prev.op(0);
            } else {
                continue;
            }
            if (accOp != null && accOp != prev.op) continue;
            accOp = prev.op;
            sites.add(new Site(b, call, prev));
        }
        BasicBlock entry = f.entry();
        if (sites.isEmpty() || isSite(entry, sites)) return false;
        // For a small branching recurrence, inlining the straight-line calls
        // keeps the base tests together. An accumulator loop would split them.
        if (accOp != null && sites.size() == 1 && f.instructionCount() <= 32 && f.blocks.stream()
                .flatMap(b -> b.insts.stream()).filter(i -> isSelfCall(i, f)).count() == 2) return false;

        BasicBlock header = f.newBlock("tailrec");
        List<Instruction> moved = new ArrayList<>();
        for (Instruction i : entry.insts) {
            if (i.op != Op.ALLOCA) moved.add(i);
        }
        entry.insts.removeAll(moved);
        for (Instruction i : moved) header.append(i);
        entry.append(Instruction.br(header));
        f.blocks.add(1, header);
        for (BasicBlock s : header.successors()) s.replacePhiIncomingBlock(entry, header);

        List<Instruction> paramPhis = new ArrayList<>();
        for (Argument p : f.params) {
            Instruction phi = Instruction.phi(p.ty);
            header.insert(paramPhis.size(), phi);
            p.replaceAllUsesWith(phi);
            phi.addIncoming(p, entry);
            paramPhis.add(phi);
        }
        Instruction acc = null;
        if (accOp != null) {
            acc = Instruction.phi(Ty.I32);
            header.insert(paramPhis.size(), acc);
            acc.addIncoming(Const.i32(accOp == Op.ADD ? 0 : 1), entry);
            // Every ordinary return delivers acc (op) value.
            for (BasicBlock b : new ArrayList<>(f.blocks)) {
                Instruction ret = b.terminator();
                if (ret == null || ret.op != Op.RET || isSite(b, sites)) continue;
                Instruction combined = Instruction.binary(accOp, acc, ret.op(0));
                b.insertBefore(ret, combined);
                ret.setOperand(0, combined);
            }
        }
        for (Site s : sites) {
            BasicBlock b = s.block();
            for (int k = 0; k < paramPhis.size(); k++) paramPhis.get(k).addIncoming(s.call().op(k), b);
            if (acc != null) {
                Value next = acc;
                if (s.combine() != null) {
                    // Read the operand now: the parameters were just replaced by phis.
                    Instruction c = s.combine();
                    Value other = c.op(0) == s.call() ? c.op(1) : c.op(0);
                    Instruction step = Instruction.binary(accOp, acc, other);
                    b.insertBefore(s.call(), step);
                    next = step;
                }
                acc.addIncoming(next, b);
            }
            Instruction ret = b.terminator();
            ret.erase();
            if (s.combine() != null) s.combine().erase();
            s.call().erase();
            b.append(Instruction.br(header));
        }
        return true;
    }

    private static boolean isSite(BasicBlock b, List<Site> sites) {
        for (Site s : sites) {
            if (s.block() == b) return true;
        }
        return false;
    }

    private static boolean isSelfCall(Instruction i, Function f) {
        return i.op == Op.CALL && i.callee == f;
    }

    private static boolean argsSafe(Instruction call) {
        for (Value a : call.operands()) {
            if (a.ty == Ty.PTR && !(Alias.root(a) instanceof Argument) && !(Alias.root(a) instanceof impl.ir.Global)) {
                return false;
            }
        }
        return true;
    }
}
