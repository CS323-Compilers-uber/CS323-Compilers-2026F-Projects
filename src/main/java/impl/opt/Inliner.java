package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Module;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/** SPL declares callees before callers. Inline small functions bottom-up.
 * For recursion, copy all sites from the same snapshot before changing any. */
public final class Inliner {

    private Inliner() {}

    public static void run(Module module) {
        var shortRecursions = new HashSet<Function>();
        var tailLoops = new HashSet<Function>();
        var unknownSeeds = new HashSet<Value>();
        for (Function f : module.functions)
            for (Instruction c : calls(f))
                for (int k = 0; c.callee != f && k < c.numOps(); k++) if (
                    Bounds.upper(c.op(k), 4) < 0
                ) unknownSeeds.add(c.callee.params.get(k));
        for (Function f : module.functions) {
            if (hasEuclideanStep(f)) shortRecursions.add(f);
            else if (turnTailCallIntoLoop(f, unknownSeeds)) tailLoops.add(f);
            for (Instruction call : calls(f)) {
                Function g = call.callee;
                // Allow phis for the small tail loops built above.
                if (
                    f == g ||
                    g.name.equals("main0") ||
                    (!tailLoops.contains(g) &&
                        (g.blocks.size() > 5 ||
                            g.blocks
                                .stream()
                                .anyMatch(b -> !b.phis().isEmpty()))) ||
                    g.instructionCount() > 200 ||
                    f.instructionCount() > 4000
                ) continue;
                // Spend extra space on short quotient chains that also need the remainders.
                if (
                    g.instructionCount() > 60 &&
                    (!tailLoops.contains(g) ||
                        g.blocks
                            .stream()
                            .flatMap(b -> b.insts.stream())
                            .noneMatch(
                                i ->
                                    i.op == Op.SREM &&
                                    i.op(1) instanceof Const d &&
                                    d.value >= 4
                            ))
                ) continue;
                if (
                    calls(g)
                        .stream()
                        .noneMatch(i -> i.callee == g)
                ) inline(f, call, copy(f, call));
            }
        }
        for (Function f : module.functions) {
            // Do not multiply local array space in a recursive frame.
            if (
                f.name.equals("main0") ||
                f.params.size() > 2 ||
                f
                    .entry()
                    .insts.stream()
                    .anyMatch(i -> i.op == Op.ALLOCA)
            ) continue;
            // Constant quotients compose across calls. Cap other trees at four copies per round.
            int rounds = shortRecursions.contains(f) ? 3 : 4;
            for (int round = 0; round < rounds; round++) {
                List<Instruction> sites = calls(f)
                    .stream()
                    .filter(i -> i.callee == f)
                    .toList();
                if (
                    sites.isEmpty() ||
                    sites.size() > 16 ||
                    f.instructionCount() > (sites.size() == 1 ? 120 : 200)
                ) break;
                if (
                    sites.size() > 4 &&
                    sites
                        .stream()
                        .flatMap(i -> i.operands().stream())
                        .noneMatch(
                            v ->
                                v instanceof Instruction q &&
                                q.op == Op.SDIV &&
                                q.op(1) instanceof Const
                        )
                ) sites = sites.subList(0, 4);
                List<List<BasicBlock>> bodies = sites
                    .stream()
                    .map(site -> copy(f, site))
                    .toList();
                for (int k = 0; k < sites.size(); k++) inline(
                    f,
                    sites.get(k),
                    bodies.get(k)
                );
            }
        }
    }

    // With a zero guard, (a,b) -> (b,a%b) strictly reduces the divisor's magnitude.
    // Three doublings cover eight steps without loop-carried phi copies at -O0.
    private static boolean hasEuclideanStep(Function f) {
        if (
            f.params.size() != 2 || f.retTy != Ty.I32 || f.blocks.size() != 3
        ) return false;
        Instruction branch = f.entry().terminator();
        if (
            branch.op != Op.CONDBR ||
            !(branch.op(0) instanceof Instruction cmp) ||
            cmp.op != Op.ICMP ||
            !Simplify.isConst(cmp.op(1), 0) ||
            !(cmp.pred.equals("eq") || cmp.pred.equals("ne"))
        ) return false;
        int zero = cmp.pred.equals("eq") ? 0 : 1;
        if (branch.targets.get(zero).terminator().op != Op.RET) return false;
        BasicBlock step = branch.targets.get(1 - zero);
        Instruction ret = step.terminator();
        if (
            ret.op != Op.RET ||
            !(ret.op(0) instanceof Instruction call) ||
            call.op != Op.CALL ||
            call.callee != f ||
            call.block != step ||
            step.insts.get(step.insts.size() - 2) != call ||
            calls(f).size() != 1
        ) return false;
        int d = cmp.op(0) == f.params.get(0) ? 0 : 1;
        Value divisor = f.params.get(d),
            dividend = f.params.get(1 - d);
        return (
            cmp.op(0) == divisor &&
            call.op(1 - d) == divisor &&
            call.op(d) instanceof Instruction rem &&
            rem.op == Op.SREM &&
            rem.op(0) == dividend &&
            rem.op(1) == divisor
        );
    }

    // A direct return of the self-call needs no new stack frame.
    // Feed all arguments back together, so e.g. swapping parameters is safe.
    private static boolean turnTailCallIntoLoop(
        Function f,
        HashSet<Value> unknownSeeds
    ) {
        if (
            f.retTy != Ty.I32 ||
            f.params.size() > 2 ||
            f.params.stream().anyMatch(p -> p.ty != Ty.I32) ||
            f
                .entry()
                .insts.stream()
                .anyMatch(i -> i.op == Op.ALLOCA)
        ) return false;
        List<Instruction> self = calls(f)
            .stream()
            .filter(i -> i.callee == f)
            .toList();
        if (self.size() != 1) return false;
        Instruction call = self.get(0);
        BasicBlock back = call.block,
            head = f.entry();
        Instruction ret = back.terminator();
        if (
            back == head ||
            ret.op != Op.RET ||
            ret.op(0) != call ||
            call.users.size() != 1 ||
            back.insts.get(back.insts.size() - 2) != call
        ) return false;
        // Expose constant divisions for folding, retaining each early exit.
        boolean quotient = call
            .operands()
            .stream()
            .anyMatch(
                v ->
                    v instanceof Instruction q &&
                    q.op == Op.SDIV &&
                    q.op(1) instanceof Const d &&
                    d.value > 1 &&
                    (Long.bitCount(d.value) != 1 ||
                        unknownSeeds.contains(q.op(0)))
            );
        if (
            quotient ||
            call
                .operands()
                .stream()
                .anyMatch(
                    v ->
                        v instanceof Instruction i &&
                        (i.op == Op.SREM || i.op == Op.SDIV) &&
                        !(i.op(1) instanceof Const)
                )
        ) {
            for (
                int r = quotient ? 4 : 2;
                r > 0 && f.instructionCount() <= (quotient ? 120 : 12);
                r--
            ) {
                inline(f, call, copy(f, call));
                call = calls(f)
                    .stream()
                    .filter(s -> s.callee == f)
                    .findFirst()
                    .orElseThrow();
            }
            back = call.block;
            ret = back.terminator();
        }
        BasicBlock start = f.newBlock("start");
        f.blocks.add(0, start);
        start.append(Instruction.br(head));
        for (int k = 0; k < f.params.size(); k++) {
            Value arg = f.params.get(k);
            Instruction phi = Instruction.phi(arg.ty);
            head.insert(k, phi);
            arg.replaceAllUsesWith(phi);
            phi.addIncoming(arg, start);
        }
        for (int k = 0; k < f.params.size(); k++) head.insts
            .get(k)
            .addIncoming(call.op(k), back);
        ret.erase();
        call.erase();
        back.append(Instruction.br(head));
        return true;
    }

    private static List<Instruction> calls(Function f) {
        return f.blocks
            .stream()
            .flatMap(b -> b.insts.stream())
            .filter(i -> i.op == Op.CALL && !i.callee.external)
            .toList();
    }

    /** Clone all definitions first, then reconnect uses (including phi backedges). */
    private static List<BasicBlock> copy(Function caller, Instruction call) {
        Function g = call.callee;
        Map<Value, Value> values = new HashMap<>();
        Map<BasicBlock, BasicBlock> blocks = new LinkedHashMap<>();
        for (int k = 0; k < g.params.size(); k++) values.put(
            g.params.get(k),
            call.op(k)
        );
        for (BasicBlock b : g.blocks) {
            BasicBlock c = caller.newBlock(g.name + "." + b.name);
            blocks.put(b, c);
            for (Instruction i : b.insts) {
                Instruction clone = i.copy();
                values.put(i, clone);
                // Only the fixed slot moves. Initialization stays at the call site.
                if (i.op == Op.ALLOCA) caller.entry().insert(0, clone);
                else c.append(clone);
            }
        }
        for (BasicBlock b : blocks.values()) {
            for (Instruction i : b.insts) {
                for (int k = 0; k < i.numOps(); k++) i.setOperand(
                    k,
                    values.getOrDefault(i.op(k), i.op(k))
                );
                i.targets.replaceAll(blocks::get);
            }
        }
        return List.copyOf(blocks.values());
    }

    /** Split at the call. Each return jumps to rest and supplies its result. */
    private static void inline(
        Function f,
        Instruction call,
        List<BasicBlock> body
    ) {
        BasicBlock site = call.block;
        int pos = f.blocks.indexOf(site) + 1;
        f.blocks.addAll(pos, body);
        // For return self(...), the copy can return directly to the caller.
        if (
            call.callee == f &&
            call.ty != Ty.VOID &&
            site.insts.indexOf(call) == site.insts.size() - 2 &&
            site.terminator().op == Op.RET &&
            site.terminator().op(0) == call
        ) {
            site.terminator().erase();
            call.erase();
            site.append(Instruction.br(body.get(0)));
            return;
        }
        BasicBlock rest = f.newBlock("cont");
        List<Instruction> tail = site.insts.subList(
            site.insts.indexOf(call) + 1,
            site.insts.size()
        );
        for (Instruction i : tail) rest.append(i);
        tail.clear();
        for (BasicBlock s : rest.successors())
            s.replacePhiIncomingBlock(site, rest);

        Instruction result =
            call.ty == Ty.VOID ? null : Instruction.phi(call.ty);
        for (BasicBlock b : body) {
            Instruction ret = b.terminator();
            if (ret.op != Op.RET) continue;
            if (result != null) result.addIncoming(ret.op(0), b);
            ret.erase();
            b.append(Instruction.br(rest));
        }
        if (result != null) {
            rest.insert(0, result);
            call.replaceAllUsesWith(result);
        }
        call.erase();
        site.append(Instruction.br(body.get(0)));
        f.blocks.add(pos + body.size(), rest);
    }
}
