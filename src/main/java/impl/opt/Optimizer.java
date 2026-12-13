package impl.opt;

import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Module;
import impl.ir.Runtime;
import java.util.HashSet;
import java.util.Set;

/**
 * The pass pipeline, run on the whole module before printing.
 *
 * 1. Per function: SSA construction and local clean-up.
 * 2. Tail recursion to loops; inlining (bottom-up, see Inliner).
 * 3. Per function: memory and redundancy optimizations, loop-invariant code
 *    motion, range-based folding, strength reduction, and a final CFG
 *    shaping for clang -O0.
 */
public final class Optimizer {
    private final Module module;
    private final Runtime runtime;

    public Optimizer(Module module, Runtime runtime) {
        this.module = module;
        this.runtime = runtime;
    }

    public void run() {
        for (Function f : module.functions) {
            Cfg.removeUnreachable(f);
            Mem2Reg.run(f);
            Simplify.run(f);
            Cfg.simplify(f);
            Simplify.run(f);
            if (TailRecursion.run(f)) {
                Simplify.run(f);
                Cfg.simplify(f);
            }
        }
        Inliner.run(module);
        NarrowArrays.run(module);
        for (Function f : module.functions) {
            ExpandMemOps.run(f);
            Simplify.run(f);
            Cfg.simplify(f);
            if (PromoteGlobals.run(f)) {
                Simplify.run(f);
                Cfg.simplify(f);
            }
            Gvn.run(f);
            Simplify.run(f);
            SinkStores.run(f);
            // Again after the cleanup: converting an inner if leaves its block
            // and join as a chain, which Cfg.simplify merges into an arm of the outer if.
            for (int round = 0; round < 4 && IfConvert.run(f); round++) {
                Simplify.run(f);
                Cfg.simplify(f);
                Gvn.run(f);
                Simplify.run(f);
            }
            Licm.run(f);
            RangeFold.run(f, false);
            StrengthReduce.run(f, false);
            Simplify.run(f);
            Gvn.run(f);
            Simplify.run(f);
            Cfg.simplify(f);
            if (Unroll.run(f)) {
                Simplify.run(f);
                Gvn.run(f);
                Simplify.run(f);
            }
            // A loop entered with non-negative values gets a copy that ranges
            // know to stay so, where recurrences through remainders fold.
            Set<Instruction> plain = new HashSet<>();
            if (SignVersion.run(f) | ModFold.run(f, plain)) {
                Simplify.run(f);
                Gvn.run(f);
                Simplify.run(f);
            }
            // Divisions by constants after unrolling: each unrolled step's
            // remainder then bounds the next step's dividend (RangeFold).
            if (RangeFold.run(f, true, plain) | StrengthReduce.run(f)) {
                Simplify.run(f);
                Gvn.run(f);
                Simplify.run(f);
            }
            OffsetGeps.run(f);
            SkipAhead.run(f);
            Remat.run(f);
            PointerIv.run(f);
            StrengthReduce.multiplies(f);
            DemotePhis.run(f);
        }
    }
}
