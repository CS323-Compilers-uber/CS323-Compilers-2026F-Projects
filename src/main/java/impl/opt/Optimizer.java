package impl.opt;

import impl.ir.Function;
import impl.ir.Module;
import impl.ir.Runtime;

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
            if (IfConvert.run(f)) {
                Simplify.run(f);
                Cfg.simplify(f);
                Gvn.run(f);
                Simplify.run(f);
            }
            Licm.run(f);
            RangeFold.run(f);
            StrengthReduce.run(f);
            Simplify.run(f);
            Gvn.run(f);
            Simplify.run(f);
            Cfg.simplify(f);
            if (Unroll.run(f)) {
                Simplify.run(f);
                Gvn.run(f);
                Simplify.run(f);
            }
            OffsetGeps.run(f);
            SkipAhead.run(f);
            SplitEdges.run(f);
            Remat.run(f);
            DemotePhis.run(f);
        }
    }
}
