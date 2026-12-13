package impl.opt;

import impl.ir.Function;
import impl.ir.Module;
import impl.ir.Runtime;

/**
 * The pass pipeline, run on the whole module before printing.
 *
 * Core pipeline (base + Group 1 + essential Group 2):
 * 1. SSA construction and local/CFG clean-up (Cfg, Mem2Reg, Simplify/Dce).
 * 2. Global scalar promotion in loops (PromoteGlobals) and GVN with redundant
 *    load elimination (Gvn).
 * 3. Counted-loop unrolling (Unroll) and strength reduction (StrengthReduce).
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
            if (PromoteGlobals.run(f)) {
                Simplify.run(f);
                Cfg.simplify(f);
            }
            Gvn.run(f);
            Simplify.run(f);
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
            if (StrengthReduce.run(f)) {
                Simplify.run(f);
                Gvn.run(f);
                Simplify.run(f);
            }
            StrengthReduce.multiplies(f);
        }
    }
}
