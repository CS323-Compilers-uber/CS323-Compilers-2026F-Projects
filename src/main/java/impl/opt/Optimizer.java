package impl.opt;

import impl.ir.Function;
import impl.ir.Module;
import impl.ir.Runtime;

/**
 * Build SSA first. Unroll before lowering divisions so the loop stays small.
 */
public final class Optimizer {

    private final Module module;

    public Optimizer(Module module, Runtime runtime) {
        this.module = module;
    }

    public void run() {
        for (Function f : module.functions) {
            Cfg.removeUnreachable(f);
            PromoteGlobals.run(f);
            Mem2Reg.run(f);
            Simplify.run(f);
            Cfg.simplify(f);
            Simplify.run(f);
        }
        Inliner.run(module);
        for (Function f : module.functions) Memoize.run(module, f);
        MatrixLayout.run(module);
        NarrowArrays.run(module);
        for (Function f : module.functions) {
            ExpandMemOps.run(f);
            for (int round = 0; ; round++) {
                Simplify.run(f);
                Cfg.simplify(f);
                Gvn.run(f);
                Simplify.run(f);
                if (round == 4 || !IfConvert.run(f)) break;
            }
            StrengthReduce.run(f, false);
            cleanValues(f);
            Cfg.simplify(f);
            if (Unroll.run(f)) cleanValues(f);
            if (StrengthReduce.run(f, true)) cleanValues(f);
            OffsetGeps.run(f);
            PointerIv.run(f);
            Reductions.run(module, f);
            DemotePhis.run(f);
        }
    }

    private static void cleanValues(Function f) {
        Simplify.run(f);
        Gvn.run(f);
        Simplify.run(f);
    }
}
