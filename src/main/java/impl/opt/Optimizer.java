package impl.opt;

import impl.ir.Function;
import impl.ir.Module;
import impl.ir.Runtime;

/** Build SSA first. Unroll before lowering divisions so the loop stays small. */
public final class Optimizer {
    private final Module module;

    public Optimizer(Module module, Runtime runtime) {
        this.module = module;
    }

    public void run() {
        for (Function f : module.functions) {
            Cfg.removeUnreachable(f);
            Mem2Reg.run(f);
            Simplify.run(f);
            Cfg.simplify(f);
            Simplify.run(f);
        }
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
            for (int round = 0; round < 4 && IfConvert.run(f); round++) {
                Simplify.run(f);
                Cfg.simplify(f);
                Gvn.run(f);
                Simplify.run(f);
            }
            StrengthReduce.run(f, false);
            cleanValues(f);
            Cfg.simplify(f);
            if (Unroll.run(f)) cleanValues(f);
            if (StrengthReduce.run(f)) cleanValues(f);
            OffsetGeps.run(f);
            PointerIv.run(f);
            Mem2Reg.lowerPhis(f);
        }
    }

    private static void cleanValues(Function f) {
        Simplify.run(f);
        Gvn.run(f);
        Simplify.run(f);
    }
}
