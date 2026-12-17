package impl.opt;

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
 * Small llvm.memset / llvm.memmove (struct copies, zeroing of small locals)
 * become explicit word loads and stores. clang -O0 turns these intrinsics into
 * calls of the C library, which cost far more than a few moves; as plain loads
 * and stores they are also visible to value numbering.
 *
 * Every SPL object is a sequence of i32 words (no padding), so an object of n
 * bytes is accessed as [n/4 x i32]. A copy loads all words before storing any,
 * which is correct even when source and destination are the same object.
 */
public final class ExpandMemOps {

    private static final long MAX_BYTES = 64;

    private ExpandMemOps() {}

    public static void run(Function f) {
        for (BasicBlock b : f.blocks) {
            for (Instruction call : new ArrayList<>(b.insts)) {
                if (
                    call.op != Op.CALL ||
                    !call.callee.name.startsWith("llvm.mem")
                ) continue;
                boolean isSet = call.callee.name.startsWith("llvm.memset");
                long bytes = ((Const) call.op(2)).value;
                if (bytes > MAX_BYTES || bytes % 4 != 0) continue;
                int words = (int) (bytes / 4);
                String type = "[" + words + " x i32]";
                Value destination = call.op(0);
                if (isSet) {
                    for (int k = 0; k < words; k++) {
                        b.insertBefore(
                            call,
                            Instruction.store(
                                Const.i32(0),
                                word(b, call, type, destination, k)
                            )
                        );
                    }
                } else {
                    Value source = call.op(1);
                    List<Value> loaded = new ArrayList<>();
                    for (int k = 0; k < words; k++) {
                        Instruction load = Instruction.load(
                            Ty.I32,
                            word(b, call, type, source, k)
                        );
                        b.insertBefore(call, load);
                        loaded.add(load);
                    }
                    for (int k = 0; k < words; k++) {
                        b.insertBefore(
                            call,
                            Instruction.store(
                                loaded.get(k),
                                word(b, call, type, destination, k)
                            )
                        );
                    }
                }
                call.erase();
            }
        }
    }

    private static Value word(
        BasicBlock b,
        Instruction at,
        String type,
        Value base,
        int k
    ) {
        Instruction gep = Instruction.gep(
            type,
            base,
            List.of(Const.i32(0), Const.i32(k))
        );
        b.insertBefore(at, gep);
        return gep;
    }
}
