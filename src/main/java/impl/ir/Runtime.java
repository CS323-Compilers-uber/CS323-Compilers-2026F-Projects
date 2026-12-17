package impl.ir;

/**
 * Functions provided outside SPL: the fixed runtime and two LLVM memory
 * intrinsics.
 */
public record Runtime(
    Function read,
    Function write,
    Function pow,
    Function memset,
    Function memmove
) {
    public static Runtime declare(Module module) {
        Function read = module.declare("read", Ty.I32);
        Function write = module.declare("write", Ty.I32, Ty.I32);
        Function pow = module.declare("__spl_pow", Ty.I32, Ty.I32, Ty.I32);
        pow.pure = true;
        Function memset = module.declare(
            "llvm.memset.p0.i64",
            Ty.VOID,
            Ty.PTR,
            Ty.I8,
            Ty.I64,
            Ty.I1
        );
        Function memmove = module.declare(
            "llvm.memmove.p0.p0.i64",
            Ty.VOID,
            Ty.PTR,
            Ty.PTR,
            Ty.I64,
            Ty.I1
        );
        return new Runtime(read, write, pow, memset, memmove);
    }
}
