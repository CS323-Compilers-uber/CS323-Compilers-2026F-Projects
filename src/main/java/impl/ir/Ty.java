package impl.ir;

/**
 * First-class LLVM types used by the IR; aggregates appear only as type text of
 * alloca and GEP.
 */
public enum Ty {
    VOID("void"),
    I1("i1"),
    I8("i8"),
    I32("i32"),
    I64("i64"),
    V16I32("<16 x i32>"),
    PTR("ptr");

    public final String text;

    Ty(String text) {
        this.text = text;
    }

    /** Bit width of an integer type. */
    public int bits() {
        return switch (this) {
            case I1 -> 1;
            case I8 -> 8;
            case I32 -> 32;
            case I64 -> 64;
            default -> throw new IllegalStateException(
                "not an integer type: " + this
            );
        };
    }
}
