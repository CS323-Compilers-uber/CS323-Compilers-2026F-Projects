package impl.ir;

/** Integer constant; value is kept sign-extended to 64 bits (i1 true is 1). */
public final class Const extends Value {

    public final long value;

    private Const(Ty ty, long value) {
        super(ty);
        this.value = value;
    }

    public static Const of(Ty ty, long value) {
        return new Const(ty, normalize(ty, value));
    }

    public static Const i32(long value) {
        return of(Ty.I32, value);
    }

    public static Const i1(boolean value) {
        return of(Ty.I1, value ? 1 : 0);
    }

    /** Wraps value to the width of ty, as LLVM integer arithmetic does. */
    public static long normalize(Ty ty, long value) {
        return switch (ty) {
            case I1 -> value & 1;
            case I8 -> (byte) value;
            case I32 -> (int) value;
            default -> value;
        };
    }

    public boolean is(long v) {
        return value == v;
    }

    public String text() {
        if (ty == Ty.I1) return value != 0 ? "true" : "false";
        return Long.toString(value);
    }
}
