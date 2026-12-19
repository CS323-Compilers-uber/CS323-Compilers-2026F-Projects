package impl.opt;

import impl.ir.Const;
import impl.ir.Instruction.Op;
import impl.ir.Ty;

/**
 * Constant evaluation with LLVM's wrapping semantics. Returns null when the
 * result would be undefined (division by zero, INT_MIN / -1, an oversized
 * shift): such an operation is left in the program as written.
 */
public final class Fold {

    private Fold() {}

    public static Const binary(Op op, Ty ty, long a, long b) {
        long min =
            ty == Ty.I64
                ? Long.MIN_VALUE
                : ty == Ty.I32
                  ? Integer.MIN_VALUE
                  : Long.MIN_VALUE;
        long r;
        switch (op) {
            case ADD -> r = a + b;
            case SUB -> r = a - b;
            case MUL -> r = ty == Ty.I32 ? (long) ((int) a * (int) b) : a * b;
            case SDIV, SREM -> {
                if (b == 0 || ty == Ty.I1 || ty == Ty.I8) return null;
                if (a == min && b == -1) return null;
                r = op == Op.SDIV ? a / b : a % b;
            }
            case SHL, ASHR, LSHR -> {
                if (b < 0 || b >= ty.bits()) return null;
                int s = (int) b;
                r = switch (op) {
                    case SHL -> a << s;
                    case ASHR -> a >> s;
                    default -> unsigned(ty, a) >>> s;
                };
            }
            case AND -> r = a & b;
            case OR -> r = a | b;
            case XOR -> r = a ^ b;
            default -> {
                return null;
            }
        }
        return Const.of(ty, r);
    }

    /**
     * The bits of a (sign-extended) as an unsigned number of ty's width; i64 stays
     * as is.
     */
    public static long unsigned(Ty ty, long a) {
        return switch (ty) {
            case I1 -> a & 1;
            case I8 -> a & 0xFF;
            case I32 -> a & 0xFFFFFFFFL;
            default -> a;
        };
    }

    public static Boolean compare(String pred, Ty ty, long a, long b) {
        return switch (pred) {
            case "eq" -> a == b;
            case "ne" -> a != b;
            case "slt" -> a < b;
            case "sle" -> a <= b;
            case "sgt" -> a > b;
            case "sge" -> a >= b;
            case "ult" -> Long.compareUnsigned(
                unsigned(ty, a),
                unsigned(ty, b)
            ) < 0;
            case "ule" -> Long.compareUnsigned(
                unsigned(ty, a),
                unsigned(ty, b)
            ) <= 0;
            case "ugt" -> Long.compareUnsigned(
                unsigned(ty, a),
                unsigned(ty, b)
            ) > 0;
            case "uge" -> Long.compareUnsigned(
                unsigned(ty, a),
                unsigned(ty, b)
            ) >= 0;
            default -> null;
        };
    }

    /** a pred b == b swapped(pred) a. */
    public static String swapped(String pred) {
        return switch (pred) {
            case "slt" -> "sgt";
            case "sgt" -> "slt";
            case "sle" -> "sge";
            case "sge" -> "sle";
            case "ult" -> "ugt";
            case "ugt" -> "ult";
            case "ule" -> "uge";
            case "uge" -> "ule";
            default -> pred;
        };
    }

    /** !(a pred b) == a inverse(pred) b. */
    public static String inverse(String pred) {
        return switch (pred) {
            case "eq" -> "ne";
            case "ne" -> "eq";
            case "slt" -> "sge";
            case "sge" -> "slt";
            case "sgt" -> "sle";
            case "sle" -> "sgt";
            case "ult" -> "uge";
            case "uge" -> "ult";
            case "ugt" -> "ule";
            case "ule" -> "ugt";
            default -> throw new IllegalArgumentException(pred);
        };
    }

    /**
     * The fixed runtime's __spl_pow: a negative exponent gives 0; products wrap.
     */
    public static int pow(int base, int exponent) {
        int result = 1;
        if (exponent < 0) return 0;
        while (exponent != 0) {
            if ((exponent & 1) != 0) result *= base;
            base *= base;
            exponent >>>= 1;
        }
        return result;
    }
}
