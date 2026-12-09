package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * The exit test of four iterations of a search loop at once, as the LLVM
 * vector code of a KERNEL instruction: bit j of its i32 result is set if the
 * iteration d + js may leave the loop.
 *
 * The condition of every exiting branch is computed for the four lanes, and
 * the lanes are or-ed. Conditions of branches that an iteration would not
 * reach are evaluated too; they can only send control to the original loop
 * early, which runs on from there.
 *
 * Division uses doubles, whose divider takes two lanes at once (the integer
 * divider takes one value at a time). For 32-bit a, b with b != 0 and a / b
 * not 2^31: |fl(a/b) - a/b| <= 2^-53 |a/b| <= 2^-22 / |b| < 1/|b|, and 1/|b|
 * is the least distance from a/b to an integer other than a/b. Hence
 * trunc(fl(a/b)) = trunc(a/b), and a % b == 0 iff fl(a/b) is an integer.
 * A lane that may divide by 0 or -1 counts as exiting (a step in which some
 * lane may, as exiting at d), so a division that traps in the original
 * program still runs, in the original loop, and traps. Only in such lanes can
 * fptosi give poison; it is frozen, so the branch never depends on poison.
 *
 * A load reads the four neighbors a[..][d+c], ..., a[..][d+c+3s] at once.
 * When they are not all inside the object (the element number of the lowest
 * in the whole object is compared with its size, as IfConvert's guard does),
 * it reads the start of the object instead and the step enters the original
 * loop at d. The loop writes no memory, so the lanes see what the original
 * iterations would read.
 *
 * In the text, operand k of the kernel instruction is written {k}, its
 * result %=, and its local values %.name; operand 0 is the induction
 * variable of lane 0.
 */
final class LaneKernel {
    private static final int LANES = SkipAhead.LANES;

    private final Instruction iv;
    private final Set<BasicBlock> body;
    private final long step;
    private final StringBuilder text = new StringBuilder();
    private final List<Value> args;
    private final Map<Value, String> vectors = new HashMap<>();
    private final Map<Instruction, String[]> quotients = new HashMap<>();
    /** Per lane: may divide by 0 or -1. Per step: may divide so in some lane, or a load leaves its object. */
    private final List<String> vectorFaults = new ArrayList<>();
    private final List<String> scalarFaults = new ArrayList<>();
    private int temps;

    private LaneKernel(SearchLoop loop) {
        this.iv = loop.iv;
        this.body = loop.body;
        this.step = loop.step;
        this.args = new ArrayList<>(List.of(iv));
    }

    /** The kernel of the loop's exit test, or null if no branch leaves the loop. */
    static LaneKernel build(SearchLoop loop) {
        LaneKernel k = new LaneKernel(loop);
        String exit = null;
        for (BasicBlock b : loop.function.blocks) {
            if (!k.body.contains(b)) continue;
            Instruction t = b.terminator();
            if (t.op != Op.CONDBR) continue;
            boolean onTrue = !k.body.contains(t.targets.get(0));
            boolean onFalse = !k.body.contains(t.targets.get(1));
            if (!onTrue && !onFalse) continue;
            String c = k.value(t.op(0));
            if (onFalse) c = k.emit("xor <4 x i1> " + c + ", " + splat(Ty.I1, 1));
            exit = exit == null ? c : k.emit("or <4 x i1> " + exit + ", " + c);
        }
        if (exit == null) return null;
        for (String fault : k.vectorFaults) exit = k.emit("or <4 x i1> " + exit + ", " + fault);
        // Bit j: lane j may exit. A step-wide fault sets bit 0 (enter at d).
        String mask = k.emit("bitcast <4 x i1> " + exit + " to i" + LANES);
        String result = "zext i" + LANES + " " + mask + " to i32";
        if (!k.scalarFaults.isEmpty()) {
            String fault = k.scalarFaults.get(0);
            for (int j = 1; j < k.scalarFaults.size(); j++) fault = k.emit("or i1 " + fault + ", " + k.scalarFaults.get(j));
            result = "or i32 " + k.emit(result) + ", " + k.emit("zext i1 " + fault + " to i32");
        }
        k.text.append("%= = ").append(result);
        return k;
    }

    /** The LLVM text of the kernel. */
    String text() {
        return text.toString();
    }

    /** The kernel's operands: the induction variable, then the values from outside the loop that the text uses. */
    List<Value> args() {
        return args;
    }

    /** d, d+s, d+2s, d+3s. */
    private String lanesOfIv() {
        String d = splatArg(iv);
        StringBuilder offsets = new StringBuilder("<");
        for (int j = 0; j < LANES; j++) {
            if (j > 0) offsets.append(", ");
            offsets.append("i32 ").append(Const.normalize(Ty.I32, j * step));
        }
        return emit("add <4 x i32> " + d + ", " + offsets + ">");
    }

    private String emit(String rhs) {
        String name = "%.k" + (temps++);
        text.append(name).append(" = ").append(rhs).append('\n');
        return name;
    }

    private static String vt(Ty ty) {
        return "<4 x " + ty.text + ">";
    }

    private static String splat(Ty ty, long c) {
        String lane = ty.text + " " + (ty == Ty.I1 ? (c != 0 ? "true" : "false") : Long.toString(c));
        return "<" + String.join(", ", Collections.nCopies(LANES, lane)) + ">";
    }

    private String arg(Value v) {
        int k = args.indexOf(v);
        if (k < 0) {
            k = args.size();
            args.add(v);
        }
        return "{" + k + "}";
    }

    private String scalar(Value v) {
        return v instanceof Const c ? Long.toString(c.value) : arg(v);
    }

    private String splatArg(Value v) {
        String one = emit("insertelement " + vt(v.ty) + " poison, " + v.ty.text + " " + arg(v) + ", i32 0");
        return emit("shufflevector " + vt(v.ty) + " " + one + ", " + vt(v.ty) + " poison, <4 x i32> zeroinitializer");
    }

    private String value(Value v) {
        String known = vectors.get(v);
        if (known != null) return known;
        String result;
        if (v == iv) {
            result = lanesOfIv();
        } else if (v instanceof Const c) {
            result = splat(c.ty, c.value);
        } else if (!(v instanceof Instruction i) || !body.contains(i.block)) {
            result = splatArg(v);
        } else {
            result = instruction(i);
        }
        vectors.put(v, result);
        return result;
    }

    private String instruction(Instruction i) {
        return switch (i.op) {
            case LOAD -> load(i);
            case SDIV -> quotient(i)[1];
            case SREM -> {
                String product = emit("mul <4 x i32> " + quotient(i)[1] + ", " + value(i.op(1)));
                yield emit("sub <4 x i32> " + value(i.op(0)) + ", " + product);
            }
            case ICMP -> {
                if ((i.pred.equals("eq") || i.pred.equals("ne")) && i.op(1) instanceof Const c && c.value == 0
                        && i.op(0) instanceof Instruction r && r.op == Op.SREM && body.contains(r.block)) {
                    // remainder zero iff the double quotient is an integer
                    String[] q = quotient(r);
                    String back = emit("sitofp <4 x i32> " + q[1] + " to <4 x double>");
                    yield emit("fcmp " + (i.pred.equals("eq") ? "oeq" : "une") + " <4 x double> " + back + ", " + q[0]);
                }
                yield emit("icmp " + i.pred + " " + vt(i.op(0).ty) + " " + value(i.op(0)) + ", " + value(i.op(1)));
            }
            case SELECT -> emit("select <4 x i1> " + value(i.op(0)) + ", " + vt(i.ty) + " " + value(i.op(1))
                    + ", " + vt(i.ty) + " " + value(i.op(2)));
            case ZEXT, SEXT, TRUNC -> emit(i.op.text + " " + vt(i.op(0).ty) + " " + value(i.op(0)) + " to " + vt(i.ty));
            case PHI -> throw new IllegalStateException("phi other than the induction variable");
            default -> emit(i.op.text + " " + vt(i.ty) + " " + value(i.op(0)) + ", " + value(i.op(1)));
        };
    }

    /** Lanes of a load of a[..][d + c]: one load of the four neighbors (see the class comment). */
    private String load(Instruction i) {
        Instruction p = (Instruction) i.op(0);
        List<Instruction> levels = SearchLoop.neighbors(i, body, iv, step);
        long low = SearchLoop.offset(iv, p.op(2)) + (step < 0 ? 1 - LANES : 0);
        String first = emit("add i32 {0}, " + Const.normalize(Ty.I32, low));
        // element number of the lowest of the four in the whole object
        String flat = first;
        String flatTy = "i32";
        long total = IfConvert.length(p.typeText);
        if (levels.size() > 1) {
            flat = null;
            flatTy = "i64";
            total = 1;
            for (Instruction level : levels) {
                long n = IfConvert.length(level.typeText);
                String index = emit("sext i32 " + (level == p ? first : scalar(level.op(2))) + " to i64");
                flat = flat == null ? index : emit("add i64 " + emit("mul i64 " + flat + ", " + n) + ", " + index);
                total *= n;
            }
        }
        String inside = emit("icmp ule " + flatTy + " " + flat + ", " + (total - LANES));
        scalarFaults.add(emit("xor i1 " + inside + ", true"));
        String address = emit("getelementptr " + p.typeText + ", ptr " + scalar(p.op(0)) + ", i32 0, i32 " + first);
        String safe = emit("select i1 " + inside + ", ptr " + address + ", ptr " + scalar(Alias.root(p)));
        String lanes = emit("load " + vt(i.ty) + ", ptr " + safe + ", align " + i.ty.bits() / 8);
        if (step > 0) return lanes;
        return emit("shufflevector " + vt(i.ty) + " " + lanes + ", " + vt(i.ty)
                + " poison, <4 x i32> <i32 3, i32 2, i32 1, i32 0>");
    }

    /** Records the lanes that may divide by 0 or -1 (where the original loop traps). */
    private void fault(Value divisor) {
        if (divisor instanceof Const c) {
            if (c.value == 0 || c.value == -1) scalarFaults.add("true");
            return;
        }
        Long offset = SearchLoop.offset(iv, divisor);
        if (offset != null && Math.abs(step) < 1 << 28) {
            // Lanes d + c + j*s, j < 4, include 0 or -1 only if d + c lies in
            // [-1 - 3s, 0] (s > 0) or in [-1, 3|s|] (s < 0): one unsigned compare.
            long span = (LANES - 1) * Math.abs(step);
            long shift = offset + 1 + (step > 0 ? span : 0);
            String moved = emit("add i32 {0}, " + Const.normalize(Ty.I32, shift));
            scalarFaults.add(emit("icmp ule i32 " + moved + ", " + (span + 1)));
            return;
        }
        if (!(divisor instanceof Instruction i) || !body.contains(i.block)) {
            String moved = emit("add i32 " + arg(divisor) + ", 1");
            scalarFaults.add(emit("icmp ule i32 " + moved + ", 1"));
            return;
        }
        String lanes = value(divisor);
        String zero = emit("icmp eq <4 x i32> " + lanes + ", zeroinitializer");
        String minusOne = emit("icmp eq <4 x i32> " + lanes + ", " + splat(Ty.I32, -1));
        vectorFaults.add(emit("or <4 x i1> " + zero + ", " + minusOne));
    }

    /** {double quotient, frozen i32 quotient} of a division. */
    private String[] quotient(Instruction div) {
        String[] known = quotients.get(div);
        if (known != null) return known;
        fault(div.op(1));
        String divisor = value(div.op(1));
        String a = emit("sitofp <4 x i32> " + value(div.op(0)) + " to <4 x double>");
        String b = emit("sitofp <4 x i32> " + divisor + " to <4 x double>");
        String q = emit("fdiv <4 x double> " + a + ", " + b);
        String t = emit("fptosi <4 x double> " + q + " to <4 x i32>");
        String[] result = {q, emit("freeze <4 x i32> " + t)};
        quotients.put(div, result);
        return result;
    }
}
