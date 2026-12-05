package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Early-exit vectorization of search loops that divide by their induction
 * variable (trial division: while (d * d <= x) { if (x % d == 0) ...; d++; }).
 *
 * Shape: an innermost loop whose header has one phi d (i32), updated to
 * d + s (constant s) on the only back edge, and whose blocks hold only i1/i32
 * arithmetic, compares, selects and branches. An iteration then depends on
 * nothing but d: it leaves through one of the exiting branches, or it
 * continues with d + s and has no other effect.
 *
 * A new loop in front of the header evaluates the exit conditions of the
 * iterations d, d+s, d+2s, d+3s in one vector kernel and skips ahead by 4s
 * while none of them holds. Otherwise the original loop runs from d and leaves
 * through the right exit within four iterations. Conditions of branches that
 * an iteration would not reach are evaluated too; they can only send control
 * to the original loop early.
 *
 * Division uses doubles, whose divider takes two lanes at once (the integer
 * divider takes one value at a time). For 32-bit a, b with b != 0 and a / b
 * not 2^31: |fl(a/b) - a/b| <= 2^-53 |a/b| <= 2^-22 / |b| < 1/|b|, and 1/|b|
 * is the least distance from a/b to an integer other than a/b. Hence
 * trunc(fl(a/b)) = trunc(a/b), and a % b == 0 iff fl(a/b) is an integer.
 * A step in which some lane may divide by 0 or -1 counts as a possible exit,
 * so a division that traps in the original program still runs, in the
 * original loop, and traps. Only in such lanes can fptosi give poison; it is
 * frozen, so the branch never depends on poison.
 */
public final class SkipAhead {
    private static final int LANES = 4;

    private final Function function;
    private final BasicBlock header;
    private final Set<BasicBlock> body;
    private final Instruction iv;
    private final long step;

    private SkipAhead(Function f, BasicBlock header, Set<BasicBlock> body, Instruction iv, long step) {
        this.function = f;
        this.header = header;
        this.body = body;
        this.iv = iv;
        this.step = step;
    }

    public static boolean run(Function f) {
        boolean changed = false;
        Set<BasicBlock> done = new HashSet<>();
        while (true) {
            SkipAhead loop = find(f, done);
            if (loop == null) return changed;
            done.add(loop.header);
            if (loop.transform()) changed = true;
        }
    }

    // ------------------------------------------------------------ matching

    private static SkipAhead find(Function f, Set<BasicBlock> done) {
        DomTree dom = new DomTree(f);
        for (BasicBlock latch : dom.rpo) {
            for (BasicBlock h : latch.successors()) {
                if (done.contains(h) || !dom.dominates(h, latch)) continue;
                SkipAhead loop = match(dom, h, latch);
                if (loop != null) return loop;
            }
        }
        return null;
    }

    private static SkipAhead match(DomTree dom, BasicBlock h, BasicBlock latch) {
        List<BasicBlock> preds = dom.preds.get(h);
        if (preds.size() != 2 || !preds.contains(latch) || preds.get(0) == preds.get(1)) return null;
        Set<BasicBlock> body = new HashSet<>(List.of(h));
        Deque<BasicBlock> work = new ArrayDeque<>();
        if (body.add(latch)) work.push(latch);
        while (!work.isEmpty()) {
            for (BasicBlock p : dom.preds.get(work.pop())) {
                if (!dom.isReachable(p)) continue;
                if (body.add(p)) work.push(p);
            }
        }
        List<Instruction> phis = h.phis();
        if (phis.size() != 1 || phis.get(0).ty != Ty.I32) return null;
        Instruction iv = phis.get(0);
        Long step = offset(iv, iv.incoming(latch));
        if (step == null || step == 0) return null;
        if (!acyclic(h, latch, body)) return null;
        boolean divides = false;
        for (BasicBlock b : body) {
            for (Instruction i : b.insts) {
                if (i.op == Op.PHI && i != iv) return null;
                if (!vectorizable(i, body)) return null;
                if ((i.op == Op.SDIV || i.op == Op.SREM) && !(i.op(1) instanceof Const)) divides = true;
            }
        }
        return divides ? new SkipAhead(dom.function, h, body, iv, step) : null;
    }

    /**
     * True if the body without the edge latch -> h has no cycle, so that an
     * iteration that takes no exit reaches the latch (no inner loop, also no
     * irreducible one).
     */
    private static boolean acyclic(BasicBlock h, BasicBlock latch, Set<BasicBlock> body) {
        Map<BasicBlock, Integer> pending = new HashMap<>();
        for (BasicBlock b : body) pending.put(b, 0);
        for (BasicBlock b : body) {
            for (BasicBlock s : b.successors()) {
                if (body.contains(s) && !(b == latch && s == h)) pending.merge(s, 1, Integer::sum);
            }
        }
        Deque<BasicBlock> ready = new ArrayDeque<>();
        for (BasicBlock b : body) {
            if (pending.get(b) == 0) ready.push(b);
        }
        int seen = 0;
        while (!ready.isEmpty()) {
            BasicBlock b = ready.pop();
            seen++;
            for (BasicBlock s : b.successors()) {
                if (body.contains(s) && !(b == latch && s == h) && pending.merge(s, -1, Integer::sum) == 0) {
                    ready.push(s);
                }
            }
        }
        return seen == body.size();
    }

    /** The constant c if v is d + c (or d - (-c)) for the induction variable d, else null. */
    private static Long offset(Instruction iv, Value v) {
        if (v == iv) return 0L;
        if (!(v instanceof Instruction n)) return null;
        if (n.op == Op.ADD && n.op(0) == iv && n.op(1) instanceof Const c) return c.value;
        if (n.op == Op.ADD && n.op(1) == iv && n.op(0) instanceof Const c) return c.value;
        if (n.op == Op.SUB && n.op(0) == iv && n.op(1) instanceof Const c) return Const.normalize(Ty.I32, -c.value);
        return null;
    }

    private static boolean vectorizable(Instruction i, Set<BasicBlock> body) {
        if (i.ty != Ty.I1 && i.ty != Ty.I32 && i.ty != Ty.VOID) return false;
        for (Value v : i.operands()) {
            if (v.ty != Ty.I1 && v.ty != Ty.I32) return false;
        }
        return switch (i.op) {
            case ADD, SUB, MUL, AND, OR, XOR, ICMP, SELECT, ZEXT, SEXT, TRUNC, PHI -> true;
            case SDIV, SREM -> i.ty == Ty.I32;
            case SHL, ASHR, LSHR -> i.op(1) instanceof Const c && c.value >= 0 && c.value < i.ty.bits();
            case BR -> body.contains(i.targets.get(0));
            case CONDBR -> body.contains(i.targets.get(0)) || body.contains(i.targets.get(1));
            default -> false;
        };
    }

    // ------------------------------------------------------------ rewriting

    private boolean transform() {
        BasicBlock pre = null;
        for (BasicBlock p : function.predecessors().get(header)) {
            if (!body.contains(p)) pre = p;
        }
        Kernel k = new Kernel();
        String exit = null;
        for (BasicBlock b : function.blocks) {
            if (!body.contains(b)) continue;
            Instruction t = b.terminator();
            if (t.op != Op.CONDBR) continue;
            boolean onTrue = !body.contains(t.targets.get(0));
            boolean onFalse = !body.contains(t.targets.get(1));
            if (!onTrue && !onFalse) continue;
            String c = k.value(t.op(0));
            if (onFalse) c = k.emit("xor <4 x i1> " + c + ", " + Kernel.splat(Ty.I1, 1));
            exit = exit == null ? c : k.emit("or <4 x i1> " + exit + ", " + c);
        }
        if (exit == null) return false;
        for (String fault : k.vectorFaults) exit = k.emit("or <4 x i1> " + exit + ", " + fault);
        String mask = k.emit("bitcast <4 x i1> " + exit + " to i" + LANES);
        String result = "icmp ne i" + LANES + " " + mask + ", 0";
        for (String fault : k.scalarFaults) result = "or i1 " + k.emit(result) + ", " + fault;
        k.text.append("%= = ").append(result);

        // skip:  dk = phi [init, pre], [dk + 4s, skip]
        //        any = kernel(dk, invariants...)
        //        br any, header, skip
        BasicBlock skip = function.newBlock(header.name + ".skip");
        Instruction dk = Instruction.phi(Ty.I32);
        skip.append(dk);
        List<Value> args = new ArrayList<>();
        args.add(dk);
        args.addAll(k.args.subList(1, k.args.size()));
        Instruction any = Instruction.kernel(Ty.I1, k.text.toString(), args);
        skip.append(any);
        Instruction next = Instruction.binary(Op.ADD, dk, Const.i32(LANES * step));
        skip.append(next);
        skip.append(Instruction.condbr(any, header, skip));
        dk.addIncoming(iv.incoming(pre), pre);
        dk.addIncoming(next, skip);
        function.blocks.add(function.blocks.indexOf(header), skip);

        List<BasicBlock> targets = pre.terminator().targets;
        for (int t = 0; t < targets.size(); t++) {
            if (targets.get(t) == header) targets.set(t, skip);
        }
        int slot = iv.targets.indexOf(pre);
        iv.setOperand(slot, dk);
        iv.targets.set(slot, skip);
        return true;
    }

    /**
     * LLVM text of the vector kernel. Operand k of the kernel instruction is
     * written {k}, its result %=, and its local values %.name; operand 0 is
     * the induction variable of lane 0.
     */
    private final class Kernel {
        final StringBuilder text = new StringBuilder();
        final List<Value> args = new ArrayList<>(List.of(iv));
        final Map<Value, String> vectors = new HashMap<>();
        final Map<Instruction, String[]> quotients = new HashMap<>();
        /** Possible division by 0 or -1: per lane (vector), or in some lane (scalar). */
        final List<String> vectorFaults = new ArrayList<>();
        final List<String> scalarFaults = new ArrayList<>();
        int temps;

        Kernel() {
            String d = splatArg(iv);
            StringBuilder offsets = new StringBuilder("<");
            for (int j = 0; j < LANES; j++) {
                if (j > 0) offsets.append(", ");
                offsets.append("i32 ").append(Const.normalize(Ty.I32, j * step));
            }
            vectors.put(iv, emit("add <4 x i32> " + d + ", " + offsets + ">"));
        }

        String emit(String rhs) {
            String name = "%.k" + (temps++);
            text.append(name).append(" = ").append(rhs).append('\n');
            return name;
        }

        static String vt(Ty ty) {
            return "<4 x " + ty.text + ">";
        }

        static String splat(Ty ty, long c) {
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

        private String splatArg(Value v) {
            String one = emit("insertelement " + vt(v.ty) + " poison, " + v.ty.text + " " + arg(v) + ", i32 0");
            return emit("shufflevector " + vt(v.ty) + " " + one + ", " + vt(v.ty) + " poison, <4 x i32> zeroinitializer");
        }

        String value(Value v) {
            String known = vectors.get(v);
            if (known != null) return known;
            String result;
            if (v instanceof Const c) {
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

        /** Records the lanes that may divide by 0 or -1 (where the original loop traps). */
        private void fault(Value divisor) {
            if (divisor instanceof Const c) {
                if (c.value == 0 || c.value == -1) scalarFaults.add("true");
                return;
            }
            Long offset = offset(iv, divisor);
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
}
