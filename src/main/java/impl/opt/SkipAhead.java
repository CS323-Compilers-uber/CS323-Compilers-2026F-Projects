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
import java.util.Objects;
import java.util.Set;

/**
 * Early-exit vectorization of search loops: trial division
 * (while (d * d <= x) { if (x % d == 0) ...; d++; }) and scans
 * (while (a[i] < pivot) i++).
 *
 * Shape: an innermost loop whose header has one phi d (i32), updated to
 * d + s (constant s) on the only back edge, and whose blocks hold only
 * i1/i8/i32 arithmetic, compares, selects, branches and loads of array
 * elements a[..][d + c] (then s = 1 or -1). An iteration then depends on
 * nothing but d: it leaves through one of the exiting branches, or it
 * continues with d + s and has no other effect. Loops that divide by a
 * variable or load are taken.
 *
 * A new loop in front of the header evaluates the exit conditions of the
 * iterations d, d+s, d+2s, d+3s in one vector kernel and skips ahead by 4s
 * while none of them holds. Otherwise it enters the original loop at the
 * first lane j whose condition holds, with d + js, and the original loop
 * leaves through the right exit, normally at once. That branch is easy to
 * predict, whereas a scan's own exit test goes either way at random.
 * Conditions of branches that an iteration would not reach are evaluated too;
 * they can only send control to the original loop early, which runs on from
 * there.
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
 * Un-peeling: the front end turns while (c) S into if (c) do S while (c), so
 * a scan has a second random branch, the guard, in front of the loop. When
 * the block before the header ends in "br c0, header, E", the loop's only
 * exit goes to E when the loop's test c fails, and c0 and the values E gets
 * from the guard equal c and the values E gets from the loop with d + s
 * replaced by the header's start value d0 (every instruction of the loop but
 * d and d + s being part of these), then the guard is the loop's iteration
 * at d0 - s. The guard then jumps to the header with d = d0 - s, and the loop
 * alone tests. A load in c0 must be in the guard's block with no store or
 * call after it, so it reads what the loop's first load reads.
 */
public final class SkipAhead {
    private static final int LANES = 4;
    /** Nibble m: the lowest set bit of the 4-bit mask m, or 4 for m = 0. */
    private static final long FIRST_LANE = firstLaneTable();

    private final Function function;
    private final BasicBlock header;
    private final BasicBlock latch;
    private final Set<BasicBlock> body;
    private final Instruction iv;
    private final long step;

    private SkipAhead(Function f, BasicBlock header, BasicBlock latch, Set<BasicBlock> body, Instruction iv,
            long step) {
        this.function = f;
        this.header = header;
        this.latch = latch;
        this.body = body;
        this.iv = iv;
        this.step = step;
    }

    public static boolean run(Function f) {
        boolean changed = false;
        Set<BasicBlock> done = new HashSet<>();
        while (true) {
            SkipAhead loop = find(f, done);
            if (loop == null) break;
            done.add(loop.header);
            if (loop.transform()) changed = true;
        }
        // an un-peeled guard's test is dead
        if (changed) Dce.run(f);
        return changed;
    }

    private static long firstLaneTable() {
        long table = 0;
        for (int m = 0; m < 1 << LANES; m++) {
            long lane = m == 0 ? LANES : Integer.numberOfTrailingZeros(m);
            table |= lane << (4 * m);
        }
        return table;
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
        boolean worth = false;
        for (BasicBlock b : body) {
            for (Instruction i : b.insts) {
                if (i.op == Op.PHI && i != iv) return null;
                if (!vectorizable(i, body, iv, step)) return null;
                if ((i.op == Op.SDIV || i.op == Op.SREM) && !(i.op(1) instanceof Const) || i.op == Op.LOAD) worth = true;
            }
        }
        return worth ? new SkipAhead(dom.function, h, latch, body, iv, step) : null;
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

    private static boolean lane(Ty ty) {
        return ty == Ty.I1 || ty == Ty.I8 || ty == Ty.I32;
    }

    private static boolean vectorizable(Instruction i, Set<BasicBlock> body, Instruction iv, long step) {
        // An address; in the loop only a load can use it (no other instruction takes a pointer here).
        if (i.op == Op.GEP) return true;
        if (i.op == Op.LOAD) return neighbors(i, body, iv, step) != null;
        if (!lane(i.ty) && i.ty != Ty.VOID) return false;
        for (Value v : i.operands()) {
            if (!lane(v.ty)) return false;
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

    /**
     * The array levels of a load of a[..][d + c] (s = 1 or -1) whose other
     * indices are loop-invariant, from an object of at least four elements;
     * null for any other load.
     */
    private static List<Instruction> neighbors(Instruction load, Set<BasicBlock> body, Instruction iv, long step) {
        if ((load.ty != Ty.I32 && load.ty != Ty.I8) || Math.abs(step) != 1) return null;
        if (!(load.op(0) instanceof Instruction p) || p.op != Op.GEP) return null;
        List<Instruction> levels = IfConvert.arrayLevels(p);
        if (levels == null || levels.isEmpty() || levels.get(levels.size() - 1) != p) return null;
        if (!IfConvert.element(p.typeText).equals(load.ty.text) || offset(iv, p.op(2)) == null) return null;
        if (p.op(0) instanceof Instruction base && body.contains(base.block)) return null;
        long total = 1;
        for (Instruction level : levels) {
            total *= IfConvert.length(level.typeText);
            if (total > 1L << 40) return null;
        }
        return total >= LANES ? levels : null;
    }

    private static boolean same(Value a, Value b) {
        return a == b || a instanceof Const x && b instanceof Const y && x.ty == y.ty && x.value == y.value;
    }

    // ------------------------------------------------------------ rewriting

    private boolean transform() {
        BasicBlock pre = null;
        for (BasicBlock p : function.predecessors().get(header)) {
            if (!body.contains(p)) pre = p;
        }
        unpeel(pre);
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
        // Bit j: lane j may exit. A step-wide fault sets bit 0 (enter at d).
        String mask = k.emit("bitcast <4 x i1> " + exit + " to i" + LANES);
        String result = "zext i" + LANES + " " + mask + " to i32";
        if (!k.scalarFaults.isEmpty()) {
            String fault = k.scalarFaults.get(0);
            for (int j = 1; j < k.scalarFaults.size(); j++) fault = k.emit("or i1 " + fault + ", " + k.scalarFaults.get(j));
            result = "or i32 " + k.emit(result) + ", " + k.emit("zext i1 " + fault + " to i32");
        }
        k.text.append("%= = ").append(result);

        // skip:   dk = phi [d0, pre], [next, skip]
        //         mask = kernel(dk, invariants...)
        //         next = dk + 4s
        //         br mask == 0, skip, found
        // found:  lane = lowest set bit of mask (nibble 'mask' of FIRST_LANE)
        //         br header                        (the header's d is dk + lane * s)
        // The back edge does not wait for the kernel (next depends on dk only),
        // and the lane is found only on the way out.
        BasicBlock skip = function.newBlock(header.name + ".skip");
        Instruction dk = Instruction.phi(Ty.I32);
        skip.append(dk);
        List<Value> args = new ArrayList<>();
        args.add(dk);
        args.addAll(k.args.subList(1, k.args.size()));
        Instruction lanes = Instruction.kernel(Ty.I32, k.text.toString(), args);
        skip.append(lanes);
        Instruction next = Instruction.binary(Op.ADD, dk, Const.i32(LANES * step));
        skip.append(next);
        Instruction stay = Instruction.icmp("eq", lanes, Const.i32(0));
        skip.append(stay);
        BasicBlock found = function.newBlock(header.name + ".found");
        skip.append(Instruction.condbr(stay, skip, found));
        Instruction shift = Instruction.cast(Op.ZEXT, Instruction.binary(Op.SHL, lanes, Const.i32(2)), Ty.I64);
        found.append((Instruction) shift.op(0));
        found.append(shift);
        Instruction nibble = Instruction.binary(Op.LSHR, Const.of(Ty.I64, FIRST_LANE), shift);
        found.append(nibble);
        Instruction low = Instruction.cast(Op.TRUNC, nibble, Ty.I32);
        found.append(low);
        Instruction lane = Instruction.binary(Op.AND, low, Const.i32(15));
        found.append(lane);
        Value moved = lane;
        if (Math.abs(step) != 1) {
            Instruction scaled = Instruction.binary(Op.MUL, lane, Const.i32(Math.abs(step)));
            found.append(scaled);
            moved = scaled;
        }
        Instruction entry = Instruction.binary(step > 0 ? Op.ADD : Op.SUB, dk, moved);
        found.append(entry);
        found.append(Instruction.br(header));
        dk.addIncoming(iv.incoming(pre), pre);
        dk.addIncoming(next, skip);
        function.blocks.add(function.blocks.indexOf(header), skip);
        function.blocks.add(function.blocks.indexOf(header), found);

        List<BasicBlock> targets = pre.terminator().targets;
        for (int t = 0; t < targets.size(); t++) {
            if (targets.get(t) == header) targets.set(t, skip);
        }
        int slot = iv.targets.indexOf(pre);
        iv.setOperand(slot, entry);
        iv.targets.set(slot, found);
        return true;
    }

    /** Un-peels the guard of a rotated loop (see the class comment); true if it did. */
    private boolean unpeel(BasicBlock pre) {
        Instruction guard = pre.terminator();
        if (guard.op != Op.CONDBR || guard.targets.get(0) == guard.targets.get(1)) return false;
        int in = guard.targets.indexOf(header);
        if (in < 0) return false;
        BasicBlock out = guard.targets.get(1 - in);
        if (body.contains(out)) return false;
        Instruction test = null;
        for (BasicBlock b : body) {
            Instruction t = b.terminator();
            for (BasicBlock s : t.targets) {
                if (body.contains(s)) continue;
                if (test != null && test != t) return false;
                test = t;
            }
        }
        if (test == null || test.op != Op.CONDBR) return false;
        int stay = body.contains(test.targets.get(0)) ? 0 : 1;
        if (stay != in || !body.contains(test.targets.get(stay)) || test.targets.get(1 - stay) != out) return false;
        Value start = iv.incoming(pre);
        Instruction next = (Instruction) iv.incoming(latch);
        Matcher m = new Matcher(pre, start, next);
        if (!m.eq(guard.op(0), test.op(0))) return false;
        for (Instruction phi : out.phis()) {
            Value fromGuard = phi.incoming(pre);
            Value fromLoop = phi.incoming(test.block);
            if (fromGuard == null || fromLoop == null || !m.eq(fromGuard, fromLoop)) return false;
        }
        for (BasicBlock b : body) {
            for (Instruction i : b.insts) {
                if (i != iv && i != next && !i.isTerminator() && !m.pairs.containsKey(i)) return false;
            }
        }
        // d0 - s, folded into d0 = x + c
        Value before;
        if (start instanceof Const c) {
            before = Const.i32(c.value - step);
        } else if (start instanceof Instruction a && a.op == Op.ADD && a.op(1) instanceof Const c) {
            long folded = Const.normalize(Ty.I32, c.value - step);
            before = folded == 0 ? a.op(0) : Instruction.binary(Op.ADD, a.op(0), Const.i32(folded));
        } else {
            before = Instruction.binary(Op.ADD, start, Const.i32(-step));
        }
        if (before instanceof Instruction i && i.block == null) pre.insertBefore(guard, i);
        guard.erase();
        pre.append(Instruction.br(header));
        for (Instruction phi : out.phis()) phi.removeIncoming(pre);
        iv.setOperand(iv.targets.indexOf(pre), before);
        return true;
    }

    /** Pairs guard values g with loop values l that are equal when the loop's d + s is the guard's d0. */
    private final class Matcher {
        final BasicBlock guard;
        final Value start;
        final Instruction next;
        final Map<Instruction, Instruction> pairs = new HashMap<>();

        Matcher(BasicBlock guard, Value start, Instruction next) {
            this.guard = guard;
            this.start = start;
            this.next = next;
        }

        boolean eq(Value g, Value l) {
            if (l == next) return same(g, start);
            if (l == iv) return false;
            if (!(l instanceof Instruction li) || !body.contains(li.block)) return same(g, l);
            Instruction known = pairs.get(li);
            if (known != null) return known == g;
            if (!(g instanceof Instruction gi) || gi.op != li.op || gi.ty != li.ty || gi.numOps() != li.numOps()
                    || !Objects.equals(gi.pred, li.pred) || !Objects.equals(gi.typeText, li.typeText)) {
                return false;
            }
            if (li.op == Op.PHI || li.op == Op.CALL || li.op == Op.KERNEL || li.isTerminator()) return false;
            if (li.op == Op.LOAD && !unclobbered(gi)) return false;
            for (int k = 0; k < li.numOps(); k++) {
                if (!eq(gi.op(k), li.op(k))) return false;
            }
            pairs.put(li, gi);
            return true;
        }

        /** A load in the guard's block with no store or call after it. */
        private boolean unclobbered(Instruction load) {
            if (load.block != guard) return false;
            List<Instruction> insts = guard.insts;
            for (int j = insts.indexOf(load) + 1; j < insts.size(); j++) {
                Op op = insts.get(j).op;
                if (op == Op.STORE || op == Op.CALL || op == Op.KERNEL) return false;
            }
            return true;
        }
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
        /** Per lane: may divide by 0 or -1. Per step: may divide so in some lane, or a load leaves its object. */
        final List<String> vectorFaults = new ArrayList<>();
        final List<String> scalarFaults = new ArrayList<>();
        int temps;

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

        private String scalar(Value v) {
            return v instanceof Const c ? Long.toString(c.value) : arg(v);
        }

        private String splatArg(Value v) {
            String one = emit("insertelement " + vt(v.ty) + " poison, " + v.ty.text + " " + arg(v) + ", i32 0");
            return emit("shufflevector " + vt(v.ty) + " " + one + ", " + vt(v.ty) + " poison, <4 x i32> zeroinitializer");
        }

        String value(Value v) {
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
            List<Instruction> levels = neighbors(i, body, iv, step);
            long low = offset(iv, p.op(2)) + (step < 0 ? 1 - LANES : 0);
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
