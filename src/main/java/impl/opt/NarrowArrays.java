package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.Function;
import impl.ir.Global;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Module;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.regex.Pattern;

/**
 * Narrowing of global int arrays whose elements always fit in a byte.
 *
 * A zero-initialized global "[N x i32]" (or "[N x [M x i32]]", ...) whose
 * address is only used to reach elements (GEPs, and selects/phis of such
 * addresses) that are loaded or stored as i32, and whose every stored value
 * fits one common byte representation, gets i8 elements. For [0, 255] use
 * zext so later passes see a non-negative value. For [-128, 127] use sext.
 * A store becomes trunc plus "store i8". Every element keeps its
 * value, so the program computes the same results, while the array takes a
 * quarter of the memory: a sieve's 40 MB flag array becomes 10 MB and fits
 * in the last-level cache, which matters when the loops over it are bound by
 * cache misses.
 *
 * A stored value fits a signed byte when it is a small constant, "x srem c" with |c| <= 128,
 * "x and c" with 0 <= c <= 127, a sext from i1/i8, a zext from i1, a value
 * loaded from the same array (by induction over the stores), or a select or
 * phi of fitting values.
 *
 * Runs once on the whole module after inlining, so calls that received the
 * array are gone, and before strength reduction rewrites "x srem 3".
 */
public final class NarrowArrays {
    private static final Pattern INT_ARRAY = Pattern.compile("(\\[\\d+ x )+i32\\]+");
    private static final Pattern INT_ELEMENTS = Pattern.compile("(\\[\\d+ x )*i32\\]*");

    private NarrowArrays() {}

    public static boolean run(Module m) {
        boolean changed = false;
        Map<Function, Ranges> ranges = new HashMap<>();
        for (int k = 0; k < m.globals.size(); k++) {
            Global g = m.globals.get(k);
            if (!"zeroinitializer".equals(g.initializer) || !INT_ARRAY.matcher(g.typeText).matches()) continue;
            Set<Instruction> derived = derivedAddresses(g);
            if (derived == null) continue;
            Op extension = extension(g, derived, ranges);
            if (extension == null) continue;
            Global narrow = new Global(g.name, narrowType(g.typeText), g.initializer);
            g.replaceAllUsesWith(narrow);
            m.globals.set(k, narrow);
            rewrite(narrow, derived, extension);
            changed = true;
        }
        return changed;
    }

    /** Addresses computed from g; null if g's address is used in any other way. */
    private static Set<Instruction> derivedAddresses(Global g) {
        Set<Instruction> derived = new LinkedHashSet<>();
        List<Value> work = new ArrayList<>(List.of(g));
        while (!work.isEmpty()) {
            Value p = work.remove(work.size() - 1);
            for (Instruction u : p.users) {
                switch (u.op) {
                    case GEP -> {
                        if (u.op(0) != p || !INT_ELEMENTS.matcher(u.typeText).matches()) return null;
                        for (int i = 1; i < u.numOps(); i++) if (u.op(i) == p) return null;
                        if (derived.add(u)) work.add(u);
                    }
                    case LOAD -> {
                        if (u.ty != Ty.I32) return null;
                    }
                    case STORE -> {
                        if (u.op(0) == p || u.op(1) != p || u.op(0).ty != Ty.I32) return null;
                    }
                    case SELECT -> {
                        if (u.op(0) == p) return null;
                        if (derived.add(u)) work.add(u);
                    }
                    case PHI -> {
                        if (derived.add(u)) work.add(u);
                    }
                    default -> {
                        return null;
                    }
                }
            }
        }
        // A select or phi of addresses must not mix in addresses of another object.
        for (Instruction d : derived) {
            if (d.op == Op.SELECT) {
                if (!isAddress(d.op(1), g, derived) || !isAddress(d.op(2), g, derived)) return null;
            } else if (d.op == Op.PHI) {
                for (Value v : d.operands()) if (!isAddress(v, g, derived)) return null;
            }
        }
        return derived;
    }

    private static boolean isAddress(Value v, Global g, Set<Instruction> derived) {
        return v == g || v instanceof Instruction i && derived.contains(i);
    }

    // The extension is uniform for the whole array, including its initial zeros.
    private static Op extension(Global g, Set<Instruction> derived, Map<Function, Ranges> ranges) {
        boolean signed = true, unsigned = true;
        List<Value> addresses = new ArrayList<>(derived);
        addresses.add(g);
        for (Value p : addresses) {
            for (Instruction u : p.users) {
                if (u.op != Op.STORE) continue;
                Ranges.Interval x = ranges.computeIfAbsent(u.block.parent, Ranges::of).at(u.op(0), u.block);
                unsigned &= x != null && x.lo() >= 0 && x.hi() <= 255;
                signed &= x != null && x.lo() >= -128 && x.hi() <= 127
                        || fits(u.op(0), g, derived, new HashSet<>());
                if (!signed && !unsigned) return null;
            }
        }
        return unsigned ? Op.ZEXT : Op.SEXT;
    }

    /** Does v lie in [-128, 127] on every execution? */
    private static boolean fits(Value v, Global g, Set<Instruction> derived, Set<Instruction> visiting) {
        if (v instanceof Const c) return c.value >= -128 && c.value <= 127;
        if (!(v instanceof Instruction i)) return false;
        return switch (i.op) {
            case SREM -> i.op(1) instanceof Const d && d.value != 0 && Math.abs(d.value) <= 128;
            case AND -> smallMask(i.op(0)) || smallMask(i.op(1));
            case SEXT -> i.op(0).ty == Ty.I1 || i.op(0).ty == Ty.I8;
            case ZEXT -> i.op(0).ty == Ty.I1;
            case LOAD -> isAddress(i.op(0), g, derived);
            case SELECT -> {
                if (!visiting.add(i)) yield true;
                yield fits(i.op(1), g, derived, visiting) && fits(i.op(2), g, derived, visiting);
            }
            case PHI -> {
                if (!visiting.add(i)) yield true;
                for (Value x : i.operands()) if (!fits(x, g, derived, visiting)) yield false;
                yield true;
            }
            default -> false;
        };
    }

    private static boolean smallMask(Value v) {
        return v instanceof Const c && c.value >= 0 && c.value <= 127;
    }

    private static String narrowType(String typeText) {
        return typeText.replaceFirst("i32(\\]*)$", "i8$1");
    }

    private static void rewrite(Global narrow, Set<Instruction> derived, Op extension) {
        for (Instruction d : derived) {
            if (d.op == Op.GEP) d.typeText = narrowType(d.typeText);
        }
        List<Value> addresses = new ArrayList<>(derived);
        addresses.add(narrow);
        for (Value p : addresses) {
            for (Instruction u : new ArrayList<>(p.users)) {
                if (u.block == null) continue;
                BasicBlock b = u.block;
                if (u.op == Op.LOAD) {
                    Instruction load = Instruction.load(Ty.I8, p);
                    Instruction ext = Instruction.cast(extension, load, Ty.I32);
                    b.insertBefore(u, load);
                    b.insertBefore(u, ext);
                    u.replaceAllUsesWith(ext);
                    u.erase();
                } else if (u.op == Op.STORE && u.op(1) == p) {
                    Value v = u.op(0);
                    Value small;
                    if (v instanceof Const c) {
                        small = Const.of(Ty.I8, c.value);
                    } else {
                        Instruction t = Instruction.cast(Op.TRUNC, v, Ty.I8);
                        b.insertBefore(u, t);
                        small = t;
                    }
                    b.insertBefore(u, Instruction.store(small, p));
                    u.erase();
                }
            }
        }
    }
}
