package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Ty;
import impl.ir.Value;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Out-of-SSA for clang -O0 (run last): int and pointer phis that can share
 * one stack slot are replaced by that slot.
 *
 * clang -O0 keeps every value that crosses a block boundary in a stack slot
 * anyway, but a phi costs more than a variable in memory: a copy (load and
 * store) on every incoming edge, also where the value passes through
 * unchanged, and one more spill of the phi itself when it is used beyond its
 * block. A counter updated in a rarely taken branch thus costs several
 * memory operations per iteration; in a slot it costs nothing on the other
 * paths.
 *
 * A web is a set of phis connected through incoming values. It gets one slot
 * s if no two members are live at the same time: for each incoming edge
 * (v, p) of a member, the members live at the end of p are none (then
 * "store v, s" is placed at the end of p) or only v itself, a member (s holds
 * it already). Each block also gets at most one store per web. Then s always
 * holds the one live member, so every use of a member may load s.
 *
 * Afterwards a value v of block d that d stores into a slot (the last store
 * to that slot in d) is in the slot on the edges out of d. In a block whose
 * only predecessor is d, a use of v loads the slot instead, and a compare or
 * cheap arithmetic on such values is computed again there. v is then no
 * longer live out of d, which clang -O0 would pay for with a spill on every
 * pass through d (the exit of an unrolled loop uses the last step's values).
 */
public final class DemotePhis {

    private static final int MAX_LEVEL = 2;

    private DemotePhis() {}

    public static boolean run(Function f) {
        List<Instruction> phis = new ArrayList<>();
        for (BasicBlock b : f.blocks) {
            // i32: 普通整数变量，例如循环计数器。
            // ptr: 指针变量，例如上一个 PointerIv 创建的指针归纳变量。
            for (Instruction i : b.phis()) {
                if (i.ty == Ty.I32 || i.ty == Ty.PTR) phis.add(i);
            }
        }
        if (phis.isEmpty()) return false;
        // 通过 incoming value 相互连接的一组 phi 称为 web
        // 初始化并查集
        Map<Instruction, Instruction> parent = new HashMap<>();
        for (Instruction p : phis) parent.put(p, p);
        for (Instruction p : phis) {
            for (Value v : p.operands()) {
                if (v instanceof Instruction q && parent.containsKey(q)) union(
                    parent,
                    p,
                    q
                );
            }
        }
        // 构建最终分组
        Map<Instruction, List<Instruction>> webs = new LinkedHashMap<>();
        for (Instruction p : phis)
            webs.computeIfAbsent(find(parent, p), k -> new ArrayList<>()).add(
                p
            );
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        boolean changed = false;
        for (List<Instruction> web : webs.values()) {
            Map<BasicBlock, Value> stores = plan(web, preds);
            if (stores == null) continue;
            demote(f, web, stores);
            changed = true;
        }
        // 清理空基本块
        if (changed) {
            bypassEmptyBlocks(f);
            reloadAfter(f);
        }
        return changed;
    }

    /** Uses of values that the only predecessor left in slots load them (see the class comment). */
    /*
    D:
        %v = add i32 %x, 1
        store i32 %v, ptr %slot
        br i1 %cond, label %U, label %other

    U:
        %result = mul i32 %v, 2

        =>
    D:
        %v = add i32 %x, 1
        store i32 %v, ptr %slot
        br i1 %cond, label %U, label %other

    U:
        %reload = load i32, ptr %slot
        %result = mul i32 %reload, 2
    */
    private static void reloadAfter(Function f) {
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock u : f.blocks) {
            List<BasicBlock> ps = preds.get(u);
            // 要求唯一前驱
            if (ps == null || ps.size() != 1 || ps.get(0) == u) continue;
            BasicBlock d = ps.get(0);
            // 收集栈槽中的最新值
            Map<Instruction, Instruction> inSlot = new HashMap<>();
            for (Instruction i : d.insts) {
                if (
                    i.op != Op.STORE ||
                    !(i.op(1) instanceof Instruction s) ||
                    !isSlot(s)
                ) continue;
                inSlot.values().removeIf(x -> x == s);
                if (
                    i.op(0) instanceof Instruction v && v.block == d
                ) inSlot.put(v, s);
            }
            if (inSlot.isEmpty()) continue;
            Instruction first = u.insts.get(u.firstNonPhi());
            Map<Instruction, Instruction> memo = new HashMap<>();
            for (Instruction user : new ArrayList<>(u.insts)) {
                if (user.op == Op.PHI) continue;
                for (int k = 0; k < user.numOps(); k++) {
                    if (
                        !(user.op(k) instanceof Instruction v) || v.block != d
                    ) continue;
                    // 尝试重建跨块使用的值
                    Instruction r = rebuild(v, u, first, inSlot, memo, 0);
                    if (r != null) user.setOperand(k, r);
                }
            }
        }
        Dce.run(f);
    }

    /** v recomputed at 'before' in u from the slots holding d's values, or null. */
    /*
    D:
        %x = add i32 %a, 1
        store i32 %x, ptr %slot

        %cmp = icmp slt i32 %x, 100
        br label %U

    U:
        br i1 %cmp, label %A, label %B

        =>

    D:
        %x = add i32 %a, 1
        store i32 %x, ptr %slot
        br label %U

    U:
        %reload = load i32, ptr %slot
        %cmp2 = icmp slt i32 %reload, 100
        br i1 %cmp2, label %A, label %B
    */
    private static Instruction rebuild(
        Instruction v,
        BasicBlock u,
        Instruction before,
        Map<Instruction, Instruction> inSlot,
        Map<Instruction, Instruction> memo,
        int level
    ) {
        // 查询缓存
        Instruction done = memo.get(v);
        if (done != null) return done;
        Instruction r;
        // 优先从栈槽加载
        Instruction slot = inSlot.get(v);
        if (slot != null) {
            r = Instruction.load(v.ty, slot);
        } else if (
            level < MAX_LEVEL &&
            (v.op == Op.ICMP ||
                (v.op.isBinary() && v.op != Op.SDIV && v.op != Op.SREM))
        ) {
            r = v.copy();
            for (int k = 0; k < r.numOps(); k++) {
                if (
                    !(v.op(k) instanceof Instruction o) || o.block != v.block
                ) continue;
                Instruction c = rebuild(o, u, before, inSlot, memo, level + 1);
                if (c == null) {
                    r.dropOperands();
                    return null;
                }
                r.setOperand(k, c);
            }
        } else {
            return null;
        }
        u.insertBefore(before, r);
        memo.put(v, r);
        return r;
    }

    /** An i32 alloca only loaded and stored to directly (a slot of this pass). */
    private static boolean isSlot(Instruction s) {
        if (s.op != Op.ALLOCA || !"i32".equals(s.typeText)) return false;
        for (Instruction u : s.users) {
            if (
                u.op == Op.LOAD
                    ? u.op(0) != s
                    : u.op != Op.STORE || u.op(0) == s
            ) return false;
        }
        return true;
    }

    /** The store to place at the end of each block, or null if the web's members interfere. */
    private static Map<BasicBlock, Value> plan(
        List<Instruction> web,
        Map<BasicBlock, List<BasicBlock>> preds
    ) {
        // 计算每个 phi 的活跃范围
        Set<Instruction> members = new HashSet<>(web);
        Set<BasicBlock> homes = new HashSet<>();
        Map<Instruction, Set<BasicBlock>> liveOut = new HashMap<>();
        for (Instruction p : web) {
            if (!homes.add(p.block)) return null;
            liveOut.put(p, liveOut(p, preds));
        }
        Map<BasicBlock, Value> stores = new LinkedHashMap<>();
        for (Instruction p : web) {
            for (int k = 0; k < p.numOps(); k++) {
                Value v = p.op(k);
                BasicBlock from = p.targets.get(k);
                for (Instruction q : web) {
                    // 准备在 from 的末尾写入值 v，但另一个共享该栈槽的 phi 值 q 在这里仍然活跃，就不能执行这个优化。
                    if (q != v && liveOut.get(q).contains(from)) return null;
                }
                if (members.contains(v)) continue;
                Value previous = stores.putIfAbsent(from, v);
                if (
                    previous != null && !Simplify.same(previous, v)
                ) return null;
            }
        }
        return stores;
    }

    /** Blocks at whose end the phi is live (SSA liveness; a phi use counts at the end of its edge's source). */
    private static Set<BasicBlock> liveOut(
        Instruction phi,
        Map<BasicBlock, List<BasicBlock>> preds
    ) {
        BasicBlock home = phi.block;
        // 入口处需要这个值的基本块
        Set<BasicBlock> in = new HashSet<>();
        // 出口处需要这个值的基本块
        Set<BasicBlock> out = new HashSet<>();
        Deque<BasicBlock> work = new ArrayDeque<>();
        for (Instruction u : new LinkedHashSet<>(phi.users)) {
            if (u.op == Op.PHI) {
                for (int k = 0; k < u.numOps(); k++) {
                    if (
                        u.op(k) == phi &&
                        out.add(u.targets.get(k)) &&
                        u.targets.get(k) != home
                    ) work.push(u.targets.get(k));
                }
            } else if (u.block != home && in.add(u.block)) {
                for (BasicBlock q : preds.get(u.block)) {
                    if (out.add(q) && q != home) work.push(q);
                }
            }
        }
        while (!work.isEmpty()) {
            BasicBlock b = work.pop();
            if (!in.add(b)) continue;
            for (BasicBlock q : preds.get(b)) {
                if (out.add(q) && q != home) work.push(q);
            }
        }
        return out;
    }

    private static void demote(
        Function f,
        List<Instruction> web,
        Map<BasicBlock, Value> stores
    ) {
        Ty ty = web.get(0).ty;
        Instruction slot = Instruction.alloca(ty.text);
        f.entry().insert(0, slot);
        // 按计划插入 STORE
        for (Map.Entry<BasicBlock, Value> e : stores.entrySet()) {
            BasicBlock b = e.getKey();
            b.insertBefore(
                b.terminator(),
                Instruction.store(e.getValue(), slot)
            );
        }
        Set<Instruction> members = new HashSet<>(web);
        for (Instruction p : web) {
            // 按基本块收集使用者
            Map<BasicBlock, List<Instruction>> uses = new LinkedHashMap<>();
            for (Instruction u : new LinkedHashSet<>(p.users)) {
                if (!members.contains(u)) uses.computeIfAbsent(u.block, k ->
                    new ArrayList<>()
                ).add(u);
            }
            // 找到最早的使用位置
            for (Map.Entry<BasicBlock, List<Instruction>> e : uses.entrySet()) {
                BasicBlock b = e.getKey();
                Instruction first = null;
                for (Instruction u : e.getValue()) {
                    if (
                        first == null ||
                        b.insts.indexOf(u) < b.insts.indexOf(first)
                    ) first = u;
                }
                // 插入 LOAD 并替换使用者
                Instruction load = Instruction.load(ty, slot);
                b.insertBefore(first, load);
                for (Instruction u : e.getValue()) u.replaceOperand(p, load);
            }
        }
        for (Instruction p : web) p.erase();
    }

    /** Removes blocks left holding only a jump, where the target has no phis. */
    private static void bypassEmptyBlocks(Function f) {
        for (BasicBlock e : new ArrayList<>(f.blocks)) {
            if (
                e == f.entry() ||
                e.insts.size() != 1 ||
                e.terminator().op != Op.BR
            ) continue;
            BasicBlock target = e.terminator().targets.get(0);
            if (target == e || !target.phis().isEmpty()) continue;
            for (BasicBlock b : f.blocks) {
                Instruction t = b.terminator();
                if (t == null) continue;
                for (int k = 0; k < t.targets.size(); k++) {
                    if (t.targets.get(k) == e) t.targets.set(k, target);
                }
            }
            f.blocks.remove(e);
        }
        Cfg.foldBranches(f);
    }

    private static Instruction find(
        Map<Instruction, Instruction> parent,
        Instruction x
    ) {
        while (parent.get(x) != x) {
            parent.put(x, parent.get(parent.get(x)));
            x = parent.get(x);
        }
        return x;
    }

    private static void union(
        Map<Instruction, Instruction> parent,
        Instruction a,
        Instruction b
    ) {
        parent.put(find(parent, a), find(parent, b));
    }
}
