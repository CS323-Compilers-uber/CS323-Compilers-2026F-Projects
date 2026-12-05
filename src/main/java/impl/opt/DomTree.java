package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Dominator tree of the reachable blocks (Cooper, Harvey and Kennedy, "A
 * Simple, Fast Dominance Algorithm"): idom is refined over reverse postorder
 * until it no longer changes. Dominance queries use pre/post numbers of a
 * walk over the tree.
 */
public final class DomTree {
    public final Function function;
    public final List<BasicBlock> rpo = new ArrayList<>();
    public final Map<BasicBlock, List<BasicBlock>> preds;
    private final Map<BasicBlock, Integer> order = new HashMap<>();
    private final Map<BasicBlock, BasicBlock> idom = new HashMap<>();
    private final Map<BasicBlock, List<BasicBlock>> children = new HashMap<>();
    private final Map<BasicBlock, Integer> pre = new HashMap<>();
    private final Map<BasicBlock, Integer> post = new HashMap<>();

    public DomTree(Function f) {
        function = f;
        preds = f.predecessors();
        computeReversePostorder(f.entry());
        computeIdom();
        number();
    }

    private void computeReversePostorder(BasicBlock entry) {
        List<BasicBlock> postorder = new ArrayList<>();
        Set<BasicBlock> seen = new LinkedHashSet<>();
        Deque<BasicBlock> blocks = new ArrayDeque<>();
        Deque<Integer> next = new ArrayDeque<>();
        seen.add(entry);
        blocks.push(entry);
        next.push(0);
        while (!blocks.isEmpty()) {
            BasicBlock b = blocks.peek();
            int k = next.pop();
            List<BasicBlock> succ = b.successors();
            if (k < succ.size()) {
                next.push(k + 1);
                BasicBlock s = succ.get(k);
                if (seen.add(s)) {
                    blocks.push(s);
                    next.push(0);
                }
            } else {
                blocks.pop();
                postorder.add(b);
            }
        }
        for (int i = postorder.size() - 1; i >= 0; i--) {
            order.put(postorder.get(i), rpo.size());
            rpo.add(postorder.get(i));
        }
    }

    private void computeIdom() {
        BasicBlock entry = rpo.get(0);
        idom.put(entry, entry);
        boolean changed = true;
        while (changed) {
            changed = false;
            for (int i = 1; i < rpo.size(); i++) {
                BasicBlock b = rpo.get(i);
                BasicBlock candidate = null;
                for (BasicBlock p : preds.get(b)) {
                    if (!idom.containsKey(p)) continue;
                    candidate = candidate == null ? p : intersect(p, candidate);
                }
                if (candidate != idom.get(b)) {
                    idom.put(b, candidate);
                    changed = true;
                }
            }
        }
        for (BasicBlock b : rpo) children.put(b, new ArrayList<>());
        for (int i = 1; i < rpo.size(); i++) children.get(idom.get(rpo.get(i))).add(rpo.get(i));
    }

    private BasicBlock intersect(BasicBlock a, BasicBlock b) {
        while (a != b) {
            while (order.get(a) > order.get(b)) a = idom.get(a);
            while (order.get(b) > order.get(a)) b = idom.get(b);
        }
        return a;
    }

    private void number() {
        int counter = 0;
        Deque<BasicBlock> blocks = new ArrayDeque<>();
        Deque<Integer> next = new ArrayDeque<>();
        BasicBlock root = rpo.get(0);
        pre.put(root, counter++);
        blocks.push(root);
        next.push(0);
        while (!blocks.isEmpty()) {
            BasicBlock b = blocks.peek();
            int k = next.pop();
            List<BasicBlock> kids = children.get(b);
            if (k < kids.size()) {
                next.push(k + 1);
                BasicBlock c = kids.get(k);
                pre.put(c, counter++);
                blocks.push(c);
                next.push(0);
            } else {
                blocks.pop();
                post.put(b, counter++);
            }
        }
    }

    public boolean isReachable(BasicBlock b) {
        return order.containsKey(b);
    }

    /** Immediate dominator; null for the entry block. */
    public BasicBlock idom(BasicBlock b) {
        BasicBlock d = idom.get(b);
        return d == b ? null : d;
    }

    public List<BasicBlock> children(BasicBlock b) {
        return children.get(b);
    }

    /** a dominates b (every block dominates itself). */
    public boolean dominates(BasicBlock a, BasicBlock b) {
        return pre.get(a) <= pre.get(b) && post.get(b) <= post.get(a);
    }

    /** Dominance frontier of every reachable block. */
    public Map<BasicBlock, Set<BasicBlock>> frontiers() {
        Map<BasicBlock, Set<BasicBlock>> df = new HashMap<>();
        for (BasicBlock b : rpo) df.put(b, new LinkedHashSet<>());
        for (BasicBlock b : rpo) {
            List<BasicBlock> ps = preds.get(b);
            if (ps.size() < 2) continue;
            for (BasicBlock p : ps) {
                if (!isReachable(p)) continue;
                BasicBlock runner = p;
                while (runner != idom.get(b)) {
                    df.get(runner).add(b);
                    runner = idom.get(runner);
                }
            }
        }
        return df;
    }
}
