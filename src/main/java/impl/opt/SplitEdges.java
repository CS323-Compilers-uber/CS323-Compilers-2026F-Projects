package impl.opt;

import impl.ir.BasicBlock;
import impl.ir.Function;
import impl.ir.Instruction;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * Splits critical edges into blocks with phis (run last, after all CFG
 * clean-up, which would undo it).
 *
 * clang -O0 does not split critical edges: the copies that implement a phi
 * are placed at the end of the predecessor, before its conditional branch, so
 * they run on both outgoing paths. For a loop whose latch also exits, the
 * copies feeding the exit block's phis would run on every iteration. A block
 * on the edge makes them run only when the edge is taken. Loop back edges
 * (to a block that dominates the source) are left alone: their copies are
 * needed on every iteration anyway, and a split would only add a jump.
 */
public final class SplitEdges {
    private SplitEdges() {}

    public static void run(Function f) {
        DomTree dom = new DomTree(f);
        Map<BasicBlock, List<BasicBlock>> preds = f.predecessors();
        for (BasicBlock b : new ArrayList<>(f.blocks)) {
            Instruction term = b.terminator();
            if (term == null || term.targets.size() < 2) continue;
            for (int k = 0; k < term.targets.size(); k++) {
                BasicBlock s = term.targets.get(k);
                if (s.phis().isEmpty() || preds.get(s).size() < 2) continue;
                if (dom.dominates(s, b)) continue;
                BasicBlock edge = f.newBlock(b.name + ".to." + s.name);
                edge.append(Instruction.br(s));
                f.blocks.add(f.blocks.indexOf(s), edge);
                term.targets.set(k, edge);
                s.replacePhiIncomingBlock(b, edge);
            }
        }
    }
}
