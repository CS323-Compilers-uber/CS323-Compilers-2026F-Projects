package impl.ir;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * A defined function (blocks, entry first) or an external declaration. As an
 * operand it is its address; calls refer to it through Instruction.callee.
 */
public final class Function extends Value {

    public final String name;
    public final Ty retTy;
    public final List<Argument> params = new ArrayList<>();
    public final List<BasicBlock> blocks = new ArrayList<>();
    public final boolean external;
    /** No side effects and no memory access: an unused call may be deleted. */
    public boolean pure;
    private int counter;

    public Function(String name, Ty retTy, boolean external) {
        super(Ty.PTR);
        this.name = name;
        this.retTy = retTy;
        this.external = external;
    }

    public Argument addParam(Ty ty, String hint) {
        Argument a = new Argument(ty, hint);
        a.parent = this;
        params.add(a);
        return a;
    }

    public BasicBlock entry() {
        return blocks.get(0);
    }

    /** A block with a fresh label; the caller decides where it goes in blocks. */
    public BasicBlock newBlock(String base) {
        BasicBlock b = new BasicBlock(base + "." + ++counter);
        b.parent = this;
        return b;
    }

    /**
     * Predecessor lists in block order; a block reached by two edges of one branch
     * is listed twice.
     */
    public Map<BasicBlock, List<BasicBlock>> predecessors() {
        Map<BasicBlock, List<BasicBlock>> preds = new LinkedHashMap<>();
        for (BasicBlock b : blocks) preds.put(b, new ArrayList<>());
        for (BasicBlock b : blocks) {
            for (BasicBlock s : b.successors()) preds.get(s).add(b);
        }
        return preds;
    }

    public int instructionCount() {
        int n = 0;
        for (BasicBlock b : blocks) n += b.insts.size();
        return n;
    }
}
