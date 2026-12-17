package impl.ir;

import java.util.ArrayList;
import java.util.List;

/**
 * A label and its instructions; a finished block ends with exactly one
 * terminator.
 */
public final class BasicBlock {

    public final String name;
    public Function parent;
    public final List<Instruction> insts = new ArrayList<>();

    public BasicBlock(String name) {
        this.name = name;
    }

    public void append(Instruction i) {
        i.block = this;
        insts.add(i);
    }

    public void insert(int index, Instruction i) {
        i.block = this;
        insts.add(index, i);
    }

    public void insertBefore(Instruction before, Instruction i) {
        insert(insts.indexOf(before), i);
    }

    public Instruction terminator() {
        if (insts.isEmpty()) return null;
        Instruction last = insts.get(insts.size() - 1);
        return last.isTerminator() ? last : null;
    }

    public List<BasicBlock> successors() {
        Instruction t = terminator();
        return t == null ? List.of() : t.targets;
    }

    public List<Instruction> phis() {
        List<Instruction> result = new ArrayList<>();
        for (Instruction i : insts) {
            if (i.op != Instruction.Op.PHI) break;
            result.add(i);
        }
        return result;
    }

    public int firstNonPhi() {
        int k = 0;
        while (k < insts.size() && insts.get(k).op == Instruction.Op.PHI) k++;
        return k;
    }

    /** Replaces "from" by "to" in the incoming blocks of this block's phis. */
    public void replacePhiIncomingBlock(BasicBlock from, BasicBlock to) {
        for (Instruction phi : phis()) {
            for (int k = 0; k < phi.targets.size(); k++) {
                if (phi.targets.get(k) == from) phi.targets.set(k, to);
            }
        }
    }

    @Override
    public String toString() {
        return name;
    }
}
