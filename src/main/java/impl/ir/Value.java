package impl.ir;

import java.util.ArrayList;
import java.util.List;

/**
 * Anything an instruction can use as an operand. users holds one entry per
 * operand slot that refers to this value, so a value used twice by the same
 * instruction appears twice.
 */
public abstract class Value {

    public final Ty ty;
    public final List<Instruction> users = new ArrayList<>();

    protected Value(Ty ty) {
        this.ty = ty;
    }

    public void replaceAllUsesWith(Value replacement) {
        if (replacement == this) return;
        for (Instruction user : new ArrayList<>(users)) {
            user.replaceOperand(this, replacement);
        }
    }

    public boolean isConst() {
        return this instanceof Const;
    }
}
