package impl.ir;

import java.util.ArrayList;
import java.util.List;

/**
 * Instruction buffer of one function.
 *
 * All allocas are collected into the entry block, so a local declared inside
 * a loop does not grow the stack on every iteration.
 *
 * The builder tracks whether the current basic block already ends with a
 * terminator (br or ret), which keeps every block well formed:
 * - starting a new label closes an open block with a fall-through br;
 * - an unconditional jump is dropped after a terminator (e.g. after return);
 * - an instruction emitted after a terminator (dead code after return) first
 *   opens a fresh block with no predecessors.
 */
public final class IRBuilder {
    private final List<String> allocas = new ArrayList<>();
    private final List<String> body = new ArrayList<>();
    private int counter;
    private String currentBlock = "entry";
    private boolean terminated;

    /** Unique SSA name; the base keeps the IR readable, e.g. %x.3 for variable x. */
    public String freshName(String base) {
        return "%" + base + "." + (++counter);
    }

    public String freshLabel(String base) {
        return base + "." + (++counter);
    }

    /** Reserves storage in the entry block and returns its address. */
    public String alloca(String llvmType, String base) {
        String address = freshName(base);
        allocas.add("  " + address + " = alloca " + llvmType);
        return address;
    }

    public void emit(String instruction) {
        if (terminated) startBlock(freshLabel("dead"));
        body.add("  " + instruction);
    }

    /** Emits "%tN = rhs" and returns %tN. */
    public String compute(String rhs) {
        String result = "%t" + (++counter);
        emit(result + " = " + rhs);
        return result;
    }

    public void startBlock(String label) {
        if (!terminated) body.add("  br label %" + label);
        body.add(label + ":");
        currentBlock = label;
        terminated = false;
    }

    public String currentBlock() {
        return currentBlock;
    }

    public void jump(String label) {
        if (terminated) return;
        body.add("  br label %" + label);
        terminated = true;
    }

    public void branch(String condition, String ifTrue, String ifFalse) {
        emit("br i1 " + condition + ", label %" + ifTrue + ", label %" + ifFalse);
        terminated = true;
    }

    public void ret(String typedOperand) {
        emit("ret " + typedOperand);
        terminated = true;
    }

    public void zero(String address, long size) {
        emit("call void @llvm.memset.p0.i64(ptr " + address + ", i8 0, i64 " + size + ", i1 false)");
    }

    /** memmove rather than memcpy: a = a copies a struct onto itself. */
    public void copy(String destination, String source, long size) {
        emit("call void @llvm.memmove.p0.p0.i64(ptr " + destination + ", ptr " + source
                + ", i64 " + size + ", i1 false)");
    }

    /** The complete function; a block still open at the end returns defaultReturn. */
    public String finish(String header, String defaultReturn) {
        if (!terminated) ret(defaultReturn);
        StringBuilder text = new StringBuilder(header).append(" {\nentry:\n");
        for (String line : allocas) text.append(line).append('\n');
        for (String line : body) text.append(line).append('\n');
        return text.append("}\n").toString();
    }
}
