package impl.ir;

import java.util.Arrays;
import java.util.List;

/**
 * Appends instructions to the current block of one function.
 *
 * All allocas are collected at the top of the entry block, so a local declared
 * inside a loop does not grow the stack on every iteration.
 *
 * The builder tracks whether the current block already ends with a terminator,
 * which keeps every block well formed: - starting a new block closes an open
 * block with a fall-through br; - an unconditional jump is dropped after a
 * terminator (e.g. after return); - an instruction emitted after a terminator
 * (dead code after return) first opens a fresh block with no predecessors,
 * removed later by the optimizer.
 */
public final class IRBuilder {

    private final Function function;
    private final Runtime runtime;
    private final BasicBlock entry;
    private BasicBlock current;
    private boolean terminated;
    private int allocaCount;

    public IRBuilder(Function function, Runtime runtime) {
        this.function = function;
        this.runtime = runtime;
        entry = new BasicBlock("entry");
        entry.parent = function;
        function.blocks.add(entry);
        current = entry;
    }

    public BasicBlock newBlock(String base) {
        return function.newBlock(base);
    }

    /** Reserves storage in the entry block and returns its address. */
    public Instruction alloca(String typeText) {
        Instruction a = Instruction.alloca(typeText);
        entry.insert(allocaCount++, a);
        return a;
    }

    public Instruction add(Instruction i) {
        if (terminated) startBlock(newBlock("dead"));
        current.append(i);
        return i;
    }

    public void startBlock(BasicBlock b) {
        if (!terminated) current.append(Instruction.br(b));
        function.blocks.add(b);
        current = b;
        terminated = false;
    }

    public BasicBlock currentBlock() {
        return current;
    }

    public void jump(BasicBlock target) {
        if (terminated) return;
        current.append(Instruction.br(target));
        terminated = true;
    }

    public void branch(Value condition, BasicBlock ifTrue, BasicBlock ifFalse) {
        add(Instruction.condbr(condition, ifTrue, ifFalse));
        terminated = true;
    }

    public void ret(Value v) {
        add(Instruction.ret(v));
        terminated = true;
    }

    /** A block still open at the end returns defaultReturn (null for void). */
    public void finish(Value defaultReturn) {
        if (!terminated) ret(defaultReturn);
    }

    // ------------------------------------------------------------ shorthands

    public Instruction binary(Instruction.Op op, Value a, Value b) {
        return add(Instruction.binary(op, a, b));
    }

    public Instruction icmp(String pred, Value a, Value b) {
        return add(Instruction.icmp(pred, a, b));
    }

    public Instruction zext(Value v, Ty to) {
        return add(Instruction.cast(Instruction.Op.ZEXT, v, to));
    }

    public Instruction load(Ty ty, Value ptr) {
        return add(Instruction.load(ty, ptr));
    }

    public void store(Value v, Value ptr) {
        add(Instruction.store(v, ptr));
    }

    public Instruction gep(String typeText, Value base, Value... indices) {
        return add(Instruction.gep(typeText, base, Arrays.asList(indices)));
    }

    public Instruction call(Function callee, List<Value> args) {
        return add(Instruction.call(callee, args));
    }

    public Instruction phi(Ty ty) {
        return add(Instruction.phi(ty));
    }

    public void zero(Value address, long size) {
        call(
            runtime.memset(),
            List.of(
                address,
                Const.of(Ty.I8, 0),
                Const.of(Ty.I64, size),
                Const.i1(false)
            )
        );
    }

    /** memmove rather than memcpy: a = a copies a struct onto itself. */
    public void copy(Value destination, Value source, long size) {
        call(
            runtime.memmove(),
            List.of(
                destination,
                source,
                Const.of(Ty.I64, size),
                Const.i1(false)
            )
        );
    }
}
