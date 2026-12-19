package impl.ir;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/**
 * One LLVM instruction. Operands live in ops; branch successors and phi
 * incoming blocks live in targets (for a phi, targets.get(i) is the block that
 * ops.get(i) comes from).
 */
public final class Instruction extends Value {

    public enum Op {
        ADD("add"),
        SUB("sub"),
        MUL("mul"),
        SDIV("sdiv"),
        SREM("srem"),
        SHL("shl"),
        ASHR("ashr"),
        LSHR("lshr"),
        AND("and"),
        OR("or"),
        XOR("xor"),
        ICMP("icmp"),
        ZEXT("zext"),
        SEXT("sext"),
        TRUNC("trunc"),
        SELECT("select"),
        PHI("phi"),
        ALLOCA("alloca"),
        LOAD("load"),
        STORE("store"),
        GEP("getelementptr"),
        CALL("call"),
        BR("br"),
        CONDBR("br"),
        RET("ret"),
        /** Pure LLVM text with several lines (vector code); see kernel. */
        KERNEL("kernel");

        public final String text;

        Op(String text) {
            this.text = text;
        }

        public boolean isBinary() {
            return ordinal() <= XOR.ordinal();
        }

        public boolean isCast() {
            return this == ZEXT || this == SEXT || this == TRUNC;
        }

        public boolean isTerminator() {
            return this == BR || this == CONDBR || this == RET;
        }

        public boolean isCommutative() {
            return (
                this == ADD ||
                this == MUL ||
                this == AND ||
                this == OR ||
                this == XOR
            );
        }
    }

    public final Op op;
    private final List<Value> ops = new ArrayList<>();
    public final List<BasicBlock> targets = new ArrayList<>();
    /** icmp predicate (eq, ne, slt, ...). */
    public String pred;
    /** Allocated type of an alloca, source element type of a GEP. */
    public String typeText;
    public Function callee;
    /**
     * Lines of a KERNEL: operand k is written {k}, the result %=, and local values
     * %.name (printed with the result's name as prefix).
     */
    public String kernel;
    public BasicBlock block;

    private Instruction(Op op, Ty ty) {
        super(ty);
        this.op = op;
    }

    // ------------------------------------------------------------ operands

    public int numOps() {
        return ops.size();
    }

    public Value op(int i) {
        return ops.get(i);
    }

    public List<Value> operands() {
        return Collections.unmodifiableList(ops);
    }

    public void addOperand(Value v) {
        ops.add(v);
        v.users.add(this);
    }

    public void setOperand(int i, Value v) {
        Value old = ops.get(i);
        if (old == v) return;
        old.users.remove(this);
        ops.set(i, v);
        v.users.add(this);
    }

    public void replaceOperand(Value old, Value v) {
        for (int i = 0; i < ops.size(); i++) {
            if (ops.get(i) == old) setOperand(i, v);
        }
    }

    public void removeOperand(int i) {
        ops.get(i).users.remove(this);
        ops.remove(i);
    }

    public void dropOperands() {
        for (Value v : ops) v.users.remove(this);
        ops.clear();
    }

    /**
     * Unlinks the instruction from its block and from the users of its operands.
     */
    public void erase() {
        dropOperands();
        if (block != null) block.insts.remove(this);
        block = null;
    }

    // ------------------------------------------------------------ phi

    public void addIncoming(Value v, BasicBlock from) {
        addOperand(v);
        targets.add(from);
    }

    public Value incoming(BasicBlock from) {
        int i = targets.indexOf(from);
        return i < 0 ? null : ops.get(i);
    }

    public void removeIncoming(BasicBlock from) {
        // target和from一一对应(index)
        int i = targets.indexOf(from);
        if (i < 0) return;
        removeOperand(i);
        targets.remove(i);
    }

    // ------------------------------------------------------------ properties

    public boolean isTerminator() {
        return op.isTerminator();
    }

    /** Writes memory, transfers control, or calls a function that might. */
    public boolean hasSideEffects() {
        return switch (op) {
            case STORE, BR, CONDBR, RET -> true;
            case CALL -> !callee.pure;
            default -> false;
        };
    }

    /** Result depends only on the operands (no memory, no control flow). */
    public boolean isPureValue() {
        return (
            op.isBinary() ||
            op.isCast() ||
            op == Op.ICMP ||
            op == Op.SELECT ||
            op == Op.GEP ||
            (op == Op.CALL && callee.pure)
        );
    }

    // ------------------------------------------------------------ factories

    public static Instruction binary(Op op, Value a, Value b) {
        Instruction i = new Instruction(op, a.ty);
        i.addOperand(a);
        i.addOperand(b);
        return i;
    }

    public static Instruction icmp(String pred, Value a, Value b) {
        Instruction i = new Instruction(Op.ICMP, Ty.I1);
        i.pred = pred;
        i.addOperand(a);
        i.addOperand(b);
        return i;
    }

    public static Instruction cast(Op op, Value v, Ty to) {
        Instruction i = new Instruction(op, to);
        i.addOperand(v);
        return i;
    }

    public static Instruction select(Value c, Value a, Value b) {
        Instruction i = new Instruction(Op.SELECT, a.ty);
        i.addOperand(c);
        i.addOperand(a);
        i.addOperand(b);
        return i;
    }

    public static Instruction phi(Ty ty) {
        return new Instruction(Op.PHI, ty);
    }

    public static Instruction alloca(String typeText) {
        Instruction i = new Instruction(Op.ALLOCA, Ty.PTR);
        i.typeText = typeText;
        return i;
    }

    public static Instruction load(Ty ty, Value ptr) {
        Instruction i = new Instruction(Op.LOAD, ty);
        i.addOperand(ptr);
        return i;
    }

    public static Instruction store(Value v, Value ptr) {
        Instruction i = new Instruction(Op.STORE, Ty.VOID);
        i.addOperand(v);
        i.addOperand(ptr);
        return i;
    }

    public static Instruction gep(
        String typeText,
        Value base,
        List<Value> indices
    ) {
        Instruction i = new Instruction(Op.GEP, Ty.PTR);
        i.typeText = typeText;
        i.addOperand(base);
        for (Value index : indices) i.addOperand(index);
        return i;
    }

    public static Instruction call(Function callee, List<Value> args) {
        Instruction i = new Instruction(Op.CALL, callee.retTy);
        i.callee = callee;
        for (Value arg : args) i.addOperand(arg);
        return i;
    }

    public static Instruction br(BasicBlock target) {
        Instruction i = new Instruction(Op.BR, Ty.VOID);
        i.targets.add(target);
        return i;
    }

    public static Instruction condbr(
        Value c,
        BasicBlock ifTrue,
        BasicBlock ifFalse
    ) {
        Instruction i = new Instruction(Op.CONDBR, Ty.VOID);
        i.addOperand(c);
        i.targets.add(ifTrue);
        i.targets.add(ifFalse);
        return i;
    }

    public static Instruction ret(Value v) {
        Instruction i = new Instruction(Op.RET, Ty.VOID);
        if (v != null) i.addOperand(v);
        return i;
    }

    public static Instruction kernel(Ty ty, String text, List<Value> args) {
        Instruction i = new Instruction(Op.KERNEL, ty);
        i.kernel = text;
        for (Value arg : args) i.addOperand(arg);
        return i;
    }

    /**
     * A copy with the same operands; the caller remaps operands and targets as
     * needed.
     */
    public Instruction copy() {
        Instruction c = new Instruction(op, ty);
        c.pred = pred;
        c.typeText = typeText;
        c.callee = callee;
        c.kernel = kernel;
        for (Value v : ops) c.addOperand(v);
        c.targets.addAll(targets);
        return c;
    }
}
