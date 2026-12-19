package impl.gen;

import generated.Splc;
import generated.SplcBaseVisitor;
import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.IRBuilder;
import impl.ir.Instruction;
import impl.ir.Instruction.Op;
import impl.ir.Runtime;
import impl.ir.Ty;
import impl.ir.Value;
import impl.scope.Scope;
import impl.scope.Symbol;
import impl.types.SplType;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.function.Supplier;

/**
 * Translates expressions. visit() returns the rvalue of an expression;
 * location() returns the address of an lvalue (variable, parenthesized lvalue,
 * array element, struct field). Operands are evaluated left to right.
 */
public final class ExpressionGenerator extends SplcBaseVisitor<TypedValue> {

    private static final Value ZERO = Const.i32(0);

    private final IRBuilder builder;
    private final Runtime runtime;
    private final Supplier<Scope> scope;

    public ExpressionGenerator(
        IRBuilder builder,
        Runtime runtime,
        Supplier<Scope> scope
    ) {
        this.builder = builder;
        this.runtime = runtime;
        this.scope = scope;
    }

    public TypedValue emit(Splc.ExpressionContext ctx) {
        return visit(ctx);
    }

    /** i1 truth value of an int expression: zero is false, non-zero is true. */
    public Value condition(Splc.ExpressionContext ctx) {
        return builder.icmp("ne", emit(ctx).value(), ZERO);
    }

    /**
     * Writes value into target's storage: a store for int, a byte copy for a
     * struct.
     */
    public void store(TypedValue target, TypedValue value) {
        if (value.type().isAggregate()) {
            builder.copy(target.value(), value.value(), value.type().size());
        } else {
            builder.store(value.value(), target.value());
        }
    }

    // ---------------------------------------------------------------- lvalues

    private TypedValue location(Splc.ExpressionContext ctx) {
        if (ctx instanceof Splc.NameExprContext name) {
            Symbol.Variable variable = (Symbol.Variable) scope
                .get()
                .resolve(name.Identifier().getText());
            return new TypedValue(variable.type(), variable.address());
        }
        if (ctx instanceof Splc.ParenExprContext paren) return location(
            paren.expression()
        );
        if (ctx instanceof Splc.IndexExprContext index) return element(index);
        if (ctx instanceof Splc.MemberExprContext member) return field(member);
        throw new IllegalStateException(
            "not an assignable expression: " + ctx.getText()
        );
    }

    /** a[i]: the array (always an address) is evaluated before the index. */
    private TypedValue element(Splc.IndexExprContext ctx) {
        TypedValue base = emit(ctx.expression(0));
        TypedValue index = emit(ctx.expression(1));
        SplType.Array array = (SplType.Array) base.type();
        Value address = builder.gep(
            array.llvm(),
            base.value(),
            ZERO,
            index.value()
        );
        return new TypedValue(array.element(), address);
    }

    /**
     * s.f: the base may be any struct value, e.g. a call result held in a temporary
     * slot.
     */
    private TypedValue field(Splc.MemberExprContext ctx) {
        TypedValue base = emit(ctx.expression());
        SplType.Struct struct = (SplType.Struct) base.type();
        SplType.Struct.Field field = struct.field(ctx.Identifier().getText());
        Value address = builder.gep(
            struct.llvm(),
            base.value(),
            ZERO,
            Const.i32(field.index())
        );
        return new TypedValue(field.type(), address);
    }

    /** Reading a location: an int is loaded; an aggregate stays its address. */
    private TypedValue load(TypedValue location) {
        if (location.type().isAggregate()) return location;
        return new TypedValue(
            SplType.INT,
            builder.load(Ty.I32, location.value())
        );
    }

    // ------------------------------------------------------- primary and postfix

    @Override
    public TypedValue visitNumberExpr(Splc.NumberExprContext ctx) {
        // 2147483648 only occurs as the operand of unary minus; wrap it to i32 like C.
        int value = new BigInteger(ctx.Number().getText()).intValue();
        return new TypedValue(SplType.INT, Const.i32(value));
    }

    @Override
    public TypedValue visitNameExpr(Splc.NameExprContext ctx) {
        return load(location(ctx));
    }

    @Override
    public TypedValue visitParenExpr(Splc.ParenExprContext ctx) {
        return emit(ctx.expression());
    }

    @Override
    public TypedValue visitIndexExpr(Splc.IndexExprContext ctx) {
        return load(element(ctx));
    }

    @Override
    public TypedValue visitMemberExpr(Splc.MemberExprContext ctx) {
        return load(field(ctx));
    }

    @Override
    public TypedValue visitCallExpr(Splc.CallExprContext ctx) {
        List<Splc.ExpressionContext> arguments =
            ctx.argumentList() == null
                ? List.of()
                : ctx.argumentList().expression();
        String name = ctx.Identifier().getText();
        if (scope.get().resolve(name) instanceof Symbol.Function function) {
            return callFunction(function, arguments);
        }
        return callRuntime(name, arguments);
    }

    /**
     * int is passed by value and an array by address. A struct is passed as the
     * address of a fresh copy owned by this call, so the callee may modify its
     * parameter without touching the caller's object. A struct result is written by
     * the callee into a slot passed as hidden first argument.
     */
    private TypedValue callFunction(
        Symbol.Function function,
        List<Splc.ExpressionContext> arguments
    ) {
        List<Value> operands = new ArrayList<>();
        Value resultSlot = null;
        if (function.returnsStruct()) {
            resultSlot = builder.alloca(function.returnType().llvm());
            operands.add(resultSlot);
        }
        for (Splc.ExpressionContext argument : arguments) {
            TypedValue value = emit(argument);
            if (value.type() instanceof SplType.Struct) {
                Value copy = builder.alloca(value.type().llvm());
                builder.copy(copy, value.value(), value.type().size());
                operands.add(copy);
            } else {
                operands.add(value.value());
            }
        }
        Instruction call = builder.call(function.ir(), operands);
        if (resultSlot != null) return new TypedValue(
            function.returnType(),
            resultSlot
        );
        return new TypedValue(SplType.INT, call);
    }

    /**
     * read() and write(x) are provided by the fixed runtime, not declared in SPL.
     */
    private TypedValue callRuntime(
        String name,
        List<Splc.ExpressionContext> arguments
    ) {
        if (name.equals("read")) {
            return new TypedValue(
                SplType.INT,
                builder.call(runtime.read(), List.of())
            );
        }
        if (name.equals("write")) {
            TypedValue value = emit(arguments.get(0));
            return new TypedValue(
                SplType.INT,
                builder.call(runtime.write(), List.of(value.value()))
            );
        }
        throw new IllegalStateException("unknown function: " + name);
    }

    // ------------------------------------------------------------- operators

    @Override
    public TypedValue visitPowExpr(Splc.PowExprContext ctx) {
        TypedValue base = emit(ctx.expression(0));
        TypedValue exponent = emit(ctx.expression(1));
        return new TypedValue(
            SplType.INT,
            builder.call(runtime.pow(), List.of(base.value(), exponent.value()))
        );
    }

    @Override
    public TypedValue visitUnaryExpr(Splc.UnaryExprContext ctx) {
        TypedValue operand = emit(ctx.expression());
        return switch (ctx.op.getType()) {
            case Splc.PLUS -> operand;
            case Splc.MINUS -> new TypedValue(
                SplType.INT,
                builder.binary(Op.SUB, ZERO, operand.value())
            );
            default -> bool(builder.icmp("eq", operand.value(), ZERO));
        };
    }

    @Override
    public TypedValue visitMulDivModExpr(Splc.MulDivModExprContext ctx) {
        Op op = switch (ctx.op.getType()) {
            case Splc.MUL -> Op.MUL;
            case Splc.DIV -> Op.SDIV;
            default -> Op.SREM;
        };
        return arithmetic(op, ctx.expression(0), ctx.expression(1));
    }

    @Override
    public TypedValue visitAddSubExpr(Splc.AddSubExprContext ctx) {
        return arithmetic(
            ctx.op.getType() == Splc.PLUS ? Op.ADD : Op.SUB,
            ctx.expression(0),
            ctx.expression(1)
        );
    }

    @Override
    public TypedValue visitRelationalExpr(Splc.RelationalExprContext ctx) {
        String predicate = switch (ctx.op.getType()) {
            case Splc.LT -> "slt";
            case Splc.LE -> "sle";
            case Splc.GT -> "sgt";
            default -> "sge";
        };
        return compare(predicate, ctx.expression(0), ctx.expression(1));
    }

    @Override
    public TypedValue visitEqualityExpr(Splc.EqualityExprContext ctx) {
        return compare(
            ctx.op.getType() == Splc.EQ ? "eq" : "ne",
            ctx.expression(0),
            ctx.expression(1)
        );
    }

    @Override
    public TypedValue visitAndExpr(Splc.AndExprContext ctx) {
        return shortCircuit(ctx.expression(0), ctx.expression(1), true);
    }

    @Override
    public TypedValue visitOrExpr(Splc.OrExprContext ctx) {
        return shortCircuit(ctx.expression(0), ctx.expression(1), false);
    }

    /**
     * The target's address is computed before the right-hand side is evaluated. The
     * result is the assigned value (int) or the target object (struct), so a = b =
     * c works.
     */
    @Override
    public TypedValue visitAssignExpr(Splc.AssignExprContext ctx) {
        TypedValue target = location(ctx.expression(0));
        TypedValue value = emit(ctx.expression(1));
        store(target, value);
        return value.type().isAggregate() ? target : value;
    }

    private TypedValue arithmetic(
        Op op,
        Splc.ExpressionContext left,
        Splc.ExpressionContext right
    ) {
        TypedValue a = emit(left);
        TypedValue b = emit(right);
        return new TypedValue(
            SplType.INT,
            builder.binary(op, a.value(), b.value())
        );
    }

    private TypedValue compare(
        String predicate,
        Splc.ExpressionContext left,
        Splc.ExpressionContext right
    ) {
        TypedValue a = emit(left);
        TypedValue b = emit(right);
        return bool(builder.icmp(predicate, a.value(), b.value()));
    }

    /** SPL has no boolean type: an i1 result becomes the int 0 or 1. */
    private TypedValue bool(Value i1) {
        return new TypedValue(SplType.INT, builder.zext(i1, Ty.I32));
    }

    /**
     * a && b, a || b: b is evaluated only when a does not decide the result. The
     * join block merges the two incoming edges with a phi: the value decided by a,
     * or the truth value of b.
     */
    private TypedValue shortCircuit(
        Splc.ExpressionContext left,
        Splc.ExpressionContext right,
        boolean isAnd
    ) {
        String prefix = isAnd ? "and" : "or";
        BasicBlock rightBlock = builder.newBlock(prefix + ".rhs");
        BasicBlock endBlock = builder.newBlock(prefix + ".end");

        Value leftTrue = condition(left);
        BasicBlock leftEnd = builder.currentBlock();
        if (isAnd) {
            builder.branch(leftTrue, rightBlock, endBlock);
        } else {
            builder.branch(leftTrue, endBlock, rightBlock);
        }

        builder.startBlock(rightBlock);
        Value rightTrue = condition(right);
        BasicBlock rightEnd = builder.currentBlock();
        builder.jump(endBlock);

        builder.startBlock(endBlock);
        Instruction phi = builder.phi(Ty.I1);
        phi.addIncoming(Const.i1(!isAnd), leftEnd);
        phi.addIncoming(rightTrue, rightEnd);
        return bool(phi);
    }
}
