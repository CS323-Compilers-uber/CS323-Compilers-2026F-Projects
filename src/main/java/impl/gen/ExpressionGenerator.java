package impl.gen;

import generated.Splc;
import generated.SplcBaseVisitor;
import impl.ir.IRBuilder;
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
 * location() returns the address of an lvalue (variable, parenthesized
 * lvalue, array element, struct field). Operands are evaluated left to right.
 */
public final class ExpressionGenerator extends SplcBaseVisitor<Value> {
    private final IRBuilder builder;
    private final Supplier<Scope> scope;

    public ExpressionGenerator(IRBuilder builder, Supplier<Scope> scope) {
        this.builder = builder;
        this.scope = scope;
    }

    public Value emit(Splc.ExpressionContext ctx) {
        return visit(ctx);
    }

    /** i1 truth value of an int expression: zero is false, non-zero is true. */
    public String condition(Splc.ExpressionContext ctx) {
        return builder.compute("icmp ne i32 " + emit(ctx).operand() + ", 0");
    }

    /** Writes value into target's storage: a store for int, a byte copy for a struct. */
    public void store(Value target, Value value) {
        if (value.type().isAggregate()) {
            builder.copy(target.operand(), value.operand(), value.type().size());
        } else {
            builder.emit("store i32 " + value.operand() + ", ptr " + target.operand());
        }
    }

    // ---------------------------------------------------------------- lvalues

    private Value location(Splc.ExpressionContext ctx) {
        if (ctx instanceof Splc.NameExprContext name) {
            Symbol.Variable variable = (Symbol.Variable) scope.get().resolve(name.Identifier().getText());
            return new Value(variable.type(), variable.address());
        }
        if (ctx instanceof Splc.ParenExprContext paren) return location(paren.expression());
        if (ctx instanceof Splc.IndexExprContext index) return element(index);
        if (ctx instanceof Splc.MemberExprContext member) return field(member);
        throw new IllegalStateException("not an assignable expression: " + ctx.getText());
    }

    /** a[i]: the array (always an address) is evaluated before the index. */
    private Value element(Splc.IndexExprContext ctx) {
        Value base = emit(ctx.expression(0));
        Value index = emit(ctx.expression(1));
        SplType.Array array = (SplType.Array) base.type();
        String address = builder.compute("getelementptr " + array.llvm() + ", ptr " + base.operand()
                + ", i32 0, i32 " + index.operand());
        return new Value(array.element(), address);
    }

    /** s.f: the base may be any struct value, e.g. a call result held in a temporary slot. */
    private Value field(Splc.MemberExprContext ctx) {
        Value base = emit(ctx.expression());
        SplType.Struct struct = (SplType.Struct) base.type();
        SplType.Struct.Field field = struct.field(ctx.Identifier().getText());
        String address = builder.compute("getelementptr " + struct.llvm() + ", ptr " + base.operand()
                + ", i32 0, i32 " + field.index());
        return new Value(field.type(), address);
    }

    /** Reading a location: an int is loaded; an aggregate stays its address. */
    private Value load(Value location) {
        if (location.type().isAggregate()) return location;
        return new Value(SplType.INT, builder.compute("load i32, ptr " + location.operand()));
    }

    // ------------------------------------------------------- primary and postfix

    @Override
    public Value visitNumberExpr(Splc.NumberExprContext ctx) {
        // 2147483648 only occurs as the operand of unary minus; wrap it to i32 like C.
        int value = new BigInteger(ctx.Number().getText()).intValue();
        return new Value(SplType.INT, Integer.toString(value));
    }

    @Override
    public Value visitNameExpr(Splc.NameExprContext ctx) {
        return load(location(ctx));
    }

    @Override
    public Value visitParenExpr(Splc.ParenExprContext ctx) {
        return emit(ctx.expression());
    }

    @Override
    public Value visitIndexExpr(Splc.IndexExprContext ctx) {
        return load(element(ctx));
    }

    @Override
    public Value visitMemberExpr(Splc.MemberExprContext ctx) {
        return load(field(ctx));
    }

    @Override
    public Value visitCallExpr(Splc.CallExprContext ctx) {
        List<Splc.ExpressionContext> arguments = ctx.argumentList() == null
                ? List.of() : ctx.argumentList().expression();
        String name = ctx.Identifier().getText();
        if (scope.get().resolve(name) instanceof Symbol.Function function) {
            return callFunction(function, arguments);
        }
        return callRuntime(name, arguments);
    }

    /**
     * int is passed by value and an array by address. A struct is passed as
     * the address of a fresh copy owned by this call, so the callee may modify
     * its parameter without touching the caller's object. A struct result is
     * written by the callee into a slot passed as hidden first argument.
     */
    private Value callFunction(Symbol.Function function, List<Splc.ExpressionContext> arguments) {
        List<String> operands = new ArrayList<>();
        String resultSlot = null;
        if (function.returnsStruct()) {
            resultSlot = builder.alloca(function.returnType().llvm(), "call.result");
            operands.add("ptr " + resultSlot);
        }
        for (Splc.ExpressionContext argument : arguments) {
            Value value = emit(argument);
            if (value.type() instanceof SplType.Struct) {
                String copy = builder.alloca(value.type().llvm(), "arg.copy");
                builder.copy(copy, value.operand(), value.type().size());
                operands.add("ptr " + copy);
            } else if (value.type().isAggregate()) {
                operands.add("ptr " + value.operand());
            } else {
                operands.add("i32 " + value.operand());
            }
        }
        String call = "call " + function.llvmReturnType() + " " + function.llvmName()
                + "(" + String.join(", ", operands) + ")";
        if (resultSlot != null) {
            builder.emit(call);
            return new Value(function.returnType(), resultSlot);
        }
        return new Value(SplType.INT, builder.compute(call));
    }

    /** read() and write(x) are provided by the fixed runtime, not declared in SPL. */
    private Value callRuntime(String name, List<Splc.ExpressionContext> arguments) {
        if (name.equals("read")) {
            return new Value(SplType.INT, builder.compute("call i32 @read()"));
        }
        if (name.equals("write")) {
            Value value = emit(arguments.get(0));
            return new Value(SplType.INT, builder.compute("call i32 @write(i32 " + value.operand() + ")"));
        }
        throw new IllegalStateException("unknown function: " + name);
    }

    // ------------------------------------------------------------- operators

    @Override
    public Value visitPowExpr(Splc.PowExprContext ctx) {
        Value base = emit(ctx.expression(0));
        Value exponent = emit(ctx.expression(1));
        return new Value(SplType.INT, builder.compute(
                "call i32 @__spl_pow(i32 " + base.operand() + ", i32 " + exponent.operand() + ")"));
    }

    @Override
    public Value visitUnaryExpr(Splc.UnaryExprContext ctx) {
        Value operand = emit(ctx.expression());
        return switch (ctx.op.getType()) {
            case Splc.PLUS -> operand;
            case Splc.MINUS -> new Value(SplType.INT, builder.compute("sub i32 0, " + operand.operand()));
            default -> bool(builder.compute("icmp eq i32 " + operand.operand() + ", 0"));
        };
    }

    @Override
    public Value visitMulDivModExpr(Splc.MulDivModExprContext ctx) {
        String opcode = switch (ctx.op.getType()) {
            case Splc.MUL -> "mul";
            case Splc.DIV -> "sdiv";
            default -> "srem";
        };
        return arithmetic(opcode, ctx.expression(0), ctx.expression(1));
    }

    @Override
    public Value visitAddSubExpr(Splc.AddSubExprContext ctx) {
        return arithmetic(ctx.op.getType() == Splc.PLUS ? "add" : "sub", ctx.expression(0), ctx.expression(1));
    }

    @Override
    public Value visitRelationalExpr(Splc.RelationalExprContext ctx) {
        String predicate = switch (ctx.op.getType()) {
            case Splc.LT -> "slt";
            case Splc.LE -> "sle";
            case Splc.GT -> "sgt";
            default -> "sge";
        };
        return compare(predicate, ctx.expression(0), ctx.expression(1));
    }

    @Override
    public Value visitEqualityExpr(Splc.EqualityExprContext ctx) {
        return compare(ctx.op.getType() == Splc.EQ ? "eq" : "ne", ctx.expression(0), ctx.expression(1));
    }

    @Override
    public Value visitAndExpr(Splc.AndExprContext ctx) {
        return shortCircuit(ctx.expression(0), ctx.expression(1), true);
    }

    @Override
    public Value visitOrExpr(Splc.OrExprContext ctx) {
        return shortCircuit(ctx.expression(0), ctx.expression(1), false);
    }

    /**
     * The target's address is computed before the right-hand side is
     * evaluated. The result is the assigned value (int) or the target object
     * (struct), so a = b = c works.
     */
    @Override
    public Value visitAssignExpr(Splc.AssignExprContext ctx) {
        Value target = location(ctx.expression(0));
        Value value = emit(ctx.expression(1));
        store(target, value);
        return value.type().isAggregate() ? target : value;
    }

    private Value arithmetic(String opcode, Splc.ExpressionContext left, Splc.ExpressionContext right) {
        Value a = emit(left);
        Value b = emit(right);
        return new Value(SplType.INT, builder.compute(opcode + " i32 " + a.operand() + ", " + b.operand()));
    }

    private Value compare(String predicate, Splc.ExpressionContext left, Splc.ExpressionContext right) {
        Value a = emit(left);
        Value b = emit(right);
        return bool(builder.compute("icmp " + predicate + " i32 " + a.operand() + ", " + b.operand()));
    }

    /** SPL has no boolean type: an i1 result becomes the int 0 or 1. */
    private Value bool(String i1) {
        return new Value(SplType.INT, builder.compute("zext i1 " + i1 + " to i32"));
    }

    /**
     * a && b, a || b: b is evaluated only when a does not decide the result.
     * The join block merges the two incoming edges with a phi: the value
     * decided by a, or the truth value of b.
     */
    private Value shortCircuit(Splc.ExpressionContext left, Splc.ExpressionContext right, boolean isAnd) {
        String prefix = isAnd ? "and" : "or";
        String rightLabel = builder.freshLabel(prefix + ".rhs");
        String endLabel = builder.freshLabel(prefix + ".end");

        String leftTrue = condition(left);
        String leftBlock = builder.currentBlock();
        if (isAnd) {
            builder.branch(leftTrue, rightLabel, endLabel);
        } else {
            builder.branch(leftTrue, endLabel, rightLabel);
        }

        builder.startBlock(rightLabel);
        String rightTrue = condition(right);
        String rightBlock = builder.currentBlock();
        builder.jump(endLabel);

        builder.startBlock(endLabel);
        String decided = isAnd ? "false" : "true";
        return bool(builder.compute("phi i1 [ " + decided + ", %" + leftBlock + " ], [ "
                + rightTrue + ", %" + rightBlock + " ]"));
    }
}
