package impl.gen;

import generated.Splc;
import generated.SplcBaseVisitor;
import impl.ir.IRBuilder;
import impl.ir.Value;
import impl.scope.Scope;
import impl.scope.Symbol;
import impl.types.SplType;
import impl.types.TypeTable;
import java.util.ArrayList;
import java.util.List;

/** Translates one function definition: parameters, statements and control flow. */
public final class FunctionGenerator extends SplcBaseVisitor<Void> {
    private final TypeTable types;
    private final Symbol.Function function;
    private final IRBuilder builder = new IRBuilder();
    private final ExpressionGenerator expressions;
    private Scope scope;
    private String returnSlot;

    public FunctionGenerator(TypeTable types, Scope globals, Symbol.Function function) {
        this.types = types;
        this.function = function;
        // Parameters and the outermost locals of the body share one scope.
        this.scope = new Scope(globals);
        this.expressions = new ExpressionGenerator(builder, () -> scope);
    }

    /**
     * An int parameter is copied into its own alloca, so assigning to it never
     * affects the caller. A struct parameter already points to a copy made by
     * the caller; an array parameter points to the caller's array.
     */
    public String generate(Splc.FunctionDefContext ctx) {
        List<String> parameters = new ArrayList<>();
        if (function.returnsStruct()) {
            returnSlot = builder.freshName("ret");
            parameters.add("ptr " + returnSlot);
        }
        if (ctx.parameterList() != null) {
            List<Splc.ParameterContext> declared = ctx.parameterList().parameter();
            for (int i = 0; i < declared.size(); i++) {
                String name = declared.get(i).variableDecl().Identifier().getText();
                SplType type = function.parameterTypes().get(i);
                String incoming = builder.freshName(name + ".in");
                String address = incoming;
                if (type.isAggregate()) {
                    parameters.add("ptr " + incoming);
                } else {
                    parameters.add("i32 " + incoming);
                    address = builder.alloca("i32", name);
                    builder.emit("store i32 " + incoming + ", ptr " + address);
                }
                scope.define(new Symbol.Variable(name, type, address));
            }
        }
        for (Splc.StatementContext statement : ctx.block().statement()) {
            visit(statement);
        }
        String header = "define " + function.llvmReturnType() + " " + function.llvmName()
                + "(" + String.join(", ", parameters) + ")";
        // A path that falls off the end of the body returns 0 (or nothing for a struct).
        return builder.finish(header, function.returnsStruct() ? "void" : "i32 0");
    }

    @Override
    public Void visitBlock(Splc.BlockContext ctx) {
        scope = new Scope(scope);
        for (Splc.StatementContext statement : ctx.statement()) {
            visit(statement);
        }
        scope = scope.parent();
        return null;
    }

    /**
     * The variable is visible in its own initializer. It is zeroed each time
     * the declaration executes, so it never holds a value from an earlier
     * loop iteration.
     */
    @Override
    public Void visitLocalVarDef(Splc.LocalVarDefContext ctx) {
        Splc.VariableDeclContext declaration = ctx.variableDecl();
        String name = declaration.Identifier().getText();
        SplType type = types.declaredType(declaration);
        String address = builder.alloca(type.llvm(), name);
        scope.define(new Symbol.Variable(name, type, address));
        if (type.isAggregate()) {
            builder.zero(address, type.size());
        } else {
            builder.emit("store i32 0, ptr " + address);
        }
        if (ctx.expression() != null) {
            expressions.store(new Value(type, address), expressions.emit(ctx.expression()));
        }
        return null;
    }

    @Override
    public Void visitIfStatement(Splc.IfStatementContext ctx) {
        String condition = expressions.condition(ctx.expression());
        String thenLabel = builder.freshLabel("if.then");
        String elseLabel = ctx.ELSE() != null ? builder.freshLabel("if.else") : null;
        String endLabel = builder.freshLabel("if.end");
        builder.branch(condition, thenLabel, elseLabel != null ? elseLabel : endLabel);

        builder.startBlock(thenLabel);
        visit(ctx.block(0));
        builder.jump(endLabel);

        if (elseLabel != null) {
            builder.startBlock(elseLabel);
            visit(ctx.block(1));
            builder.jump(endLabel);
        }
        builder.startBlock(endLabel);
        return null;
    }

    /** The condition block is re-entered before every iteration. */
    @Override
    public Void visitWhileStatement(Splc.WhileStatementContext ctx) {
        String conditionLabel = builder.freshLabel("while.cond");
        String bodyLabel = builder.freshLabel("while.body");
        String endLabel = builder.freshLabel("while.end");

        builder.startBlock(conditionLabel);
        builder.branch(expressions.condition(ctx.expression()), bodyLabel, endLabel);

        builder.startBlock(bodyLabel);
        visit(ctx.block());
        builder.jump(conditionLabel);

        builder.startBlock(endLabel);
        return null;
    }

    @Override
    public Void visitReturnStatement(Splc.ReturnStatementContext ctx) {
        Value value = expressions.emit(ctx.expression());
        if (function.returnsStruct()) {
            builder.copy(returnSlot, value.operand(), value.type().size());
            builder.ret("void");
        } else {
            builder.ret("i32 " + value.operand());
        }
        return null;
    }

    @Override
    public Void visitExpressionStatement(Splc.ExpressionStatementContext ctx) {
        expressions.emit(ctx.expression());
        return null;
    }
}
