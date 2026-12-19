package impl.gen;

import generated.Splc;
import generated.SplcBaseVisitor;
import impl.ir.BasicBlock;
import impl.ir.Const;
import impl.ir.IRBuilder;
import impl.ir.Runtime;
import impl.ir.Ty;
import impl.ir.Value;
import impl.scope.Scope;
import impl.scope.Symbol;
import impl.types.SplType;
import impl.types.TypeTable;
import java.util.List;

/**
 * Translates one function definition: parameters, statements and control flow.
 */
public final class FunctionGenerator extends SplcBaseVisitor<Void> {

    private final TypeTable types;
    private final Symbol.Function function;
    private final IRBuilder builder;
    private final ExpressionGenerator expressions;
    private Scope scope;
    private Value returnSlot;

    public FunctionGenerator(
        TypeTable types,
        Scope globals,
        Symbol.Function function,
        Runtime runtime
    ) {
        this.types = types;
        this.function = function;
        this.builder = new IRBuilder(function.ir(), runtime);
        // Parameters and the outermost locals of the body share one scope.
        this.scope = new Scope(globals);
        this.expressions = new ExpressionGenerator(
            builder,
            runtime,
            () -> scope
        );
    }

    /**
     * An int parameter is copied into its own alloca, so assigning to it never
     * affects the caller. A struct parameter already points to a copy made by the
     * caller; an array parameter points to the caller's array.
     */
    public void generate(Splc.FunctionDefContext ctx) {
        impl.ir.Function ir = function.ir();
        if (function.returnsStruct()) {
            returnSlot = ir.addParam(Ty.PTR, "ret");
        }
        if (ctx.parameterList() != null) {
            List<Splc.ParameterContext> declared = ctx
                .parameterList()
                .parameter();
            for (int i = 0; i < declared.size(); i++) {
                String name = declared
                    .get(i)
                    .variableDecl()
                    .Identifier()
                    .getText();
                SplType type = function.parameterTypes().get(i);
                Value address;
                if (type.isAggregate()) {
                    address = ir.addParam(Ty.PTR, name);
                } else {
                    Value incoming = ir.addParam(Ty.I32, name);
                    address = builder.alloca("i32");
                    builder.store(incoming, address);
                }
                scope.define(new Symbol.Variable(name, type, address));
            }
        }
        for (Splc.StatementContext statement : ctx.block().statement()) {
            visit(statement);
        }
        // A path that falls off the end of the body returns 0 (or nothing for a
        // struct).
        builder.finish(function.returnsStruct() ? null : Const.i32(0));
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
     * The variable is visible in its own initializer. It is zeroed each time the
     * declaration executes, so it never holds a value from an earlier loop
     * iteration.
     */
    @Override
    public Void visitLocalVarDef(Splc.LocalVarDefContext ctx) {
        Splc.VariableDeclContext declaration = ctx.variableDecl();
        String name = declaration.Identifier().getText();
        SplType type = types.declaredType(declaration);
        Value address = builder.alloca(type.llvm());
        scope.define(new Symbol.Variable(name, type, address));
        if (type.isAggregate()) {
            builder.zero(address, type.size());
        } else {
            builder.store(Const.i32(0), address);
        }
        if (ctx.expression() != null) {
            expressions.store(
                new TypedValue(type, address),
                expressions.emit(ctx.expression())
            );
        }
        return null;
    }

    @Override
    public Void visitIfStatement(Splc.IfStatementContext ctx) {
        Value condition = expressions.condition(ctx.expression());
        BasicBlock thenBlock = builder.newBlock("if.then");
        BasicBlock elseBlock =
            ctx.ELSE() != null ? builder.newBlock("if.else") : null;
        BasicBlock endBlock = builder.newBlock("if.end");
        builder.branch(
            condition,
            thenBlock,
            elseBlock != null ? elseBlock : endBlock
        );

        builder.startBlock(thenBlock);
        visit(ctx.block(0));
        builder.jump(endBlock);

        if (elseBlock != null) {
            builder.startBlock(elseBlock);
            visit(ctx.block(1));
            builder.jump(endBlock);
        }
        builder.startBlock(endBlock);
        return null;
    }

    /**
     * Rotated loop: while (c) S is emitted as if (c) { do S while (c) }. The
     * condition is evaluated exactly when the original loop would evaluate it, but
     * the test at the bottom shares a block with the end of the body, so one
     * iteration of a straight-line body is a single block.
     */
    @Override
    public Void visitWhileStatement(Splc.WhileStatementContext ctx) {
        BasicBlock bodyBlock = builder.newBlock("while.body");
        BasicBlock endBlock = builder.newBlock("while.end");

        builder.branch(
            expressions.condition(ctx.expression()),
            bodyBlock,
            endBlock
        );

        builder.startBlock(bodyBlock);
        visit(ctx.block());
        builder.branch(
            expressions.condition(ctx.expression()),
            bodyBlock,
            endBlock
        );

        builder.startBlock(endBlock);
        return null;
    }

    @Override
    public Void visitReturnStatement(Splc.ReturnStatementContext ctx) {
        TypedValue value = expressions.emit(ctx.expression());
        if (function.returnsStruct()) {
            builder.copy(returnSlot, value.value(), value.type().size());
            builder.ret(null);
        } else {
            builder.ret(value.value());
        }
        return null;
    }

    @Override
    public Void visitExpressionStatement(Splc.ExpressionStatementContext ctx) {
        expressions.emit(ctx.expression());
        return null;
    }
}
