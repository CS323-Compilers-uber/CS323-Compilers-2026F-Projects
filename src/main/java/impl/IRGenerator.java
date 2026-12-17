package impl;

import generated.Splc;
import generated.SplcBaseVisitor;
import impl.gen.FunctionGenerator;
import impl.ir.Function;
import impl.ir.Global;
import impl.ir.Module;
import impl.ir.Printer;
import impl.ir.Runtime;
import impl.ir.Ty;
import impl.opt.Optimizer;
import impl.scope.Scope;
import impl.scope.Symbol;
import impl.types.SplType;
import impl.types.TypeTable;
import java.util.ArrayList;
import java.util.List;

/**
 * SPL to LLVM IR module, in three steps: translate the program into the
 * in-memory IR (impl.ir), optimize it (impl.opt), print it as LLVM text.
 *
 * Global definitions are translated in source order, so a name used in a
 * function body resolves as SPL's scoping rules require: to globals and
 * functions defined earlier, and to the current function itself, which is
 * registered before its body for direct recursion.
 *
 * SPL globals and functions get the prefix "spl." in LLVM (except the entry
 * main0), so they can never collide with runtime or C library symbols.
 */
public class IRGenerator extends SplcBaseVisitor<Void> {

    private TypeTable types;
    private Scope globals;
    private Module module;
    private Runtime runtime;

    /**
     * The ONLY required interface for the fixed framework.
     *
     * Safety net: should the optimizer fail on some program (an exception, or IR
     * that LLVM's verifier rejects), the unoptimized translation is returned
     * instead, so a defect in an optimization costs speed, not correctness.
     * SPL_NO_OPT=1 always gives the unoptimized IR (debugging).
     */
    public String generate(Splc.ProgramContext tree) {
        if (System.getenv("SPL_NO_OPT") == null) {
            try {
                String optimized = translate(tree, true);
                if (Verifier.accepts(optimized)) return optimized;
                System.err.println(
                    "optimized IR rejected by the verifier, using unoptimized IR"
                );
            } catch (RuntimeException | StackOverflowError e) {
                System.err.println(
                    "optimizer failed, using unoptimized IR: " + e
                );
            }
        }
        return translate(tree, false);
    }

    private String translate(Splc.ProgramContext tree, boolean optimize) {
        types = new TypeTable();
        globals = new Scope(null);
        module = new Module();
        runtime = Runtime.declare(module);
        visit(tree);
        module.typeDefinitions.addAll(types.definitions());
        if (optimize) new Optimizer(module, runtime).run();
        return Printer.print(module);
    }

    @Override
    public Void visitProgram(Splc.ProgramContext ctx) {
        for (Splc.GlobalDefContext definition : ctx.globalDef()) {
            visit(definition);
        }
        return null;
    }

    @Override
    public Void visitStructDef(Splc.StructDefContext ctx) {
        types.defineStruct(ctx);
        return null;
    }

    /** Globals are zero-initialized. */
    @Override
    public Void visitGlobalVarDef(Splc.GlobalVarDefContext ctx) {
        Splc.VariableDeclContext declaration = ctx.variableDecl();
        String name = declaration.Identifier().getText();
        SplType type = types.declaredType(declaration);
        Global global = new Global(
            "spl." + name,
            type.llvm(),
            type.isAggregate() ? "zeroinitializer" : "0"
        );
        module.globals.add(global);
        globals.define(new Symbol.Variable(name, type, global));
        return null;
    }

    @Override
    public Void visitFunctionDef(Splc.FunctionDefContext ctx) {
        String name = ctx.Identifier().getText();
        List<SplType> parameterTypes = new ArrayList<>();
        if (ctx.parameterList() != null) {
            for (Splc.ParameterContext parameter : ctx
                .parameterList()
                .parameter()) {
                parameterTypes.add(
                    types.declaredType(parameter.variableDecl())
                );
            }
        }
        SplType returnType = types.baseType(ctx.type());
        Function ir = new Function(
            name.equals("main0") ? "main0" : "spl." + name,
            returnType.isAggregate() ? Ty.VOID : Ty.I32,
            false
        );
        module.functions.add(ir);
        Symbol.Function function = new Symbol.Function(
            name,
            returnType,
            parameterTypes,
            ir
        );
        globals.define(function);
        new FunctionGenerator(types, globals, function, runtime).generate(ctx);
        return null;
    }
}
