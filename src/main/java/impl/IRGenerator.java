package impl;

import generated.Splc;
import generated.SplcBaseVisitor;
import impl.gen.FunctionGenerator;
import impl.scope.Scope;
import impl.scope.Symbol;
import impl.types.SplType;
import impl.types.TypeTable;
import java.util.ArrayList;
import java.util.List;

/**
 * SPL to LLVM IR module.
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
    private static final List<String> EXTERNAL_DECLARATIONS = List.of(
            "declare i32 @read()",
            "declare i32 @write(i32)",
            "declare i32 @__spl_pow(i32, i32)",
            "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)",
            "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)");

    private TypeTable types;
    private Scope globals;
    private List<String> globalVariables;
    private List<String> functions;

    /** The ONLY required interface for the fixed framework. */
    public String generate(Splc.ProgramContext tree) {
        types = new TypeTable();
        globals = new Scope(null);
        globalVariables = new ArrayList<>();
        functions = new ArrayList<>();
        visit(tree);
        return assemble();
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
        String address = "@spl." + name;
        globalVariables.add(address + " = global " + type.llvm()
                + (type.isAggregate() ? " zeroinitializer" : " 0"));
        globals.define(new Symbol.Variable(name, type, address));
        return null;
    }

    @Override
    public Void visitFunctionDef(Splc.FunctionDefContext ctx) {
        String name = ctx.Identifier().getText();
        List<SplType> parameterTypes = new ArrayList<>();
        if (ctx.parameterList() != null) {
            for (Splc.ParameterContext parameter : ctx.parameterList().parameter()) {
                parameterTypes.add(types.declaredType(parameter.variableDecl()));
            }
        }
        String llvmName = name.equals("main0") ? "@main0" : "@spl." + name;
        Symbol.Function function = new Symbol.Function(
                name, llvmName, types.baseType(ctx.type()), parameterTypes);
        globals.define(function);
        functions.add(new FunctionGenerator(types, globals, function).generate(ctx));
        return null;
    }

    private String assemble() {
        StringBuilder module = new StringBuilder("; SPL -> LLVM IR\n");
        appendSection(module, types.definitions());
        appendSection(module, globalVariables);
        appendSection(module, EXTERNAL_DECLARATIONS);
        for (String function : functions) {
            module.append('\n').append(function);
        }
        return module.toString();
    }

    private static void appendSection(StringBuilder module, List<String> lines) {
        if (lines.isEmpty()) return;
        module.append('\n');
        for (String line : lines) module.append(line).append('\n');
    }
}
