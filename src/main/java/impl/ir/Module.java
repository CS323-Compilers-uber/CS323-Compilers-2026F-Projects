package impl.ir;

import java.util.ArrayList;
import java.util.List;

/**
 * The whole translation unit: struct types, globals, defined functions,
 * external declarations.
 */
public final class Module {

    public final List<String> typeDefinitions = new ArrayList<>();
    public final List<Global> globals = new ArrayList<>();
    public final List<Function> functions = new ArrayList<>();
    public final List<Function> externals = new ArrayList<>();

    public Function declare(String name, Ty retTy, Ty... paramTys) {
        Function f = new Function(name, retTy, true);
        for (Ty t : paramTys) f.addParam(t, "p");
        externals.add(f);
        return f;
    }
}
