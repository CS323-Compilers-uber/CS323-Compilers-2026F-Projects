package impl.scope;

import java.util.HashMap;
import java.util.Map;

/**
 * One lexical scope. Lookup walks outwards, so an inner declaration shadows an
 * outer one; two variables with the same SPL name bind to different storage.
 */
public final class Scope {

    private final Scope parent;
    private final Map<String, Symbol> symbols = new HashMap<>();

    public Scope(Scope parent) {
        this.parent = parent;
    }

    public Scope parent() {
        return parent;
    }

    public void define(Symbol symbol) {
        symbols.put(symbol.name(), symbol);
    }

    /** The nearest visible symbol, or null (read/write are runtime functions). */
    public Symbol resolve(String name) {
        for (Scope scope = this; scope != null; scope = scope.parent) {
            Symbol symbol = scope.symbols.get(name);
            if (symbol != null) return symbol;
        }
        return null;
    }
}
