package impl.scope;

import impl.ir.Value;
import impl.types.SplType;
import java.util.List;

/** An ordinary SPL name: a variable or a function. */
public sealed interface Symbol permits Symbol.Variable, Symbol.Function {
    String name();

    /**
     * address is the variable's storage: an alloca, a global, or a pointer
     * parameter (array or struct parameter).
     */
    record Variable(
        String name,
        SplType type,
        Value address
    ) implements Symbol {}

    /**
     * A function returning a struct gets a hidden first ptr parameter: the caller
     * passes a slot and the callee copies the result into it.
     */
    record Function(
        String name,
        SplType returnType,
        List<SplType> parameterTypes,
        impl.ir.Function ir
    ) implements Symbol {
        public boolean returnsStruct() {
            return returnType.isAggregate();
        }
    }
}
