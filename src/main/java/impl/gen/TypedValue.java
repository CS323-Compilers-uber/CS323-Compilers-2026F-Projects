package impl.gen;

import impl.ir.Value;
import impl.types.SplType;

/**
 * Result of translating an expression. For int, value is an i32 constant or
 * instruction; for an aggregate (array or struct), value is the address of its
 * storage. The same record also describes an lvalue location, in which case
 * value is always the address.
 */
public record TypedValue(SplType type, Value value) {}
