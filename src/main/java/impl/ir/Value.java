package impl.ir;

import impl.types.SplType;

/**
 * Result of translating an expression. For int, operand is an i32 constant or
 * SSA name; for an aggregate (array or struct), operand is the ptr address of
 * its storage. The same record also describes an lvalue location, in which
 * case operand is always the address.
 */
public record Value(SplType type, String operand) {}
