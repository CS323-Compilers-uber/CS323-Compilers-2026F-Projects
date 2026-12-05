parser grammar Splc;
options { tokenVocab=SplLexer; }
program: globalDef* EOF;
globalDef: structDef | functionDef | globalVarDef;
structDef: STRUCT Identifier LBRACE fieldDef* RBRACE SEMI;
fieldDef: variableDecl SEMI;
globalVarDef: variableDecl SEMI;
functionDef: type Identifier LPAREN parameterList? RPAREN block;
parameterList: parameter (COMMA parameter)*;
parameter: variableDecl;
type: INT | STRUCT Identifier;
variableDecl: type Identifier arrayDimension*;
arrayDimension: LBRACK Number RBRACK;
block: LBRACE statement* RBRACE;
statement: block | localVarDef | ifStatement | whileStatement | returnStatement | expressionStatement;
localVarDef: variableDecl (ASSIGN expression)? SEMI;
ifStatement: IF LPAREN expression RPAREN block (ELSE block)?;
whileStatement: WHILE LPAREN expression RPAREN block;
returnStatement: RETURN expression SEMI;
expressionStatement: expression SEMI;
argumentList: expression (COMMA expression)*;
// Only labels (#...) and operator names (op=) are added; the alternatives,
// their order (precedence) and the assoc options are unchanged.
expression
 : Number                                          # NumberExpr
 | Identifier LPAREN argumentList? RPAREN          # CallExpr
 | Identifier                                      # NameExpr
 | LPAREN expression RPAREN                        # ParenExpr
 | expression LBRACK expression RBRACK             # IndexExpr
 | expression DOT Identifier                       # MemberExpr
 | <assoc=right> expression POW expression         # PowExpr
 | op=(PLUS | MINUS | NOT) expression              # UnaryExpr
 | expression op=(MUL | DIV | MOD) expression      # MulDivModExpr
 | expression op=(PLUS | MINUS) expression         # AddSubExpr
 | expression op=(LT | LE | GT | GE) expression    # RelationalExpr
 | expression op=(EQ | NEQ) expression             # EqualityExpr
 | expression AND expression                       # AndExpr
 | expression OR expression                        # OrExpr
 | <assoc=right> expression ASSIGN expression      # AssignExpr
 ;
