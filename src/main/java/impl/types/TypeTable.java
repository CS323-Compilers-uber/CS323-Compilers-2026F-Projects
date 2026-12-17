package impl.types;

import generated.Splc;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/** Struct definitions in source order, and resolution of declared SPL types. */
public final class TypeTable {

    private final Map<String, SplType.Struct> structs = new LinkedHashMap<>();

    /**
     * Builds the struct from its fields; a field may use any struct defined
     * earlier.
     */
    public void defineStruct(Splc.StructDefContext ctx) {
        SplType.Struct struct = new SplType.Struct(ctx.Identifier().getText());
        for (Splc.FieldDefContext field : ctx.fieldDef()) {
            Splc.VariableDeclContext declaration = field.variableDecl();
            struct.addField(
                declaration.Identifier().getText(),
                declaredType(declaration)
            );
        }
        structs.put(struct.name(), struct);
    }

    /** int, or a struct defined earlier (input programs are semantically valid). */
    public SplType baseType(Splc.TypeContext ctx) {
        if (ctx.INT() != null) return SplType.INT;
        return structs.get(ctx.Identifier().getText());
    }

    /** Full declared type: array dimensions are wrapped right to left. */
    public SplType declaredType(Splc.VariableDeclContext ctx) {
        SplType type = baseType(ctx.type());
        List<Splc.ArrayDimensionContext> dimensions = ctx.arrayDimension();
        for (int i = dimensions.size() - 1; i >= 0; i--) {
            type = new SplType.Array(
                type,
                Integer.parseInt(dimensions.get(i).Number().getText())
            );
        }
        return type;
    }

    /** One "%struct.Name = type {...}" line per struct. */
    public List<String> definitions() {
        List<String> lines = new ArrayList<>();
        for (SplType.Struct struct : structs.values()) {
            lines.add(struct.llvm() + " = type " + struct.body());
        }
        return lines;
    }
}
