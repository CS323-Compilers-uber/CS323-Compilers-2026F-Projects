package impl.types;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/**
 * SPL types and their LLVM representation.
 *
 * Every scalar is an i32, so every type is 4-byte aligned and an aggregate has
 * no padding: its size is simply the sum of its parts.
 */
public sealed interface SplType
    permits SplType.Int, SplType.Array, SplType.Struct
{
    SplType INT = new Int();

    /** LLVM type text, e.g. i32, [3 x i32], %struct.Point. */
    String llvm();

    /** Size in bytes, used to zero or copy an aggregate. */
    long size();

    /**
     * Aggregates (arrays, structs) are handled through their address, int as an SSA
     * value.
     */
    default boolean isAggregate() {
        return !(this instanceof Int);
    }

    final class Int implements SplType {

        private Int() {}

        @Override
        public String llvm() {
            return "i32";
        }

        @Override
        public long size() {
            return 4;
        }
    }

    /** int a[2][3] is Array(Array(INT, 3), 2): the outer dimension comes first. */
    record Array(SplType element, int length) implements SplType {
        @Override
        public String llvm() {
            return "[" + length + " x " + element.llvm() + "]";
        }

        @Override
        public long size() {
            return length * element.size();
        }
    }

    /** A named LLVM struct; field indices follow declaration order. */
    final class Struct implements SplType {

        public record Field(String name, SplType type, int index) {}

        private final String name;
        private final List<Field> fields = new ArrayList<>();

        public Struct(String name) {
            this.name = name;
        }

        public String name() {
            return name;
        }

        public List<Field> fields() {
            return Collections.unmodifiableList(fields);
        }

        public void addField(String fieldName, SplType type) {
            fields.add(new Field(fieldName, type, fields.size()));
        }

        public Field field(String fieldName) {
            for (Field field : fields) {
                if (field.name().equals(fieldName)) return field;
            }
            throw new IllegalStateException(
                "struct " + name + " has no field " + fieldName
            );
        }

        @Override
        public String llvm() {
            return "%struct." + name;
        }

        @Override
        public long size() {
            long size = 0;
            for (Field field : fields) size += field.type().size();
            return size;
        }

        /**
         * Body of the type definition, e.g. { i32, [3 x i32] }; an empty struct is {}.
         */
        public String body() {
            if (fields.isEmpty()) return "{}";
            List<String> parts = new ArrayList<>();
            for (Field field : fields) parts.add(field.type().llvm());
            return "{ " + String.join(", ", parts) + " }";
        }
    }
}
