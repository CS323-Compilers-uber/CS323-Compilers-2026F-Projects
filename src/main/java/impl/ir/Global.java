package impl.ir;

/** A module-level variable; as an operand it is its address. */
public final class Global extends Value {

    public final String name;
    public final String typeText;
    public final String initializer;

    public Global(String name, String typeText, String initializer) {
        super(Ty.PTR);
        this.name = name;
        this.typeText = typeText;
        this.initializer = initializer;
    }
}
