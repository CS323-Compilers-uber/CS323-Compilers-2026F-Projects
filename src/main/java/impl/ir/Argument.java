package impl.ir;

/** A formal parameter of a function. */
public final class Argument extends Value {

    public final String name;
    public Function parent;

    public Argument(Ty ty, String name) {
        super(ty);
        this.name = name;
    }
}
