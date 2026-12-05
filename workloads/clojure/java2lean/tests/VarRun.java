import clojure.lang.*;

/** The JVM side of java2lean's Var/Namespace differential. */
public final class VarRun {
    static String r(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + r(v));
    }

    public static void main(String[] args) {
        Var v0 = Var.create(42L);
        row("create-root", v0.getRawRoot());
        row("create-get", v0.get());
        row("create-hasRoot", v0.hasRoot());
        row("create-toString", v0.toString());
        row("create-dynamic", v0.isDynamic());
        row("setDynamic", v0.setDynamic().isDynamic());
        Namespace ns = Namespace.findOrCreate(Symbol.intern("my.ns"));
        row("namespace-toString", ns.toString());
        row("namespace-name", ns.getName().toString());
        Var v1 = Var.intern(ns, Symbol.intern("x"), 7L);
        row("var-root", v1.getRawRoot());
        row("var-toString", v1.toString());
    }
}
