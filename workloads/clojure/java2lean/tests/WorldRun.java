import clojure.lang.*;

/** The JVM side of the mutable-world differential: roots, interning, thread bindings. */
public final class WorldRun {
    static String r(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + r(v));
    }

    public static void main(String[] args) {
        Namespace ns = Namespace.findOrCreate(Symbol.intern("my.ns"));
        Var v = Var.intern(ns, Symbol.intern("x"), 1L);
        row("root1", v.get());
        v.bindRoot(2L);
        row("root2", v.get());
        v.setDynamic();
        Var.pushThreadBindings(RT.map(v, 9L));
        row("bound", v.get());
        Var.popThreadBindings();
        row("after-pop", v.get());
        row("hasRoot", v.hasRoot());
        Var v2 = Var.intern(ns, Symbol.intern("x"));
        row("intern-same-root", v2.get());
    }
}
