import clojure.lang.Symbol;

/** The JVM side of java2lean's Symbol differential. */
public final class SymbolRun {
    static String r(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + r(v));
    }

    public static void main(String[] args) {
        Symbol a = Symbol.intern("a");
        Symbol b = Symbol.intern("b");
        Symbol nsname = Symbol.intern("ns/name");
        row("a-toString", a.toString());
        row("a-name", a.getName());
        row("a-ns", a.getNamespace());
        row("a-hash", a.hashCode());
        row("a-hasheq", a.hasheq());
        row("a-equals-a", a.equals(a));
        row("a-equals-b", a.equals(b));
        row("nsname-toString", nsname.toString());
        row("nsname-name", nsname.getName());
        row("nsname-ns", nsname.getNamespace());
        row("nsname-hash", nsname.hashCode());
        row("nsname-hasheq", nsname.hasheq());
    }
}
