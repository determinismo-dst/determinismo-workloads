import clojure.lang.Keyword;

/** The JVM side of java2lean's Keyword differential. */
public final class KeywordRun {
    static String r(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + r(v));
    }

    public static void main(String[] args) {
        Keyword kw = Keyword.intern("ns", "name");
        row("toString", kw.toString());
        row("getName", kw.getName());
        row("getNamespace", kw.getNamespace());
        row("hashCode", kw.hashCode());
        row("hasheq", kw.hasheq());
    }
}
