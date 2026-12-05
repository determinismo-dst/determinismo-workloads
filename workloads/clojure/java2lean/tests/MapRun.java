import clojure.lang.*;

/** The JVM side of java2lean's PersistentArrayMap differential. */
public final class MapRun {
    static String r(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + r(v));
    }

    public static void main(String[] args) {
        PersistentArrayMap m = new PersistentArrayMap(new Object[]{"a", 1L, "b", 2L});
        row("count", m.count());
        row("val-a", m.valAt("a"));
        row("val-z", m.valAt("z"));
        row("val-z-default", m.valAt("z", 99L));
        row("contains-b", m.containsKey("b"));
        row("contains-z", m.containsKey("z"));
        IPersistentMap m2 = m.assoc("c", 3L);
        row("assoc-count", m2.count());
        row("assoc-val-c", m2.valAt("c"));
        row("assoc-val-a", m2.valAt("a"));
        IPersistentMap m3 = m.assoc("a", 7L);
        row("assoc-replace-count", m3.count());
        row("assoc-replace-val", m3.valAt("a"));
    }
}
