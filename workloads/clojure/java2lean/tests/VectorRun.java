import clojure.lang.PersistentVector;

/** The JVM side of java2lean's small PersistentVector differential. */
public final class VectorRun {
    static String r(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + r(v));
    }

    public static void main(String[] args) {
        PersistentVector v = PersistentVector.adopt(new Object[]{1L, 2L, 3L});
        row("count", v.count());
        row("nth-0", v.nth(0));
        row("nth-1", v.nth(1));
        row("nth-2", v.nth(2));
        row("nth-oob-default", v.nth(9, 99L));
        row("assoc-count", v.assocN(0, 9L).count());
        row("assoc-nth0", v.assocN(0, 9L).nth(0));
        row("cons-count", v.cons(4L).count());
        row("cons-nth3", v.cons(4L).nth(3));
        row("pop-count", v.pop().count());
        row("pop-nth1", v.pop().nth(1));
    }
}
