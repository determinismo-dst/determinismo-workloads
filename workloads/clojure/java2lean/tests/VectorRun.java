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
        PersistentVector v40 = PersistentVector.EMPTY;
        for (int i = 0; i < 40; i++) v40 = v40.cons((long) (i + 1));
        row("large-count", v40.count());
        row("large-nth0", v40.nth(0));
        row("large-nth31", v40.nth(31));
        row("large-nth32", v40.nth(32));
        row("large-nth39", v40.nth(39));
        row("large-assoc-count", v40.assocN(35, 99L).count());
        row("large-assoc-nth35", v40.assocN(35, 99L).nth(35));
        row("large-cons-count", v40.cons(41L).count());
        row("large-cons-nth40", v40.cons(41L).nth(40));
        row("large-pop-count", v40.pop().count());
        row("large-pop-nth38", v40.pop().nth(38));
    }
}
