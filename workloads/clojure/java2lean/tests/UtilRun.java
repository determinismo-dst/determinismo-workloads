import clojure.lang.Util;

/** The JVM side of java2lean's Util differential. */
public final class UtilRun {
    static String r(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + r(v));
    }

    public static void main(String[] args) {
        row("equals-ss", Util.equals("a", "a"));
        row("equals-sb", Util.equals("a", "b"));
        row("equals-nn", Util.equals(null, null));
        row("equals-ns", Util.equals(null, "a"));
        row("equals-ll", Util.equals(1L, 1L));
        row("equals-l2", Util.equals(1L, 2L));
        row("identical-ss", Util.identical("a", "a"));
        row("identical-l2", Util.identical(1L, 2L));
        row("hash-s", Util.hash("abc"));
        row("hash-l", Util.hash(1L));
        row("hash-nil", Util.hash(null));
        row("hashCombine-1-2", Util.hashCombine(1, 2));
        row("hashCombine-0-0", Util.hashCombine(0, 0));
        row("isInteger-l", Util.isInteger(1L));
        row("isInteger-s", Util.isInteger("a"));
        row("isInteger-d", Util.isInteger(1.0));
        row("isInteger-nil", Util.isInteger(null));
    }
}
