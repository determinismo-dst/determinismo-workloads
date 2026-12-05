import clojure.lang.MapEntry;

/** The JVM side of java2lean's first differential: construct MapEntry and call its methods. */
public final class JavaRun {
    static String render(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void run(Object k, Object v) {
        MapEntry m = new MapEntry(k, v);
        System.out.println(render(m.key()) + "|" + render(m.val()) + "|"
                + render(m.getKey()) + "|" + render(m.getValue()));
    }

    public static void main(String[] args) {
        run(1L, "a");
        // The second case goes through the static factory.
        MapEntry m = MapEntry.create(null, 2L);
        System.out.println(render(m.key()) + "|" + render(m.val()) + "|"
                + render(m.getKey()) + "|" + render(m.getValue()));
    }
}
