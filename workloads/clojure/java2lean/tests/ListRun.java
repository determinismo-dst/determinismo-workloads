import clojure.lang.*;

/** The JVM side of java2lean's list differential. */
public final class ListRun {
    static String r(Object o) {
        if (o == null) return "nil";
        if (o instanceof String) return "\"" + o + "\"";
        return o.toString();
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + r(v));
    }

    public static void main(String[] args) {
        IPersistentList empty = PersistentList.EMPTY;
        row("empty-count", empty.count());
        row("empty-cons-first", ((ISeq) empty.cons(9L)).first());
        IPersistentList l = (IPersistentList) empty.cons(1L).cons(2L).cons(3L);
        ISeq s = (ISeq) l;
        row("list-first", s.first());
        row("list-count", ((Counted) l).count());
        row("list-next-first", s.next().first());
        row("list-more-first", s.more().first());
        row("list-peek", s.first());
        row("list-pop-first", ((ISeq) l.pop()).first());
        row("list-empty-count", ((Counted) s.empty()).count());
        Cons c = new Cons(7L, s);
        row("cons-first", c.first());
        row("cons-count", c.count());
        row("cons-next-first", c.next().first());
    }
}
