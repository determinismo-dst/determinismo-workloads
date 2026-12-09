/** Classes: fields, constructors chaining, virtual dispatch, super calls, interfaces with default
 * methods, static initialization order, instanceof and casts. */
public class Objects1 {
    static StringBuilder log = new StringBuilder();

    interface Shape {
        long area();
        default String describe() { return name() + ":" + area(); }
        String name();
    }

    static abstract class Base implements Shape {
        protected final long w;
        Base(long w) { this.w = w; log.append("Base(").append(w).append(")"); }
        public String name() { return "base"; }
        public String toString() { return "<" + describe() + ">"; }
    }

    static class Square extends Base {
        Square(long w) { super(w); log.append("Square"); }
        public long area() { return w * w; }
        public String name() { return "square/" + super.name(); }
    }

    interface Tagged { default String tag() { return "T"; } }

    static class Rect extends Base implements Tagged {
        final long h;
        int hits = 0;
        Rect(long w, long h) { super(w); this.h = h; }
        Rect(long w) { this(w, 1); log.append("Rect1"); }
        public long area() { hits++; return w * h; }
        public String describe() { return "rect " + super.describe(); }
        public String tag() { return "R" + Tagged.super.tag(); }
    }

    static class Init {
        static int a = 1;
        static int b;
        static { b = a + 10; log.append("Init"); }
        static int c = b * 2;
    }

    public static String run() {
        Shape s = new Square(3);
        Rect r = new Rect(4);
        Shape[] all = {s, r, new Rect(2, 5)};
        long total = 0;
        for (Shape x : all) total += x.area();
        log.append("|");
        log.append(s).append(r).append(all[2].describe()).append(r.tag()).append(" hits=").append(r.hits);
        log.append(" total=").append(total);
        log.append(" ").append(s instanceof Base).append(s instanceof Rect).append(all[1] instanceof Rect rr ? rr.h : -1);
        try {
            Rect bad = (Rect) s;
            log.append(bad.h);
        } catch (ClassCastException e) {
            log.append(" cce");
        }
        log.append(" ").append(Init.c).append(Init.b);
        Object o = new Object();
        log.append(" ").append(o.equals(o)).append(o.equals(new Object())).append(o == o);
        return log.toString();
    }
}
