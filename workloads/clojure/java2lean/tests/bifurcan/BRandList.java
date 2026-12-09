import io.lacuna.bifurcan.*;

/** Random operations on List (an RRB tree), persistent and linear, and on LinearList. */
public class BRandList {
    static long digest(IList<Long> l) {
        long d = l.size();
        for (Long x : l) d = d * 31 + x;
        return d;
    }

    static String go(Rng r, IList<Long> l, int steps) {
        long acc = 0;
        for (int i = 0; i < steps; i++) {
            long n = l.size();
            switch (r.below(9)) {
                case 0, 1 -> l = l.addLast((long) i);
                case 2 -> l = l.addFirst((long) -i);
                case 3 -> { if (n > 0) l = l.removeLast(); }
                case 4 -> { if (n > 0) l = l.removeFirst(); }
                case 5 -> { if (n > 0) l = l.set(r.below((int) n), (long) i * 3); }
                case 6 -> { if (n > 0) acc += l.nth(r.below((int) n)); }
                case 7 -> { if (n > 2) { long a = r.below((int) n); long b = a + r.below((int) (n - a)); acc += digest(l.slice(a, b)); } }
                default -> { if (n < 200) l = l.concat(l.slice(0, n / 2)); }
            }
        }
        return l.size() + ":" + acc + ":" + digest(l);
    }

    public static String run() {
        return go(new Rng(5), new List<>(), 400) + " " + go(new Rng(6), new List<Long>().linear(), 400) + " "
            + go(new Rng(7), new LinearList<>(), 300);
    }
}
