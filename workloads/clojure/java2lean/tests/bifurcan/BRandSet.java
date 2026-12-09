import io.lacuna.bifurcan.*;

/** Random operations on Set and LinearSet, and the set algebra between them. */
public class BRandSet {
    static long digest(ISet<Long> s) {
        long d = s.size();
        for (Long x : s) d = d * 31 + x;
        return d;
    }

    public static String run() {
        Rng r = new Rng(9);
        ISet<Long> a = new Set<>();
        ISet<Long> b = new LinearSet<>();
        long acc = 0;
        for (int i = 0; i < 300; i++) {
            long k = r.below(80);
            switch (r.below(5)) {
                case 0, 1 -> a = a.add(k);
                case 2 -> b = b.add(k);
                case 3 -> { a = a.remove(k); b = b.remove(k); }
                default -> acc += (a.contains(k) ? 1 : 0) + (b.contains(k) ? 2 : 0);
            }
        }
        return acc + ":" + digest(a) + ":" + digest(b) + ":" + digest(a.union(b)) + ":" + digest(a.intersection(b))
            + ":" + digest(a.difference(b)) + ":" + a.containsAll(a.intersection(b)) + ":" + a.equals(b);
    }
}
