import io.lacuna.bifurcan.*;

/** Random operations on Map: default hashing, and a hash with many collisions (k % 4), persistent
 * and linear; a digest of every result. */
public class BRandMap {
    static long digest(IMap<Long, Long> m) {
        long d = m.size();
        for (IEntry<Long, Long> e : m) d = d * 31 + e.key() * 7 + e.value();
        return d;
    }

    static String go(Rng r, IMap<Long, Long> m, int steps, int keys) {
        long acc = 0;
        IMap<Long, Long> prev = m;
        for (int i = 0; i < steps; i++) {
            long k = r.below(keys);
            switch (r.below(8)) {
                case 0, 1, 2 -> m = m.put(k, (long) i);
                case 3 -> m = m.remove(k);
                case 4 -> acc += m.get(k, -1L);
                case 5 -> m = m.update(k, v -> v == null ? 1L : v + 1);
                case 6 -> acc += m.contains(k) ? 1 : 0;
                default -> { acc += m.equals(prev) ? 1 : 0; prev = m; }
            }
        }
        return m.size() + ":" + acc + ":" + digest(m) + ":" + digest(m.union(prev)) + ":" + digest(m.difference(prev))
            + ":" + digest(m.intersection(prev));
    }

    public static String run() {
        StringBuilder sb = new StringBuilder();
        sb.append(go(new Rng(1), new Map<>(), 300, 64)).append(' ');
        sb.append(go(new Rng(2), new Map<Long, Long>(k -> k % 4, (a, b) -> a.longValue() == b.longValue()), 200, 40)).append(' ');
        sb.append(go(new Rng(3), new Map<Long, Long>().linear(), 300, 50)).append(' ');
        sb.append(go(new Rng(4), new LinearMap<>(), 300, 50));
        return sb.toString();
    }
}
