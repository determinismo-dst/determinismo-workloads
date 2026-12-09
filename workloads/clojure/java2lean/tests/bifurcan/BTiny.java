import io.lacuna.bifurcan.*;

/** Runs the kernel checks (clj2lean/lean/BifurcanTheorems.lean); run() runs them on the JVM. */
public class BTiny {
    public static String run() {
        StringBuilder sb = new StringBuilder();
        for (long k = -2; k < 6; k++) sb.append(putGet(k, 42)).append(',');
        for (long k = 0; k < 6; k++) sb.append(removeOne(k)).append(',');
        for (long n = 0; n < 4; n++) sb.append(linearIsPersistent(n)).append(',');
        sb.append(collisions()).append(',').append(listEnds()).append(',');
        for (long a = 0; a < 4; a++) sb.append(sliceSize(a, 6)).append(',');
        return sb.toString();
    }

    /** A key put is found, with its value. */
    public static long putGet(long k, long v) {
        IMap<Long, Long> m = new Map<Long, Long>().put(1L, 7L).put(3L, 9L);
        return m.put(k, v).get(k, -1L);
    }

    /** Of keys 0..4, the one removed is gone and the size is one less. */
    public static long removeOne(long k) {
        IMap<Long, Long> m = new Map<>();
        for (long i = 0; i < 5; i++) m = m.put(i, i * 10);
        IMap<Long, Long> r = m.remove(k);
        return r.size() * 10 + (r.contains(k) ? 1 : 0);
    }

    /** n puts on a linear map, then forked, equal the same puts on persistent maps. */
    public static boolean linearIsPersistent(long n) {
        IMap<Long, Long> lin = new Map<Long, Long>().linear();
        IMap<Long, Long> per = new Map<>();
        for (long i = 0; i < n; i++) {
            lin.put(i * 3, i);
            per = per.put(i * 3, i);
        }
        return lin.forked().equals(per);
    }

    /** Keys whose hashes collide (k % 2) stay apart. */
    public static long collisions() {
        IMap<Long, Long> m = new Map<Long, Long>(k -> k % 2, (a, b) -> a.longValue() == b.longValue());
        for (long i = 0; i < 4; i++) m = m.put(i, i + 100);
        long s = 0;
        for (long i = 0; i < 4; i++) s += m.get(i, 0L);
        return m.size() * 1000 + s;
    }

    /** List appends at both ends, indexed. */
    public static long listEnds() {
        IList<Long> l = new List<Long>().addLast(5L).addLast(6L).addFirst(4L);
        return l.nth(0) * 100 + l.nth(2);
    }

    /** A slice of a list of 10 has b - a elements. */
    public static long sliceSize(long a, long b) {
        IList<Long> l = new List<>();
        for (long i = 0; i < 10; i++) l = l.addLast(i);
        return l.slice(a, b).size();
    }
}
