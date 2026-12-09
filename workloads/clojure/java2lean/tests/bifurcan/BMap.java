import io.lacuna.bifurcan.*;

/** bifurcan's Map: persistent puts and removes, lookups, iteration order, set operations,
 * linear (transient) use. */
public class BMap {
    public static String run() {
        StringBuilder sb = new StringBuilder();
        IMap<Long, Long> m = new Map<>();
        for (long i = 0; i < 40; i++) m = m.put(i * 7, i);
        IMap<Long, Long> m2 = m.remove(14L).remove(1000L).put(7L, 99L);
        sb.append(m.size()).append(' ').append(m2.size()).append(' ');
        sb.append(m.get(14L).get()).append(' ').append(m2.get(14L).isPresent()).append(' ').append(m2.get(7L, -1L)).append(' ');
        long sum = 0;
        for (IEntry<Long, Long> e : m2) sum += e.key() * 3 + e.value();
        sb.append(sum).append(' ');
        StringBuilder order = new StringBuilder();
        long n = 0;
        for (IEntry<Long, Long> e : m) { if (n++ < 8) order.append(e.key()).append(','); }
        sb.append(order).append(' ');
        IMap<String, Long> s = new Map<>();
        for (String w : new String[] {"alpha", "beta", "gamma", "delta", "beta"}) s = s.update(w, v -> v == null ? 1L : v + 1);
        sb.append(s.get("beta").get()).append(s.size()).append(' ');
        IMap<Long, Long> evens = new Map<>();
        for (long i = 0; i < 40; i += 2) evens = evens.put(i * 7, 0L);
        sb.append(m.difference(evens).size()).append(' ').append(m.intersection(evens).size()).append(' ');
        sb.append(m.union(evens).size()).append(' ').append(m.equals(m2)).append(' ').append(m.equals(m.remove(14L).put(14L, 2L))).append(' ');
        Map<Long, Long> lin = new Map<Long, Long>().linear();
        for (long i = 0; i < 30; i++) lin.put(i, i * i);
        lin.remove(3L);
        IMap<Long, Long> frozen = lin.forked();
        sb.append(frozen.size()).append(' ').append(frozen.get(5L).get()).append(' ').append(frozen.contains(3L)).append(' ');
        sb.append(m.indexOf(21L).isPresent()).append(' ');
        sb.append(m.hashCode() == m.clone().hashCode());
        return sb.toString();
    }
}
