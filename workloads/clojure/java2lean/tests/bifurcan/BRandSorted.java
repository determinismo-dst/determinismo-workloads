import io.lacuna.bifurcan.*;

/** Random operations on SortedMap and IntMap: puts, removes, floor and ceiling, slices, order. */
public class BRandSorted {
    static long digest(IMap<Long, Long> m) {
        long d = m.size();
        for (IEntry<Long, Long> e : m) d = d * 31 + e.key() * 7 + e.value();
        return d;
    }

    public static String run() {
        Rng r = new Rng(8);
        ISortedMap<Long, Long> s = new SortedMap<>();
        IntMap<Long> im = new IntMap<>();
        long acc = 0;
        for (int i = 0; i < 300; i++) {
            long k = r.below(100) - 50;
            switch (r.below(6)) {
                case 0, 1 -> { Long v = (long) i; s = s.put(k, v); im = im.put(k, v); }
                case 2 -> { s = s.remove(k); im = im.remove(k); }
                case 3 -> {
                    IEntry<Long, Long> f = s.floor(k);
                    IEntry<Long, Long> g = im.floor(k);
                    acc += (f == null ? 1000 : f.key()) * 3 + (g == null ? 1000 : g.key());
                }
                case 4 -> {
                    IEntry<Long, Long> f = s.ceil(k);
                    IEntry<Long, Long> g = im.ceil(k);
                    acc += (f == null ? 1000 : f.key()) * 5 + (g == null ? 1000 : g.key());
                }
                default -> acc += digest(s.slice(k, k + 20)) + digest(im.slice(k, k + 20));
            }
        }
        return s.size() + ":" + im.size() + ":" + acc + ":" + digest(s) + ":" + digest(im) + ":" + s.first().key() + ":" + im.last().key();
    }
}
