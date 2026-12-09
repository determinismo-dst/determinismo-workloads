import io.lacuna.bifurcan.*;

/** bifurcan's Set, IntMap and SortedMap. */
public class BSets {
    public static String run() {
        StringBuilder sb = new StringBuilder();
        ISet<Long> a = new Set<>();
        ISet<Long> b = new Set<>();
        for (long i = 0; i < 30; i++) a = a.add(i);
        for (long i = 20; i < 50; i++) b = b.add(i);
        sb.append(a.union(b).size()).append(' ').append(a.intersection(b).size()).append(' ').append(a.difference(b).size()).append(' ');
        sb.append(a.contains(29L)).append(a.contains(30L)).append(' ');
        IntMap<String> im = new IntMap<>();
        for (long i = -20; i < 20; i += 3) im = im.put(i, "v" + i);
        sb.append(im.size()).append(' ').append(im.get(-17L).get()).append(' ').append(im.floor(0L).key()).append(' ').append(im.ceil(0L).key()).append(' ');
        sb.append(im.first().key()).append(' ').append(im.last().key()).append(' ');
        IntMap<String> r = im.slice(-5L, 10L);
        sb.append(r.size()).append(' ');
        ISortedMap<Long, Long> sm = new SortedMap<>();
        for (long i = 0; i < 30; i++) sm = sm.put((i * 17) % 31, i);
        sb.append(sm.size()).append(' ').append(sm.first().key()).append(' ').append(sm.last().key()).append(' ');
        sb.append(sm.floor(15L).key()).append(' ').append(sm.ceil(15L).key()).append(' ');
        StringBuilder ks = new StringBuilder();
        for (IEntry<Long, Long> e : sm.remove(3L)) ks.append(e.key()).append(',');
        sb.append(ks);
        return sb.toString();
    }
}
