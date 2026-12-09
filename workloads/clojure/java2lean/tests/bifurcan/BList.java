import io.lacuna.bifurcan.*;

/** bifurcan's List (an RRB tree): appends at both ends, nth, set, slices, concatenation. */
public class BList {
    public static String run() {
        StringBuilder sb = new StringBuilder();
        IList<Long> l = new List<>();
        for (long i = 0; i < 70; i++) l = l.addLast(i);
        for (long i = 0; i < 10; i++) l = l.addFirst(-i);
        sb.append(l.size()).append(' ').append(l.nth(0)).append(' ').append(l.nth(79)).append(' ').append(l.first()).append(' ').append(l.last()).append(' ');
        IList<Long> s = l.slice(5, 40);
        sb.append(s.size()).append(' ').append(s.nth(0)).append(' ').append(s.nth(34)).append(' ');
        IList<Long> c = l.concat(s);
        sb.append(c.size()).append(' ').append(c.nth(85)).append(' ');
        IList<Long> t = l.set(3, 1000L).removeFirst().removeLast();
        sb.append(t.size()).append(' ').append(t.nth(2)).append(' ').append(l.nth(3)).append(' ');
        long sum = 0;
        for (Long x : c) sum += x;
        sb.append(sum).append(' ');
        IList<String> words = List.of("a", "b", "c");
        sb.append(words.size()).append(words.nth(1)).append(' ');
        IList<Long> lin = new List<Long>().linear();
        for (long i = 0; i < 50; i++) lin.addLast(i * 2);
        sb.append(lin.forked().nth(49)).append(' ').append(l.equals(l.slice(0, 80)));
        return sb.toString();
    }
}
