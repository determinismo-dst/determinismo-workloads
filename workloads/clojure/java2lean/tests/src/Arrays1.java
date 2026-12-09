/** Arrays: defaults, 2D, arraycopy (overlapping), clone, bounds, Objects.hash. */
public class Arrays1 {
    public static String run() {
        StringBuilder sb = new StringBuilder();
        int[] a = new int[5];
        for (int i = 0; i < a.length; i++) a[i] = i * i;
        System.arraycopy(a, 0, a, 1, 4);
        for (int x : a) sb.append(x).append(',');
        long[][] g = new long[3][4];
        g[2][3] = 7;
        sb.append(' ').append(g.length).append(g[0].length).append(g[2][3]).append(g[1][1]);
        Object[] os = {"a", null, 3L};
        Object[] cp = os.clone();
        cp[0] = "b";
        sb.append(' ').append(os[0]).append(cp[0]).append(cp[1]).append(cp.length);
        String[] ss = new String[2];
        sb.append(' ').append(ss[1]);
        try {
            a[5] = 1;
        } catch (ArrayIndexOutOfBoundsException e) {
            sb.append(" oob");
        }
        sb.append(' ').append(java.util.Objects.hash(1L, "x", null)).append(' ').append(java.util.Objects.equals(null, null));
        boolean[] bs = new boolean[2];
        bs[1] |= true;
        sb.append(' ').append(bs[0]).append(bs[1]);
        int[] counts = new int[3];
        counts[1] += 5;
        counts[1]++;
        sb.append(' ').append(counts[1]);
        return sb.toString();
    }
}
