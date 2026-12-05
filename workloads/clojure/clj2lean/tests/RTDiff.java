import clojure.lang.RT;

public final class RTDiff {
    static void row(String label, Object v) {
        System.out.println(label + " => " + RT.printString(v));
    }

    public static void main(String[] args) {
        row("count-nil", RT.count(null));
        row("seq-nil", RT.seq(null));
        row("count-vec", RT.count(clojure.lang.PersistentVector.adopt(new Object[]{1L, 2L, 3L})));
        row("seq-vec", RT.seq(clojure.lang.PersistentVector.adopt(new Object[]{1L, 2L, 3L})));
        row("count-list", RT.count(clojure.lang.PersistentList.create(java.util.Arrays.asList(1L, 2L))));
        row("seq-list", RT.seq(clojure.lang.PersistentList.create(java.util.Arrays.asList(1L, 2L))));
        row("count-map", RT.count(clojure.lang.PersistentArrayMap.create(java.util.Map.of(clojure.lang.Keyword.intern(null, "a"), 1L))));
        row("seq-map", RT.seq(clojure.lang.PersistentArrayMap.create(java.util.Map.of(clojure.lang.Keyword.intern(null, "a"), 1L))));
        row("count-set", RT.count(clojure.lang.PersistentHashSet.create(java.util.Arrays.asList(1L, 2L))));
        row("seq-set", RT.seq(clojure.lang.PersistentHashSet.create(java.util.Arrays.asList(1L, 2L))));
        row("count-str", RT.count("ab"));
        row("seq-str", RT.seq("ab"));
    }
}
