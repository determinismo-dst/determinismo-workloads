import java.util.Iterator;
import java.util.function.*;

/** Inner, anonymous and local classes; lambdas and method references; captures. */
public class Inner implements Iterable<Long> {
    final long n;
    Inner(long n) { this.n = n; }

    class Counter {
        long k = 0;
        long next() { k += n; return k; }
    }

    public Iterator<Long> iterator() {
        long start = 10;
        return new Iterator<Long>() {
            long i = 0;
            public boolean hasNext() { return i < n; }
            public Long next() { return start + i++; }
        };
    }

    static long twice(LongUnaryOperator f, long x) { return f.applyAsLong(f.applyAsLong(x)); }
    static long plus(long a, long b) { return a + b; }
    long times(long x) { return x * n; }

    public static String run() {
        StringBuilder sb = new StringBuilder();
        Inner in = new Inner(3);
        Inner.Counter c = in.new Counter();
        c.next();
        sb.append(c.next()).append(' ');
        for (long x : in) sb.append(x).append(',');
        long k = 5;
        LongUnaryOperator addK = x -> x + k;
        sb.append(twice(addK, 1)).append(' ');
        LongBinaryOperator p = Inner::plus;
        sb.append(p.applyAsLong(2, 40)).append(' ');
        LongUnaryOperator t = in::times;
        sb.append(t.applyAsLong(7)).append(' ');
        Function<Inner, Long> getN = i -> i.n;
        sb.append(getN.apply(new Inner(9))).append(' ');
        LongFunction<Inner> mk = Inner::new;
        sb.append(mk.apply(4).times(2)).append(' ');
        Supplier<String> sup = () -> "s" + k;
        sb.append(sup.get()).append(' ');
        Function<Long, Long> inc = x -> x + 1;
        Function<Long, Long> both = inc.andThen(x -> x * 10);
        class Local {
            long go(long y) { return y + k + in.n; }
        }
        sb.append(new Local().go(1)).append(' ');
        BiFunction<Long, Long, Long> f2 = (a, b) -> {
            long r = 0;
            for (long i = a; i < b; i++) r += i;
            return r;
        };
        sb.append(f2.apply(1L, 5L)).append(' ');
        Runnable r = () -> sb.append("ran");
        r.run();
        return sb.toString();
    }
}
