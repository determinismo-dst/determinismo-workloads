/** A deterministic generator (xorshift64*), the same on the JVM and in the model. */
public class Rng {
    long s;
    Rng(long seed) { s = seed == 0 ? 0x9E3779B97F4A7C15L : seed; }
    long next() {
        s ^= s >>> 12;
        s ^= s << 25;
        s ^= s >>> 27;
        return s * 0x2545F4914F6CDD1DL;
    }
    /** In [0, n). */
    int below(int n) { return (int) Long.remainderUnsigned(next(), n); }
}
