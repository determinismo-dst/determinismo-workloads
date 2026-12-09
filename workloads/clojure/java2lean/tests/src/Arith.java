/** Primitive arithmetic: wrapping, truncating division, shifts, narrowing, chars, doubles. */
public class Arith {
    public static String run() {
        StringBuilder sb = new StringBuilder();
        int a = Integer.MAX_VALUE;
        a += 1;
        sb.append(a).append(' ');
        long b = Long.MIN_VALUE;
        b -= 1;
        sb.append(b).append(' ');
        sb.append(-7 / 2).append(' ').append(-7 % 2).append(' ').append(7 % -2).append(' ');
        sb.append(-7L / 2L).append(' ').append(-7L % 2L).append(' ');
        sb.append(1 << 33).append(' ').append(1L << 33).append(' ');
        sb.append(-16 >> 2).append(' ').append(-16 >>> 28).append(' ').append(-16L >>> 60).append(' ');
        byte by = 120;
        by += 10;
        sb.append(by).append(' ');
        short sh = (short) 70000;
        sb.append(sh).append(' ');
        char c = 'a';
        c += 2;
        sb.append(c).append(' ').append(c + 1).append(' ').append((char) (c + 1)).append(' ');
        int i = 5;
        int j = i++ + ++i;
        sb.append(i).append(' ').append(j).append(' ');
        sb.append((int) 3.99).append(' ').append((int) -3.99).append(' ').append((long) 1e19).append(' ');
        double d = 7.5 % 2;
        sb.append(d).append(' ').append(1.0 / 3).append(' ').append(0.1 + 0.2).append(' ');
        sb.append(~5).append(' ').append(5 & 3).append(' ').append(5 | 3).append(' ').append(5 ^ 3).append(' ');
        sb.append(Integer.bitCount(255)).append(' ').append(Long.numberOfTrailingZeros(64)).append(' ');
        sb.append(Math.min(3, -4)).append(' ').append(Math.max(3L, 9L)).append(' ');
        try {
            int z = 0;
            sb.append(1 / z);
        } catch (ArithmeticException e) {
            sb.append("div0:").append(e.getMessage());
        }
        return sb.toString();
    }
}
