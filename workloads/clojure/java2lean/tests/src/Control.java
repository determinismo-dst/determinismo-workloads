/** Control flow: labeled break/continue, do-while, switches (fallthrough, strings, enums, arrows,
 * expressions), exceptions with finally, custom exception classes. */
public class Control {
    enum Color { RED, GREEN, BLUE; Color next() { return values()[(ordinal() + 1) % values().length]; } }

    static class MyEx extends RuntimeException {
        final int code;
        MyEx(String m, int code) { super(m); this.code = code; }
    }

    static String sw(int x) {
        StringBuilder sb = new StringBuilder();
        switch (x) {
            case 1: sb.append("one");
            case 2: sb.append("two"); break;
            case 3:
            case 4: sb.append("3or4"); break;
            default: sb.append("other");
        }
        return sb.toString();
    }

    static int strSw(String s) {
        switch (s) {
            case "a": return 1;
            case "b": return 2;
            default: return 0;
        }
    }

    static String colorSw(Color c) {
        return switch (c) {
            case RED -> "r";
            case GREEN -> { String g = "g"; yield g + g; }
            default -> "b";
        };
    }

    static int thrower(int n) {
        if (n > 2) throw new MyEx("big " + n, n);
        if (n < 0) throw new IllegalArgumentException("neg");
        return n;
    }

    static String tryIt(int n, StringBuilder log) {
        try {
            log.append("t");
            return "ok" + thrower(n);
        } catch (MyEx e) {
            log.append("c").append(e.code);
            return "my:" + e.getMessage();
        } catch (RuntimeException e) {
            return "rt:" + e.getMessage();
        } finally {
            log.append("f");
        }
    }

    public static String run() {
        StringBuilder sb = new StringBuilder();
        outer:
        for (int i = 0; i < 5; i++) {
            for (int j = 0; j < 5; j++) {
                if (j == 3) continue outer;
                if (i == 3) break outer;
                sb.append(i * 10 + j).append(',');
            }
        }
        int k = 0;
        do { k += 3; } while (k < 10);
        sb.append(" k=").append(k);
        sb.append(' ').append(sw(1)).append(sw(2)).append(sw(4)).append(sw(9));
        sb.append(' ').append(strSw("b")).append(strSw("z"));
        sb.append(' ').append(colorSw(Color.RED)).append(colorSw(Color.GREEN)).append(colorSw(Color.BLUE));
        sb.append(' ').append(Color.BLUE.next()).append(Color.valueOf("GREEN").ordinal()).append(Color.values().length);
        StringBuilder log = new StringBuilder();
        sb.append(' ').append(tryIt(1, log)).append(tryIt(5, log)).append(tryIt(-1, log)).append(' ').append(log);
        try {
            Color.valueOf("PINK");
        } catch (IllegalArgumentException e) {
            sb.append(' ').append(e.getMessage());
        }
        int w = 0;
        while (true) { if (++w > 4) break; }
        sb.append(' ').append(w);
        blk: { if (w > 0) break blk; sb.append("never"); }
        return sb.toString();
    }
}
