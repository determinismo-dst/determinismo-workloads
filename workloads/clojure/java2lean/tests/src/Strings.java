/** Strings: concatenation by static type, hashCode, compareTo, substring, chars. */
public class Strings {
    public static String run() {
        String s = "ab" + 'c' + 1 + 2L + true + null + 1.5;
        String t = 1 + 2 + "x" + 1 + 2;
        char[] cs = {'h', 'i'};
        String u = new String(cs);
        Object o = null;
        String v = "v" + o;
        StringBuilder sb = new StringBuilder("sb:");
        sb.append("x").append(3).append('y');
        return s + "|" + t + "|" + u + "|" + v + "|" + "hello".hashCode() + "|" + "".hashCode() + "|"
            + "apple".compareTo("apricot") + "|" + "ab".compareTo("abc") + "|" + "hello".substring(1, 3)
            + "|" + "hello".charAt(4) + "|" + "hello".length() + "|" + sb + "|" + "x".equals("x")
            + "|" + "日本".hashCode();
    }
}
