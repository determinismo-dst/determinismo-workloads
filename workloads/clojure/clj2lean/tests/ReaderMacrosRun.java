import clojure.lang.LispReader;
import clojure.lang.RT;
import clojure.lang.Symbol;

import java.io.PushbackReader;
import java.io.StringReader;

/** The JVM side of the mechanically translated reader-macro classes. */
public final class ReaderMacrosRun {
    static PushbackReader reader(String s) {
        return new PushbackReader(new StringReader(s));
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + RT.printString(v));
    }

    public static void main(String[] args) {
        LispReader.WrappingReader w = new LispReader.WrappingReader(Symbol.intern("quote"));
        row("wrapping-quote", w.invoke(reader("x"), null, null, null));
        LispReader.VectorReader v = new LispReader.VectorReader();
        row("vector-reader", v.invoke(reader("1 2]"), null, null, null));
        LispReader.ListReader l = new LispReader.ListReader();
        row("list-reader", l.invoke(reader("a b)"), null, null, null));
        LispReader.MapReader m = new LispReader.MapReader();
        row("map-reader", m.invoke(reader(":a 1}"), null, null, null));
        LispReader.SetReader st = new LispReader.SetReader();
        row("set-reader", st.invoke(reader("1}"), null, null, null));
        LispReader.VarReader vr = new LispReader.VarReader();
        row("var-reader", vr.invoke(reader("x"), null, null, null));
        try {
            new LispReader.UnreadableReader().invoke(reader("x"), null, null, null);
            row("unreadable", "NOERR");
        } catch (Throwable t) {
            System.out.println("unreadable => ERR");
        }
        try {
            new LispReader.UnmatchedDelimiterReader().invoke(reader("x"), ')', null, null);
            row("unmatched", "NOERR");
        } catch (Throwable t) {
            System.out.println("unmatched => ERR");
        }
    }
}
