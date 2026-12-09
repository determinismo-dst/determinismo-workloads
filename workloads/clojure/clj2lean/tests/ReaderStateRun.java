import clojure.lang.LispReader;
import clojure.lang.RT;

import java.io.PushbackReader;
import java.io.StringReader;

/** The JVM side of the stateful reader-macro model. */
public final class ReaderStateRun {
    static PushbackReader reader(String s) {
        return new PushbackReader(new StringReader(s));
    }

    static void row(String label, Object v) {
        System.out.println(label + " => " + RT.printString(v));
    }

    interface Thunk {
        Object get() throws Exception;
    }

    static void rowTry(String label, Thunk t) {
        try {
            row(label, t.get());
        } catch (Throwable ex) {
            System.out.println(label + " => ERR");
        }
    }

    public static void main(String[] args) {
        // RT first: with a Clojure built without AOT, initializing LispReader first would load
        // core.clj from source while LispReader's own statics are still unset.
        try { Class.forName("clojure.lang.RT"); } catch (ClassNotFoundException e) { throw new RuntimeException(e); }
        LispReader.StringReader sr = new LispReader.StringReader();
        rowTry("string", () -> sr.invoke(reader("hello\""), null, null, null));
        rowTry("string-escapes", () -> sr.invoke(reader("a\\nb\\tc\\\"d\\\\e\""), null, null, null));
        rowTry("string-unicode", () -> sr.invoke(reader("\\u0041\""), null, null, null));
        rowTry("string-octal", () -> sr.invoke(reader("\\101\""), null, null, null));
        rowTry("string-bad-unicode", () -> sr.invoke(reader("\\u00\""), null, null, null));
        rowTry("string-bad-escape", () -> sr.invoke(reader("\\q\""), null, null, null));
        rowTry("comment", () -> {
            PushbackReader cr = reader(";comment\nx");
            new LispReader.CommentReader().invoke(cr, null, null, null);
            return LispReader.read(cr, false, null, false);
        });
        rowTry("comment-eof", () -> {
            PushbackReader cr = reader(";comment");
            new LispReader.CommentReader().invoke(cr, null, null, null);
            return LispReader.read(cr, false, null, false);
        });
        LispReader.MetaReader mr = new LispReader.MetaReader();
        rowTry("meta", () -> mr.invoke(reader(":foo [1]"), null, null, null));
        rowTry("meta-invalid", () -> mr.invoke(reader("1 x"), null, null, null));
    }
}
