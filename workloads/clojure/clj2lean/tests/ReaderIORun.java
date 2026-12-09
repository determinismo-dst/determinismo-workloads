import clojure.lang.LineNumberingPushbackReader;

import java.io.StringReader;

/** The JVM side of the LineNumberingPushbackReader I/O model. */
public final class ReaderIORun {
    static void row(String label, String s) {
        System.out.println(label + " => " + s);
    }

    public static void main(String[] args) throws Exception {
        // RT first: with a Clojure built without AOT, initializing LispReader first would load
        // core.clj from source while LispReader's own statics are still unset.
        try { Class.forName("clojure.lang.RT"); } catch (ClassNotFoundException e) { throw new RuntimeException(e); }
        LineNumberingPushbackReader r = new LineNumberingPushbackReader(new StringReader("a\nb"));
        r.captureString();
        row("initial", r.getLineNumber() + "/" + r.getColumnNumber() + "/" + r.atLineStart());
        int c1 = r.read();
        row("read-a", c1 + " " + r.getLineNumber() + "/" + r.getColumnNumber() + "/" + r.atLineStart());
        int c2 = r.read();
        row("read-newline", c2 + " " + r.getLineNumber() + "/" + r.getColumnNumber() + "/" + r.atLineStart());
        r.unread(c2);
        row("unread-newline", r.getLineNumber() + "/" + r.getColumnNumber() + "/" + r.atLineStart());
        int c3 = r.read();
        row("read-newline-2", c3 + " " + r.getLineNumber() + "/" + r.getColumnNumber() + "/" + r.atLineStart());
        int c4 = r.read();
        row("read-b", c4 + " " + r.getLineNumber() + "/" + r.getColumnNumber() + "/" + r.atLineStart());
        String cap = r.getString();
        row("capture", "\"" + cap.replace("\n", "\\n") + "\"");
    }
}
