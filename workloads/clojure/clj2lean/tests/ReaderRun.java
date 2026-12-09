import clojure.lang.LispReader;
import clojure.lang.RT;

import java.io.BufferedReader;
import java.io.FileReader;
import java.io.PushbackReader;
import java.io.StringReader;

/** The JVM side of the reader corpus differential. */
public final class ReaderRun {
    public static void main(String[] args) throws Exception {
        // RT first: with a Clojure built without AOT, initializing LispReader first would load
        // core.clj from source while LispReader's own statics are still unset.
        try { Class.forName("clojure.lang.RT"); } catch (ClassNotFoundException e) { throw new RuntimeException(e); }
        try (BufferedReader r = new BufferedReader(new FileReader("tests/reader_corpus.txt"))) {
            String line;
            while ((line = r.readLine()) != null) {
                if (line.isEmpty()) continue;
                try {
                    PushbackReader pr = new PushbackReader(new StringReader(line));
                    Object v = LispReader.read(pr, false, null, false);
                    System.out.println(RT.printString(v));
                } catch (Throwable t) {
                    System.out.println("ERR");
                }
            }
        }
    }
}
