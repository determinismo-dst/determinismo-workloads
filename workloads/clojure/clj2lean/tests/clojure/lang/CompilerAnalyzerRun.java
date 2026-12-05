package clojure.lang;

/** The JVM side of the first mechanically translated Compiler analyzer expressions. */
public final class CompilerAnalyzerRun {
    static void row(String label, Object v) {
        System.out.println(label + " => " + RT.printString(v));
    }

    public static void main(String[] args) {
        row("nil-eval", new Compiler.NilExpr().eval());
        row("true-eval", new Compiler.BooleanExpr(true).eval());
        row("false-eval", new Compiler.BooleanExpr(false).eval());
        row("string-eval", new Compiler.StringExpr("hi").eval());
        row("empty-list-eval", new Compiler.EmptyExpr(PersistentList.EMPTY).eval());
        row("empty-vector-eval", new Compiler.EmptyExpr(PersistentVector.EMPTY).eval());
        row("keyword-eval", new Compiler.KeywordExpr(Keyword.intern("a")).eval());
        row("number-eval", new Compiler.NumberExpr(42L).eval());
    }
}
