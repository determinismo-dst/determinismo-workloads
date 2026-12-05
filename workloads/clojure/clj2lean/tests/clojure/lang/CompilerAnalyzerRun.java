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
        Compiler.Expr s1 = new Compiler.StringExpr("a");
        Compiler.Expr s2 = new Compiler.StringExpr("b");
        Compiler.Expr n1 = new Compiler.NumberExpr(1L);
        Compiler.Expr n2 = new Compiler.NumberExpr(2L);
        row("list-expr-eval", new Compiler.ListExpr(PersistentVector.create(s1, s2)).eval());
        row("vector-expr-eval", new Compiler.VectorExpr(PersistentVector.create(s1, s2)).eval());
        row("map-expr-eval", new Compiler.MapExpr(PersistentVector.create(s1, n1)).eval());
        row("set-expr-eval", new Compiler.SetExpr(PersistentVector.create(n1, n2)).eval());
        row("body-expr-eval", new Compiler.BodyExpr(PersistentVector.create(s1, n2)).eval());
        row("if-true-eval", new Compiler.IfExpr(0, 0, new Compiler.BooleanExpr(true), s1, s2).eval());
        row("if-false-eval", new Compiler.IfExpr(0, 0, new Compiler.BooleanExpr(false), s1, s2).eval());
    }
}
