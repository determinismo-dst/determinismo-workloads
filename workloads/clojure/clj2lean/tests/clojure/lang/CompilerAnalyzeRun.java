package clojure.lang;

/** The JVM side of the mechanically translated Compiler.analyze literal/collection paths. */
public final class CompilerAnalyzeRun {
    static void row(String label, Object v) {
        System.out.println(label + " => " + RT.printString(v));
    }

    static void analyze(String label, String source) {
        try {
            Object form = RT.readString(source);
            Compiler.Expr expr = Compiler.analyze(Compiler.C.EVAL, form);
            row(label, expr.eval());
        } catch (Throwable t) {
            System.out.println(label + " => ERR");
        }
    }

    static void analyzeClass(String label, String source) {
        try {
            Object form = RT.readString(source);
            Object expr = Compiler.analyze(Compiler.C.EVAL, form);
            row(label, expr.getClass().getName().replace('$', '.'));
        } catch (Throwable t) {
            System.out.println(label + " => ERR");
        }
    }

    public static void main(String[] args) {
        RT.init();
        Var.pushThreadBindings(RT.map(Compiler.LOADER, RT.makeClassLoader()));
        analyze("nil", "nil");
        analyze("true", "true");
        analyze("false", "false");
        analyze("long", "42");
        analyze("double", "3.5");
        analyze("string", "\"hi\"");
        analyze("keyword", ":kw");
        analyze("empty-list", "()");
        analyze("empty-vector", "[]");
        analyze("empty-map", "{}");
        analyze("empty-set", "#{}");
        analyze("vector", "[1 2]");
        analyze("map", "{:a 1}");
        analyze("set", "#{1 2}");
        analyze("nested-vector", "[[1] 2]");
        analyze("nested-map", "{:a [1] :b 2}");
        analyze("quote-symbol", "(quote x)");
        analyze("quote-list", "(quote (a b))");
        analyze("quote-vector", "(quote [1 2])");
        analyze("do", "(do 1 2)");
        analyze("do-empty", "(do)");
        analyze("invoke-keyword", "(:a {:a 1})");
        analyze("invoke-vector", "([1 2] 0)");
        analyze("invoke-map", "({:a 1} :a)");
        analyze("invoke-set", "(#{1 2} 1)");
        Compiler.LocalBinding lb = new Compiler.LocalBinding(
                0, Symbol.intern("x"), null, new Compiler.NumberExpr(1L), true, null);
        row("local-binding-name", lb.name);
        row("local-binding-idx", lb.idx);
        row("local-binding-isarg", lb.isArg);
        Compiler.BindingInit bi = new Compiler.BindingInit(lb, new Compiler.NumberExpr(1L));
        row("binding-init-binding-name", bi.binding().name);
        row("binding-init-init-eval", bi.init().eval());
        analyzeClass("fn-class", "(fn* [] 42)");
        analyzeClass("let-class", "(let* [x 1] 42)");
        analyze("fn-eval", "((fn* [] 42))");
        analyze("let-eval", "(let* [x 1] x)");
        analyze("fn-param", "((fn* [x] x) 7)");
        analyze("fn-two-params", "((fn* [x y] x) 1 2)");
        analyze("let-two-bindings", "(let* [x 1 y 2] y)");
        analyze("let-if", "(let* [x 1] (if x 2 3))");
    }
}
