package clojure.lang;

import clojure.asm.ClassVisitor;
import clojure.asm.ClassWriter;
import clojure.asm.Label;
import clojure.asm.MethodVisitor;
import clojure.asm.Opcodes;
import clojure.asm.Type;
import clojure.asm.commons.GeneratorAdapter;
import clojure.asm.commons.Method;

import java.util.ArrayList;
import java.util.List;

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

    static String opcodeName(int opcode) {
        if (opcode == Opcodes.ACONST_NULL) return "ACONST_NULL";
        if (opcode == Opcodes.POP) return "POP";
        if (opcode == Opcodes.IF_ACMPEQ) return "IF_ACMPEQ";
        if (opcode == Opcodes.ASTORE) return "ASTORE";
        if (opcode == Opcodes.ALOAD) return "ALOAD";
        return Integer.toString(opcode);
    }

    static class Recorder extends GeneratorAdapter {
        final List<String> calls = new ArrayList<>();

        Recorder() {
            super(Opcodes.ASM9,
                    new ClassWriter(0).visitMethod(Opcodes.ACC_PUBLIC, "x", "()V", null, null),
                    Opcodes.ACC_PUBLIC, "x", "()V");
        }

        @Override
        public void visitInsn(int opcode) {
            calls.add("visitInsn " + opcodeName(opcode));
        }

        @Override
        public void pop() {
            calls.add("pop");
        }

        @Override
        public void push(String s) {
            calls.add("push " + s);
        }

        @Override
        public void getStatic(Type owner, String name, Type type) {
            calls.add("getStatic " + owner.getClassName() + " " + name + " " + type.getClassName());
        }

        @Override
        public void push(int value) {
            calls.add("push " + value);
        }

        @Override
        public void newArray(Type type) {
            calls.add("newArray " + type.getClassName());
        }

        @Override
        public void dup() {
            calls.add("dup");
        }

        @Override
        public void arrayStore(Type type) {
            calls.add("arrayStore " + type.getClassName());
        }

        @Override
        public void invokeStatic(Type owner, Method method) {
            calls.add("invokeStatic " + owner.getClassName() + " " + method.getName());
        }

        @Override
        public void invokeVirtual(Type owner, Method method) {
            calls.add("invokeVirtual " + owner.getClassName() + " " + method.getName());
        }

        @Override
        public void push(boolean value) {
            calls.add("push " + value);
        }

        @Override
        public Label newLabel() {
            calls.add("newLabel");
            return new Label();
        }

        @Override
        public Label mark() {
            calls.add("mark");
            return new Label();
        }

        @Override
        public void mark(Label label) {
            calls.add("mark");
        }

        @Override
        public void visitLineNumber(int line, Label start) {
            calls.add("visitLineNumber " + line);
        }

        @Override
        public void ifNull(Label label) {
            calls.add("ifNull");
        }

        @Override
        public void goTo(Label label) {
            calls.add("goTo");
        }

        @Override
        public void visitJumpInsn(int opcode, Label label) {
            calls.add("visitJumpInsn " + opcodeName(opcode));
        }

        @Override
        public void checkCast(Type type) {
            calls.add("checkCast " + type.getClassName());
        }

        @Override
        public void invokeInterface(Type owner, Method method) {
            calls.add("invokeInterface " + owner.getClassName() + " " + method.getName());
        }

        @Override
        public void visitVarInsn(int opcode, int var) {
            calls.add("visitVarInsn " + opcodeName(opcode) + " " + var);
        }

        @Override
        public void visitTryCatchBlock(Label start, Label end, Label handler, String type) {
            calls.add("visitTryCatchBlock nil nil nil " + type);
        }

        @Override
        public void visitLocalVariable(String name, String descriptor, String signature,
                                       Label start, Label end, int index) {
            calls.add("visitLocalVariable " + name + " " + descriptor + " "
                    + (signature == null ? "nil" : signature) + " nil nil " + index);
        }
    }

    static class RecObj extends Compiler.ObjExpr {
        final List<String> calls;

        RecObj(List<String> calls) {
            super(null);
            this.calls = calls;
        }

        @Override
        public void emitConstant(GeneratorAdapter gen, int id) {
            calls.add("emitConstant");
        }

        @Override
        public void emitKeyword(GeneratorAdapter gen, Keyword k) {
            calls.add("emitKeyword");
        }

        @Override
        public void emitVar(GeneratorAdapter gen, Var v) {
            calls.add("emitVar");
        }

        @Override
        public void emit(Compiler.C context, Compiler.ObjExpr objx, GeneratorAdapter gen) {
            calls.add("initEmit");
        }

        @Override
        public void emitLetFnInits(GeneratorAdapter gen, Compiler.ObjExpr objx, IPersistentSet letFnLocals) {
            calls.add("emitLetFnInits");
        }
    }

    static void emitTryCatchRow(String label) {
        Recorder r = new Recorder();
        RecObj objx = new RecObj(r.calls);
        Compiler.LocalBinding lb = new Compiler.LocalBinding(
                3, Symbol.intern("e"), null, null, false, null);
        Compiler.TryExpr.CatchClause cc = new Compiler.TryExpr.CatchClause(
                Exception.class, lb, new Compiler.StringExpr("h"));
        Compiler.TryExpr e = new Compiler.TryExpr(new Compiler.ConstantExpr("v"),
                PersistentVector.create(cc), null, 1, 2);
        e.emit(Compiler.C.EVAL, objx, r);
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static class MethodRecorder extends MethodVisitor {
        final List<String> calls;

        MethodRecorder(List<String> calls) {
            super(Opcodes.ASM9);
            this.calls = calls;
        }

        @Override
        public void visitCode() {
            calls.add("visitCode");
        }

        @Override
        public void visitLabel(Label label) {
            calls.add("mark");
        }

        @Override
        public void visitLineNumber(int line, Label start) {
            calls.add("visitLineNumber " + line);
        }

        @Override
        public void visitInsn(int opcode) {
            if (opcode == Opcodes.ARETURN) {
                calls.add("returnValue");
            } else {
                calls.add("visitInsn " + opcodeName(opcode));
            }
        }

        @Override
        public void visitLocalVariable(String name, String descriptor, String signature,
                                       Label start, Label end, int index) {
            calls.add("visitLocalVariable " + name + " " + descriptor + " nil nil nil " + index);
        }

        @Override
        public void visitMaxs(int maxStack, int maxLocals) {
            calls.add("endMethod");
        }
    }

    static class RecordingClassVisitor extends ClassVisitor {
        final List<String> calls;

        RecordingClassVisitor(List<String> calls) {
            super(Opcodes.ASM9);
            this.calls = calls;
        }

        @Override
        public MethodVisitor visitMethod(int access, String name, String descriptor,
                                         String signature, String[] exceptions) {
            return new MethodRecorder(calls);
        }
    }

    static void objexprStructureRow(String label) throws Exception {
        Compiler.ObjExpr o = new Compiler.ObjExpr(null);
        o.name = "clj.lean.Probe";
        o.internalName = "clj/lean/Probe";
        o.objtype = Type.getObjectType(o.internalName);
        o.line = 1;
        o.column = 1;
        o.closes = PersistentHashMap.EMPTY;
        o.closesExprs = PersistentVector.EMPTY;
        o.constants = PersistentVector.EMPTY;
        o.usedConstants = PersistentHashSet.EMPTY;
        o.keywordCallsites = PersistentVector.EMPTY;
        o.protocolCallsites = PersistentVector.EMPTY;
        o.opts = PersistentArrayMap.EMPTY;
        o.compile("java/lang/Object", new String[0], false);
        java.lang.reflect.Field f = Compiler.ObjExpr.class.getDeclaredField("bytecode");
        f.setAccessible(true);
        byte[] b = (byte[]) f.get(o);
        List<String> out = new ArrayList<>();
        new clojure.asm.ClassReader(b).accept(new clojure.asm.ClassVisitor(Opcodes.ASM9) {
            @Override
            public void visit(int version, int access, String name, String signature,
                              String superName, String[] interfaces) {
                out.add("CLASS " + name + " " + superName);
            }

            @Override
            public clojure.asm.FieldVisitor visitField(int access, String name, String descriptor,
                                                       String signature, Object value) {
                out.add("FIELD " + name);
                return null;
            }

            @Override
            public clojure.asm.MethodVisitor visitMethod(int access, String name, String descriptor,
                                                         String signature, String[] exceptions) {
                out.add("METHOD " + name);
                return null;
            }
        }, 0);
        row(label, PersistentVector.create(out.toArray(new String[0])));
    }

    static void emitFnMethodRow(String label) {
        Recorder r = new Recorder();
        Compiler.FnMethod fm = new Compiler.FnMethod(null, null);
        fm.line = 1;
        fm.restParm = null;
        fm.prim = null;
        fm.retClass = Object.class;
        fm.reqParms = PersistentVector.EMPTY;
        fm.argLocals = PersistentVector.EMPTY;
        fm.body = new Compiler.BodyExpr(PersistentVector.create(new Compiler.NilExpr()));
        fm.doEmit(null, new RecordingClassVisitor(r.calls));
        r.calls.add(0, "visitMethod ACC_PUBLIC+ACC_FINAL invoke()Ljava/lang/Object;");
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void emitFnMethodDispatchRow(String label) {
        Recorder r = new Recorder();
        Compiler.FnMethod fm = new Compiler.FnMethod(null, null);
        fm.line = 1;
        fm.restParm = null;
        fm.prim = null;
        fm.retClass = Object.class;
        fm.reqParms = PersistentVector.EMPTY;
        fm.argLocals = PersistentVector.EMPTY;
        fm.body = new Compiler.BodyExpr(PersistentVector.create(new Compiler.NilExpr()));
        Compiler.ObjExpr objx = new Compiler.ObjExpr(null);
        fm.emit(objx, new RecordingClassVisitor(r.calls));
        r.calls.add(0, "visitMethod ACC_PUBLIC+ACC_FINAL invoke()Ljava/lang/Object;");
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void emitLetFnRow(String label) {
        Recorder r = new Recorder();
        RecObj init = new RecObj(r.calls);
        RecObj objx = new RecObj(r.calls);
        Compiler.LocalBinding lb = new Compiler.LocalBinding(
                1, Symbol.intern("f"), null, init, false, null);
        Compiler.LetFnExpr e = new Compiler.LetFnExpr(
                PersistentVector.create(new Compiler.BindingInit(lb, init)),
                new Compiler.ConstantExpr("v"));
        e.emit(Compiler.C.EVAL, objx, r);
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void emitRow(String label, Compiler.Expr e, Compiler.C context) {
        Recorder r = new Recorder();
        e.emit(context, new RecObj(r.calls), r);
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void emitBooleanRow(String label, boolean v, Compiler.C context) {
        Recorder r = new Recorder();
        new Compiler.BooleanExpr(v).emit(context, null, r);
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void emitNumberRow(String label, long n, Compiler.C context) {
        Recorder r = new Recorder();
        new Compiler.NumberExpr(n).emit(context, new RecObj(r.calls), r);
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void emitKeywordRow(String label, Compiler.C context) {
        Recorder r = new Recorder();
        new Compiler.KeywordExpr(Keyword.intern("a")).emit(context, new RecObj(r.calls), r);
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void emitConstantRow(String label, Object v, Compiler.C context) {
        Recorder r = new Recorder();
        new Compiler.ConstantExpr(v).emit(context, new RecObj(r.calls), r);
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void emitEmptyRow(String label, Object coll, Compiler.C context) {
        Recorder r = new Recorder();
        new Compiler.EmptyExpr(coll).emit(context, null, r);
        row(label, PersistentVector.create(r.calls.toArray(new String[0])));
    }

    static void resolveRow(String label, String name) {
        try {
            row(label, Compiler.resolve(Symbol.intern(name)).getClass().getName().replace('$', '.'));
        } catch (Throwable t) {
            System.out.println(label + " => ERR");
        }
    }

    static void macroexpand1(String label, String source) {
        try {
            row(label, Compiler.macroexpand1(RT.readString(source)));
        } catch (Throwable t) {
            System.out.println(label + " => ERR");
        }
    }

    static void macroexpand(String label, String source) {
        try {
            row(label, Compiler.macroexpand(RT.readString(source)));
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

    public static void main(String[] args) throws Exception {
        RT.init();
        Var.pushThreadBindings(RT.map(Compiler.LOADER, RT.makeClassLoader()));
        Compiler.eval(RT.readString("(defmacro my-macro [x] 42)"));
        Compiler.eval(RT.readString("(defmacro my-macro-fn [x] 42)"));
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
        macroexpand1("macroexpand1-quote", "(quote x)");
        macroexpand1("macroexpand1-do", "(do 1 2)");
        macroexpand1("macroexpand1-number", "42");
        macroexpand1("macroexpand1-vector", "[1 2]");
        macroexpand("macroexpand-quote", "(quote x)");
        analyzeClass("monitor-enter-class", "(monitor-enter 1)");
        analyzeClass("monitor-exit-class", "(monitor-exit 1)");
        analyzeClass("throw-class", "(throw 1)");
        analyzeClass("try-class", "(try 1)");
        analyzeClass("def-class", "(def x 1)");
        row("macro-function-expand", Compiler.macroexpand1(RT.readString("(my-macro-fn 1)")));
        try {
            Compiler.eval(RT.readString("(def inc-x (fn* [x] x))"));
            row("var-expr-invoke", Compiler.eval(RT.readString("(inc-x 7)")));
        } catch (Throwable t) {
            System.out.println("var-expr-invoke => ERR");
        }
        row("class-resolve", Compiler.eval(RT.readString("java.lang.String")));
        analyzeClass("new-class", "(new java.lang.String \"hi\")");
        analyzeClass("array-class", "String/1");
        analyzeClass("qualified-static-symbol", "clojure.lang.RT/conj");
        analyzeClass("set-assign-class", "(set! clojure.lang.Agent/pooledExecutor nil)");
        analyzeClass("import-star-class", "(clojure.core/import* \"java.lang.String\")");
        analyzeClass("reify-class", "(reify* [clojure.lang.IFn] (invoke [_] 42))");
        analyzeClass("deftype-class", "(deftype* Foo user.Foo [x] :implements [clojure.lang.ILookup] (valAt [_ k] nil))");
        row("new-instance-method-msig", Compiler.NewInstanceMethod.msig("m", new Class[]{}));
        row("new-instance-slashname", Compiler.NewInstanceExpr.slashname(String.class));
        try {
            Compiler.eval(RT.readString("(do (def core-macro-fn (fn* [&form &env x] 42)) (. (var core-macro-fn) (setMacro)) (var core-macro-fn))"));
            row("macroexpanded-defmacro", Compiler.macroexpand1(RT.readString("(core-macro-fn 1)")));
        } catch (Throwable t) {
            System.out.println("macroexpanded-defmacro => ERR");
        }
        analyzeClass("loop-recur-class", "(loop* [x 1] (if true (recur x) x))");
        analyzeClass("loop-recur-tail", "(loop* [x 1] (recur x))");
        analyze("loop-eval", "(loop* [x 1] (if x (recur nil) 42))");
        analyze("loop-no-recur", "(loop* [x nil] (if x 1 2))");
        analyzeClass("var-class", "(var my-macro)");
        analyzeClass("letfn-class", "(letfn* [f (fn* [] 42)] (f))");
        analyze("user-macro", "(my-macro 1)");
        resolveRow("resolve-class", "my-macro");
        Compiler.Expr bodyExpr = new Compiler.BodyExpr(PersistentVector.create(
                new Compiler.StringExpr("a"), new Compiler.StringExpr("b")));
        emitRow("body-emit-eval", bodyExpr, Compiler.C.EVAL);
        emitRow("body-emit-statement", bodyExpr, Compiler.C.STATEMENT);
        Compiler.Expr letInit = new Compiler.ConstantExpr("v");
        Compiler.LocalBinding letLb = new Compiler.LocalBinding(
                1, Symbol.intern("x"), null, letInit, false, null);
        Compiler.Expr letExpr = new Compiler.LetExpr(
                PersistentVector.create(new Compiler.BindingInit(letLb, letInit)),
                new Compiler.StringExpr("b"), false);
        emitRow("let-emit-eval", letExpr, Compiler.C.EVAL);
        Compiler.Expr defExpr = new Compiler.DefExpr(null, 0, 0, Var.create(),
                new Compiler.ConstantExpr("v"), null, true, false);
        emitRow("def-emit-eval", defExpr, Compiler.C.EVAL);
        Compiler.Expr tryExpr = new Compiler.TryExpr(new Compiler.ConstantExpr("v"),
                PersistentVector.EMPTY, null, 1, 2);
        emitRow("try-emit-eval", tryExpr, Compiler.C.EVAL);
        emitTryCatchRow("try-catch-emit-eval");
        emitFnMethodRow("fnmethod-doemit");
        emitFnMethodDispatchRow("fnmethod-emit");
        objexprStructureRow("objexpr-structure");
        emitLetFnRow("letfn-emit-eval");
        emitRow("nil-emit-eval", new Compiler.NilExpr(), Compiler.C.EVAL);
        emitRow("nil-emit-statement", new Compiler.NilExpr(), Compiler.C.STATEMENT);
        emitRow("string-emit-eval", new Compiler.StringExpr("hi"), Compiler.C.EVAL);
        emitRow("string-emit-statement", new Compiler.StringExpr("hi"), Compiler.C.STATEMENT);
        emitBooleanRow("bool-true-emit-eval", true, Compiler.C.EVAL);
        emitBooleanRow("bool-true-emit-statement", true, Compiler.C.STATEMENT);
        emitBooleanRow("bool-false-emit-eval", false, Compiler.C.EVAL);
        emitNumberRow("number-emit-eval", 1L, Compiler.C.EVAL);
        emitNumberRow("number-emit-expression", 1L, Compiler.C.EXPRESSION);
        emitNumberRow("number-emit-statement", 1L, Compiler.C.STATEMENT);
        emitKeywordRow("keyword-emit-eval", Compiler.C.EVAL);
        emitKeywordRow("keyword-emit-statement", Compiler.C.STATEMENT);
        emitConstantRow("constant-emit-eval", 7L, Compiler.C.EVAL);
        emitEmptyRow("empty-list-emit-eval", PersistentList.EMPTY, Compiler.C.EVAL);
        emitEmptyRow("empty-vector-emit-statement", PersistentVector.EMPTY, Compiler.C.STATEMENT);
        emitEmptyRow("empty-map-emit-eval", PersistentArrayMap.EMPTY, Compiler.C.EVAL);
        emitEmptyRow("empty-set-emit-eval", PersistentHashSet.EMPTY, Compiler.C.EVAL);
        Compiler.Expr listExpr = new Compiler.ListExpr(PersistentVector.create(
                new Compiler.StringExpr("a"), new Compiler.NumberExpr(1L)));
        emitRow("list-emit-eval", listExpr, Compiler.C.EVAL);
        emitRow("list-emit-statement", listExpr, Compiler.C.STATEMENT);
        Compiler.Expr vectorExpr = new Compiler.VectorExpr(PersistentVector.create(
                new Compiler.StringExpr("a"), new Compiler.NumberExpr(1L)));
        emitRow("vector-emit-eval", vectorExpr, Compiler.C.EVAL);
        emitRow("vector-emit-statement", vectorExpr, Compiler.C.STATEMENT);
        Compiler.Expr mapExpr = new Compiler.MapExpr(PersistentVector.create(
                new Compiler.KeywordExpr(Keyword.intern("a")), new Compiler.NumberExpr(1L)));
        emitRow("map-emit-eval", mapExpr, Compiler.C.EVAL);
        Compiler.Expr setExpr = new Compiler.SetExpr(PersistentVector.create(new Compiler.NumberExpr(1L)));
        emitRow("set-emit-eval", setExpr, Compiler.C.EVAL);
        Compiler.Expr ifExpr = new Compiler.IfExpr(0, 0, new Compiler.BooleanExpr(true),
                new Compiler.StringExpr("a"), new Compiler.StringExpr("b"));
        emitRow("if-emit-eval", ifExpr, Compiler.C.EVAL);
        Compiler.Expr invokeExpr = new Compiler.InvokeExpr(null, 0, 0, null,
                new Compiler.KeywordExpr(Keyword.intern("a")),
                PersistentVector.create(new Compiler.ConstantExpr(
                        RT.map(Keyword.intern("a"), 1L))),
                false);
        emitRow("invoke-emit-eval", invokeExpr, Compiler.C.EVAL);
    }
}
