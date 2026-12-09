import com.sun.source.util.JavacTask;
import com.sun.tools.javac.api.JavacTaskImpl;
import com.sun.tools.javac.code.Flags;
import com.sun.tools.javac.code.Symbol;
import com.sun.tools.javac.code.Symbol.ClassSymbol;
import com.sun.tools.javac.code.Symbol.MethodSymbol;
import com.sun.tools.javac.code.Symbol.VarSymbol;
import com.sun.tools.javac.code.Type;
import com.sun.tools.javac.code.TypeTag;
import com.sun.tools.javac.code.Types;
import com.sun.tools.javac.tree.JCTree;
import com.sun.tools.javac.tree.JCTree.*;
import com.sun.tools.javac.tree.TreeInfo;
import com.sun.tools.javac.util.Context;

import javax.tools.*;
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.util.*;

/**
 * java2lean's front end: Java source to JSON, through javac's own parser and attribution.
 *
 *   java --add-exports ... JavaFront OUT.json CLASSPATH FILE.java...
 *
 * Every expression comes with its erased type, every name with what javac resolved it to (a
 * local, a field and its declaring class, a method and its declaring class and erased
 * signature, a constructor), every lambda and method reference with the functional interface
 * method it implements. Each class lists its methods under every erased signature they
 * override (the bridges javac would generate), so dispatch by erased signature is Java's.
 * Constructs the back end does not know are emitted as {"op":"unsupported"}.
 */
public class JavaFront {
    final Types types;
    final List<Object> classes = new ArrayList<>();
    final Map<Symbol, Integer> localIds = new IdentityHashMap<>();
    int nextLocal = 0;
    int anon = 0;

    JavaFront(Context ctx) { types = Types.instance(ctx); }

    public static void main(String[] args) throws Exception {
        String out = args[0], cp = args[1];
        List<File> files = new ArrayList<>();
        for (int i = 2; i < args.length; i++) files.add(new File(args[i]));
        JavaCompiler jc = ToolProvider.getSystemJavaCompiler();
        StandardJavaFileManager fm = jc.getStandardFileManager(null, null, StandardCharsets.UTF_8);
        DiagnosticCollector<JavaFileObject> diags = new DiagnosticCollector<>();
        JavacTask task = (JavacTask) jc.getTask(null, fm, diags,
                List.of("-proc:none", "-cp", cp, "-encoding", "UTF-8", "-Xlint:none", "-nowarn"),
                null, fm.getJavaFileObjectsFromFiles(files));
        Iterable<? extends com.sun.source.tree.CompilationUnitTree> units = task.parse();
        task.analyze();
        boolean bad = false;
        for (Diagnostic<? extends JavaFileObject> d : diags.getDiagnostics())
            if (d.getKind() == Diagnostic.Kind.ERROR) { System.err.println(d); bad = true; }
        if (bad) System.exit(1);
        JavaFront f = new JavaFront(((JavacTaskImpl) task).getContext());
        for (com.sun.source.tree.CompilationUnitTree u : units)
            for (JCTree t : ((JCCompilationUnit) u).defs)
                if (t instanceof JCClassDecl c) f.cls(c, null);
        Map<String, Object> doc = new LinkedHashMap<>();
        doc.put("classes", f.classes);
        try (Writer w = new OutputStreamWriter(new FileOutputStream(out), StandardCharsets.UTF_8)) {
            json(w, doc);
            w.write("\n");
        }
    }

    // ------------------------------------------------------------------ types and names

    /** The erased type as Java writes it: `int`, `java.lang.String`, `a.b.C$D`, `int[]`. */
    String ty(Type t) {
        if (t == null) return null;
        t = types.erasure(t);
        switch (t.getTag()) {
            case BOOLEAN: return "boolean";
            case BYTE: return "byte";
            case SHORT: return "short";
            case CHAR: return "char";
            case INT: return "int";
            case LONG: return "long";
            case FLOAT: return "float";
            case DOUBLE: return "double";
            case VOID: return "void";
            case BOT: return "null";
            case ARRAY: return ty(((Type.ArrayType) t).elemtype) + "[]";
            case CLASS: return ((ClassSymbol) t.tsym).flatName().toString();
            default: return t.toString();
        }
    }

    String owner(Symbol s) { return ((ClassSymbol) s.owner).flatName().toString(); }

    /** A method's erased signature: `name(int,java.lang.Object)`. */
    String sig(MethodSymbol m) {
        StringBuilder b = new StringBuilder(m.name.toString()).append('(');
        Type et = types.erasure(m.type);
        boolean first = true;
        for (Type p : et.getParameterTypes()) {
            if (!first) b.append(',');
            b.append(ty(p));
            first = false;
        }
        return b.append(')').toString();
    }

    int local(Symbol s) {
        Integer i = localIds.get(s);
        if (i == null) { i = nextLocal++; localIds.put(s, i); }
        return i;
    }

    static Map<String, Object> node(String op) {
        Map<String, Object> m = new LinkedHashMap<>();
        m.put("op", op);
        return m;
    }

    Map<String, Object> unsupported(JCTree t, String what) {
        Map<String, Object> m = node("unsupported");
        m.put("what", what + " (" + t.getKind() + ")");
        return m;
    }

    // ------------------------------------------------------------------ classes

    void cls(JCClassDecl c, String outer) {
        ClassSymbol s = c.sym;
        Map<String, Object> m = new LinkedHashMap<>();
        m.put("name", s.flatName().toString());
        m.put("kind", (s.flags() & Flags.INTERFACE) != 0 ? "interface"
                : (s.flags() & Flags.ENUM) != 0 ? "enum"
                : (s.flags() & Flags.RECORD) != 0 ? "record" : "class");
        m.put("abstract", (s.flags() & Flags.ABSTRACT) != 0);
        m.put("outer", outer);
        // an inner class (not static, not an interface) holds its enclosing instance
        m.put("inner", outer != null && (s.flags() & Flags.STATIC) == 0
                && (s.flags() & Flags.INTERFACE) == 0 && s.hasOuterInstance());
        Type sup = types.supertype(s.type);
        m.put("super", sup == null || sup.getTag() != TypeTag.CLASS ? null : ty(sup));
        List<Object> ifs = new ArrayList<>();
        for (Type i : types.interfaces(s.type)) ifs.add(ty(i));
        m.put("interfaces", ifs);
        List<Object> fields = new ArrayList<>(), methods = new ArrayList<>(),
                inits = new ArrayList<>(), clinit = new ArrayList<>();
        for (JCTree d : c.defs) {
            if (d instanceof JCVariableDecl v) {
                Map<String, Object> f = new LinkedHashMap<>();
                boolean st = (v.sym.flags() & Flags.STATIC) != 0;
                f.put("name", v.name.toString());
                f.put("type", ty(v.sym.type));
                f.put("static", st);
                // an enum constant: `new` of the enum (or its body class)
                f.put("enumConstant", (v.sym.flags() & Flags.ENUM) != 0);
                fields.add(f);
                if (v.init != null) {
                    Map<String, Object> a = node("putfield");
                    a.put("owner", s.flatName().toString());
                    a.put("name", v.name.toString());
                    a.put("static", st);
                    a.put("value", expr(v.init));
                    (st ? clinit : inits).add(a);
                }
            } else if (d instanceof JCMethodDecl md) {
                methods.add(method(md, s));
            } else if (d instanceof JCBlock b) {
                Map<String, Object> blk = node("block");
                blk.put("stmts", stmts(b.stats));
                ((b.flags & Flags.STATIC) != 0 ? clinit : inits).add(blk);
            } else if (d instanceof JCClassDecl inner) {
                cls(inner, s.flatName().toString());
            }
        }
        m.put("fields", fields);
        m.put("methods", methods);
        m.put("inits", inits);
        m.put("clinit", clinit);
        classes.add(m);
    }

    Map<String, Object> method(JCMethodDecl md, ClassSymbol cls) {
        MethodSymbol ms = md.sym;
        Map<String, Object> m = new LinkedHashMap<>();
        m.put("name", ms.name.toString());
        m.put("sig", sig(ms));
        m.put("ctor", ms.isConstructor());
        m.put("static", ms.isStatic());
        m.put("abstract", (ms.flags() & Flags.ABSTRACT) != 0);
        m.put("default", (ms.flags() & Flags.DEFAULT) != 0);
        m.put("varargs", ms.isVarArgs());
        m.put("ret", ty(ms.getReturnType()));
        List<Object> ps = new ArrayList<>();
        for (JCVariableDecl p : md.params) {
            Map<String, Object> pm = new LinkedHashMap<>();
            pm.put("id", local(p.sym));
            pm.put("name", p.name.toString());
            pm.put("type", ty(p.sym.type));
            ps.add(pm);
        }
        m.put("params", ps);
        // the erased signatures of what it overrides: it is dispatched under each
        Set<String> also = new TreeSet<>();
        if (!ms.isStatic() && !ms.isConstructor())
            for (Type st : types.closure(cls.type)) {
                if (st.tsym == cls) continue;
                for (Symbol o : st.tsym.members().getSymbolsByName(ms.name)) {
                    if (o instanceof MethodSymbol om && !om.isStatic()
                            && ms.overrides(om, cls, types, false)) {
                        String os = sig(om);
                        if (!os.equals(sig(ms))) also.add(os);
                    }
                }
            }
        m.put("bridges", new ArrayList<>(also));
        m.put("body", md.body == null ? null : stmts(md.body.stats));
        return m;
    }

    // ------------------------------------------------------------------ statements

    List<Object> stmts(com.sun.tools.javac.util.List<JCStatement> ss) {
        List<Object> out = new ArrayList<>();
        for (JCStatement s : ss) out.add(stmt(s));
        return out;
    }

    Object stmt(JCStatement s) {
        switch (s.getTag()) {
            case BLOCK: {
                Map<String, Object> m = node("block");
                m.put("stmts", stmts(((JCBlock) s).stats));
                return m;
            }
            case VARDEF: {
                JCVariableDecl v = (JCVariableDecl) s;
                Map<String, Object> m = node("local");
                m.put("id", local(v.sym));
                m.put("name", v.name.toString());
                m.put("type", ty(v.sym.type));
                m.put("init", v.init == null ? null : expr(v.init));
                return m;
            }
            case EXEC: {
                Map<String, Object> m = node("expr");
                m.put("expr", expr(((JCExpressionStatement) s).expr));
                return m;
            }
            case IF: {
                JCIf i = (JCIf) s;
                Map<String, Object> m = node("if");
                m.put("cond", expr(i.cond));
                m.put("then", stmt(i.thenpart));
                m.put("else", i.elsepart == null ? null : stmt(i.elsepart));
                return m;
            }
            case WHILELOOP: {
                JCWhileLoop w = (JCWhileLoop) s;
                Map<String, Object> m = node("while");
                m.put("cond", expr(w.cond));
                m.put("body", stmt(w.body));
                return m;
            }
            case DOLOOP: {
                JCDoWhileLoop w = (JCDoWhileLoop) s;
                Map<String, Object> m = node("dowhile");
                m.put("cond", expr(w.cond));
                m.put("body", stmt(w.body));
                return m;
            }
            case FORLOOP: {
                JCForLoop f = (JCForLoop) s;
                Map<String, Object> m = node("for");
                m.put("init", stmts(f.init));
                m.put("cond", f.cond == null ? null : expr(f.cond));
                List<Object> st = new ArrayList<>();
                for (JCExpressionStatement e : f.step) st.add(stmt(e));
                m.put("step", st);
                m.put("body", stmt(f.body));
                return m;
            }
            case FOREACHLOOP: {
                JCEnhancedForLoop f = (JCEnhancedForLoop) s;
                Map<String, Object> m = node("foreach");
                m.put("var", local(f.var.sym));
                m.put("name", f.var.name.toString());
                m.put("varType", ty(f.var.sym.type));
                m.put("array", f.expr.type.getTag() == TypeTag.ARRAY);
                m.put("expr", expr(f.expr));
                m.put("body", stmt(f.body));
                return m;
            }
            case LABELLED: {
                JCLabeledStatement l = (JCLabeledStatement) s;
                Map<String, Object> m = node("labeled");
                m.put("label", l.label.toString());
                m.put("body", stmt(l.body));
                return m;
            }
            case BREAK: {
                JCBreak b = (JCBreak) s;
                Map<String, Object> m = node("break");
                m.put("label", b.label == null ? null : b.label.toString());
                return m;
            }
            case CONTINUE: {
                JCContinue c = (JCContinue) s;
                Map<String, Object> m = node("continue");
                m.put("label", c.label == null ? null : c.label.toString());
                return m;
            }
            case RETURN: {
                JCReturn r = (JCReturn) s;
                Map<String, Object> m = node("return");
                m.put("expr", r.expr == null ? null : expr(r.expr));
                return m;
            }
            case THROW: {
                Map<String, Object> m = node("throw");
                m.put("expr", expr(((JCThrow) s).expr));
                return m;
            }
            case TRY: {
                JCTry t = (JCTry) s;
                Map<String, Object> m = node("try");
                List<Object> res = new ArrayList<>();
                for (JCTree r : t.resources) res.add(r instanceof JCVariableDecl v ? stmt(v) : expr((JCExpression) r));
                m.put("resources", res);
                m.put("body", stmt(t.body));
                List<Object> cs = new ArrayList<>();
                for (JCCatch c : t.catchers) {
                    Map<String, Object> cm = new LinkedHashMap<>();
                    List<Object> tys = new ArrayList<>();
                    if (c.param.vartype instanceof JCTypeUnion u)
                        for (JCExpression a : u.alternatives) tys.add(ty(a.type));
                    else tys.add(ty(c.param.sym.type));
                    cm.put("types", tys);
                    cm.put("var", local(c.param.sym));
                    cm.put("body", stmt(c.body));
                    cs.add(cm);
                }
                m.put("catches", cs);
                m.put("finally", t.finalizer == null ? null : stmt(t.finalizer));
                return m;
            }
            case SWITCH: {
                JCSwitch sw = (JCSwitch) s;
                Map<String, Object> m = node("switch");
                m.put("selector", expr(sw.selector));
                m.put("selType", ty(sw.selector.type));
                m.put("cases", cases(sw.cases));
                return m;
            }
            case SYNCHRONIZED: {
                JCSynchronized y = (JCSynchronized) s;
                Map<String, Object> m = node("synchronized");
                m.put("lock", expr(y.lock));
                m.put("body", stmt(y.body));
                return m;
            }
            case ASSERT: {
                // assertions are disabled by default: no effect
                return node("skip");
            }
            case SKIP: return node("skip");
            case YIELD: {
                Map<String, Object> m = node("yield");
                m.put("expr", expr(((JCYield) s).value));
                return m;
            }
            case CLASSDEF: {
                JCClassDecl c = (JCClassDecl) s;
                cls(c, c.sym.owner.enclClass().flatName().toString());
                Map<String, Object> m = node("localclass");
                m.put("name", c.sym.flatName().toString());
                return m;
            }
            default:
                return unsupported(s, "statement");
        }
    }

    List<Object> cases(com.sun.tools.javac.util.List<JCCase> cs) {
        List<Object> out = new ArrayList<>();
        for (JCCase c : cs) {
            Map<String, Object> m = new LinkedHashMap<>();
            List<Object> labels = new ArrayList<>();
            boolean dflt = false;
            for (JCCaseLabel l : c.labels) {
                if (l instanceof JCDefaultCaseLabel) dflt = true;
                else if (l instanceof JCConstantCaseLabel k) {
                    Symbol sym = TreeInfo.symbol(k.expr);
                    if (sym instanceof VarSymbol vs && (vs.flags() & Flags.ENUM) != 0) {
                        Map<String, Object> e = node("enumlabel");
                        e.put("name", vs.name.toString());
                        labels.add(e);
                    } else labels.add(expr(k.expr));
                } else labels.add(unsupported(l, "case label"));
            }
            m.put("labels", labels);
            m.put("default", dflt);
            m.put("arrow", c.caseKind == JCCase.RULE);
            m.put("stmts", stmts(c.stats));
            m.put("body", c.body == null ? null :
                    (c.body instanceof JCExpression e ? expr(e) : stmt((JCStatement) c.body)));
            m.put("bodyIsExpr", c.body instanceof JCExpression);
            out.add(m);
        }
        return out;
    }

    // ------------------------------------------------------------------ expressions

    Object expr(JCExpression e) {
        // a compile-time constant (JLS 15.29), as javac folds it: a literal
        Symbol cs = (e instanceof JCIdent || e instanceof JCFieldAccess) ? TreeInfo.symbol(e) : null;
        if (cs instanceof VarSymbol cv && cv.getConstValue() != null && e.type != null) {
            Map<String, Object> m = node("lit");
            Object v = cv.getConstValue();
            if (e.type.getTag() == TypeTag.CHAR && v instanceof Integer) v = (Integer) v;
            else if (e.type.getTag() == TypeTag.BOOLEAN && v instanceof Integer i) v = i != 0;
            m.put("v", v);
            m.put("type", ty(e.type));
            return m;
        }
        Map<String, Object> m = expr0(e);
        if (m != null && e.type != null && !m.containsKey("type")) m.put("type", ty(e.type));
        return m;
    }

    Map<String, Object> expr0(JCExpression e) {
        switch (e.getTag()) {
            case PARENS:
                return (Map<String, Object>) expr(((JCParens) e).expr);
            case LITERAL: {
                JCLiteral l = (JCLiteral) e;
                Map<String, Object> m = node("lit");
                Object v = l.getValue();
                if (l.typetag == TypeTag.CHAR) v = (int) (Character) v;
                else if (l.typetag == TypeTag.BOOLEAN) v = (Boolean) v;
                m.put("v", v);
                return m;
            }
            case IDENT: {
                JCIdent i = (JCIdent) e;
                Symbol s = i.sym;
                String in = i.name.toString();
                if (in.equals("this") || in.equals("super")) return node(in);
                if (s instanceof VarSymbol v) {
                    if (v.owner instanceof MethodSymbol || v.owner.kind == com.sun.tools.javac.code.Kinds.Kind.VAR
                            || localIds.containsKey(v)) {
                        Map<String, Object> m = node("local");
                        m.put("id", local(v));
                        m.put("name", v.name.toString());
                        return m;
                    }
                    Map<String, Object> m = node("field");
                    m.put("owner", owner(v));
                    m.put("name", v.name.toString());
                    m.put("static", v.isStatic());
                    m.put("target", null);
                    return m;
                }
                if (s instanceof ClassSymbol c) {
                    Map<String, Object> m = node("class");
                    m.put("name", c.flatName().toString());
                    return m;
                }
                String n = i.name.toString();
                if (n.equals("this") || n.equals("super")) return node(n);
                return unsupported(e, "identifier " + n);
            }
            case SELECT: {
                JCFieldAccess f = (JCFieldAccess) e;
                Symbol s = f.sym;
                String n = f.name.toString();
                if (n.equals("class")) {
                    Map<String, Object> m = node("classlit");
                    m.put("name", ty(f.selected.type));
                    return m;
                }
                if (n.equals("this") || n.equals("super")) {
                    // Outer.this: the enclosing instance of that class
                    Map<String, Object> m = node("outerthis");
                    m.put("name", ty(f.selected.type));
                    m.put("super", n.equals("super"));
                    return m;
                }
                if (n.equals("length") && f.selected.type.getTag() == TypeTag.ARRAY) {
                    Map<String, Object> m = node("arraylength");
                    m.put("array", expr(f.selected));
                    return m;
                }
                if (s instanceof VarSymbol v) {
                    Map<String, Object> m = node("field");
                    m.put("owner", owner(v));
                    m.put("name", n);
                    m.put("static", v.isStatic());
                    m.put("target", v.isStatic() ? null : expr(f.selected));
                    return m;
                }
                if (s instanceof ClassSymbol c) {
                    Map<String, Object> m = node("class");
                    m.put("name", c.flatName().toString());
                    return m;
                }
                return unsupported(e, "select " + n);
            }
            case APPLY: {
                JCMethodInvocation a = (JCMethodInvocation) e;
                MethodSymbol ms = (MethodSymbol) TreeInfo.symbol(a.meth);
                Map<String, Object> m = node("call");
                m.put("owner", owner(ms));
                m.put("ownerKind", (ms.owner.flags() & Flags.INTERFACE) != 0 ? "interface" : "class");
                m.put("name", ms.name.toString());
                m.put("sig", sig(ms));
                m.put("static", ms.isStatic());
                m.put("ret", ty(ms.getReturnType()));
                boolean isSuper = false, isThisCtor = false;
                Object target = null;
                if (a.meth instanceof JCFieldAccess fa) {
                    String q = TreeInfo.name(fa.selected) == null ? "" : TreeInfo.name(fa.selected).toString();
                    if (q.equals("super")) isSuper = true;
                    else if (!ms.isStatic()) target = expr(fa.selected);
                } else if (a.meth instanceof JCIdent id) {
                    String n = id.name.toString();
                    if (n.equals("super")) isSuper = true;
                    if (n.equals("this")) isThisCtor = true;
                }
                m.put("ctorCall", ms.isConstructor());
                m.put("super", isSuper);
                m.put("thisCtor", isThisCtor);
                m.put("target", target);
                m.put("args", args(a.args, ms, a.varargsElement));
                return m;
            }
            case NEWCLASS: {
                JCNewClass n = (JCNewClass) e;
                MethodSymbol ctor = (MethodSymbol) n.constructor;
                Map<String, Object> m = node("new");
                if (n.def != null) {
                    String outer = n.def.sym.owner.enclClass() == null ? null
                            : n.def.sym.owner.enclClass().flatName().toString();
                    cls(n.def, outer);
                    m.put("anon", true);
                    m.put("class", n.def.sym.flatName().toString());
                } else {
                    m.put("anon", false);
                    m.put("class", ty(n.type));
                }
                m.put("sig", ctor == null ? null : sig(ctor));
                m.put("ctorOwner", ctor == null ? null : owner(ctor));
                m.put("outer", n.encl == null ? null : expr(n.encl));
                m.put("args", args(n.args, ctor, n.varargsElement));
                return m;
            }
            case NEWARRAY: {
                JCNewArray n = (JCNewArray) e;
                Map<String, Object> m = node("newarray");
                List<Object> dims = new ArrayList<>();
                for (JCExpression d : n.dims) dims.add(expr(d));
                m.put("dims", dims);
                m.put("elems", n.elems == null ? null : exprs(n.elems));
                m.put("elemType", ty(((Type.ArrayType) types.erasure(n.type)).elemtype));
                return m;
            }
            case INDEXED: {
                JCArrayAccess x = (JCArrayAccess) e;
                Map<String, Object> m = node("aget");
                m.put("array", expr(x.indexed));
                m.put("index", expr(x.index));
                return m;
            }
            case ASSIGN: {
                JCAssign a = (JCAssign) e;
                Map<String, Object> m = node("assign");
                m.put("lhs", expr(a.lhs));
                m.put("rhs", expr(a.rhs));
                return m;
            }
            case TYPECAST: {
                JCTypeCast c = (JCTypeCast) e;
                Map<String, Object> m = node("cast");
                m.put("to", ty(c.type));
                m.put("from", ty(c.expr.type));
                m.put("expr", expr(c.expr));
                return m;
            }
            case TYPETEST: {
                JCInstanceOf i = (JCInstanceOf) e;
                Map<String, Object> m = node("instanceof");
                m.put("expr", expr(i.expr));
                if (i.pattern instanceof JCBindingPattern bp) {
                    m.put("class", ty(bp.var.sym.type));
                    m.put("bind", local(bp.var.sym));
                } else {
                    m.put("class", ty(i.pattern.type));
                    m.put("bind", null);
                }
                return m;
            }
            case CONDEXPR: {
                JCConditional c = (JCConditional) e;
                Map<String, Object> m = node("cond");
                m.put("cond", expr(c.cond));
                m.put("then", expr(c.truepart));
                m.put("else", expr(c.falsepart));
                return m;
            }
            case LAMBDA: {
                JCLambda l = (JCLambda) e;
                Map<String, Object> m = node("lambda");
                MethodSymbol sam = (MethodSymbol) types.findDescriptorSymbol(l.type.tsym);
                m.put("iface", ty(l.type));
                m.put("sam", sig(sam));
                List<Object> ps = new ArrayList<>();
                for (JCVariableDecl p : l.params) ps.add(local(p.sym));
                m.put("params", ps);
                if (l.body instanceof JCExpression be) {
                    m.put("bodyExpr", expr(be));
                    m.put("void", sam.getReturnType().getTag() == TypeTag.VOID);
                } else m.put("body", stmt((JCStatement) l.body));
                return m;
            }
            case REFERENCE: {
                JCMemberReference r = (JCMemberReference) e;
                Map<String, Object> m = node("methodref");
                MethodSymbol sam = (MethodSymbol) types.findDescriptorSymbol(r.type.tsym);
                m.put("iface", ty(r.type));
                m.put("sam", sig(sam));
                m.put("samArity", sam.params().size());
                m.put("samVoid", sam.getReturnType().getTag() == TypeTag.VOID);
                m.put("kind", r.kind.toString());
                m.put("mode", r.mode.toString());
                if (r.sym instanceof MethodSymbol ms) {
                    m.put("owner", owner(ms));
                    m.put("name", ms.name.toString());
                    m.put("sig", sig(ms));
                    m.put("static", ms.isStatic());
                    m.put("ctor", ms.isConstructor());
                    m.put("varargs", ms.isVarArgs() && r.varargsElement != null);
                    m.put("nparams", ms.params().size());
                }
                m.put("class", ty(r.expr.type));
                boolean isType = TreeInfo.symbol(r.expr) instanceof ClassSymbol;
                m.put("qualifier", isType ? null : expr(r.expr));
                return m;
            }
            case SWITCH_EXPRESSION: {
                JCSwitchExpression sw = (JCSwitchExpression) e;
                Map<String, Object> m = node("switchexpr");
                m.put("selector", expr(sw.selector));
                m.put("selType", ty(sw.selector.type));
                m.put("cases", cases(sw.cases));
                return m;
            }
            default:
                if (e instanceof JCAssignOp a) {
                    Map<String, Object> m = node("compound");
                    m.put("opr", opName(a.getTag().noAssignOp()));
                    m.put("lhs", expr(a.lhs));
                    m.put("rhs", expr(a.rhs));
                    // the arithmetic happens in the binary operator's type, then narrows to the lhs's
                    m.put("opType", ty(a.operator.type.getReturnType()));
                    m.put("lhsType", ty(a.lhs.type));
                    m.put("rhsType", ty(a.rhs.type));
                    return m;
                }
                if (e instanceof JCUnary u) {
                    Map<String, Object> m = node("unary");
                    m.put("opr", opName(u.getTag()));
                    m.put("expr", expr(u.arg));
                    m.put("argType", ty(u.arg.type));
                    return m;
                }
                if (e instanceof JCBinary b) {
                    Map<String, Object> m = node("binary");
                    m.put("opr", opName(b.getTag()));
                    m.put("lhs", expr(b.lhs));
                    m.put("rhs", expr(b.rhs));
                    // the operands' promoted type (int, long, double, boolean, a reference, String)
                    // (string concatenation: its operator's first parameter may be a primitive)
                    m.put("opType", b.getTag() == JCTree.Tag.PLUS && "java.lang.String".equals(ty(b.type))
                            ? "java.lang.String" : ty(b.operator.type.getParameterTypes().head));
                    m.put("lhsType", ty(b.lhs.type));
                    m.put("rhsType", ty(b.rhs.type));
                    return m;
                }
                return unsupported(e, "expression");
        }
    }

    List<Object> exprs(com.sun.tools.javac.util.List<JCExpression> es) {
        List<Object> out = new ArrayList<>();
        for (JCExpression e : es) out.add(expr(e));
        return out;
    }

    /** Arguments; a variable-arity call's trailing arguments gathered into a new array. */
    List<Object> args(com.sun.tools.javac.util.List<JCExpression> as, MethodSymbol ms, Type varargsElement) {
        List<Object> out = new ArrayList<>();
        if (varargsElement == null || ms == null) {
            for (JCExpression a : as) out.add(expr(a));
            return out;
        }
        int fixed = ms.params().size() - 1;
        int i = 0;
        List<Object> rest = new ArrayList<>();
        for (JCExpression a : as) {
            if (i < fixed) out.add(expr(a)); else rest.add(expr(a));
            i++;
        }
        Map<String, Object> arr = node("newarray");
        arr.put("dims", new ArrayList<>());
        arr.put("elems", rest);
        arr.put("elemType", ty(varargsElement));
        arr.put("type", ty(varargsElement) + "[]");
        out.add(arr);
        return out;
    }

    static String opName(JCTree.Tag t) {
        switch (t) {
            case PLUS: return "+"; case MINUS: return "-"; case MUL: return "*"; case DIV: return "/";
            case MOD: return "%"; case SL: return "<<"; case SR: return ">>"; case USR: return ">>>";
            case BITAND: return "&"; case BITOR: return "|"; case BITXOR: return "^";
            case AND: return "&&"; case OR: return "||";
            case EQ: return "=="; case NE: return "!="; case LT: return "<"; case GT: return ">";
            case LE: return "<="; case GE: return ">=";
            case POS: return "u+"; case NEG: return "u-"; case NOT: return "!"; case COMPL: return "~";
            case PREINC: return "++x"; case PREDEC: return "--x"; case POSTINC: return "x++"; case POSTDEC: return "x--";
            default: return t.toString();
        }
    }

    // ------------------------------------------------------------------ JSON

    static void json(Writer w, Object o) throws IOException {
        if (o == null) w.write("null");
        else if (o instanceof String s) str(w, s);
        else if (o instanceof Boolean || o instanceof Integer || o instanceof Long) w.write(o.toString());
        else if (o instanceof Double d) {
            if (d.isNaN() || d.isInfinite()) str(w, "double:" + d); else w.write(Double.toString(d));
        } else if (o instanceof Float f) {
            if (f.isNaN() || f.isInfinite()) str(w, "double:" + f); else w.write(Double.toString(f.doubleValue()));
        } else if (o instanceof Character c) w.write(Integer.toString(c));
        else if (o instanceof Short || o instanceof Byte) w.write(o.toString());
        else if (o instanceof Map<?, ?> m) {
            w.write('{');
            boolean first = true;
            for (Map.Entry<?, ?> e : m.entrySet()) {
                if (!first) w.write(',');
                str(w, e.getKey().toString());
                w.write(':');
                json(w, e.getValue());
                first = false;
            }
            w.write('}');
        } else if (o instanceof List<?> l) {
            w.write('[');
            boolean first = true;
            for (Object x : l) {
                if (!first) w.write(',');
                json(w, x);
                first = false;
            }
            w.write(']');
        } else str(w, o.toString());
    }

    static void str(Writer w, String s) throws IOException {
        w.write('"');
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            switch (c) {
                case '"': w.write("\\\""); break;
                case '\\': w.write("\\\\"); break;
                case '\n': w.write("\\n"); break;
                case '\r': w.write("\\r"); break;
                case '\t': w.write("\\t"); break;
                default:
                    if (c < 0x20 || c >= 0x7f) w.write(String.format("\\u%04x", (int) c));
                    else w.write(c);
            }
        }
        w.write('"');
    }
}
