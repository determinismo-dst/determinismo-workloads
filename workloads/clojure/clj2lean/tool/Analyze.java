package clojure.lang;

import java.lang.reflect.Field;
import java.util.*;

/**
 * clj2lean's front end: Clojure's own analyzer, dumped as JSON.
 *
 * This class lives in package clojure.lang because Compiler.Expr and its subclasses are
 * package-private; that is also why it must be compiled against the same Clojure it analyzes.
 *
 * Entry point: jsonAt(form, file, line, column). It calls Compiler.analyze(C.EVAL, form), the
 * same entry Compiler.eval uses, so macroexpansion, inlining, primitive type inference, direct
 * calls, protocol caches and source positions are the compiler's own. The result is a resolved
 * tree; this class only lowers it to JSON.
 *
 * Unsupported constructs are emitted as {"op":"unsupported", ...}; the Lean generator refuses
 * them. Nothing is guessed.
 */
public final class Analyze {
    private final IdentityHashMap<Compiler.LocalBinding, Integer> locals = new IdentityHashMap<>();
    private int nextLocal = 0;

    public static String jsonAt(Object form, String file, int line, int column) throws Exception {
        Var.pushThreadBindings(RT.map(
                Compiler.SOURCE_PATH, file,
                Compiler.LINE, line,
                Compiler.COLUMN, column));
        try {
            Compiler.Expr e = Compiler.analyze(Compiler.C.EVAL, form);
            return new Analyze().expr(e);
        } finally {
            Var.popThreadBindings();
        }
    }

    // ---------------------------------------------------------------- helpers

    private int localId(Compiler.LocalBinding b) {
        Integer id = locals.get(b);
        if (id == null) {
            id = nextLocal++;
            locals.put(b, id);
        }
        return id;
    }

    private static String q(String s) {
        StringBuilder sb = new StringBuilder("\"");
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            switch (c) {
                case '"': sb.append("\\\""); break;
                case '\\': sb.append("\\\\"); break;
                case '\n': sb.append("\\n"); break;
                case '\r': sb.append("\\r"); break;
                case '\t': sb.append("\\t"); break;
                case '\b': sb.append("\\b"); break;
                case '\f': sb.append("\\f"); break;
                default:
                    if (c < 0x20) sb.append(String.format("\\u%04x", (int) c));
                    else sb.append(c);
            }
        }
        return sb.append('"').toString();
    }

    /** A method's erased signature as java2lean names it: `name(T1,T2)`, arrays as `T[]`. */
    private static String javaSig(java.lang.reflect.Method m) {
        StringBuilder sb = new StringBuilder(m.getName()).append('(');
        Class<?>[] ps = m.getParameterTypes();
        for (int i = 0; i < ps.length; i++) {
            if (i > 0) sb.append(',');
            sb.append(ps[i].getTypeName());
        }
        return sb.append(')').toString();
    }

    private static String className(Class<?> c) {
        return c == null ? null : c.getName();
    }

    private static String varName(Var v) {
        return v.ns.name + "/" + v.sym.name;
    }

    private static Integer line(Object e) {
        for (Class<?> c = e.getClass(); c != null; c = c.getSuperclass()) {
            try {
                Field f = c.getDeclaredField("line");
                f.setAccessible(true);
                Object v = f.get(e);
                if (v instanceof Integer) return (Integer) v;
            } catch (NoSuchFieldException ignored) {
            } catch (IllegalAccessException ignored) {
            }
        }
        return null;
    }

    // ---------------------------------------------------------------- exprs

    private String expr(Object o) {
        if (o == null) return "{\"op\":\"nil\"}";
        Class<?> c = o.getClass();
        String cn = c.getName();

        if (o instanceof Compiler.BodyExpr) {
            Compiler.BodyExpr b = (Compiler.BodyExpr) o;
            List<String> xs = new ArrayList<>();
            for (Object x : items(b.exprs)) xs.add(expr(x));
            return "{\"op\":\"body\",\"exprs\":" + arr(xs) + "}";
        }
        if (o instanceof Compiler.DefExpr) {
            Compiler.DefExpr d = (Compiler.DefExpr) o;
            StringBuilder sb = new StringBuilder("{\"op\":\"def\",\"ns\":")
                    .append(q(d.var.ns.name.toString())).append(",\"name\":").append(q(d.var.sym.name))
                    .append(",\"line\":").append(d.line)
                    .append(",\"init\":").append(d.init == null ? "null" : expr(d.init));
            if (d.meta != null) sb.append(",\"meta\":").append(expr(d.meta));
            return sb.append("}").toString();
        }
        if (o instanceof Compiler.FnExpr) {
            return fn((Compiler.FnExpr) o);
        }
        if (o instanceof Compiler.InvokeExpr) {
            Compiler.InvokeExpr i = (Compiler.InvokeExpr) o;
            List<String> xs = new ArrayList<>();
            for (Object a : items(i.args)) xs.add(expr(a));
            return "{\"op\":\"invoke\",\"line\":" + i.line + ",\"f\":" + expr(i.fexpr)
                    + ",\"args\":" + arr(xs)
                    + ",\"isProtocol\":" + i.isProtocol
                    + ",\"isDirect\":" + i.isDirect + "}";
        }
        if (o instanceof Compiler.VarExpr) {
            Var v = ((Compiler.VarExpr) o).var;
            return "{\"op\":\"var\",\"name\":" + q(varName(v)) + protocolInfo(v) + "}";
        }
        if (o instanceof Compiler.TheVarExpr) {
            return "{\"op\":\"the-var\",\"name\":" + q(varName(((Compiler.TheVarExpr) o).var)) + "}";
        }
        if (o instanceof Compiler.LocalBindingExpr) {
            Compiler.LocalBindingExpr l = (Compiler.LocalBindingExpr) o;
            return "{\"op\":\"local\",\"id\":" + localId(l.b) + ",\"sym\":"
                    + q(l.b.sym.name) + ",\"tag\":"
                    + (l.tag == null ? "null" : q(l.tag.name)) + "}";
        }
        if (o instanceof Compiler.LetExpr) {
            Compiler.LetExpr l = (Compiler.LetExpr) o;
            List<String> inits = new ArrayList<>();
            for (Object x : items(l.bindingInits)) {
                Compiler.BindingInit bi = (Compiler.BindingInit) x;
                inits.add("{\"id\":" + localId(bi.binding()) + ",\"sym\":"
                        + q(bi.binding().sym.name) + ",\"init\":" + expr(bi.init()) + "}");
            }
            return "{\"op\":\"" + (l.isLoop ? "loop" : "let") + "\",\"inits\":" + arr(inits)
                    + ",\"body\":" + expr(l.body) + "}";
        }
        if (o instanceof Compiler.LetFnExpr) {
            // (letfn [f (fn ...) ...] body): fns that may call each other
            Compiler.LetFnExpr l = (Compiler.LetFnExpr) o;
            List<String> inits = new ArrayList<>();
            for (Object x : items(l.bindingInits)) {
                Compiler.BindingInit bi = (Compiler.BindingInit) x;
                inits.add("{\"id\":" + localId(bi.binding()) + ",\"sym\":"
                        + q(bi.binding().sym.name) + ",\"init\":" + expr(bi.init()) + "}");
            }
            return "{\"op\":\"letfn\",\"inits\":" + arr(inits) + ",\"body\":" + expr(l.body) + "}";
        }
        if (o instanceof Compiler.MonitorEnterExpr) {
            return "{\"op\":\"monitor-enter\",\"target\":" + expr(((Compiler.MonitorEnterExpr) o).target) + "}";
        }
        if (o instanceof Compiler.MonitorExitExpr) {
            return "{\"op\":\"monitor-exit\",\"target\":" + expr(((Compiler.MonitorExitExpr) o).target) + "}";
        }
        if (o instanceof Compiler.RecurExpr) {
            Compiler.RecurExpr r = (Compiler.RecurExpr) o;
            List<String> xs = new ArrayList<>();
            for (Object a : items(r.args)) xs.add(expr(a));
            List<String> ls = new ArrayList<>();
            for (Object x : items(r.loopLocals)) ls.add(String.valueOf(localId((Compiler.LocalBinding) x)));
            return "{\"op\":\"recur\",\"args\":" + arr(xs) + ",\"loopLocals\":[" + String.join(",", ls) + "]}";
        }
        if (o instanceof Compiler.IfExpr) {
            Compiler.IfExpr i = (Compiler.IfExpr) o;
            return "{\"op\":\"if\",\"line\":" + i.line + ",\"test\":" + expr(i.testExpr)
                    + ",\"then\":" + expr(i.thenExpr) + ",\"else\":" + expr(i.elseExpr) + "}";
        }
        if (o instanceof Compiler.NumberExpr) {
            Number n = ((Compiler.NumberExpr) o).n;
            if (n instanceof Long || n instanceof Integer || n instanceof Short || n instanceof Byte) {
                return "{\"op\":\"const\",\"type\":\"long\",\"v\":" + n.longValue() + "}";
            }
            if (n instanceof Double || n instanceof Float) {
                return "{\"op\":\"const\",\"type\":\"double\",\"v\":" + n.doubleValue() + "}";
            }
            return unsupported(o, "number " + n.getClass().getName());
        }
        if (o instanceof Compiler.StringExpr) {
            return "{\"op\":\"const\",\"type\":\"string\",\"v\":" + q(((Compiler.StringExpr) o).str) + "}";
        }
        if (o instanceof Compiler.BooleanExpr) {
            return "{\"op\":\"const\",\"type\":\"bool\",\"v\":" + ((Compiler.BooleanExpr) o).val + "}";
        }
        if (o instanceof Compiler.NilExpr) {
            return "{\"op\":\"const\",\"type\":\"nil\"}";
        }
        if (o instanceof Compiler.KeywordExpr) {
            Keyword k = ((Compiler.KeywordExpr) o).k;
            String s = k.getNamespace() == null ? k.getName() : k.getNamespace() + "/" + k.getName();
            return "{\"op\":\"const\",\"type\":\"keyword\",\"v\":" + q(s) + "}";
        }
        if (o instanceof Compiler.ConstantExpr) {
            return constant(((Compiler.ConstantExpr) o).v);
        }
        if (o instanceof Compiler.EmptyExpr) {
            Object coll = ((Compiler.EmptyExpr) o).coll;
            return "{\"op\":\"const\",\"type\":\"empty\",\"class\":" + q(className(coll.getClass())) + "}";
        }
        if (o instanceof Compiler.VectorExpr) {
            return coll("vector", ((Compiler.VectorExpr) o).args);
        }
        if (o instanceof Compiler.ListExpr) {
            return coll("list", ((Compiler.ListExpr) o).args);
        }
        if (o instanceof Compiler.SetExpr) {
            return coll("set", ((Compiler.SetExpr) o).keys);
        }
        if (o instanceof Compiler.MapExpr) {
            Compiler.MapExpr m = (Compiler.MapExpr) o;
            List<String> xs = new ArrayList<>();
            for (Object x : items(m.keyvals)) xs.add(expr(x));
            return "{\"op\":\"const\",\"type\":\"map-expr\",\"args\":" + arr(xs) + "}";
        }
        if (o instanceof Compiler.StaticMethodExpr) {
            Compiler.StaticMethodExpr s = (Compiler.StaticMethodExpr) o;
            List<String> xs = new ArrayList<>();
            for (Object a : items(s.args)) xs.add(expr(a));
            String ret;
            try { ret = s.hasJavaClass() ? className(s.getJavaClass()) : null; }
            catch (Throwable t) { ret = null; }
            return "{\"op\":\"static\",\"line\":" + s.line + ",\"class\":" + q(className(s.c))
                    + ",\"method\":" + q(s.methodName) + ",\"args\":" + arr(xs)
                    + ",\"sig\":" + (s.method == null ? "null" : q(javaSig(s.method)))
                    + ",\"ret\":" + (ret == null ? "null" : q(ret)) + "}";
        }
        if (o instanceof Compiler.InstanceMethodExpr) {
            Compiler.InstanceMethodExpr m = (Compiler.InstanceMethodExpr) o;
            List<String> xs = new ArrayList<>();
            for (Object a : items(m.args)) xs.add(expr(a));
            String owner = m.method != null ? className(m.method.getDeclaringClass()) : null;
            return "{\"op\":\"method\",\"line\":" + m.line + ",\"method\":" + q(m.methodName)
                    + ",\"class\":" + (owner == null ? "null" : q(owner))
                    + ",\"sig\":" + (m.method == null ? "null" : q(javaSig(m.method)))
                    + ",\"target\":" + expr(m.target) + ",\"args\":" + arr(xs) + "}";
        }
        if (o instanceof Compiler.StaticFieldExpr) {
            Compiler.StaticFieldExpr f = (Compiler.StaticFieldExpr) o;
            return "{\"op\":\"static-field\",\"class\":" + q(className(f.c)) + ",\"field\":" + q(f.fieldName) + "}";
        }
        if (o instanceof Compiler.InstanceFieldExpr) {
            Compiler.InstanceFieldExpr f = (Compiler.InstanceFieldExpr) o;
            return "{\"op\":\"field\",\"line\":" + f.line + ",\"field\":" + q(f.fieldName)
                    + ",\"target\":" + expr(f.target) + "}";
        }
        if (o instanceof Compiler.NewExpr) {
            Compiler.NewExpr n = (Compiler.NewExpr) o;
            List<String> xs = new ArrayList<>();
            for (Object a : items(n.args)) xs.add(expr(a));
            // the constructor's parameter types, when the compiler resolved it
            String params = "null";
            if (n.ctor != null) {
                List<String> ps = new ArrayList<>();
                for (Class<?> pc : n.ctor.getParameterTypes()) ps.add(q(pc.getTypeName()));
                params = arr(ps);
            }
            return "{\"op\":\"new\",\"class\":" + q(className(n.c).replace("compile__stub.", "")) + ",\"args\":" + arr(xs)
                + ",\"params\":" + params + "}";
        }
        if (o instanceof Compiler.ImportExpr) {
            return "{\"op\":\"import\",\"class\":" + q(((Compiler.ImportExpr) o).c) + "}";
        }
        if (o instanceof Compiler.InstanceOfExpr) {
            Compiler.InstanceOfExpr i = (Compiler.InstanceOfExpr) o;
            return "{\"op\":\"instance?\",\"class\":" + q(className(i.c)) + ",\"expr\":" + expr(i.expr) + "}";
        }
        if (o instanceof Compiler.AssignExpr) {
            // (set! target val): a deftype's mutable field, an instance or static field, a var
            Compiler.AssignExpr a = (Compiler.AssignExpr) o;
            return "{\"op\":\"set!\",\"target\":" + expr(a.target) + ",\"val\":" + expr(a.val) + "}";
        }
        if (o instanceof Compiler.NewInstanceExpr) {
            return newInstance((Compiler.NewInstanceExpr) o);
        }
        if (o instanceof Compiler.MetaExpr) {
            return "{\"op\":\"meta\",\"expr\":" + expr(((Compiler.MetaExpr) o).expr) + "}";
        }
        if (o instanceof Compiler.TryExpr) {
            // (try body (catch Class e handler)* (finally f)?)
            Compiler.TryExpr t = (Compiler.TryExpr) o;
            List<String> cs = new ArrayList<>();
            for (Object x : items(t.catchExprs)) {
                Compiler.TryExpr.CatchClause cc = (Compiler.TryExpr.CatchClause) x;
                cs.add("{\"class\":" + q(className(cc.c)) + ",\"local\":" + localId(cc.lb)
                        + ",\"sym\":" + q(cc.lb.sym.name) + ",\"body\":" + expr(cc.handler) + "}");
            }
            return "{\"op\":\"try\",\"body\":" + expr(t.tryExpr) + ",\"catches\":" + arr(cs)
                    + ",\"finally\":" + (t.finallyExpr == null ? "null" : expr(t.finallyExpr)) + "}";
        }
        if (o instanceof Compiler.ThrowExpr) {
            return "{\"op\":\"throw\",\"expr\":" + expr(((Compiler.ThrowExpr) o).excExpr) + "}";
        }
        if (o instanceof Compiler.CaseExpr) {
            // case*: each test's then; the compiler checks the test unless the hash bucket is in
            // skipCheck (colliding tests, whose then is a condp over them ending in the default)
            Compiler.CaseExpr ce = (Compiler.CaseExpr) o;
            List<String> cl = new ArrayList<>();
            for (Map.Entry<Integer, Compiler.Expr> en : ce.tests.entrySet()) {
                int k = en.getKey();
                boolean check = ce.skipCheck == null || !ce.skipCheck.contains(k);
                cl.add("{\"test\":" + expr(en.getValue()) + ",\"then\":" + expr(ce.thens.get(k))
                        + ",\"check\":" + check + "}");
            }
            return "{\"op\":\"case\",\"line\":" + ce.line + ",\"expr\":" + expr(ce.expr)
                    + ",\"testType\":" + q(ce.testType.getName()) + ",\"clauses\":" + arr(cl)
                    + ",\"default\":" + expr(ce.defaultExpr) + "}";
        }
        if (o instanceof Compiler.KeywordInvokeExpr) {
            Compiler.KeywordInvokeExpr k = (Compiler.KeywordInvokeExpr) o;
            Keyword kw = k.kw.k;
            String s = kw.getNamespace() == null ? kw.getName() : kw.getNamespace() + "/" + kw.getName();
            return "{\"op\":\"kw-invoke\",\"line\":" + k.line + ",\"kw\":" + q(s)
                    + ",\"target\":" + expr(k.target) + "}";
        }
        if (o instanceof Compiler.ObjExpr) {
            return unsupported(o, "obj/deftype/reify");
        }
        if (cn.contains("Compiler$")) {
            return unsupported(o, cn.substring(cn.lastIndexOf('$') + 1));
        }
        return unsupported(o, cn);
    }

    /** For a protocol method's var: the protocol, its interface and the method's Java name. */
    private static String protocolInfo(Var v) {
        Object p = RT.get(v.meta(), Keyword.intern(null, "protocol"));
        if (!(p instanceof Var)) return "";
        Object pm = ((Var) p).deref();
        Object on = RT.get(pm, Keyword.intern(null, "on"));
        return ",\"protocol\":" + q(varName((Var) p)) + ",\"on\":" + q(on == null ? null : on.toString())
                + ",\"method\":" + q(Compiler.munge(v.sym.name));
    }

    /** deftype* / reify*: the class, its fields (deftype) in order, its interfaces, and each
     *  method with this, its params, its body and the interfaces that declare it. */
    private String newInstance(Compiler.NewInstanceExpr ni) {
        ISeq form = RT.seq(ni.src);
        boolean reify = Symbol.intern("reify*").equals(form.first());
        List<String> fields = new ArrayList<>();
        List<String> ifaces = new ArrayList<>();
        Object ifaceSyms = null;
        if (reify) {
            ifaceSyms = RT.second(form);
        } else {
            IPersistentVector fs = (IPersistentVector) RT.nth(form, 3);
            for (Object x : items(fs)) {
                Compiler.LocalBinding lb = (Compiler.LocalBinding) ni.fields.valAt(x);
                IPersistentMap fm = ((Symbol) x).meta();
                boolean mutable = fm != null
                        && (RT.booleanCast(fm.valAt(Keyword.intern(null, "unsynchronized-mutable")))
                            || RT.booleanCast(fm.valAt(Keyword.intern(null, "volatile-mutable"))));
                fields.add("{\"id\":" + localId(lb) + ",\"sym\":" + q(((Symbol) x).name)
                        + (mutable ? ",\"mutable\":true" : "") + "}");
            }
            ISeq opts = form;
            for (int i = 0; i < 4 && opts != null; i++) opts = opts.next();
            for (ISeq s = opts; s != null && s.next() != null; s = s.next().next()) {
                if (Keyword.intern(null, "implements").equals(s.first())) ifaceSyms = RT.second(s);
            }
        }
        Set<String> supers = new LinkedHashSet<>();
        if (!reify) supers.add("clojure.lang.IType");
        for (Object x : items(ifaceSyms)) {
            Object c = Compiler.resolve((Symbol) x);
            ifaces.add(q(c instanceof Class ? ((Class<?>) c).getName() : x.toString()));
            if (c instanceof Class) superInterfaces((Class<?>) c, supers);
        }
        supers.add("java.lang.Object");
        List<String> sups = new ArrayList<>();
        for (String x : supers) sups.add(q(x));
        List<String> methods = new ArrayList<>();
        for (Object x : items(ni.methods)) {
            Compiler.NewInstanceMethod m = (Compiler.NewInstanceMethod) x;
            String thisId = "null";
            for (Object k : items(RT.keys(m.locals))) {
                Compiler.LocalBinding lb = (Compiler.LocalBinding) k;
                if (lb.idx == 0) thisId = String.valueOf(localId(lb));
            }
            List<String> ps = new ArrayList<>();
            for (Object a : items(m.argLocals)) ps.add(String.valueOf(localId((Compiler.LocalBinding) a)));
            Set<String> decl = new TreeSet<>();
            for (java.lang.reflect.Method jm : ni.mmap.values())
                if (jm.getName().equals(m.name) && jm.getParameterCount() == ps.size())
                    decl.add(jm.getDeclaringClass().getName());
            List<String> ds = new ArrayList<>();
            for (String d : decl) ds.add(q(d));
            methods.add("{\"name\":" + q(m.name) + ",\"this\":" + thisId + ",\"params\":[" + String.join(",", ps)
                    + "],\"interfaces\":" + arr(ds) + ",\"body\":" + expr(m.body) + "}");
        }
        return "{\"op\":\"" + (reify ? "reify" : "deftype") + "\",\"class\":" + q(ni.name)
                + ",\"fields\":" + arr(fields) + ",\"interfaces\":" + arr(ifaces)
                + ",\"supers\":" + arr(sups) + ",\"methods\":" + arr(methods) + "}";
    }

    /** `c` and the interfaces above it, breadth first (`Class.getInterfaces`, recursively). */
    private static void superInterfaces(Class<?> c, Set<String> out) {
        java.util.ArrayDeque<Class<?>> todo = new java.util.ArrayDeque<>();
        todo.add(c);
        while (!todo.isEmpty()) {
            Class<?> k = todo.poll();
            if (k == Object.class || !out.add(k.getName())) continue;
            for (Class<?> i : k.getInterfaces()) todo.add(i);
        }
    }

    private String unsupported(Object o, String what) {
        Integer l = line(o);
        return "{\"op\":\"unsupported\",\"what\":" + q(what) + ",\"class\":"
                + q(o.getClass().getName()) + ",\"line\":" + (l == null ? "null" : l) + "}";
    }

    private String fn(Compiler.FnExpr f) {
        List<String> methods = new ArrayList<>();
        for (ISeq fs = RT.seq(f.methods); fs != null; fs = fs.next()) {
            Compiler.FnMethod m = (Compiler.FnMethod) fs.first();
            List<String> req = new ArrayList<>();
            for (Object p : items(m.reqParms)) req.add(String.valueOf(localId((Compiler.LocalBinding) p)));
            String rest = m.restParm == null ? "null" : String.valueOf(localId(m.restParm));
            // a named fn's own name, local 0 of each method: (fn cat [..] .. (cat ..)); a
            // ^:static fn has none (its local 0 is its first parameter)
            String self = "null";
            if (f.thisName != null)
                for (Object k : items(RT.keys(m.locals))) {
                    Compiler.LocalBinding lb = (Compiler.LocalBinding) k;
                    if (lb.idx == 0 && !items(m.reqParms).contains(lb) && lb != m.restParm)
                        self = String.valueOf(localId(lb));
                }
            methods.add("{\"req\":[" + String.join(",", req) + "],\"rest\":" + rest
                    + ",\"self\":" + self + ",\"body\":" + expr(m.body) + "}");
        }
        Integer l = line(f);
        return "{\"op\":\"fn\",\"line\":" + (l == null ? "null" : l) + ",\"name\":"
                + q(f.name == null ? "" : f.name) + ",\"methods\":[" + String.join(",", methods) + "]}";
    }

    private String coll(String type, Object xs) {
        List<String> es = new ArrayList<>();
        for (Object x : items(xs)) es.add(expr(x));
        return "{\"op\":\"const\",\"type\":\"" + type + "\",\"args\":" + arr(es) + "}";
    }

    private String constant(Object v) {
        if (v == null) return "{\"op\":\"const\",\"type\":\"nil\"}";
        if (v instanceof Symbol) {
            return "{\"op\":\"const\",\"type\":\"symbol\",\"v\":" + q(v.toString()) + "}";
        }
        if (v instanceof Keyword) {
            Keyword k = (Keyword) v;
            String s = k.getNamespace() == null ? k.getName() : k.getNamespace() + "/" + k.getName();
            return "{\"op\":\"const\",\"type\":\"keyword\",\"v\":" + q(s) + "}";
        }
        if (v instanceof String) return "{\"op\":\"const\",\"type\":\"string\",\"v\":" + q((String) v) + "}";
        if (v instanceof Class) return "{\"op\":\"const\",\"type\":\"class\",\"v\":" + q(((Class<?>) v).getName()) + "}";
        if (v instanceof Boolean) return "{\"op\":\"const\",\"type\":\"bool\",\"v\":" + v + "}";
        if (v instanceof Character) return "{\"op\":\"const\",\"type\":\"char\",\"v\":" + q(v.toString()) + "}";
        if (v instanceof Long || v instanceof Integer || v instanceof Short || v instanceof Byte)
            return "{\"op\":\"const\",\"type\":\"long\",\"v\":" + ((Number) v).longValue() + "}";
        if (v instanceof Double || v instanceof Float)
            return "{\"op\":\"const\",\"type\":\"double\",\"v\":" + ((Number) v).doubleValue() + "}";
        if (v instanceof IPersistentVector) {
            List<String> es = new ArrayList<>();
            for (Object x : items(v)) es.add(constant(x));
            return "{\"op\":\"const\",\"type\":\"vector\",\"args\":[" + String.join(",", es) + "]}";
        }
        if (v instanceof IPersistentList) {
            List<String> es = new ArrayList<>();
            for (Object x : items(v)) es.add(constant(x));
            return "{\"op\":\"const\",\"type\":\"list\",\"args\":[" + String.join(",", es) + "]}";
        }
        if (v instanceof IPersistentSet) {
            List<String> es = new ArrayList<>();
            for (Object x : items(v)) es.add(constant(x));
            return "{\"op\":\"const\",\"type\":\"set\",\"args\":[" + String.join(",", es) + "]}";
        }
        if (v instanceof Namespace)
            return "{\"op\":\"const\",\"type\":\"namespace\",\"v\":" + q(((Namespace) v).name.name) + "}";
        if (v instanceof ISeq) {
            // a seq as a constant (a quoted list read as a ChunkedSeq, a Cons): a list
            List<String> es = new ArrayList<>();
            for (Object x : items(v)) es.add(constant(x));
            return "{\"op\":\"const\",\"type\":\"list\",\"args\":[" + String.join(",", es) + "]}";
        }
        if (v instanceof IPersistentMap) {
            List<String> es = new ArrayList<>();
            for (Object x : items(v)) {
                IMapEntry en = (IMapEntry) x;
                es.add("{\"k\":" + constant(en.key()) + ",\"v\":" + constant(en.val()) + "}");
            }
            return "{\"op\":\"const\",\"type\":\"map\",\"entries\":[" + String.join(",", es) + "]}";
        }
        return "{\"op\":\"unsupported\",\"what\":" + q("constant " + v.getClass().getName()) + "}";
    }

    private static List<Object> items(Object coll) {
        List<Object> out = new ArrayList<>();
        for (ISeq s = RT.seq(coll); s != null; s = s.next()) out.add(s.first());
        return out;
    }

    private static String arr(List<String> xs) {
        return "[" + String.join(",", xs) + "]";
    }
}
