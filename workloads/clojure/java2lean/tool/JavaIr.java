import com.sun.source.tree.*;
import com.sun.source.util.JavacTask;
import com.sun.source.util.SourcePositions;
import com.sun.source.util.TreePath;
import com.sun.source.util.Trees;
import javax.lang.model.element.*;
import javax.lang.model.type.TypeMirror;
import javax.lang.model.util.Elements;
import javax.lang.model.util.Types;
import javax.tools.*;
import java.io.File;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;

/**
 * java2lean's front end: javac's attributed AST for Clojure's Java sources, dumped as JSON.
 *
 * This is the Java analogue of clj2lean's tool/Analyze.java and cpp2lean's tool/ir.cpp. It uses
 * javac itself (parse + attribute), so every name, overload, type, cast and implicit conversion
 * is the compiler's, not a guess. The JSON is the resolved form the Lean back end consumes.
 *
 * Deliberately not resolved here: lambda bodies, method references, anonymous class bodies,
 * switch expressions, patterns. They are emitted as {"op":"unsupported"}; the back end refuses
 * them until their rule exists.
 *
 * Usage:
 *   java JavaIr --cp <classpath> --src <sourcepath> FILE OUT
 */
public final class JavaIr {
    private final CompilationUnitTree unit;
    private final Trees trees;
    private final Types types;
    private final Elements elements;
    private final SourcePositions positions;

    private JavaIr(CompilationUnitTree unit, Trees trees, Types types, Elements elements) {
        this.unit = unit;
        this.trees = trees;
        this.types = types;
        this.elements = elements;
        this.positions = trees.getSourcePositions();
    }

    public static void main(String[] args) throws Exception {
        String cp = null, src = null, file = null, out = null;
        for (int i = 0; i < args.length; i++) {
            switch (args[i]) {
                case "--cp": cp = args[++i]; break;
                case "--src": src = args[++i]; break;
                default:
                    if (file == null) file = args[i]; else out = args[i];
            }
        }
        if (file == null || out == null) {
            System.err.println("usage: JavaIr --cp CLASSES --src SOURCES FILE OUT");
            System.exit(2);
        }

        JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
        DiagnosticCollector<JavaFileObject> diags = new DiagnosticCollector<>();
        StandardJavaFileManager fm = compiler.getStandardFileManager(diags, null, null);
        Iterable<? extends JavaFileObject> files = fm.getJavaFileObjects(new File(file));
        List<String> options = new ArrayList<>(List.of("-proc:none", "-nowarn", "--release", "17"));
        if (cp != null) { options.add("-classpath"); options.add(cp); }
        if (src != null) { options.add("-sourcepath"); options.add(src); }
        JavacTask task = (JavacTask) compiler.getTask(null, fm, diags, options, null, files);
        Iterable<? extends CompilationUnitTree> units = task.parse();
        boolean analyzed = true;
        try {
            task.analyze();
        } catch (Throwable t) {
            analyzed = false;
            System.err.println("java2lean: attribution incomplete: " + t);
        }
        for (Diagnostic<? extends JavaFileObject> d : diags.getDiagnostics()) {
            if (d.getKind() == Diagnostic.Kind.ERROR)
                System.err.println("javac: " + d.getMessage(null));
        }
        Trees trees = Trees.instance(task);
        CompilationUnitTree unit = units.iterator().next();
        JavaIr ir = new JavaIr(unit, trees, task.getTypes(), task.getElements());
        String json = ir.dump(analyzed);
        Files.writeString(Path.of(out), json + "\n");
        System.err.println("java2lean: " + (analyzed ? "attributed" : "parsed only") + " -> " + out);
    }

    // ---------------------------------------------------------------- dump

    private String dump(boolean analyzed) {
        List<String> classes = new ArrayList<>();
        TreePath root = new TreePath(unit);
        for (Tree t : unit.getTypeDecls()) {
            if (t instanceof ClassTree) classes.add(classDecl((ClassTree) t, new TreePath(root, t)));
        }
        return "{\"file\":" + q(unit.getSourceFile().getName())
            + ",\"package\":" + q(unit.getPackageName() == null ? "" : unit.getPackageName().toString())
            + ",\"analyzed\":" + analyzed
            + ",\"classes\":[" + String.join(",", classes) + "]}";
    }

    private String classDecl(ClassTree ct, TreePath p) {
        TypeElement te = element(p, TypeElement.class);
        List<String> fs = new ArrayList<>(), ms = new ArrayList<>(), nested = new ArrayList<>();
        for (Tree m : ct.getMembers()) {
            TreePath mp = new TreePath(p, m);
            if (m instanceof VariableTree) fs.add(fieldDecl((VariableTree) m, mp));
            else if (m instanceof MethodTree) ms.add(methodDecl((MethodTree) m, mp));
            else if (m instanceof ClassTree) nested.add(classDecl((ClassTree) m, mp));
            else if (m instanceof BlockTree && ((BlockTree) m).isStatic())
                ms.add("{\"op\":\"static-init\",\"body\":" + stmt((BlockTree) m, mp) + "}");
        }
        String name = te != null ? te.getQualifiedName().toString() : ct.getSimpleName().toString();
        String sup = te != null && te.getSuperclass() != null ? te.getSuperclass().toString() : null;
        List<String> ifaces = new ArrayList<>();
        if (te != null) for (TypeMirror i : te.getInterfaces()) ifaces.add(q(i.toString()));
        return "{\"name\":" + q(name)
            + ",\"kind\":" + q(ct.getKind().name())
            + ",\"modifiers\":" + mods(ct.getModifiers())
            + ",\"super\":" + (sup == null ? "null" : q(sup))
            + ",\"interfaces\":[" + String.join(",", ifaces) + "]"
            + ",\"line\":" + line(ct)
            + ",\"fields\":[" + String.join(",", fs) + "]"
            + ",\"methods\":[" + String.join(",", ms) + "]"
            + ",\"nested\":[" + String.join(",", nested) + "]}";
    }

    private String fieldDecl(VariableTree vt, TreePath p) {
        VariableElement ve = element(p, VariableElement.class);
        String ty = ve != null ? ve.asType().toString() : type(vt.getType(), p);
        return "{\"name\":" + q(vt.getName().toString())
            + ",\"type\":" + q(ty)
            + ",\"modifiers\":" + mods(vt.getModifiers())
            + ",\"line\":" + line(vt)
            + ",\"init\":" + (vt.getInitializer() == null ? "null"
                : expr(vt.getInitializer(), new TreePath(p, vt.getInitializer()))) + "}";
    }

    private String methodDecl(MethodTree mt, TreePath p) {
        ExecutableElement ee = element(p, ExecutableElement.class);
        List<String> params = new ArrayList<>();
        for (VariableTree v : mt.getParameters()) {
            TreePath vp = new TreePath(p, v);
            VariableElement ve = element(vp, VariableElement.class);
            params.add("{\"name\":" + q(v.getName().toString())
                + ",\"type\":" + q(ve != null ? ve.asType().toString() : type(v.getType(), vp))
                + ",\"modifiers\":" + mods(v.getModifiers()) + "}");
        }
        String ret = ee != null ? ee.getReturnType().toString()
            : (mt.getReturnType() == null ? "void" : type(mt.getReturnType(), p));
        boolean ctor = ee != null && ee.getKind() == ElementKind.CONSTRUCTOR;
        return "{\"name\":" + q(mt.getName().toString())
            + ",\"constructor\":" + ctor
            + ",\"ret\":" + q(ret)
            + ",\"params\":[" + String.join(",", params) + "]"
            + ",\"modifiers\":" + mods(mt.getModifiers())
            + ",\"line\":" + line(mt)
            + ",\"body\":" + (mt.getBody() == null ? "null"
                : stmt(mt.getBody(), new TreePath(p, mt.getBody()))) + "}";
    }

    // ---------------------------------------------------------------- statements

    private String stmt(Tree t, TreePath p) {
        switch (t.getKind()) {
            case BLOCK: {
                BlockTree b = (BlockTree) t;
                List<String> ss = new ArrayList<>();
                for (StatementTree s : b.getStatements()) ss.add(stmt(s, new TreePath(p, s)));
                return "{\"op\":\"block\",\"stmts\":[" + String.join(",", ss) + "]}";
            }
            case VARIABLE: {
                VariableTree v = (VariableTree) t;
                return "{\"op\":\"var\",\"name\":" + q(v.getName().toString())
                    + ",\"type\":" + q(type(v.getType(), p))
                    + ",\"init\":" + (v.getInitializer() == null ? "null"
                        : expr(v.getInitializer(), new TreePath(p, v.getInitializer()))) + "}";
            }
            case EXPRESSION_STATEMENT: {
                ExpressionStatementTree e = (ExpressionStatementTree) t;
                return "{\"op\":\"expr\",\"expr\":" + expr(e.getExpression(), new TreePath(p, e.getExpression())) + "}";
            }
            case RETURN: {
                ReturnTree r = (ReturnTree) t;
                return "{\"op\":\"return\",\"expr\":" + (r.getExpression() == null ? "null"
                    : expr(r.getExpression(), new TreePath(p, r.getExpression()))) + "}";
            }
            case IF: {
                IfTree i = (IfTree) t;
                return "{\"op\":\"if\",\"cond\":" + expr(i.getCondition(), new TreePath(p, i.getCondition()))
                    + ",\"then\":" + stmt(i.getThenStatement(), new TreePath(p, i.getThenStatement()))
                    + ",\"else\":" + (i.getElseStatement() == null ? "null"
                        : stmt(i.getElseStatement(), new TreePath(p, i.getElseStatement()))) + "}";
            }
            case WHILE_LOOP: {
                WhileLoopTree w = (WhileLoopTree) t;
                return "{\"op\":\"while\",\"cond\":" + expr(w.getCondition(), new TreePath(p, w.getCondition()))
                    + ",\"body\":" + stmt(w.getStatement(), new TreePath(p, w.getStatement())) + "}";
            }
            case DO_WHILE_LOOP: {
                DoWhileLoopTree w = (DoWhileLoopTree) t;
                return "{\"op\":\"do-while\",\"body\":" + stmt(w.getStatement(), new TreePath(p, w.getStatement()))
                    + ",\"cond\":" + expr(w.getCondition(), new TreePath(p, w.getCondition())) + "}";
            }
            case FOR_LOOP: {
                ForLoopTree f = (ForLoopTree) t;
                List<String> init = new ArrayList<>();
                for (StatementTree s : f.getInitializer()) init.add(stmt(s, new TreePath(p, s)));
                List<String> upd = new ArrayList<>();
                for (ExpressionStatementTree s : f.getUpdate()) upd.add(expr(s.getExpression(), new TreePath(p, s.getExpression())));
                return "{\"op\":\"for\",\"init\":[" + String.join(",", init) + "]"
                    + ",\"cond\":" + (f.getCondition() == null ? "null"
                        : expr(f.getCondition(), new TreePath(p, f.getCondition())))
                    + ",\"update\":[" + String.join(",", upd) + "]"
                    + ",\"body\":" + stmt(f.getStatement(), new TreePath(p, f.getStatement())) + "}";
            }
            case ENHANCED_FOR_LOOP: {
                EnhancedForLoopTree f = (EnhancedForLoopTree) t;
                return "{\"op\":\"for-each\",\"var\":" + stmt(f.getVariable(), new TreePath(p, f.getVariable()))
                    + ",\"expr\":" + expr(f.getExpression(), new TreePath(p, f.getExpression()))
                    + ",\"body\":" + stmt(f.getStatement(), new TreePath(p, f.getStatement())) + "}";
            }
            case BREAK: return "{\"op\":\"break\"}";
            case CONTINUE: return "{\"op\":\"continue\"}";
            case THROW: {
                ThrowTree th = (ThrowTree) t;
                return "{\"op\":\"throw\",\"expr\":" + expr(th.getExpression(), new TreePath(p, th.getExpression())) + "}";
            }
            case TRY: {
                TryTree tr = (TryTree) t;
                List<String> cs = new ArrayList<>();
                for (CatchTree c : tr.getCatches()) cs.add(catchDecl(c, new TreePath(p, c)));
                List<String> rs = new ArrayList<>();
                for (Tree r : tr.getResources()) rs.add(stmt(r, new TreePath(p, r)));
                return "{\"op\":\"try\",\"resources\":[" + String.join(",", rs) + "]"
                    + ",\"body\":" + stmt(tr.getBlock(), new TreePath(p, tr.getBlock()))
                    + ",\"catches\":[" + String.join(",", cs) + "]"
                    + ",\"finally\":" + (tr.getFinallyBlock() == null ? "null"
                        : stmt(tr.getFinallyBlock(), new TreePath(p, tr.getFinallyBlock()))) + "}";
            }
            case SWITCH: {
                SwitchTree sw = (SwitchTree) t;
                List<String> cs = new ArrayList<>();
                for (CaseTree c : sw.getCases()) cs.add(caseDecl(c, new TreePath(p, c)));
                return "{\"op\":\"switch\",\"expr\":" + expr(sw.getExpression(), new TreePath(p, sw.getExpression()))
                    + ",\"cases\":[" + String.join(",", cs) + "]}";
            }
            case LABELED_STATEMENT: {
                LabeledStatementTree l = (LabeledStatementTree) t;
                return "{\"op\":\"label\",\"name\":" + q(l.getLabel().toString())
                    + ",\"body\":" + stmt(l.getStatement(), new TreePath(p, l.getStatement())) + "}";
            }
            case SYNCHRONIZED: {
                SynchronizedTree s = (SynchronizedTree) t;
                return "{\"op\":\"synchronized\",\"expr\":" + expr(s.getExpression(), new TreePath(p, s.getExpression()))
                    + ",\"body\":" + stmt(s.getBlock(), new TreePath(p, s.getBlock())) + "}";
            }
            case ASSERT: {
                AssertTree a = (AssertTree) t;
                return "{\"op\":\"assert\",\"cond\":" + expr(a.getCondition(), new TreePath(p, a.getCondition()))
                    + ",\"detail\":" + (a.getDetail() == null ? "null"
                        : expr(a.getDetail(), new TreePath(p, a.getDetail()))) + "}";
            }
            case EMPTY_STATEMENT: return "{\"op\":\"empty\"}";
            default:
                return "{\"op\":\"unsupported\",\"what\":\"stmt " + t.getKind() + "\",\"line\":" + line(t) + "}";
        }
    }

    private String catchDecl(CatchTree c, TreePath p) {
        return "{\"param\":" + stmt(c.getParameter(), new TreePath(p, c.getParameter()))
            + ",\"body\":" + stmt(c.getBlock(), new TreePath(p, c.getBlock())) + "}";
    }

    private String caseDecl(CaseTree c, TreePath p) {
        List<String> stmts = new ArrayList<>();
        for (StatementTree s : c.getStatements()) stmts.add(stmt(s, new TreePath(p, s)));
        List<String> labels = new ArrayList<>();
        if (c.getExpressions() != null) for (ExpressionTree e : c.getExpressions())
            labels.add(expr(e, new TreePath(p, e)));
        return "{\"labels\":[" + String.join(",", labels) + "]"
            + ",\"is-default\":" + (c.getLabels() == null)
            + ",\"stmts\":[" + String.join(",", stmts) + "]}";
    }

    // ---------------------------------------------------------------- expressions

    private String expr(ExpressionTree e, TreePath p) {
        switch (e.getKind()) {
            case INT_LITERAL: case LONG_LITERAL: case FLOAT_LITERAL: case DOUBLE_LITERAL:
            case BOOLEAN_LITERAL: case CHAR_LITERAL: case STRING_LITERAL: case NULL_LITERAL: {
                LiteralTree l = (LiteralTree) e;
                Object v = l.getValue();
                String ty = type(e, p);
                String val = v == null ? "null" : (v instanceof String ? q((String) v) : v.toString());
                if (v instanceof Character) val = q(v.toString());
                return "{\"op\":\"literal\",\"type\":" + q(ty) + ",\"value\":" + val + "}";
            }
            case IDENTIFIER: {
                IdentifierTree id = (IdentifierTree) e;
                Element el = trees.getElement(p);
                boolean st = el != null && el.getModifiers().contains(Modifier.STATIC);
                String own = "";
                if (el instanceof VariableElement && el.getEnclosingElement() instanceof TypeElement)
                    own = ((TypeElement) el.getEnclosingElement()).getQualifiedName().toString();
                return "{\"op\":\"name\",\"name\":" + q(id.getName().toString())
                    + ",\"kind\":" + q(el == null ? "unresolved" : el.getKind().name())
                    + ",\"static\":" + st + ",\"owner\":" + q(own)
                    + ",\"type\":" + q(type(e, p))
                    + ",\"line\":" + line(e) + "}";
            }
            case MEMBER_SELECT: {
                MemberSelectTree ms = (MemberSelectTree) e;
                Element el = trees.getElement(p);
                boolean st = el != null && el.getModifiers().contains(Modifier.STATIC);
                String own = "";
                if (el instanceof VariableElement && el.getEnclosingElement() instanceof TypeElement)
                    own = ((TypeElement) el.getEnclosingElement()).getQualifiedName().toString();
                return "{\"op\":\"select\",\"name\":" + q(ms.getIdentifier().toString())
                    + ",\"kind\":" + q(el == null ? "unresolved" : el.getKind().name())
                    + ",\"static\":" + st + ",\"owner\":" + q(own)
                    + ",\"expr\":" + expr(ms.getExpression(), new TreePath(p, ms.getExpression()))
                    + ",\"type\":" + q(type(e, p))
                    + ",\"line\":" + line(e) + "}";
            }
            case METHOD_INVOCATION: {
                MethodInvocationTree mi = (MethodInvocationTree) e;
                Element el = trees.getElement(p);
                String owner = "", name = "", kind = "unresolved";
                if (el instanceof ExecutableElement) {
                    ExecutableElement ee = (ExecutableElement) el;
                    owner = ee.getEnclosingElement() instanceof TypeElement
                        ? ((TypeElement) ee.getEnclosingElement()).getQualifiedName().toString() : "";
                    name = ee.getSimpleName().toString();
                    boolean isStatic = ee.getModifiers().contains(Modifier.STATIC);
                    boolean isCtor = ee.getKind() == ElementKind.CONSTRUCTOR;
                    boolean isInterface = ee.getEnclosingElement() instanceof TypeElement
                        && ((TypeElement) ee.getEnclosingElement()).getKind() == ElementKind.INTERFACE;
                    kind = isCtor ? "constructor" : isStatic ? "static" : isInterface ? "interface" : "virtual";
                } else {
                    name = mi.getMethodSelect().toString();
                }
                List<String> args = new ArrayList<>();
                for (ExpressionTree a : mi.getArguments()) args.add(expr(a, new TreePath(p, a)));
                String recv = "null";
                if (mi.getMethodSelect() instanceof MemberSelectTree) {
                    ExpressionTree r = ((MemberSelectTree) mi.getMethodSelect()).getExpression();
                    recv = expr(r, new TreePath(p, r));
                }
                return "{\"op\":\"call\",\"kind\":" + q(kind) + ",\"owner\":" + q(owner)
                    + ",\"name\":" + q(name) + ",\"recv\":" + recv
                    + ",\"ret\":" + q(type(e, p))
                    + ",\"args\":[" + String.join(",", args) + "],\"line\":" + line(e) + "}";
            }
            case NEW_CLASS: {
                NewClassTree nc = (NewClassTree) e;
                List<String> args = new ArrayList<>();
                for (ExpressionTree a : nc.getArguments()) args.add(expr(a, new TreePath(p, a)));
                String cls = type(e, p);
                return "{\"op\":\"new\",\"class\":" + q(cls)
                    + ",\"args\":[" + String.join(",", args) + "]"
                    + ",\"body\":" + (nc.getClassBody() == null ? "null"
                        : classDecl(nc.getClassBody(), new TreePath(p, nc.getClassBody()))) + "}";
            }
            case ASSIGNMENT: {
                AssignmentTree a = (AssignmentTree) e;
                return "{\"op\":\"assign\",\"lhs\":" + expr(a.getVariable(), new TreePath(p, a.getVariable()))
                    + ",\"rhs\":" + expr(a.getExpression(), new TreePath(p, a.getExpression())) + "}";
            }
            case MULTIPLY_ASSIGNMENT: case DIVIDE_ASSIGNMENT: case REMAINDER_ASSIGNMENT:
            case PLUS_ASSIGNMENT: case MINUS_ASSIGNMENT: case LEFT_SHIFT_ASSIGNMENT:
            case RIGHT_SHIFT_ASSIGNMENT: case UNSIGNED_RIGHT_SHIFT_ASSIGNMENT:
            case AND_ASSIGNMENT: case XOR_ASSIGNMENT: case OR_ASSIGNMENT: {
                CompoundAssignmentTree a = (CompoundAssignmentTree) e;
                return "{\"op\":\"assign-op\",\"operator\":" + q(e.getKind().name())
                    + ",\"lhs\":" + expr(a.getVariable(), new TreePath(p, a.getVariable()))
                    + ",\"rhs\":" + expr(a.getExpression(), new TreePath(p, a.getExpression())) + "}";
            }
            case CONDITIONAL_EXPRESSION: {
                ConditionalExpressionTree c = (ConditionalExpressionTree) e;
                return "{\"op\":\"cond\",\"cond\":" + expr(c.getCondition(), new TreePath(p, c.getCondition()))
                    + ",\"then\":" + expr(c.getTrueExpression(), new TreePath(p, c.getTrueExpression()))
                    + ",\"else\":" + expr(c.getFalseExpression(), new TreePath(p, c.getFalseExpression()))
                    + ",\"type\":" + q(type(e, p)) + "}";
            }
            case TYPE_CAST: {
                TypeCastTree c = (TypeCastTree) e;
                return "{\"op\":\"cast\",\"to\":" + q(type(c.getType(), p))
                    + ",\"expr\":" + expr(c.getExpression(), new TreePath(p, c.getExpression()))
                    + ",\"type\":" + q(type(e, p)) + "}";
            }
            case INSTANCE_OF: {
                InstanceOfTree i = (InstanceOfTree) e;
                return "{\"op\":\"instanceof\",\"of\":" + q(type(i.getType(), p))
                    + ",\"expr\":" + expr(i.getExpression(), new TreePath(p, i.getExpression())) + "}";
            }
            case ARRAY_ACCESS: {
                ArrayAccessTree a = (ArrayAccessTree) e;
                return "{\"op\":\"array-get\",\"array\":" + expr(a.getExpression(), new TreePath(p, a.getExpression()))
                    + ",\"index\":" + expr(a.getIndex(), new TreePath(p, a.getIndex()))
                    + ",\"type\":" + q(type(e, p)) + "}";
            }
            case NEW_ARRAY: {
                NewArrayTree a = (NewArrayTree) e;
                List<String> dims = new ArrayList<>(), inits = new ArrayList<>();
                if (a.getDimensions() != null) for (ExpressionTree d : a.getDimensions())
                    dims.add(expr(d, new TreePath(p, d)));
                if (a.getInitializers() != null) for (ExpressionTree d : a.getInitializers())
                    inits.add(expr(d, new TreePath(p, d)));
                return "{\"op\":\"new-array\",\"type\":" + q(type(e, p))
                    + ",\"dims\":[" + String.join(",", dims) + "]"
                    + ",\"elems\":[" + String.join(",", inits) + "]}";
            }
            case PARENTHESIZED: {
                ParenthesizedTree pt = (ParenthesizedTree) e;
                return expr(pt.getExpression(), new TreePath(p, pt.getExpression()));
            }
            case LAMBDA_EXPRESSION:
            case MEMBER_REFERENCE:
            case SWITCH_EXPRESSION:
            case ANNOTATION:
                return "{\"op\":\"unsupported\",\"what\":\"expr " + e.getKind() + "\",\"line\":" + line(e) + "}";
            default:
                if (e instanceof BinaryTree) {
                    BinaryTree b = (BinaryTree) e;
                    return "{\"op\":\"binary\",\"operator\":" + q(e.getKind().name()) + ",\"line\":" + line(e)
                        + ",\"left\":" + expr(b.getLeftOperand(), new TreePath(p, b.getLeftOperand()))
                        + ",\"right\":" + expr(b.getRightOperand(), new TreePath(p, b.getRightOperand()))
                        + ",\"type\":" + q(type(e, p)) + "}";
                }
                if (e instanceof UnaryTree) {
                    UnaryTree u = (UnaryTree) e;
                    return "{\"op\":\"unary\",\"operator\":" + q(e.getKind().name()) + ",\"line\":" + line(e)
                        + ",\"expr\":" + expr(u.getExpression(), new TreePath(p, u.getExpression()))
                        + ",\"type\":" + q(type(e, p)) + "}";
                }
                return "{\"op\":\"unsupported\",\"what\":\"expr " + e.getKind() + "\",\"line\":" + line(e) + "}";
        }
    }

    // ---------------------------------------------------------------- helpers

    private <T extends Element> T element(TreePath p, Class<T> cls) {
        try {
            Element e = trees.getElement(p);
            return cls.isInstance(e) ? cls.cast(e) : null;
        } catch (Throwable t) {
            return null;
        }
    }

    private String type(Tree t, TreePath p) {
        try {
            TypeMirror tm = trees.getTypeMirror(new TreePath(p, t));
            return tm == null ? t.toString() : tm.toString();
        } catch (Throwable ex) {
            try { return t.toString(); } catch (Throwable e2) { return "?"; }
        }
    }

    private String mods(ModifiersTree m) {
        List<String> out = new ArrayList<>();
        if (m != null) for (Modifier f : m.getFlags()) out.add(q(f.name().toLowerCase(Locale.ROOT)));
        return "[" + String.join(",", out) + "]";
    }

    private long line(Tree t) {
        long pos = positions.getStartPosition(unit, t);
        return pos < 0 ? -1 : unit.getLineMap().getLineNumber(pos);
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
                default:
                    if (c < 0x20 || (c >= 0xD800 && c <= 0xDFFF))
                        sb.append(String.format("\\u%04x", (int) c));
                    else sb.append(c);
            }
        }
        return sb.append('"').toString();
    }
}
