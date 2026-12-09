#!/usr/bin/env python3
"""java2lean's back end: the front end's JSON (tool/JavaFront.java) to Lean over the Java runtime
(clj2lean/lean/Clj/Java.lean, Clj/Jdk.lean) and the world (Clj/Sched.lean).

    python3 gen.py --ir OUT.json --out ../clj2lean/lean --name Name [--main]

Generates `JGen<Name>.lean`: every method with a body as a function with an id in the
dispatcher (`call`); the class hierarchy (`supersOf`, `isSub`); each class's vtable (Java's
resolution: its own methods and bridges, then its superclass chain's, then its interfaces'
default methods); instance field layouts; static initializers run on first use; lambdas and
method references as closures tagged with the interface method they implement; anonymous and
local classes holding the locals they capture and their enclosing instance; enums' constants,
`values()` and `valueOf`. What the JDK provides is called through `Clj/Jdk.lean`; what that does
not model fails with `unsupported` where it runs, as does any construct the back end does not
translate (listed on stderr).

With `--main`, also `JMain<Name>.lean`: each class's `static String run()` run on one thread,
printed as `Class => result` (tests/run.sh compares it with the JVM's).
"""
import argparse
import json
import os
import sys

PRIMS = {"boolean", "byte", "short", "char", "int", "long", "float", "double"}
INTLIKE = {"byte", "short", "char", "int"}
VIRT_ID = 99
FUEL = 100000000


def lq(s):
    return json.dumps(s, ensure_ascii=False)


def indent(s, n):
    pad = " " * n
    return "\n".join(pad + line if line else line for line in s.splitlines())


def do(stmts):
    """A `do` block from statements (each possibly multi-line)."""
    if not stmts:
        return "(pure ())"
    out = ["(do"]
    for st in stmts:
        out.append(indent(st, 2))
    out.append(")")
    return "\n".join(out)


def walk_locals(x, declared, used):
    """Local ids `x` declares and uses (lambda parameters, pattern bindings, catch variables and
    loop variables count as declared)."""
    if isinstance(x, list):
        for y in x:
            walk_locals(y, declared, used)
        return
    if not isinstance(x, dict):
        return
    op = x.get("op")
    if op == "local" and "init" in x:
        declared.add(x["id"])
    elif op == "local":
        used.add(x["id"])
    if op == "foreach":
        declared.add(x["var"])
    if op == "lambda":
        declared.update(x["params"])
    if op == "instanceof" and x.get("bind") is not None:
        declared.add(x["bind"])
    if op == "try":
        for cc in x["catches"]:
            declared.add(cc["var"])
    for v in x.values():
        walk_locals(v, declared, used)


def tree_lines(items, var, leaf, miss):
    if not items:
        return [miss]
    if len(items) == 1:
        return [leaf(items[0])]
    mid = len(items) // 2
    return ([f"if {var} < {items[mid][0]} then"] + ["  " + l for l in tree_lines(items[:mid], var, leaf, miss)] +
            ["else"] + ["  " + l for l in tree_lines(items[mid:], var, leaf, miss)])


def tree(items, var, leaf, miss):
    """A balanced decision tree on `var` (a `Nat`) over `items` sorted by distinct keys, as the
    body of a definition (lines after the first indented by two): each lookup takes log2(n)
    comparisons (the kernel evaluates these; a `match` on n literals is a chain of n tests)."""
    return "\n  ".join(tree_lines(items, var, leaf, miss))


class Unsupported(Exception):
    pass


class Ctx:
    def __init__(self, cls, static, captured=None):
        self.cls = cls          # the class whose code this is
        self.static = static    # no `this`
        self.captured = captured or {}  # local id -> field key on `this` (anonymous/local class)
        self.labels = []        # pending labels for the next loop
        self.tmp = 0

    def fresh(self, base="t"):
        self.tmp += 1
        return f"{base}{self.tmp}"


FOREIGN_ID = 97


class JGen:
    def __init__(self, ir, name, id_base=100):
        self.name = name
        self.ns = "JGen" + name
        self.classes = {c["name"]: c for c in ir["classes"]}
        self.ids = {}           # (class, sig) -> id, for methods and constructors with bodies
        self.fns = []           # [(id, lean text)] for lambdas and method references
        self.next_id = id_base
        self.next_local = 10000000
        self.unsupported = []
        for n in sorted(self.classes):
            c = self.classes[n]
            for m in c["methods"]:
                if m["body"] is not None:
                    self.ids[(n, m["sig"])] = self.alloc()
            if c["kind"] == "enum":
                self.ids[(n, "values()")] = self.alloc()
                self.ids[(n, "valueOf(java.lang.String)")] = self.alloc()
        # `new C(args)` as a function of the args, for code outside the translation (Clojure's
        # `(C. args)`): each constructor of a class that is not abstract, inner or anonymous
        self.news = {}
        for n in sorted(self.classes):
            c = self.classes[n]
            if c["abstract"] or c["kind"] in ("interface", "enum") or c.get("inner") or n.rsplit("$", 1)[-1][:1].isdigit():
                continue
            for m in c["methods"]:
                if m["ctor"] and m["body"] is not None:
                    self.news[(n, m["sig"])] = self.alloc()
        self.captures = self.all_captures()

    def alloc(self):
        i = self.next_id
        self.next_id += 1
        return i

    def local_id(self):
        self.next_local += 1
        return self.next_local

    # ------------------------------------------------------------------ the class table

    def supers(self, cls):
        c = self.classes.get(cls)
        if c is None:
            return []
        out = []
        if c.get("super"):
            out.append(c["super"])
        out.extend(c.get("interfaces", []))
        return out

    def superclass(self, cls):
        c = self.classes.get(cls)
        return c.get("super") if c else None

    def all_supers(self, cls):
        seen, todo = [], [cls]
        while todo:
            x = todo.pop(0)
            if x in seen:
                continue
            seen.append(x)
            todo.extend(self.supers(x))
        return seen

    def is_sub(self, c, d):
        return d in self.all_supers(c)

    def own_method(self, cls, sig):
        c = self.classes.get(cls)
        if c is None:
            return None
        for m in c["methods"]:
            if m["ctor"] or m["static"]:
                continue
            if m["sig"] == sig or sig in m.get("bridges", []):
                return m
        return None

    def resolve(self, cls, sig):
        """The method a call of `sig` on an object of class `cls` runs (JLS 15.12.4.4): its own
        or its superclasses', then a default method of its interfaces (the most specific one).
        (class, method) or None."""
        x = cls
        while x is not None and x in self.classes:
            m = self.own_method(x, sig)
            if m is not None:
                if m["body"] is not None and not m["abstract"]:
                    return (x, m)
                if self.classes[x]["kind"] != "interface":
                    return None  # abstract here: a subclass's
            x = self.superclass(x)
        cands = []
        for s in self.all_supers(cls):
            c = self.classes.get(s)
            if c and c["kind"] == "interface":
                m = self.own_method(s, sig)
                if m is not None and m["body"] is not None:
                    cands.append((s, m))
        # the most specific default: one no other candidate's interface extends
        for s, m in cands:
            if not any(t != s and self.is_sub(t, s) for t, _ in cands):
                return (s, m)
        return None

    def sigs_of(self, cls):
        out = set()
        for s in self.all_supers(cls):
            c = self.classes.get(s)
            if c:
                for m in c["methods"]:
                    if not m["ctor"] and not m["static"]:
                        out.add(m["sig"])
                        out.update(m.get("bridges", []))
        return sorted(out)

    def instance_fields(self, cls):
        out = []
        x = cls
        while x is not None and x in self.classes:
            for f in self.classes[x]["fields"]:
                if not f["static"]:
                    out.append((self.fkey(x, f["name"]), f["type"]))
            x = self.superclass(x)
        return out

    def fkey(self, owner, name):
        # the name first: keys of one object then differ early (cheap to compare in the kernel)
        return f"{name}@{owner}"

    def has_statics(self, cls):
        c = self.classes.get(cls)
        return bool(c) and (any(f["static"] for f in c["fields"]) or bool(c["clinit"]))

    # ------------------------------------------------------------------ captures

    def all_captures(self):
        """Locals an anonymous or local class uses from the code around it: ids it reads but
        does not declare, and those of the anonymous and local classes it makes in turn."""
        direct, makes = {}, {}
        for n, c in self.classes.items():
            declared, used = set(), set()
            for m in c["methods"]:
                for p in m["params"]:
                    declared.add(p["id"])
                walk_locals(m["body"], declared, used)
            walk_locals(c["inits"], declared, used)
            direct[n] = (declared, used - declared)
            made = set()

            def find(x):
                if isinstance(x, list):
                    for y in x:
                        find(y)
                elif isinstance(x, dict):
                    if x.get("op") == "new" and x.get("class") in self.classes:
                        made.add(x["class"])
                    for v in x.values():
                        find(v)
            find(c["methods"])
            find(c["inits"])
            makes[n] = made
        caps = {n: set(u) for n, (_, u) in direct.items()}
        changed = True
        while changed:
            changed = False
            for n in caps:
                declared = direct[n][0]
                for k in makes[n]:
                    if k == n:
                        continue
                    extra = caps[k] - declared - caps[n]
                    if extra:
                        caps[n] |= extra
                        changed = True
        return {n: sorted(v) for n, v in caps.items()}

    # ------------------------------------------------------------------ expressions

    def lit(self, e):
        t, v = e.get("type"), e.get("v")
        if v is None or t == "null":
            return "pure Value.nil"
        if t == "boolean":
            return f"pure (Value.bool {'true' if v else 'false'})"
        if t == "java.lang.String":
            return f"pure (Value.str {lq(v)})"
        if t in ("double", "float"):
            if isinstance(v, str):
                return {"double:NaN": "pure (Value.double (0.0/0.0))",
                        "double:Infinity": "pure (Value.double (1.0/0.0))",
                        "double:-Infinity": "pure (Value.double (-1.0/0.0))"}[v]
            f = float(v)
            return f"pure (Value.double ({f!r}))" if f >= 0 else f"pure (Value.double (-{-f!r}))"
        if isinstance(v, bool):
            return f"pure (Value.bool {'true' if v else 'false'})"
        n = int(v)
        return f"pure (Value.long {n})" if n >= 0 else f"pure (Value.long ({n}))"

    def this_for(self, owner, ctx):
        """The instance an implicit member of class `owner` belongs to: `this`, or the enclosing
        instance up the chain of inner and anonymous classes."""
        if ctx.static:
            raise Unsupported(f"implicit instance member of {owner} in a static context")
        x = ctx.cls
        code = "pure this"
        hops = 0
        while not self.is_sub(x, owner):
            c = self.classes.get(x)
            if c is None or c.get("outer") is None or not c.get("inner"):
                # a member of a JDK supertype: the object itself
                return code
            code = do([f"let o ← {code}", f"Java.getField o {lq('this$0@' + x)}"])
            x = c["outer"]
            hops += 1
            if hops > 20:
                raise Unsupported("enclosing instance chain")
        return code

    def expr(self, e, ctx):
        op = e.get("op")
        if op == "lit":
            return self.lit(e)
        if op == "local":
            if e["id"] in ctx.captured:
                return f"Java.getField this {lq(ctx.captured[e['id']])}"
            return f"Java.jget {e['id']}"
        if op == "this":
            if ctx.static:
                raise Unsupported("this in a static context")
            return "pure this"
        if op == "super":
            # `super.f`: a field of this object (the owner in the field's key says which)
            if ctx.static:
                raise Unsupported("super in a static context")
            return "pure this"
        if op == "outerthis":
            return self.this_for(e["name"], ctx)
        if op == "field":
            if e["static"]:
                return self.get_static(e["owner"], e["name"])
            t = self.expr(e["target"], ctx) if e.get("target") is not None else self.this_for(e["owner"], ctx)
            return do([f"let r ← {t}", f"Java.getFieldNN r {lq(self.fkey(e['owner'], e['name']))}"])
        if op in ("classlit", "class"):
            return f"pure (Value.jobj \"java.lang.Class\" [(\"name\", Value.str {lq(e['name'])})])"
        if op == "call":
            return self.call(e, ctx)
        if op == "new":
            return self.new(e, ctx)
        if op == "newarray":
            return self.newarray(e, ctx)
        if op == "aget":
            return do([f"let a ← {self.expr(e['array'], ctx)}", f"let i ← {self.expr(e['index'], ctx)}",
                       "Java.aget a i"])
        if op == "arraylength":
            return do([f"let a ← {self.expr(e['array'], ctx)}", "Java.alength a"])
        if op == "assign":
            return self.assign(e["lhs"], e["rhs"], ctx)
        if op == "compound":
            return self.compound(e, ctx)
        if op == "unary":
            return self.unary(e, ctx)
        if op == "binary":
            return self.binary(e, ctx)
        if op == "cond":
            return do([f"let c ← {self.expr(e['cond'], ctx)}",
                       "if Java.truthy c then",
                       indent(self.expr(e["then"], ctx), 2),
                       "else",
                       indent(self.expr(e["else"], ctx), 2)])
        if op == "cast":
            return self.cast(e, ctx)
        if op == "instanceof":
            stmts = [f"let x ← {self.expr(e['expr'], ctx)}",
                     f"let b := Java.instanceOfJ isSub x {lq(e['class'])}"]
            if e.get("bind") is not None:
                stmts.append(f"if b then Java.jset {e['bind']} x else pure ()")
            stmts.append("pure (Value.bool b)")
            return do(stmts)
        if op == "lambda":
            return self.lambda_(e, ctx)
        if op == "methodref":
            return self.methodref(e, ctx)
        if op == "switchexpr":
            return self.switch(e, ctx, as_expr=True)
        if op == "unsupported":
            raise Unsupported(e["what"])
        raise Unsupported(f"expression {op}")

    def get_static(self, owner, name):
        if owner in self.classes:
            return do([f"let s ← Java.lift (statics call {lq(owner)})",
                       f"Java.getField s {lq(self.fkey(owner, name))}"])
        return f"Java.liftR (Jdk.staticField {lq(owner)} {lq(name)})"

    def args(self, es, ctx):
        binds, names = [], []
        for a in es:
            n = ctx.fresh("a")
            binds.append(f"let {n} ← {self.expr(a, ctx)}")
            names.append(n)
        return binds, names

    def call(self, e, ctx):
        owner, sig = e["owner"], e["sig"]
        binds, names = self.args(e["args"], ctx)
        argl = f"[{', '.join(names)}]"
        if e["ctorCall"]:
            # super(...) or this(...), on the object being made
            mid = self.ids.get((owner, sig))
            if mid is not None:
                return do(binds + [f"Java.lift (call (Value.closure {mid} []) (this :: {argl}))"])
            if owner in self.classes:
                raise Unsupported(f"constructor {owner}.{sig} without a body")
            return do(binds + [f"Java.lift (Jdk.superInit call this {lq(owner)} {lq(sig)} {argl})"])
        if e["static"]:
            mid = self.ids.get((owner, sig))
            if mid is not None:
                return do(binds + [f"Java.lift (call (Value.closure {mid} []) {argl})"])
            if owner in self.classes:
                raise Unsupported(f"static {owner}.{sig} without a body")
            return do(binds + [f"Java.lift (Jdk.static call {lq(owner)} {lq(sig)} {argl})"])
        if e["super"]:
            # super.m(...) or I.super.m(...): that implementation, on this
            sup = owner if self.classes.get(owner, {}).get("kind") == "interface" else self.superclass(ctx.cls)
            r = self.resolve(sup, sig) if sup in self.classes else None
            if r is not None:
                mid = self.ids[(r[0], r[1]["sig"])]
                return do(binds + [f"Java.lift (call (Value.closure {mid} []) (this :: {argl}))"])
            return do(binds + [f"Java.lift (Jdk.invoke call this {lq(owner)} {lq(sig)} {argl})"])
        t = self.expr(e["target"], ctx) if e.get("target") is not None else self.this_for(owner, ctx)
        return do([f"let recv ← {t}"] + binds +
                  [f"Java.lift (Java.virt call recv {lq(owner)} {lq(sig)} {argl})"])

    def new(self, e, ctx, enum=None):
        cls = e["class"]
        binds, names = self.args(e["args"], ctx)
        argl = f"[{', '.join(names)}]"
        if cls not in self.classes:
            return do(binds + [f"Java.lift (Jdk.new call {lq(cls)} {lq(e.get('sig') or '')} {argl})"])
        c = self.classes[cls]
        if c["abstract"] or c["kind"] == "interface":
            raise Unsupported(f"new of abstract {cls}")
        stmts = list(binds)
        if self.has_statics(cls):
            stmts.append(f"let _ ← Java.lift (statics call {lq(cls)})")
        fields = [f"({lq(k)}, Java.defaultOf {lq(t)})" for k, t in self.instance_fields(cls)]
        if enum is not None:
            fields += [f"(\"name@java.lang.Enum\", Value.str {lq(enum[0])})",
                       f"(\"ordinal@java.lang.Enum\", Value.long {enum[1]})"]
        stmts.append(f"let o ← Java.lift (perform (.heapNew {lq(cls)} [{', '.join(fields)}] []))")
        if c.get("inner"):
            if e.get("outer") is not None:
                stmts.append(f"let encl ← {self.expr(e['outer'], ctx)}")
                stmts.append("Java.nonNull encl")
            elif ctx.static:
                stmts.append("let encl := Value.nil")
            else:
                stmts.append(f"let encl ← {self.this_for(c['outer'], ctx)}")
            stmts.append(f"Java.setField o {lq('this$0@' + cls)} encl")
        for cid in self.captures.get(cls, []):
            v = ctx.fresh("cv")
            stmts.append(f"let {v} ← {self.expr({'op': 'local', 'id': cid}, ctx)}")
            stmts.append(f"Java.setField o {lq('cap$' + str(cid) + '@' + cls)} {v}")
        mid = self.ids.get((cls, e.get("sig") or ""))
        if mid is None:
            raise Unsupported(f"constructor {cls}.{e.get('sig')} without a body")
        stmts.append(f"let _ ← Java.lift (call (Value.closure {mid} []) (o :: {argl}))")
        stmts.append("pure o")
        return do(stmts)

    def newarray(self, e, ctx):
        elem = e["elemType"]
        if e.get("elems") is not None:
            binds, names = self.args(e["elems"], ctx)
            return do(binds + [f"Java.arrayOf {lq(elem)} [{', '.join(names)}]"])
        dims = e["dims"]
        if len(dims) == 1:
            return do([f"let n ← {self.expr(dims[0], ctx)}", f"Java.newArray {lq(elem)} n"])
        binds, names = self.args(dims, ctx)
        base = elem
        extra = len(dims)
        # elemType is the array's element; the innermost element drops one [] per extra dim
        for _ in range(extra - 1):
            if base.endswith("[]"):
                base = base[:-2]
        return do(binds + [f"Java.newArrayN {lq(base)} [{', '.join(names)}]"])

    def assign(self, lhs, rhs, ctx):
        op = lhs["op"]
        r = self.expr(rhs, ctx)
        if op == "local":
            if lhs["id"] in ctx.captured:
                raise Unsupported("assignment to a captured local")
            return do([f"let v ← {r}", f"Java.jset {lhs['id']} v", "pure v"])
        if op == "field" and lhs["static"]:
            if lhs["owner"] not in self.classes:
                raise Unsupported(f"assignment to {lhs['owner']}.{lhs['name']}")
            return do([f"let s ← Java.lift (statics call {lq(lhs['owner'])})", f"let v ← {r}",
                       f"Java.setField s {lq(self.fkey(lhs['owner'], lhs['name']))} v", "pure v"])
        if op == "field":
            t = self.expr(lhs["target"], ctx) if lhs.get("target") is not None else self.this_for(lhs["owner"], ctx)
            # JLS 15.26.1: the target is evaluated first, the null check after the right side
            return do([f"let r ← {t}", f"let v ← {r}",
                       f"Java.setFieldNN r {lq(self.fkey(lhs['owner'], lhs['name']))} v", "pure v"])
        if op == "aget":
            return do([f"let a ← {self.expr(lhs['array'], ctx)}", f"let i ← {self.expr(lhs['index'], ctx)}",
                       f"let v ← {r}", "Java.aset a i v", "pure v"])
        raise Unsupported(f"assignment to {op}")

    def lvalue(self, lhs, ctx):
        """(prefix binds, read code, write fn) for a compound assignment or increment: the
        target evaluated once."""
        op = lhs["op"]
        if op == "local":
            if lhs["id"] in ctx.captured:
                raise Unsupported("assignment to a captured local")
            return [], f"Java.jget {lhs['id']}", lambda v: f"Java.jset {lhs['id']} {v}"
        if op == "field" and lhs["static"]:
            if lhs["owner"] not in self.classes:
                raise Unsupported(f"assignment to {lhs['owner']}.{lhs['name']}")
            k = lq(self.fkey(lhs["owner"], lhs["name"]))
            return ([f"let s ← Java.lift (statics call {lq(lhs['owner'])})"], f"Java.getField s {k}",
                    lambda v: f"Java.setField s {k} {v}")
        if op == "field":
            t = self.expr(lhs["target"], ctx) if lhs.get("target") is not None else self.this_for(lhs["owner"], ctx)
            k = lq(self.fkey(lhs["owner"], lhs["name"]))
            return [f"let r ← {t}"], f"Java.getFieldNN r {k}", lambda v: f"Java.setFieldNN r {k} {v}"
        if op == "aget":
            return ([f"let a ← {self.expr(lhs['array'], ctx)}", f"let i ← {self.expr(lhs['index'], ctx)}"],
                    "Java.aget a i", lambda v: f"Java.aset a i {v}")
        raise Unsupported(f"compound assignment to {op}")

    def compound(self, e, ctx):
        binds, read, write = self.lvalue(e["lhs"], ctx)
        opr, opty, lty = e["opr"], e["opType"], e["lhsType"]
        rhs = self.expr(e["rhs"], ctx)
        if opty == "java.lang.String":
            return do(binds + [f"let old ← {read}", f"let rv ← {rhs}",
                               f"let v ← Jdk.concatJ call {lq(lty)} old {lq(e['rhsType'])} rv",
                               write("v"), "pure v"])
        if opr in ("<<", ">>", ">>>"):
            opty = "long" if lty == "long" else "int"
        comb = self.arith(opr, opty, "old", "rv")
        return do(binds + [f"let old ← {read}", f"let rv ← {rhs}", f"let v0 ← {comb}",
                           f"let v := Java.convert {lq(lty)} v0", write("v"), "pure v"])

    def arith(self, opr, opty, a, b):
        if opty in INTLIKE or opty == "long":
            ty = "long" if opty == "long" else "int"
            return f"Java.liftR (Java.intOp {lq(ty)} {lq(opr)} {a} {b})"
        if opty in ("double", "float"):
            if opr == "%":
                return f"Java.liftR (Java.floatRem {a} {b})"
            return f"Java.liftR (Java.floatOp {lq(opr)} {a} {b})"
        if opty == "boolean":
            m = {"&": "Java.band", "|": "Java.bor", "^": "Java.bxor", "==": "Java.beq", "!=": "Java.bne"}
            return f"pure ({m[opr]} {a} {b})"
        if opr in ("==", "!="):
            return f"pure (Value.bool ({'' if opr == '==' else '!'}Java.refEq {a} {b}))"
        raise Unsupported(f"binary {opr} on {opty}")

    def binary(self, e, ctx):
        opr, opty = e["opr"], e["opType"]
        lhs, rhs = self.expr(e["lhs"], ctx), self.expr(e["rhs"], ctx)
        if opr == "&&":
            return do([f"let a ← {lhs}", "if Java.truthy a then", indent(rhs, 2), "else", "  pure (Value.bool false)"])
        if opr == "||":
            return do([f"let a ← {lhs}", "if Java.truthy a then", "  pure (Value.bool true)", "else", indent(rhs, 2)])
        if opty == "java.lang.String" and opr == "+":
            return do([f"let a ← {lhs}", f"let b ← {rhs}",
                       f"Jdk.concatJ call {lq(e['lhsType'])} a {lq(e['rhsType'])} b"])
        if opr in ("<<", ">>", ">>>"):
            opty = "long" if e["lhsType"] in ("long", "java.lang.Long") else "int"
        return do([f"let a ← {lhs}", f"let b ← {rhs}", self.arith(opr, opty, "a", "b")])

    def unary(self, e, ctx):
        opr, ty = e["opr"], e["argType"]
        pty = {"java.lang.Integer": "int", "java.lang.Long": "long", "java.lang.Double": "double"}.get(ty, ty)
        if opr in ("++x", "--x", "x++", "x--"):
            binds, read, write = self.lvalue(e["expr"], ctx)
            delta = "+" if "++" in opr else "-"
            if pty in ("double", "float"):
                step = f"Java.liftR (Java.floatOp {lq(delta)} old (Value.double 1.0))"
            else:
                step = f"Java.liftR (Java.intOp {lq('long' if pty == 'long' else 'int')} {lq(delta)} old (Value.long 1))"
            res = "v" if opr.startswith(("++", "--")) else "old"
            return do(binds + [f"let old ← {read}", f"let v0 ← {step}", f"let v := Java.convert {lq(pty)} v0",
                               write("v"), f"pure {res}"])
        x = self.expr(e["expr"], ctx)
        if opr == "!":
            return do([f"let x ← {x}", "pure (Value.bool (!Java.truthy x))"])
        if opr == "u+":
            return x
        if opr == "u-":
            if pty in ("double", "float"):
                return do([f"let x ← {x}", "pure (Value.double (-(Java.asFloat x)))"])
            return do([f"let x ← {x}", f"Java.liftR (Java.intOp {lq('long' if pty == 'long' else 'int')} \"-\" (Value.long 0) x)"])
        if opr == "~":
            return do([f"let x ← {x}", f"Java.liftR (Java.intOp {lq('long' if pty == 'long' else 'int')} \"^\" x (Value.long (-1)))"])
        raise Unsupported(f"unary {opr}")

    def cast(self, e, ctx):
        to, frm = e["to"], e["from"]
        x = self.expr(e["expr"], ctx)
        if to in PRIMS:
            if frm in PRIMS:
                return do([f"let x ← {x}", f"pure (Java.convert {lq(to)} x)"])
            return do([f"let x ← {x}", "Java.nonNull x", f"pure (Java.convert {lq(to)} x)"])  # unboxing
        if frm in PRIMS:
            return x  # boxing
        return do([f"let x ← {x}", f"Java.checkCast isSub {lq(to)} x"])

    # ------------------------------------------------------------------ lambdas

    def lambda_(self, e, ctx):
        body = e.get("body") if e.get("body") is not None else e.get("bodyExpr")
        declared, used = set(e["params"]), set()
        walk_locals(body, declared, used)
        caps = sorted(used - declared)
        lid = self.alloc()
        lctx = Ctx(ctx.cls, ctx.static)
        env_caps = []
        for c in caps:
            if c in ctx.captured:
                lctx.captured[c] = ctx.captured[c]
            else:
                env_caps.append(c)
        if e.get("body") is not None:
            code = self.stmt(e["body"], lctx)
        elif e.get("void"):
            code = do([f"let _ ← {self.expr(e['bodyExpr'], lctx)}", "pure ()"])
        else:
            code = do([f"let v ← {self.expr(e['bodyExpr'], lctx)}", "Java.jret v"])
        binds = [f"(({c} : Nat), env.getD {i + 1} Value.nil)" for i, c in enumerate(env_caps)]
        binds += [f"(({p} : Nat), args.getD {i} Value.nil)" for i, p in enumerate(e["params"])]
        text = "\n".join([
            f"/-- a lambda in `{ctx.cls}` -/",
            f"def m_{lid} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=",
            "  let this := env.getD 0 Value.nil",
            f"  Java.runBody [{', '.join(binds)}]",
            indent(code, 4)])
        self.fns.append((lid, text))
        stmts, cap_vals = [], []
        for c in env_caps:
            n = ctx.fresh("c")
            stmts.append(f"let {n} ← {self.expr({'op': 'local', 'id': c}, ctx)}")
            cap_vals.append(n)
        thisv = "Value.nil" if ctx.static else "this"
        stmts.append(f"pure (Java.lambda {lq(e['iface'])} {lq(e['sam'])} (Value.closure {lid} [{', '.join([thisv] + cap_vals)}]))")
        return do(stmts)

    def methodref(self, e, ctx):
        """A method reference as a lambda of the interface method's arity (JLS 15.13.3)."""
        kind, n = e["kind"], e["samArity"]
        lid = self.alloc()
        ps = [f"args.getD {i} Value.nil" for i in range(n)]
        owner, sig = e.get("owner"), e.get("sig")
        if e.get("varargs"):
            raise Unsupported("variable-arity method reference")
        if kind == "STATIC":
            mid = self.ids.get((owner, sig))
            inv = (f"call (Value.closure {mid} []) [{', '.join(ps)}]" if mid is not None
                   else f"Jdk.static call {lq(owner)} {lq(sig)} [{', '.join(ps)}]")
        elif kind == "BOUND":
            inv = f"Java.virt call (env.getD 1 Value.nil) {lq(owner)} {lq(sig)} [{', '.join(ps)}]"
        elif kind == "UNBOUND":
            inv = (f"match args.getD 0 Value.nil with\n  | .nil => .error Java.npe\n"
                   f"  | r => Java.virt call r {lq(owner)} {lq(sig)} [{', '.join(ps[1:])}]")
        elif kind in ("TOPLEVEL", "IMPLICIT_INNER") and e.get("ctor"):
            cls = e["class"]
            if cls in self.classes and self.classes[cls].get("inner"):
                raise Unsupported("constructor reference of an inner class")
            inv = f"Java.runExpr [] {self.new_of(cls, sig, ps)}"
        elif kind == "ARRAY_CTOR":
            elem = e["class"][:-2] if e["class"].endswith("[]") else "java.lang.Object"
            inv = f"Java.runExpr [] (Java.newArray {lq(elem)} (args.getD 0 Value.nil))"
        else:
            raise Unsupported(f"method reference {kind}")
        text = "\n".join([
            f"/-- a method reference in `{ctx.cls}` -/",
            f"def m_{lid} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=",
            "  let this := env.getD 0 Value.nil",
            indent(inv, 2)])
        self.fns.append((lid, text))
        stmts = []
        q = "Value.nil"
        if kind == "BOUND":
            stmts.append(f"let q ← {self.expr(e['qualifier'], ctx)}")
            stmts.append("Java.nonNull q")
            q = "q"
        thisv = "Value.nil" if ctx.static else "this"
        stmts.append(f"pure (Java.lambda {lq(e['iface'])} {lq(e['sam'])} (Value.closure {lid} [{thisv}, {q}]))")
        return do(stmts)

    def new_of(self, cls, sig, argcodes):
        """`new cls(args)` where the args are Lean terms (a constructor reference)."""
        if cls not in self.classes:
            return f"(Java.lift (Jdk.new call {lq(cls)} {lq(sig)} [{', '.join(argcodes)}]))"
        fields = ", ".join(f"({lq(k)}, Java.defaultOf {lq(t)})" for k, t in self.instance_fields(cls))
        stmts = []
        if self.has_statics(cls):
            stmts.append(f"let _ ← Java.lift (statics call {lq(cls)})")
        stmts.append(f"let o ← Java.lift (perform (.heapNew {lq(cls)} [{fields}] []))")
        mid = self.ids.get((cls, sig))
        if mid is None:
            raise Unsupported(f"constructor {cls}.{sig} without a body")
        stmts.append(f"let _ ← Java.lift (call (Value.closure {mid} []) (o :: [{', '.join(argcodes)}]))")
        stmts.append("pure o")
        return do(stmts)

    # ------------------------------------------------------------------ statements

    def stmt(self, s, ctx):
        op = s.get("op")
        if op == "block":
            return self.block(s["stmts"], ctx)
        if op == "local":
            if s.get("init") is None:
                return f"Java.jset {s['id']} (Java.defaultOf {lq(s['type'])})"
            return do([f"let v ← {self.expr(s['init'], ctx)}", f"Java.jset {s['id']} v"])
        if op == "expr":
            return do([f"let _ ← {self.expr(s['expr'], ctx)}", "pure ()"])
        if op == "if":
            els = self.stmt(s["else"], ctx) if s.get("else") is not None else "pure ()"
            return do([f"let c ← {self.expr(s['cond'], ctx)}", "if Java.truthy c then",
                       indent(self.stmt(s["then"], ctx), 2), "else", indent(els, 2)])
        if op == "return":
            if s.get("expr") is None:
                return "Java.jret Value.nil"
            return do([f"let v ← {self.expr(s['expr'], ctx)}", "Java.jret v"])
        if op == "throw":
            return do([f"let v ← {self.expr(s['expr'], ctx)}", "Java.jthrowValue v"])
        if op == "while":
            labels, ctx.labels = ctx.labels, []
            return (f"Java.jloop {self.labels(labels)} {self.cond(s['cond'], ctx)}\n"
                    f"{indent(self.stmt(s['body'], ctx), 2)}\n  (pure ()) {FUEL}")
        if op == "dowhile":
            labels, ctx.labels = ctx.labels, []
            return (f"Java.jdoWhile {self.labels(labels)}\n{indent(self.stmt(s['body'], ctx), 2)}\n"
                    f"  {self.cond(s['cond'], ctx)} {FUEL}")
        if op == "for":
            labels, ctx.labels = ctx.labels, []
            init = [self.stmt(x, ctx) for x in s["init"]]
            cond = self.cond(s["cond"], ctx) if s.get("cond") is not None else "(pure true)"
            step = self.block(s["step"], ctx)
            return do(init + [f"Java.jloop {self.labels(labels)} {cond}\n{indent(self.stmt(s['body'], ctx), 2)}\n"
                              f"{indent(step, 2)} {FUEL}"])
        if op == "foreach":
            labels, ctx.labels = ctx.labels, []
            body = self.stmt(s["body"], ctx)
            v = s["var"]
            if s["array"]:
                arr, n, i = self.local_id(), self.local_id(), self.local_id()
                return do([f"let arr ← {self.expr(s['expr'], ctx)}",
                           "Java.nonNull arr",
                           f"Java.jset {arr} arr",
                           f"Java.jset {n} (← Java.alength arr)",
                           f"Java.jset {i} (Value.long 0)",
                           f"Java.jloop {self.labels(labels)} (do return Java.truthy (← Java.liftR (Java.intOp \"int\" \"<\" (← Java.jget {i}) (← Java.jget {n}))))",
                           indent(do([f"let x ← Java.aget (← Java.jget {arr}) (← Java.jget {i})", f"Java.jset {v} x", body]), 2),
                           f"  (do Java.jset {i} (← Java.liftR (Java.intOp \"int\" \"+\" (← Java.jget {i}) (Value.long 1)))) {FUEL}"])
            it = self.local_id()
            return do([f"let coll ← {self.expr(s['expr'], ctx)}",
                       f"Java.jset {it} (← Java.lift (Java.virt call coll \"java.lang.Iterable\" \"iterator()\" []))",
                       f"Java.jloop {self.labels(labels)} (do return Java.truthy (← Java.lift (Java.virt call (← Java.jget {it}) \"java.util.Iterator\" \"hasNext()\" [])))",
                       indent(do([f"let x ← Java.lift (Java.virt call (← Java.jget {it}) \"java.util.Iterator\" \"next()\" [])",
                                  f"Java.jset {v} x", body]), 2),
                       f"  (pure ()) {FUEL}"])
        if op == "labeled":
            body = s["body"]
            if body.get("op") in ("while", "dowhile", "for", "foreach"):
                ctx.labels = ctx.labels + [s["label"]]
                return self.stmt(body, ctx)
            if body.get("op") == "labeled":
                ctx.labels = ctx.labels + [s["label"]]
                return self.stmt(body, ctx)
            labels, ctx.labels = ctx.labels + [s["label"]], []
            code = self.stmt(body, ctx)
            for l in labels:
                code = f"Java.jlabeled {lq(l)}\n{indent(code, 2)}"
            return code
        if op == "break":
            return f"Java.jbrk {'none' if s.get('label') is None else '(some ' + lq(s['label']) + ')'}"
        if op == "continue":
            return f"Java.jcont {'none' if s.get('label') is None else '(some ' + lq(s['label']) + ')'}"
        if op == "try":
            if s.get("resources"):
                raise Unsupported("try-with-resources")
            cs = []
            for c in s["catches"]:
                cs.append(f"([{', '.join(lq(t) for t in c['types'])}], {c['var']},\n{indent(self.stmt(c['body'], ctx), 4)})")
            fin = f"(some {self.stmt(s['finally'], ctx)})" if s.get("finally") is not None else "none"
            return (f"Java.jtry isSub\n{indent(self.stmt(s['body'], ctx), 2)}\n"
                    f"  [{(',' + chr(10)).join(indent(x, 2) for x in cs).lstrip()}]\n{indent(fin, 2)}")
        if op == "switch":
            return self.switch(s, ctx, as_expr=False)
        if op == "synchronized":
            return do([f"let lk ← {self.expr(s['lock'], ctx)}",
                       f"Java.jsynchronized lk\n{indent(self.stmt(s['body'], ctx), 2)}"])
        if op == "skip":
            return "pure ()"
        if op == "localclass":
            return "pure ()"
        if op == "yield":
            return do([f"let v ← {self.expr(s['expr'], ctx)}", "Java.jyield v"])
        if op == "unsupported":
            raise Unsupported(s["what"])
        raise Unsupported(f"statement {op}")

    def cond(self, e, ctx):
        return f"(do return Java.truthy (← {self.expr(e, ctx)}))"

    def labels(self, ls):
        return "[" + ", ".join(lq(l) for l in ls) + "]"

    def block(self, ss, ctx):
        return do([self.stmt(x, ctx) for x in ss])

    def switch(self, s, ctx, as_expr):
        """`switch` (JLS 14.11, 15.28): the first case whose label equals the selector (or
        `default`), then, for `case L:` cases, the cases after it until a `break`."""
        cases = []
        for c in s["cases"]:
            labels = []
            for l in c["labels"]:
                if l.get("op") == "enumlabel":
                    labels.append(f"Java.enumLabel {lq(l['name'])}")
                elif l.get("op") == "lit":
                    labels.append(self.lit(l))
                else:
                    raise Unsupported(f"case label {l.get('op')}")
            if c.get("body") is not None:
                if c.get("bodyIsExpr"):
                    body = (do([f"let v ← {self.expr(c['body'], ctx)}", "Java.jyield v"]) if as_expr else
                            do([f"let _ ← {self.expr(c['body'], ctx)}", "pure ()"]))
                else:
                    body = self.stmt(c["body"], ctx)
            else:
                body = self.block(c["stmts"], ctx)
            cases.append(f"([{', '.join(labels)}], {'true' if c['default'] else 'false'}, "
                         f"{'true' if c['arrow'] else 'false'},\n{indent(body, 2)})")
        sel = self.expr(s["selector"], ctx)
        fn = "Java.jswitchExpr" if as_expr else "Java.jswitch"
        return do([f"let sel ← {sel}", f"{fn} sel [\n" + ",\n".join(indent(x, 2) for x in cases) + "]"])

    # ------------------------------------------------------------------ methods and classes

    def fn_text(self, mid, doc, static, binds, code, this_from="args"):
        lines = [f"/-- {doc} -/",
                 f"def m_{mid} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :="]
        if not static:
            lines.append("  let this := args.getD 0 Value.nil")
        lines.append(f"  Java.runBody [{', '.join(binds)}]")
        lines.append(indent(code, 4))
        return "\n".join(lines)

    def failing(self, mid, doc, err):
        self.unsupported.append(f"{doc}: {err}")
        return "\n".join([f"/-- {doc} (not translated: {str(err).replace('-/', '- /')}) -/",
                          f"def m_{mid} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=",
                          f"  .error (.unsupported {lq('java2lean: ' + str(err))})"])

    def method(self, c, m):
        mid = self.ids[(c["name"], m["sig"])]
        doc = f"`{c['name']}.{m['sig']}`"
        caps = self.captures.get(c["name"], [])
        captured = {cid: f"cap${cid}@{c['name']}" for cid in caps}
        ctx = Ctx(c["name"], m["static"], captured)
        try:
            body = list(m["body"])
            pre = []
            if m["ctor"]:
                first = body[0] if body else None
                explicit = (first is not None and first.get("op") == "expr"
                            and first["expr"].get("op") == "call" and first["expr"].get("ctorCall"))
                this_call = explicit and first["expr"].get("thisCtor")
                if explicit:
                    pre.append(self.stmt(first, ctx))
                    body = body[1:]
                if not this_call:
                    pre.append(self.inits(c, ctx))
            code = do(pre + [self.stmt(x, ctx) for x in body])
            binds = [f"(({p['id']} : Nat), args.getD {i + (0 if m['static'] else 1)} Value.nil)"
                     for i, p in enumerate(m["params"])]
            return mid, self.fn_text(mid, doc, m["static"], binds, code)
        except Unsupported as err:
            return mid, self.failing(mid, doc, err)

    def inits(self, c, ctx):
        out = []
        for x in c["inits"]:
            if x["op"] == "putfield":
                out.append(do([f"let v ← {self.expr(x['value'], ctx)}",
                               f"Java.setField this {lq(self.fkey(x['owner'], x['name']))} v"]))
            else:
                out.append(self.stmt(x, ctx))
        return do(out) if out else "pure ()"

    def enum_constants(self, c):
        return [f["name"] for f in c["fields"] if f["static"] and f.get("enumConstant")]

    def clinit(self, c):
        """A class's static initializer (JLS 12.4.2): its superclass's first, its statics at
        their defaults, then its static field initializers and blocks in order; an enum's
        constants made with their names and ordinals."""
        cid = self.alloc()
        doc = f"`{c['name']}`'s static initializer"
        ctx = Ctx(c["name"], True)
        try:
            out = []
            sup = c.get("super")
            if sup in self.classes and self.has_statics(sup):
                out.append(f"let _ ← Java.lift (statics call {lq(sup)})")
            for f in c["fields"]:
                if f["static"]:
                    out.append(f"Java.setField s {lq(self.fkey(c['name'], f['name']))} (Java.defaultOf {lq(f['type'])})")
            consts = self.enum_constants(c)
            for x in c["clinit"]:
                if x["op"] == "putfield":
                    if x["name"] in consts and x["value"].get("op") == "new":
                        v = self.new(x["value"], ctx, enum=(x["name"], consts.index(x["name"])))
                    else:
                        v = self.expr(x["value"], ctx)
                    out.append(do([f"let v ← {v}",
                                   f"Java.setField s {lq(self.fkey(x['owner'], x['name']))} v"]))
                else:
                    out.append(self.stmt(x, ctx))
            text = "\n".join([f"/-- {doc} -/",
                              f"def m_{cid} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=",
                              "  let s := args.getD 0 Value.nil",
                              "  Java.runBody []",
                              indent(do(out), 4)])
            return cid, text
        except Unsupported as err:
            return cid, self.failing(cid, doc, err)

    def enum_methods(self, c):
        """An enum's `values()` and `valueOf(String)` (JLS 8.9.3)."""
        n = c["name"]
        consts = self.enum_constants(c)
        reads = [f"let k{i} ← Java.getField s {lq(self.fkey(n, k))}" for i, k in enumerate(consts)]
        vid = self.ids[(n, "values()")]
        values = do([f"let s ← Java.lift (statics call {lq(n)})"] + reads +
                    [f"let a ← Java.arrayOf {lq(n)} [{', '.join(f'k{i}' for i in range(len(consts)))}]", "Java.jret a"])
        oid = self.ids[(n, "valueOf(java.lang.String)")]
        canon = n.replace("$", ".")
        checks = []
        for i, k in enumerate(consts):
            checks.append(f"if SEq.beq nm (Value.str {lq(k)}) then Java.jret k{i} else pure ()")
        value_of = do([f"let s ← Java.lift (statics call {lq(n)})"] + reads +
                      ["let nm ← Java.jget 0", "Java.nonNull nm"] + checks +
                      [f"let msg ← Jdk.concatJ call \"java.lang.String\" (Value.str {lq('No enum constant ' + canon + '.')}) \"java.lang.String\" nm",
                       "Java.jthrow (.thrown (exceptionV \"java.lang.IllegalArgumentException\" msg))"])
        return [(vid, self.fn_text(vid, f"`{n}.values()`", True, [], values)),
                (oid, self.fn_text(oid, f"`{n}.valueOf(String)`", True, ["((0 : Nat), args.getD 0 Value.nil)"], value_of))]

    def emit(self):
        out = ["import Clj", "", "set_option linter.unusedVariables false", "set_option maxRecDepth 20000",
               "set_option maxHeartbeats 0", "", f"namespace {self.ns}", "", "open Clj", ""]
        out.append("/-- Each translated class's direct supertypes. -/")
        out.append("def supersOf (c : String) : List String :=")
        out.append("  match c with")
        for n in sorted(self.classes):
            out.append(f"  | {lq(n)} => [{', '.join(lq(x) for x in self.supers(n))}]")
        out.append("  | _ => []")
        out.append("")
        out.append("""/-- A class and its supertypes, breadth first (its superclass before its interfaces). -/
def allSupers (c : String) : List String :=
  go 256 [c] []
where
  go : Nat → List String → List String → List String
    | 0, _, seen => seen
    | _, [], seen => seen
    | n + 1, x :: todo, seen =>
      if seen.contains x then go n todo seen else go n (todo ++ supersOf x) (seen ++ [x])
""")
        out.append("/-- `c` is `d` or below it: the translated classes, then the JDK's. -/")
        out.append("def isSub (c d : String) : Bool := Java.isSubWith supersOf c d")
        out.append("")
        texts = []
        clinits = {}
        for n in sorted(self.classes):
            c = self.classes[n]
            for m in c["methods"]:
                if m["body"] is not None:
                    texts.append(self.method(c, m))
            if self.has_statics(n):
                cid, text = self.clinit(c)
                clinits[n] = cid
                texts.append((cid, text))
            if c["kind"] == "enum":
                texts.extend(self.enum_methods(c))
        out.append("/-- The method a call of `sig` on an object of class `c` runs (JLS 15.12.4.4). -/")
        out.append("def vtable (c : String) (sig : String) : Option Nat :=")
        out.append("  match c with")
        for n in sorted(self.classes):
            entries = []
            for sig in self.sigs_of(n):
                r = self.resolve(n, sig)
                if r is not None:
                    entries.append((sig, self.ids[(r[0], r[1]["sig"])]))
            if entries:
                out.append(f"  | {lq(n)} =>")
                out.append("    match sig with")
                for sig, i in entries:
                    out.append(f"    | {lq(sig)} => some {i}")
                out.append("    | _ => none")
        out.append("  | _ => none")
        out.append("")
        out.append("/-- A class's static initializer. -/")
        out.append("def clinitOf (c : String) : Option Nat :=")
        out.append("  match c with")
        for n, cid in sorted(clinits.items()):
            out.append(f"  | {lq(n)} => some {cid}")
        out.append("  | _ => none")
        out.append("")
        out.append(f"""/-- A class's statics object, its initializer run the first time (JLS 12.4.2). -/
def statics (call : Value → List Value → M Value) (cls : String) : M Value := do
  match ← perform (.classStatics cls) with
  | .vec [s, .bool true] => do
    match clinitOf cls with
    | some i => let _ ← call (Value.closure i []) [s]
    | none => pure ()
    let _ ← perform (.classInitDone cls)
    pure s
  | .vec [s, _] => pure s
  | _ => .error (.unsupported "class statics")

/-- A virtual or interface call (JLS 15.12.4): the receiver's class's method, a lambda's
function or its interface's default method, else what the JDK provides. -/
def dispatch (call : Value → List Value → M Value) (args : List Value) : M Value :=
  match args with
  | recv :: .str owner :: .str sig :: rest =>
    match recv with
    | .nil => .error (.thrown (exceptionV "java.lang.NullPointerException" (.str s!"Cannot invoke {{owner}}.{{sig}} on null")))
    | _ =>
      match vtable (Java.classOf recv) sig with
      | some i => call (Value.closure i []) (recv :: rest)
      | none =>
        match Java.lambdaParts recv with
        | some (iface, sam, fn) =>
          match vtable iface sig with
          | some i => call (Value.closure i []) (recv :: rest)
          | none =>
            if Java.sameMethod sig sam then call fn rest
            else call (Value.closure {FOREIGN_ID} []) args
        -- a value no translated class made: the code this translation is linked with (Clojure's
        -- objects), else the JDK (`foreign`)
        | none => call (Value.closure {FOREIGN_ID} []) args
  | _ => .error (.unsupported "virtual call")

/-- A call on a value no translated class made, when nothing else is linked: the JDK's. -/
def foreign (call : Value → List Value → M Value) (args : List Value) : M Value :=
  match args with
  | recv :: .str owner :: .str sig :: rest => Jdk.invoke call recv owner sig rest
  | _ => .error (.unsupported "foreign call")
""")
        for (cls, sig), nid in sorted(self.news.items(), key=lambda x: x[1]):
            ps = [f"args.getD {i} Value.nil" for i in range(self.ctor_arity(cls, sig))]
            body = self.new_of(cls, sig, ps)
            all_text = "\n".join([
                f"/-- `new {cls}` with `{sig}`, as a function of its arguments -/",
                f"def m_{nid} (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=",
                "  let this := Value.nil",
                f"  Java.runExpr [] {body.replace(chr(10), chr(10) + '    ')}"])
            self.fns.append((nid, all_text))
        all_fns = texts + self.fns
        for i, text in sorted(all_fns):
            out.append(text)
            out.append("")
        ids = sorted(i for i, _ in all_fns)
        out.append("def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=")
        fns = ([(FOREIGN_ID, "foreign call args"), (98, "Jdk.applyFn call env args"), (VIRT_ID, "dispatch call args")] +
               [(i, f"m_{i} call env args") for i in ids])
        out.append("  " + tree(fns, "id", lambda it: f"if id == {it[0]} then some ({it[1]}) else none", "none"))
        out.append("")
        out.append("""def call (fuel : Nat) (f : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
    match f with
    | .closure id env =>
        -- (the runtime's own functions have ids below 98; testing that first keeps the kernel
        -- from unfolding `applyCore` on every call)
        if id < 97 then
          match Clj.applyCore (call n) id (env ++ args) with
          | some r => r
          | none => .error (.external s!"no runtime function with id {id}")
        else
          match applyGenerated (call n) id env args with
          | some r => r
          | none => .error (.external s!"no generated function with id {id}")
    | f => match Clj.applyValue f args with
        | some r => liftRun r
        | none => .error (.type "apply on a non-function")
""")
        out.append("/-- The translated methods by class and signature (static methods and constructors). -/")
        out.append("def methodId (cls sig : String) : Option Nat :=")
        out.append("  match cls, sig with")
        for (cls, sig), i in sorted(self.ids.items()):
            out.append(f"  | {lq(cls)}, {lq(sig)} => some {i}")
        for (cls, sig), i in sorted(self.news.items()):
            out.append(f"  | {lq(cls)}, {lq('<new>' + sig[len('<init>'):])} => some {i}")
        out.append("  | _, _ => none")
        out.append("")
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"

    def ctor_arity(self, cls, sig):
        for m in self.classes[cls]["methods"]:
            if m["ctor"] and m["sig"] == sig:
                return len(m["params"])
        return 0

    def link_table(self):
        """What a translation linked with this one needs (clj2lean's `--java`): each class's
        supertypes and static fields, and the ids of static methods and constructors."""
        classes = {}
        for n, c in self.classes.items():
            classes[n] = {"kind": c["kind"], "supers": self.supers(n),
                          "statics": [f["name"] for f in c["fields"] if f["static"]],
                          "statics_init": self.has_statics(n)}
        ids = {}
        for (cls, sig), i in self.ids.items():
            ids[f"{cls}|{sig}"] = i
        for (cls, sig), i in self.news.items():
            ids[f"{cls}|<new>{sig[len('<init>'):]}"] = i
        return {"module": self.ns, "classes": classes, "ids": ids}

    def emit_main(self, only=None):
        runs = [n for n in sorted(self.classes)
                if any(m["sig"] == "run()" and m["static"] for m in self.classes[n]["methods"])
                and (not only or n in only)]
        lines = [f"import {self.ns}", "", "open Clj", "",
                 "def classes : List String := [" + ", ".join(lq(n) for n in runs) + "]", "",
                 "/-- A result as Java's `String.valueOf` shows it. -/",
                 "def shown : Value → String",
                 "  | .str s => s",
                 "  | .long n => toString n",
                 "  | .bool b => if b then \"true\" else \"false\"",
                 "  | .nil => \"null\"",
                 "  | v => render v",
                 "",
                 "def main : IO Unit := do",
                 "  for c in classes do",
                 f"    match {self.ns}.methodId c \"run()\" with",
                 "    | some id =>",
                 f"      let call := {self.ns}.call 100000000",
                 "      match (Java.runSolo call ({ threads := [] } : W) (call (Value.closure id []) []) 100000000).2 with",
                 "      | .ok v => IO.println s!\"{c} => {shown v}\"",
                 "      | .error e =>",
                 "        match e.exception with",
                 "        | some (cls, v, true) =>",
                 "          IO.println s!\"{c} => THROWS {cls}\"",
                 "          IO.eprintln s!\"{c}: {repr v}\"",
                 "        | _ => IO.println s!\"{c} => ERROR {e.brief}\"",
                 "    | none => IO.println s!\"{c} => ERROR no run()\""]
        return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ir", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--name", required=True)
    ap.add_argument("--main", action="store_true")
    ap.add_argument("--runs", nargs="*", default=None, help="the classes whose run() the main runs")
    ap.add_argument("--id-base", type=int, default=100,
                    help="the first id (a translation linked with another takes ids apart from it)")
    ap.add_argument("--link-out", help="the table a linked translation reads (JSON)")
    args = ap.parse_args()
    with open(args.ir) as f:
        ir = json.load(f)
    g = JGen(ir, args.name, args.id_base)
    text = g.emit()
    with open(os.path.join(args.out, f"JGen{args.name}.lean"), "w") as f:
        f.write(text)
    if args.link_out:
        with open(args.link_out, "w") as f:
            json.dump(g.link_table(), f, indent=1, sort_keys=True)
    if args.main:
        with open(os.path.join(args.out, f"JMain{args.name}.lean"), "w") as f:
            f.write(g.emit_main(set(args.runs) if args.runs else None))
    print(f"java2lean: {len(g.classes)} classes, {len(g.ids)} methods, {len(g.fns)} lambdas and "
          f"method references; {len(g.unsupported)} not translated", file=sys.stderr)
    for u in g.unsupported:
        print(f"  not translated: {u}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
