#!/usr/bin/env python3
"""java2lean's multi-class back end, first used for the list collection chain.

    python3 gen_multi.py --ir Obj.json ASeq.json Cons.json PersistentList.json \
      --out ../clj2lean/lean --ns ListGen

The classes share one module: a registry of superclasses, field layout across inheritance,
constructors, static fields, and a `javaCallAt` dispatcher that falls back to the superclass.
The list slice is selected by SUITE below; unsupported constructs are refused, not guessed.
"""
import argparse
import json
import os
import sys

from gen import lq, mangle, default_value, indent, do_block, Unsupported, json_value

RESERVED = {"meta", "match", "with", "where", "fun", "let", "in", "do", "if", "then", "else",
            "have", "show", "by", "from", "at", "end", "section", "namespace", "open", "import",
            "deriving", "class", "structure", "def", "theorem", "axiom", "opaque", "partial"}


def safe(s):
    n = mangle(s)
    return n + "_" if n in RESERVED else n


SUITE = {
    "clojure.lang.Obj": {"<init>/0", "<init>/1", "meta/0"},
    "clojure.lang.ASeq": {"<init>/0", "<init>/1", "seq/0", "more/0", "empty/0", "cons/1"},
    "clojure.lang.Cons": {"<init>/2", "<init>/3", "first/0", "next/0", "more/0", "count/0", "withMeta/1"},
    "clojure.lang.PersistentList": {"<init>/1", "<init>/4", "first/0", "next/0", "peek/0",
                                    "pop/0", "count/0", "cons/1", "empty/0", "withMeta/1"},
    "clojure.lang.PersistentList.EmptyList": {"<init>/1", "first/0", "next/0", "more/0", "cons/1",
                                              "empty/0", "withMeta/1", "peek/0", "pop/0", "count/0", "seq/0"},
}

EMPTY_CLASS = "clojure.lang.PersistentList.EmptyList"


class ClassInfo:
    def __init__(self, raw, select):
        self.raw = raw
        self.name = raw["name"]
        self.simple = self.name.split(".")[-1]
        self.super = raw.get("super")
        self.fields = [f for f in raw["fields"] if "static" not in f["modifiers"]]
        self.static_fields = [f for f in raw["fields"] if "static" in f["modifiers"]]
        self.methods = []
        self.names = {}
        selected = []
        for m in raw["methods"]:
            sig = f"{m['name']}/{len(m['params'])}"
            if sig in select:
                selected.append(m)
        counts = {}
        for m in selected:
            b = f"{mangle(self.simple)}_{mangle(m['name'])}"
            counts[b] = counts.get(b, 0) + 1
        for m in selected:
            base = f"{mangle(self.simple)}_{mangle(m['name'])}"
            n = base + (f"_{len(m['params'])}" if counts[base] > 1 else "")
            self.names[(m["name"], len(m["params"]))] = n
            self.methods.append((n, m))


class Multi:
    def __init__(self, irs, ns):
        self.ns = ns
        self.classes = []
        self.by_name = {}
        for ir in irs:
            for raw in ir["classes"]:
                self.add(raw)
                for nested in raw.get("nested", []):
                    self.add(nested)
        for c in self.classes:
            select = SUITE.get(c["raw"]["name"])
            if select is None:
                continue
            c["info"] = ClassInfo(c["raw"], select)
            self.by_name[c["raw"]["name"]] = c
        self.info = [c["info"] for c in self.classes if "info" in c]
        self.externals = []

    def add(self, raw):
        if any(c["raw"]["name"] == raw["name"] for c in self.classes):
            return
        self.classes.append({"raw": raw})

    def class_info(self, name):
        for c in self.info:
            if c.name == name:
                return c
        return None

    def all_fields(self, ci, seen=None):
        seen = seen or set()
        if ci.name in seen:
            return []
        seen.add(ci.name)
        out = []
        if ci.super:
            sup = self.class_info(ci.super)
            if sup is not None:
                out.extend(self.all_fields(sup, seen))
        for f in ci.fields:
            if not any(x["name"] == f["name"] for x in out):
                out.append(f)
        return out

    def super_of(self, name):
        ci = self.class_info(name)
        return ci.super if ci else None

    def constructor(self, ci, arity):
        return ci.names.get(("<init>", arity))

    # ---------------------------------------------------------------- expressions

    def expr(self, e, env, ci):
        op = e.get("op")
        if op == "literal":
            t, v = e.get("type"), e.get("value")
            if v is None or v == "null":
                return "pure Value.nil"
            if "String" in t:
                return f"pure (Value.str {lq(v)})"
            if t == "boolean":
                return f"pure (Value.bool {str(v).lower()})"
            if t in ("double", "float"):
                return f"pure (Value.double {v})"
            if t == "char":
                return f"pure (Value.long {ord(str(v)[0])})"
            n = int(v)
            return f"pure (Value.long ({n}))" if n < 0 else f"pure (Value.long {n})"
        if op == "name":
            name = e["name"]
            if name == "this":
                return "pure this"
            if e.get("kind") in ("PARAMETER", "LOCAL_VARIABLE", "EXCEPTION_PARAMETER"):
                if name not in env:
                    raise Unsupported(f"unbound local {name}")
                return f"pure {env[name]}"
            if e.get("kind") in ("FIELD", "ENUM_CONSTANT"):
                if e.get("static"):
                    owner = e.get("owner") or ci.name
                    return self.static_field(owner, name)
                return f"Clj.jfield this {lq(name)}"
            raise Unsupported(f"name {name} ({e.get('kind')})")
        if op == "select":
            if e.get("kind") == "FIELD" and e.get("static"):
                owner = e.get("owner") or ""
                return self.static_field(owner, e["name"])
            base = self.expr(e["expr"], env, ci)
            if e.get("kind") == "FIELD":
                return do_block([f"let o ← ({base})", f"Clj.jfield o {lq(e['name'])}"])
            raise Unsupported(f"select {e.get('kind')}")
        if op == "call":
            return self.call(e, env, ci)
        if op == "new":
            return self.new_expr(e, env, ci)
        if op == "assign":
            return self.assign(e, env, ci)
        if op == "cast" or op == "paren":
            return self.expr(e["expr"], env, ci)
        if op == "binary":
            return self.binary(e, env, ci)
        if op == "unary":
            return self.unary(e, env, ci)
        if op == "instanceof":
            v = self.expr(e["expr"], env, ci)
            return do_block([f"let x ← ({v})", f"let b ← Clj.isInstance x {lq(e['of'])}",
                             "pure (Value.bool b)"])
        raise Unsupported(f"expression {op} at line {e.get('line')}")

    def static_field(self, owner, name):
        key = f"{owner}/{name}"
        if key == "clojure.lang.PersistentList/EMPTY":
            return f"pure {self.ns}.PersistentList_EMPTY"
        self.externals.append(f"static field {key}")
        return f'Clj.externalV "unmodeled static field: {key}"'

    def call(self, e, env, ci):
        kind, owner, name = e.get("kind"), e.get("owner"), e.get("name")
        args = e.get("args", [])
        if kind in ("virtual", "interface"):
            recv = e.get("recv")
            target = self.expr(recv, env, ci) if recv else "pure this"
            binds, names = self.bind_args(args, env, ci)
            return do_block([f"let r ← ({target})"] + binds
                            + [f"call r {lq(name)} [{', '.join(names)}]"])
        binds, names = self.bind_args(args, env, ci)
        if kind == "static":
            if owner == "clojure.lang.RT" and name == "count":
                return do_block(binds + [f"Clj.javaCountV {names[0]}"])
            self.externals.append(f"static {owner}/{name}")
            return do_block(binds + [f'Clj.externalV "unmodeled static: {owner}/{name}"'])
        if kind == "constructor":
            sup = self.class_info(owner)
            ctor = self.constructor(sup, len(args)) if sup else None
            if owner == "java.lang.Object" or ctor is None:
                return "pure this"
            return do_block(binds + [f"{ctor} call this [{', '.join(names)}]"])
        raise Unsupported(f"call kind {kind}")

    def new_expr(self, e, env, ci):
        cls = e["class"]
        target = self.class_info(cls)
        if target is None:
            self.externals.append(f"new {cls}")
            return f'Clj.externalV "unmodeled new: {cls}"'
        binds, names = self.bind_args(e.get("args", []), env, ci)
        return do_block(binds + [f"{target.simple}_new call [{', '.join(names)}]"])

    def assign(self, e, env, ci):
        lhs, rhs = e["lhs"], e["rhs"]
        if lhs.get("op") == "select" and lhs["expr"].get("op") == "name" and lhs["expr"].get("name") == "this":
            v = self.expr(rhs, env, ci)
            return do_block([f"let v ← ({v})", f"Clj.jset this {lq(lhs['name'])} v"])
        if lhs.get("op") == "name" and lhs.get("kind") == "FIELD":
            v = self.expr(rhs, env, ci)
            return do_block([f"let v ← ({v})", f"Clj.jset this {lq(lhs['name'])} v"])
        raise Unsupported(f"assignment to {lhs.get('op')}")

    def binary(self, e, env, ci):
        op, t = e.get("operator"), e.get("type")
        left, right = e["left"], e["right"]
        if op in ("CONDITIONAL_AND", "CONDITIONAL_OR"):
            a = self.expr(left, env, ci)
            b = self.expr(right, env, ci)
            if op == "CONDITIONAL_AND":
                return (f"(do\n  let x ← ({a})\n  let p ← Clj.asBool x\n  if p then\n"
                        f"    (do\n      let y ← ({b})\n      let q ← Clj.asBool y\n      pure (Value.bool q))\n"
                        f"  else pure (Value.bool false))")
            return (f"(do\n  let x ← ({a})\n  let p ← Clj.asBool x\n  if p then\n"
                    f"    pure (Value.bool true)\n  else\n"
                    f"    (do\n      let y ← ({b})\n      let q ← Clj.asBool y\n      pure (Value.bool q)))")
        binds, names = self.bind_args([left, right], env, ci)
        a, b = names
        if op in ("EQUAL_TO", "NOT_EQUAL_TO"):
            eq = f"Clj.identicalV {a} {b}"
            if op == "NOT_EQUAL_TO":
                eq = f"(!{eq})"
            return do_block(binds + [f"pure (Value.bool ({eq}))"])
        if op in ("LESS_THAN", "GREATER_THAN", "LESS_THAN_EQUAL", "GREATER_THAN_EQUAL") and t in ("int", "long"):
            fn = {"LESS_THAN": "Clj.lt", "GREATER_THAN": "Clj.gt",
                  "LESS_THAN_EQUAL": "Clj.lte", "GREATER_THAN_EQUAL": "Clj.gte"}[op]
            return do_block(binds + [f"{fn} {a} {b}"])
        if op in ("XOR", "PLUS", "MINUS", "MULTIPLY", "LEFT_SHIFT", "RIGHT_SHIFT") and t == "int":
            fn = {"XOR": "Clj.intXor", "PLUS": "Clj.intAdd", "MINUS": "Clj.intSub",
                  "MULTIPLY": "Clj.intMul", "LEFT_SHIFT": "Clj.intShl",
                  "RIGHT_SHIFT": "Clj.intShr"}[op]
            return do_block(binds + [f"{fn} {a} {b}"])
        raise Unsupported(f"binary {op} ({t})")

    def unary(self, e, env, ci):
        op, t = e.get("operator"), e.get("type")
        v = self.expr(e["expr"], env, ci)
        if op in ("NOT", "LOGICAL_COMPLEMENT"):
            return do_block([f"let x ← ({v})", "let b ← Clj.asBool x", "pure (Value.bool (!b))"])
        if op == "UNARY_PLUS":
            return v
        if op == "UNARY_MINUS" and t in ("int", "long"):
            return do_block([f"let x ← ({v})", "let n ← Clj.asLong x",
                             "pure (Value.long " + ("(Clj.i32 (-n))" if t == "int" else "(-n)") + ")"])
        raise Unsupported(f"unary {op}")

    def bind_args(self, args, env, ci):
        binds, names = [], []
        for i, a in enumerate(args):
            n = f"a{i}"
            binds.append(f"let {n} ← ({self.expr(a, env, ci)})")
            names.append(n)
        return binds, names

    # ---------------------------------------------------------------- statements

    def seq(self, stmts, env, ci, ctor, fallthrough):
        if not stmts:
            return fallthrough
        s, rest = stmts[0], stmts[1:]
        op = s.get("op")
        if op == "block":
            return self.seq(s.get("stmts", []) + rest, env, ci, ctor, fallthrough)
        if op == "var":
            name = safe(s["name"])
            inner = dict(env)
            inner[s["name"]] = name
            init = (f"let {name} := {default_value(s['type'])}" if s.get("init") is None
                    else f"let {name} ← ({self.expr(s['init'], env, ci)})")
            return do_block([init, self.seq(rest, inner, ci, ctor, fallthrough)])
        if op == "expr":
            inner = s.get("expr", {})
            if inner.get("op") in ("assign", "assign-op"):
                lhs = inner.get("lhs", {})
                if lhs.get("op") == "name" and lhs.get("name") in env:
                    name = env[lhs["name"]]
                    if inner.get("op") == "assign":
                        stmt = f"let {name} ← ({self.expr(inner['rhs'], env, ci)})"
                    else:
                        fn = {"XOR_ASSIGNMENT": "Clj.intXor", "PLUS_ASSIGNMENT": "Clj.intAdd",
                              "MINUS_ASSIGNMENT": "Clj.intSub", "MULTIPLY_ASSIGNMENT": "Clj.intMul"}.get(inner.get("operator"))
                        if fn is None:
                            raise Unsupported(f"compound assignment {inner.get('operator')}")
                        rh = self.expr(inner["rhs"], env, ci)
                        stmt = do_block([f"let v ← ({rh})", f"let {name} ← ({fn} {name} v)"])
                elif (lhs.get("op") == "select" and lhs.get("expr", {}).get("name") == "this") or \
                     (lhs.get("op") == "name" and lhs.get("kind") == "FIELD"):
                    stmt = f"let this ← ({self.assign(inner, env, ci)})"
                else:
                    stmt = f"let _ ← ({self.expr(inner, env, ci)})"
            else:
                stmt = f"let _ ← ({self.expr(inner, env, ci)})"
            return do_block([stmt, self.seq(rest, env, ci, ctor, fallthrough)])
        if op == "return":
            if s.get("expr") is None:
                return "pure this" if ctor else "pure Value.nil"
            return self.expr(s["expr"], env, ci)
        if op == "if":
            cond = self.expr(s["cond"], env, ci)
            tail = self.seq(rest, env, ci, ctor, fallthrough)

            def branch(x):
                if not x:
                    return []
                return x.get("stmts", []) if x.get("op") == "block" else [x]

            then = self.seq(branch(s["then"]), env, ci, ctor, tail)
            els = self.seq(branch(s.get("else")), env, ci, ctor, tail)
            return do_block([f"let c ← ({cond})", "let b ← Clj.asBool c",
                             f"if b then\n{indent(then, 2)}\nelse\n{indent(els, 2)}"])
        if op == "throw":
            return f'Clj.externalV "Java throw at line {s.get("line")}"'
        if op == "empty":
            return self.seq(rest, env, ci, ctor, fallthrough)
        raise Unsupported(f"statement {op} at line {s.get('line')}")

    # ---------------------------------------------------------------- methods

    def method_text(self, n, m, ci):
        is_static = "static" in m["modifiers"]
        is_ctor = m.get("constructor", False)
        sig = f"def {n} (call : Value → String → List Value → Run Value)"
        if not is_static:
            sig += " (this : Value)"
        sig += " (args : List Value) : Run Value := do"
        lines = [sig, f"  if args.length != {len(m['params'])} then",
                 f'    .error (.arity {lq(ci.name + "/" + m["name"])} args.length)', "  else"]
        env = {}
        for i, p in enumerate(m["params"]):
            nm = safe(p["name"])
            lines.append(f"    let {nm} := args.getD {i} Value.nil")
            env[p["name"]] = nm
        fall = "pure this" if is_ctor else "pure Value.nil"
        body = self.seq(m["body"].get("stmts", []), env, ci, is_ctor, fall) if m.get("body") else fall
        lines.extend(indent(body, 4).splitlines())
        return "\n".join(lines) + "\n"

    def emit(self):
        lines = ["import Clj", "", "set_option linter.unusedVariables false", "",
                 f"namespace {self.ns}", "", "open Clj", ""]
        # Static EMPTY first (used by the method bodies).
        empty_ci = self.class_info(EMPTY_CLASS)
        if empty_ci is not None:
            fields = ", ".join(f"({lq(f['name'])}, {default_value(f['type'])})"
                               for f in self.all_fields(empty_ci))
            lines.append(f"def PersistentList_EMPTY : Value := Value.jobj {lq(EMPTY_CLASS)} [{fields}]")
            lines.append("")
        # Constructors and `<Class>_new` for every translated class.
        for ci in self.info:
            for n, m in ci.methods:
                if m.get("constructor"):
                    lines.append(self.method_text(n, m, ci))
            fields = ", ".join(f"({lq(f['name'])}, {default_value(f['type'])})" for f in self.all_fields(ci))
            lines.append(f"def {ci.simple}_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do")
            lines.append(f"  let this := Value.jobj {lq(ci.name)} [{fields}]")
            lines.append("  match args.length with")
            ctors = [(n, m) for n, m in ci.methods if m.get("constructor")]
            for n, m in ctors:
                lines.append(f"  | {len(m['params'])} => {n} call this args")
            lines.append("  | _ => pure this")
            lines.append("")
        # Other methods.
        for ci in self.info:
            for n, m in ci.methods:
                if not m.get("constructor"):
                    lines.append(self.method_text(n, m, ci))
        # Static field access.
        lines.append("def staticField (key : String) : Option Value :=")
        lines.append("  match key with")
        if empty_ci is not None:
            lines.append('  | "clojure.lang.PersistentList/EMPTY" => some PersistentList_EMPTY')
        lines.append("  | _ => none")
        lines.append("")
        # Superclass table.
        lines.append("def superOf : String → Option String")
        for ci in self.info:
            if ci.super and self.class_info(ci.super) is not None:
                lines.append(f"  | {lq(ci.name)} => some {lq(ci.super)}")
        lines.append("  | _ => none")
        lines.append("")
        # Dispatch by class, falling back to the superclass.
        lines.append("partial def javaCallAt (call : Value → String → List Value → Run Value)")
        lines.append("    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=")
        lines.append("  match cls, name with")
        for ci in self.info:
            for n, m in ci.methods:
                if m.get("constructor") or "static" in m["modifiers"]:
                    continue
                lines.append(f"  | {lq(ci.name)}, {lq(m['name'])} => some ({n} call recv args)")
        lines.append("  | _, _ =>")
        lines.append("      match superOf cls with")
        lines.append("      | some s => javaCallAt call s recv name args")
        lines.append("      | none => none")
        lines.append("")
        lines.append("def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : Run Value :=")
        lines.append("  match fuel with")
        lines.append("  | 0 => .error .fuel")
        lines.append("  | n + 1 =>")
        lines.append("      let call := javaCall n")
        lines.append("      match recv with")
        lines.append("      | .jobj cls _ =>")
        lines.append("          match javaCallAt call cls recv name args with")
        lines.append("          | some r => r")
        lines.append('          | none => .error (.external s!"unmodeled Java method {cls}/{name}")')
        lines.append('      | _ => .error (.type "Java call on a non-object")')
        lines.append("")
        lines.append(f"end {self.ns}")
        return "\n".join(lines) + "\n"

    def main(self):
        ns = self.ns
        lines = [f"import {ns}", "import Clj.Render", "", "open Clj", "",
                 "def run1 (r : Run Value) : String := match r with",
                 '  | .ok v => render v', '  | .error e => "ERR " ++ (repr e).pretty', "",
                 "def bindV (r : Run Value) (f : Value → Run Value) : Run Value := match r with",
                 "  | .ok v => f v", "  | .error e => .error e", "",
                 "def row (label : String) (r : Run Value) : IO Unit :=",
                 '  IO.println (label ++ " => " ++ run1 r)', "",
                 "def main : IO Unit := do",
                 f"  let call := {ns}.javaCall 100",
                 f"  let empty := {ns}.PersistentList_EMPTY",
                 '  let l1 := call empty "cons" [Value.long 1]',
                 '  let l2 := bindV l1 (fun v => call v "cons" [Value.long 2])',
                 '  let l3 := bindV l2 (fun v => call v "cons" [Value.long 3])',
                 '  row "empty-count" (call empty "count" [])',
                 '  row "empty-cons-first" (bindV (call empty "cons" [Value.long 9]) (fun v => call v "first" []))',
                 '  row "list-first" (bindV l3 (fun v => call v "first" []))',
                 '  row "list-count" (bindV l3 (fun v => call v "count" []))',
                 '  row "list-next-first" (bindV l3 (fun v => bindV (call v "next" []) (fun n => call n "first" [])))',
                 '  row "list-more-first" (bindV l3 (fun v => bindV (call v "more" []) (fun n => call n "first" [])))',
                 '  row "list-peek" (bindV l3 (fun v => call v "peek" []))',
                 '  row "list-pop-first" (bindV l3 (fun v => bindV (call v "pop" []) (fun n => call n "first" [])))',
                 '  row "list-empty-count" (bindV l3 (fun v => bindV (call v "empty" []) (fun n => call n "count" [])))',
                 f'  let c1 := bindV l3 (fun l => {ns}.Cons_new call [Value.long 7, l])',
                 '  row "cons-first" (bindV c1 (fun v => call v "first" []))',
                 '  row "cons-count" (bindV c1 (fun v => call v "count" []))',
                 '  row "cons-next-first" (bindV c1 (fun v => bindV (call v "next" []) (fun n => call n "first" [])))']
        return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ir", nargs="+", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--ns", default="ListGen")
    ap.add_argument("--main", default="MainList")
    args = ap.parse_args()
    irs = []
    for p in args.ir:
        with open(p) as f:
            irs.append(json.load(f))
    m = Multi(irs, args.ns)
    try:
        gen = m.emit()
        main_lean = m.main()
        os.makedirs(args.out, exist_ok=True)
        with open(os.path.join(args.out, f"{args.ns}.lean"), "w") as f:
            f.write(gen)
        with open(os.path.join(args.out, f"{args.main}.lean"), "w") as f:
            f.write(main_lean)
    except Unsupported as e:
        print(f"java2lean: unsupported: {e}", file=sys.stderr)
        return 1
    print(f"java2lean: translated {len(m.info)} classes, {sum(len(c.methods) for c in m.info)} methods")
    return 0


if __name__ == "__main__":
    sys.exit(main())
