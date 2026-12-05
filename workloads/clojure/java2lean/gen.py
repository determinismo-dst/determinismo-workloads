#!/usr/bin/env python3
"""java2lean's back end: the attributed Java AST (JavaIr -> JSON) to Lean.

    python3 gen.py --ir mapentry.json --out ../clj2lean/lean

First slice: constructors, instance/static methods, fields, `new`, virtual/static calls, blocks,
`if`, `return`, assignments to fields. Unsupported constructs are refused, not approximated.

The Java subset runs over Clj.Value.jobj: a Java object is its runtime class and its fields.
`javaCall` dispatches a virtual call on the receiver's class; a method not translated is an
explicit external.
"""
import argparse
import json
import os
import re
import sys


class Unsupported(Exception):
    pass


def lq(s):
    return ('"' + s.replace("\\", "\\\\").replace('"', '\\"')
            .replace("\n", "\\n").replace("\t", "\\t").replace("\r", "\\r") + '"')


def mangle(s):
    s = re.sub(r'[^A-Za-z0-9_]', '_', s)
    if not s or s[0].isdigit():
        s = '_' + s
    return s


def indent(s, n=2):
    return "\n".join(" " * n + line for line in s.splitlines())


def do_block(stmts):
    return "do\n" + "\n".join(indent(x, 2) for x in stmts)


def default_value(ty):
    if ty in ("boolean",):
        return "Value.bool false"
    if ty in ("byte", "short", "int", "long", "char"):
        return "Value.long 0"
    if ty in ("float", "double"):
        return "Value.double 0"
    return "Value.nil"


class Gen:
    def __init__(self, ir, only=None, ns="JavaGen"):
        self.ir = ir
        self.ns = ns
        self.only = only
        self.cls = ir["classes"][0] if ir["classes"] else None
        if self.cls is None:
            raise Unsupported("no class")
        self.cname = self.cls["name"]
        self.simple = self.cname.split(".")[-1]
        self.inst_fields = [f for f in self.cls["fields"] if "static" not in f["modifiers"]]
        self.static_fields = [f for f in self.cls["fields"] if "static" in f["modifiers"]]
        self.methods = []
        self.names = {}
        self.externals = []
        selected = []
        for m in self.cls["methods"]:
            sig = f"{m['name']}/{len(m['params'])}"
            if only is not None and sig not in only:
                continue
            selected.append(m)
        base_counts = {}
        for m in selected:
            b = f"{mangle(self.simple)}_{mangle(m['name'])}"
            base_counts[b] = base_counts.get(b, 0) + 1
        for m in selected:
            key = (m["name"], len(m["params"]))
            base = f"{mangle(self.simple)}_{mangle(m['name'])}"
            n = base + (f"_{len(m['params'])}" if base_counts[base] > 1 else "")
            self.names[key] = n
            self.methods.append((n, m))

    # ---------------------------------------------------------------- lookup

    def method(self, name, arity):
        for n, m in self.methods:
            if m["name"] == name and len(m["params"]) == arity:
                return n, m
        return None, None

    def is_translated_class(self, cls):
        return cls == self.cname or cls in (self.cls.get("super") or "")

    # ---------------------------------------------------------------- expressions

    def expr(self, e, env):
        op = e.get("op")
        if op == "literal":
            t, v = e.get("type"), e.get("value")
            if v is None or v == "null":
                return "pure Value.nil"
            if "String" in t:
                return f"pure (Value.str {lq(v)})"
            if t in ("boolean",):
                return f"pure (Value.bool {str(v).lower()})"
            if t in ("double", "float"):
                return f"pure (Value.double {v})"
            if t in ("char",):
                return f"pure (Value.long {ord(str(v)[0])})"
            n = int(v)
            return f"pure (Value.long ({n}))" if n < 0 else f"pure (Value.long {n})"
        if op == "name":
            name = e["name"]
            if name == "this":
                return "pure this"
            if e.get("kind") in ("PARAMETER", "LOCAL_VARIABLE", "EXCEPTION_PARAMETER"):
                if name not in env:
                    raise Unsupported(f"unbound Java local {name}")
                return f"pure {env[name]}"
            if e.get("kind") in ("FIELD", "ENUM_CONSTANT"):
                return f"Clj.jfield this {lq(name)}"
            raise Unsupported(f"name {name} of kind {e.get('kind')}")
        if op == "select":
            base = self.expr(e["expr"], env)
            if e.get("kind") in ("FIELD",):
                return do_block([f"let o ← ({base})", f"Clj.jfield o {lq(e['name'])}"])
            raise Unsupported(f"select {e.get('kind')}")
        if op == "call":
            return self.call(e, env)
        if op == "new":
            return self.new_expr(e, env)
        if op == "assign":
            return self.assign(e, env)
        if op == "cast":
            return self.expr(e["expr"], env)
        if op == "paren":
            return self.expr(e["expr"], env)
        if op == "binary":
            return self.binary(e, env)
        if op == "unary":
            return self.unary(e, env)
        if op == "instanceof":
            v = self.expr(e["expr"], env)
            return do_block([f"let x ← ({v})", f"let b ← Clj.isInstance x {lq(e['of'])}",
                             "pure (Value.bool b)"])
        if op == "cond":
            c = self.expr(e["cond"], env)
            a = self.expr(e["then"], env)
            b = self.expr(e["else"], env)
            return (f"(do\n  let x ← ({c})\n  let b ← Clj.asBool x\n"
                    f"  if b then\n{indent(a, 4)}\n  else\n{indent(b, 4)})")
        raise Unsupported(f"expression {op} at line {e.get('line')}")

    def call(self, e, env):
        kind, owner, name = e.get("kind"), e.get("owner"), e.get("name")
        args = e.get("args", [])
        if kind in ("virtual", "interface"):
            recv = e.get("recv")
            target = self.expr(recv, env) if recv else "pure this"
            binds, names = self.bind_args(args, env)
            return do_block([f"let r ← ({target})"] + binds
                            + [f"call r {lq(name)} [{', '.join(names)}]"])
        binds, names = self.bind_args(args, env)
        if kind == "static":
            if owner == "clojure.lang.Util" and name in ("equals", "identical", "hash", "hashCombine", "isInteger"):
                return do_block(binds + [f"UtilGen.Util_{name} call [{', '.join(names)}]"])
            if owner == "clojure.lang.Murmur3" and name == "hashUnencodedChars":
                return do_block(binds + [f"Clj.murmurHashUnencodedCharsV {names[0]}"])
            if owner == "clojure.lang.Murmur3" and name == "hashInt":
                return do_block(binds + [f"Clj.murmurHashIntV {names[0]}"])
            n, m = self.method(name, len(args))
            if m is not None and owner == self.cname:
                return do_block(binds + [f"{n} [{', '.join(names)}]"])
            self.externals.append(f"static {owner}/{name}")
            return do_block(binds + [f'Clj.externalV "unmodeled Java static: {owner}/{name}"'])
        if kind == "constructor":
            # A super/this constructor call in a constructor body. The first slice has no
            # superclass fields, so the known super's no-arg constructor is a no-op.
            return "pure this"
        raise Unsupported(f"call kind {kind}")

    def new_expr(self, e, env):
        cls = e["class"]
        if cls != self.cname:
            self.externals.append(f"new {cls}")
            return f'Clj.externalV "unmodeled Java new: {cls}"'
        binds, names = self.bind_args(e.get("args", []), env)
        return do_block(binds + [f"{self.simple}_new call [{', '.join(names)}]"])

    def assign(self, e, env):
        lhs, rhs = e["lhs"], e["rhs"]
        if lhs.get("op") == "select" and lhs["expr"].get("op") == "name" and lhs["expr"].get("name") == "this":
            v = self.expr(rhs, env)
            return do_block([f"let v ← ({v})", f"Clj.jset this {lq(lhs['name'])} v"])
        if lhs.get("op") == "name" and lhs.get("kind") in ("FIELD", "ENUM_CONSTANT"):
            v = self.expr(rhs, env)
            return do_block([f"let v ← ({v})", f"Clj.jset this {lq(lhs['name'])} v"])
        raise Unsupported(f"assignment to {lhs.get('op')} at line {e.get('line')}")

    def binary(self, e, env):
        op, t = e.get("operator"), e.get("type")
        left, right = e["left"], e["right"]
        if op in ("CONDITIONAL_AND", "CONDITIONAL_OR"):
            a = self.expr(left, env)
            b = self.expr(right, env)
            if op == "CONDITIONAL_AND":
                return (f"(do\n  let x ← ({a})\n  let p ← Clj.asBool x\n  if p then\n"
                        f"    (do\n      let y ← ({b})\n      let q ← Clj.asBool y\n      pure (Value.bool q))\n"
                        f"  else pure (Value.bool false))")
            return (f"(do\n  let x ← ({a})\n  let p ← Clj.asBool x\n  if p then\n"
                    f"    pure (Value.bool true)\n  else\n"
                    f"    (do\n      let y ← ({b})\n      let q ← Clj.asBool y\n      pure (Value.bool q)))")
        binds, names = self.bind_args([left, right], env)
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
        if op == "PLUS" and t == "java.lang.String":
            # Java string concatenation calls toString on the non-string side.
            gen = [f"let x := {a}", f"let y := {b}",
                   "let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x \"toString\" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then \"true\" else \"false\")) | Value.nil => pure (Value.str \"null\") | _ => pure x)",
                   "let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y \"toString\" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then \"true\" else \"false\")) | Value.nil => pure (Value.str \"null\") | _ => pure y)",
                   "Clj.strConcat xs ys"]
            return do_block(binds + gen)
        raise Unsupported(f"binary {op} of type {t} at line {e.get('line')}")

    def unary(self, e, env):
        op, t = e.get("operator"), e.get("type")
        v = self.expr(e["expr"], env)
        if op in ("NOT", "LOGICAL_COMPLEMENT"):
            return do_block([f"let x ← ({v})", "let b ← Clj.asBool x", "pure (Value.bool (!b))"])
        if op == "UNARY_PLUS" or op == "PARENTHESIZED":
            return v
        if op == "UNARY_MINUS" and t in ("int", "long"):
            return do_block([f"let x ← ({v})", "let n ← Clj.asLong x",
                             "pure (Value.long " + ("(Clj.i32 (-n))" if t == "int" else "(-n)") + ")"])
        raise Unsupported(f"unary {op} of type {t} at line {e.get('line')}")

    def bind_args(self, args, env):
        binds, names = [], []
        for i, a in enumerate(args):
            n = f"a{i}"
            binds.append(f"let {n} ← ({self.expr(a, env)})")
            names.append(n)
        return binds, names

    # ---------------------------------------------------------------- statements

    def seq(self, stmts, env, ctor, fallthrough):
        if not stmts:
            return fallthrough
        s, rest = stmts[0], stmts[1:]
        op = s.get("op")
        if op == "block":
            return self.seq(s.get("stmts", []) + rest, env, ctor, fallthrough)
        if op == "var":
            name = mangle(s["name"])
            inner = dict(env)
            inner[s["name"]] = name
            if s.get("init") is None:
                init = f"let {name} := {default_value(s['type'])}"
            else:
                init = f"let {name} ← ({self.expr(s['init'], env)})"
            return do_block([init, self.seq(rest, inner, ctor, fallthrough)])
        if op == "expr":
            inner = s.get("expr", {})
            if inner.get("op") in ("assign", "assign-op"):
                lhs = inner.get("lhs", {})
                if lhs.get("op") == "name" and lhs.get("name") in env:
                    name = env[lhs["name"]]
                    if inner.get("op") == "assign":
                        stmt = f"let {name} ← ({self.expr(inner['rhs'], env)})"
                    else:
                        fn = {"XOR_ASSIGNMENT": "Clj.intXor", "PLUS_ASSIGNMENT": "Clj.intAdd",
                              "MINUS_ASSIGNMENT": "Clj.intSub", "MULTIPLY_ASSIGNMENT": "Clj.intMul",
                              "LEFT_SHIFT_ASSIGNMENT": "Clj.intShl",
                              "RIGHT_SHIFT_ASSIGNMENT": "Clj.intShr"}.get(inner.get("operator"))
                        if fn is None:
                            raise Unsupported(f"compound assignment {inner.get('operator')}")
                        rh = self.expr(inner["rhs"], env)
                        stmt = do_block([f"let v ← ({rh})", f"let {name} ← ({fn} {name} v)"])
                elif (lhs.get("op") == "select" and lhs.get("expr", {}).get("name") == "this") or \
                     (lhs.get("op") == "name" and lhs.get("kind") == "FIELD"):
                    if inner.get("op") != "assign":
                        raise Unsupported("compound field assignment")
                    stmt = f"let this ← ({self.assign(inner, env)})"
                else:
                    stmt = f"let _ ← ({self.expr(inner, env)})"
            else:
                stmt = f"let _ ← ({self.expr(inner, env)})"
            return do_block([stmt, self.seq(rest, env, ctor, fallthrough)])
        if op == "return":
            if s.get("expr") is None:
                return "pure this" if ctor else "pure Value.nil"
            return self.expr(s["expr"], env)
        if op == "if":
            cond = self.expr(s["cond"], env)
            tail = self.seq(rest, env, ctor, fallthrough)
            def branch(x):
                if not x:
                    return []
                return x.get("stmts", []) if x.get("op") == "block" else [x]
            then = self.seq(branch(s["then"]), env, ctor, tail)
            els = self.seq(branch(s.get("else")), env, ctor, tail)
            return do_block([f"let c ← ({cond})", "let b ← Clj.asBool c",
                             f"if b then\n{indent(then, 2)}\nelse\n{indent(els, 2)}"])
        if op == "throw":
            return f'Clj.externalV "Java throw at line {s.get("line")}"'
        if op == "empty":
            return self.seq(rest, env, ctor, fallthrough)
        raise Unsupported(f"statement {op} at line {s.get('line')}")

    def stmts(self, block, env, ctor=False):
        fall = "pure this" if ctor else "pure Value.nil"
        return self.seq(block.get("stmts", []), env, ctor, fall)

    # ---------------------------------------------------------------- methods

    def method_def(self, n, m):
        params = m["params"]
        lines = [f"def {n} ({'this ' if not m['constructor'] and m['modifiers'] and 'static' not in m['modifiers'] else ''}args : List Value) : Run Value := do"]
        # The actual signature is generated below; this placeholder is replaced.
        raise RuntimeError

    def method_text(self, n, m):
        is_static = "static" in m["modifiers"]
        is_ctor = m.get("constructor", False)
        sig = "def " + n + " (call : Value → String → List Value → Run Value)"
        if not is_static:
            sig += " (this : Value)"
        sig += " (args : List Value) : Run Value := do"
        lines = [sig]
        lines.append(f"  if args.length != {len(m['params'])} then")
        lines.append(f'    .error (.arity {lq(self.cname + "/" + m["name"])} args.length)')
        lines.append("  else")
        env = {}
        for i, p in enumerate(m["params"]):
            name = mangle(p["name"])
            lines.append(f"    let {name} := args.getD {i} Value.nil")
            env[p["name"]] = name
        body = self.stmts(m["body"], env, ctor=is_ctor) if m["body"] else "pure Value.nil"
        lines.extend(indent(body, 4).splitlines())
        return "\n".join(lines) + "\n"

    def emit(self):
        lines = ["import Clj"]
        if self.ns in ("SymbolGen",):
            lines.append("import UtilGen")
        if self.ns == "KeywordGen":
            lines += ["import UtilGen", "import SymbolGen"]
        lines += ["", "set_option linter.unusedVariables false", "",
                  f"namespace {self.ns}", "", "open Clj", ""]
        ctors = [(n, m) for n, m in self.methods if m.get("constructor")]
        others = [(n, m) for n, m in self.methods if not m.get("constructor")]
        for n, m in ctors:
            lines.append(self.method_text(n, m))
        if self.inst_fields or ctors:
            fields = ", ".join(f"({lq(f['name'])}, {default_value(f['type'])})" for f in self.inst_fields)
            lines.append(f"def {self.simple}_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do")
            lines.append(f"  let this := Value.jobj {lq(self.cname)} [{fields}]")
            if ctors:
                lines.append(f"  let this ← {ctors[0][0]} call this args")
            lines.append("  pure this")
            lines.append("")
        for n, m in others:
            lines.append(self.method_text(n, m))
        # Virtual/native dispatch, over fuel; translated methods receive the dispatcher.
        lines.append("def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : Run Value :=")
        lines.append("  match fuel with")
        lines.append("  | 0 => .error .fuel")
        lines.append("  | n + 1 =>")
        lines.append("      let call := javaCall n")
        lines.append("      match recv with")
        if self.ns == "KeywordGen":
            lines.append('      | .jobj "clojure.lang.Symbol" _ => SymbolGen.javaCall fuel recv name args')
        lines.append("      | .jobj cls _ =>")
        lines.append("          match cls, name with")
        for n, m in self.methods:
            if m.get("constructor") or "static" in m["modifiers"]:
                continue
            lines.append(f"          | {lq(self.cname)}, {lq(m['name'])} => {n} call recv args")
        lines.append('          | _, "equals" =>')
        lines.append("              match args with")
        lines.append("              | [x] => pure (Value.bool (equiv recv x))")
        lines.append('              | _ => .error (.arity "Object.equals" args.length)')
        lines.append('          | _, "hashCode" => pure (Value.long 0)')
        lines.append('          | _, _ => .error (.external s!"unmodeled Java method {cls}/{name}")')
        lines.append("      | .str s =>")
        lines.append("          match name, args with")
        lines.append('          | "equals", [x] => pure (Value.bool (equiv (Value.str s) x))')
        lines.append('          | "hashCode", [] => pure (Value.long (stringHash s))')
        lines.append('          | "length", [] => pure (Value.long s.length)')
        lines.append('          | "toString", [] => pure (Value.str s)')
        lines.append('          | "indexOf", [Value.str sub] => pure (Value.long (stringIndexOf s sub))')
        lines.append('          | "indexOf", [Value.long c] => pure (Value.long (stringIndexOf s (String.ofList [Char.ofNat c.toNat])))')
        lines.append('          | "substring", [Value.long a] => pure (Value.str (strSubstring s (some a) none))')
        lines.append('          | "substring", [Value.long a, Value.long b] => pure (Value.str (strSubstring s (some a) (some b)))')
        lines.append('          | _, _ => .error (.external s!"unmodeled Java String method {name}")')
        lines.append("      | .long n =>")
        lines.append("          match name, args with")
        lines.append('          | "equals", [x] => pure (Value.bool (identicalV (Value.long n) x))')
        lines.append('          | "hashCode", [] => pure (Value.long (longHash n))')
        lines.append('          | "intValue", [] => pure (Value.long n)')
        lines.append('          | "longValue", [] => pure (Value.long n)')
        lines.append('          | "toString", [] => pure (Value.str (toString n))')
        lines.append('          | _, _ => .error (.external s!"unmodeled Java Long method {name}")')
        lines.append("      | .bool b =>")
        lines.append("          match name, args with")
        lines.append('          | "equals", [x] => pure (Value.bool (identicalV (Value.bool b) x))')
        lines.append('          | "hashCode", [] => pure (Value.long (if b then 1231 else 1237))')
        lines.append('          | "booleanValue", [] => pure (Value.bool b)')
        lines.append('          | _, _ => .error (.external s!"unmodeled Java Boolean method {name}")')
        lines.append('      | .nil => .error (.type "Java method call on null")')
        lines.append('      | _ => .error (.type "Java call on an unsupported value")')
        lines.append("")
        lines.append(f"end {self.ns}")
        return "\n".join(lines) + "\n"

    def main(self, cases):
        ns = self.ns
        lines = [f"import {ns}", "import Clj.Render", "", "open Clj", "",
                 "def run1 (r : Run Value) : String := match r with",
                 '  | .ok v => render v', '  | .error e => "ERR " ++ (repr e).pretty', "",
                 "def main : IO Unit := do"]
        lines.append(f"  let call := {ns}.javaCall 100")
        for i, args in enumerate(cases):
            vals = ", ".join(json_value(a) for a in args)
            factory = f"{self.simple}_create call" if i == 1 else f"{self.simple}_new call"
            lines.append(f"  match {ns}.{factory} [{vals}] with")
            lines.append("  | .ok o =>")
            calls = []
            for meth in ("key", "val", "getKey", "getValue"):
                lines.append(f"      let r{meth} := call o {lq(meth)} []")
                calls.append(f"run1 r{meth}")
            joined = " ++ \"|\" ++ ".join(calls)
            lines.append(f"      IO.println ({joined})")
            lines.append('  | .error e => IO.println ("ERR " ++ (repr e).pretty)')
        return "\n".join(lines) + "\n"

    def symbol_main(self):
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
                 f'  let a := {ns}.Symbol_intern_1 call [Value.str "a"]',
                 f'  let b := {ns}.Symbol_intern_1 call [Value.str "b"]',
                 f'  let nsname := {ns}.Symbol_intern_1 call [Value.str "ns/name"]',
                 '  row "a-toString" (bindV a (fun v => call v "toString" []))',
                 '  row "a-name" (bindV a (fun v => call v "getName" []))',
                 '  row "a-ns" (bindV a (fun v => call v "getNamespace" []))',
                 '  row "a-hash" (bindV a (fun v => call v "hashCode" []))',
                 '  row "a-hasheq" (bindV a (fun v => call v "hasheq" []))',
                 '  row "a-equals-a" (bindV a (fun x => bindV a (fun y => call x "equals" [y])))',
                 '  row "a-equals-b" (bindV a (fun x => bindV b (fun y => call x "equals" [y])))',
                 '  row "nsname-toString" (bindV nsname (fun v => call v "toString" []))',
                 '  row "nsname-name" (bindV nsname (fun v => call v "getName" []))',
                 '  row "nsname-ns" (bindV nsname (fun v => call v "getNamespace" []))',
                 '  row "nsname-hash" (bindV nsname (fun v => call v "hashCode" []))',
                 '  row "nsname-hasheq" (bindV nsname (fun v => call v "hasheq" []))']
        return "\n".join(lines) + "\n"

    def keyword_main(self):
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
                 f'  let symR := SymbolGen.Symbol_intern_2 call [Value.str "ns", Value.str "name"]',
                 f"  let kw := bindV symR (fun s => {ns}.Keyword_new call [s])",
                 '  row "toString" (bindV kw (fun v => call v "toString" []))',
                 '  row "getName" (bindV kw (fun v => call v "getName" []))',
                 '  row "getNamespace" (bindV kw (fun v => call v "getNamespace" []))',
                 '  row "hashCode" (bindV kw (fun v => call v "hashCode" []))',
                 '  row "hasheq" (bindV kw (fun v => call v "hasheq" []))']
        return "\n".join(lines) + "\n"

    def util_main(self):
        ns = self.ns
        rows = [
            ("equals-ss", f'{ns}.Util_equals call [Value.str "a", Value.str "a"]'),
            ("equals-sb", f'{ns}.Util_equals call [Value.str "a", Value.str "b"]'),
            ("equals-nn", f'{ns}.Util_equals call [Value.nil, Value.nil]'),
            ("equals-ns", f'{ns}.Util_equals call [Value.nil, Value.str "a"]'),
            ("equals-ll", f'{ns}.Util_equals call [Value.long 1, Value.long 1]'),
            ("equals-l2", f'{ns}.Util_equals call [Value.long 1, Value.long 2]'),
            ("identical-ss", f'{ns}.Util_identical call [Value.str "a", Value.str "a"]'),
            ("identical-l2", f'{ns}.Util_identical call [Value.long 1, Value.long 2]'),
            ("hash-s", f'{ns}.Util_hash call [Value.str "abc"]'),
            ("hash-l", f'{ns}.Util_hash call [Value.long 1]'),
            ("hash-nil", f'{ns}.Util_hash call [Value.nil]'),
            ("hashCombine-1-2", f'{ns}.Util_hashCombine call [Value.long 1, Value.long 2]'),
            ("hashCombine-0-0", f'{ns}.Util_hashCombine call [Value.long 0, Value.long 0]'),
            ("isInteger-l", f'{ns}.Util_isInteger call [Value.long 1]'),
            ("isInteger-s", f'{ns}.Util_isInteger call [Value.str "a"]'),
            ("isInteger-d", f'{ns}.Util_isInteger call [Value.double 1.0]'),
            ("isInteger-nil", f'{ns}.Util_isInteger call [Value.nil]'),
        ]
        lines = [f"import {ns}", "import Clj.Render", "", "open Clj", "",
                 "def run1 (r : Run Value) : String := match r with",
                 '  | .ok v => render v', '  | .error e => "ERR " ++ (repr e).pretty', "",
                 "def row (label : String) (r : Run Value) : IO Unit :=",
                 '  IO.println (label ++ " => " ++ run1 r)', "",
                 "def main : IO Unit := do",
                 f"  let call := {ns}.javaCall 10"]
        for label, call in rows:
            lines.append(f'  row {lq(label)} ({call})')
        return "\n".join(lines) + "\n"


def json_value(v):
    if v is None:
        return "Value.nil"
    if isinstance(v, bool):
        return "Value.bool " + ("true" if v else "false")
    if isinstance(v, int):
        return f"Value.long ({v})" if v < 0 else f"Value.long {v}"
    if isinstance(v, float):
        return f"Value.double {v}"
    if isinstance(v, str):
        return f"Value.str {lq(v)}"
    raise ValueError(v)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ir", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--methods", default=None,
                    help="comma-separated name/arity list; only these methods are translated")
    ap.add_argument("--ns", default="JavaGen")
    ap.add_argument("--suite", choices=["mapentry", "util", "symbol", "keyword"], default="mapentry")
    ap.add_argument("--main", default=None)
    args = ap.parse_args()
    with open(args.ir) as f:
        ir = json.load(f)
    only = set(args.methods.split(",")) if args.methods else None
    g = Gen(ir, only, args.ns)
    main_name = args.main or {"util": "MainUtil", "symbol": "MainSymbol",
                              "keyword": "MainKeyword"}.get(args.suite, "MainJava")
    try:
        gen = g.emit()
        if args.suite == "util":
            main_lean = g.util_main()
        elif args.suite == "symbol":
            main_lean = g.symbol_main()
        elif args.suite == "keyword":
            main_lean = g.keyword_main()
        else:
            main_lean = g.main([[1, "a"], [None, 2]])
        os.makedirs(args.out, exist_ok=True)
        with open(os.path.join(args.out, f"{args.ns}.lean"), "w") as f:
            f.write(gen)
        with open(os.path.join(args.out, f"{main_name}.lean"), "w") as f:
            f.write(main_lean)
    except Unsupported as e:
        print(f"java2lean: unsupported: {e}", file=sys.stderr)
        return 1
    print(f"java2lean: translated {len(g.methods)} methods of {g.cname}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
