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
import re
import sys

from gen import lq, mangle, default_value, indent, do_block, Unsupported, json_value

RESERVED = {"meta", "match", "with", "where", "fun", "let", "in", "do", "if", "then", "else",
            "have", "show", "by", "from", "at", "end", "section", "namespace", "open", "import",
            "deriving", "class", "structure", "def", "theorem", "axiom", "opaque", "partial",
            "matches"}


def arr_default(ty):
    if ty.endswith("[]"):
        return "Value.jarray []"
    return default_value(ty)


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
    "clojure.lang.PersistentArrayMap": {"<init>/1", "<init>/2", "count/0",
                                        "containsKey/1", "valAt/1", "valAt/2", "assoc/2",
                                        "withMeta/1", "meta/0"},
    "clojure.lang.RT": {"seq/1", "seqFrom/1", "count/1", "countFrom/1"},
    "clojure.lang.PersistentVector.Node": {"<init>/1", "<init>/2"},
    "clojure.lang.PersistentVector": {"<init>/4", "<init>/5", "adopt/1", "count/0",
                                      "withMeta/1", "meta/0", "arrayFor/1", "tailoff/0",
                                      "nth/1", "nth/2", "assocN/2", "cons/1", "pop/0",
                                      "doAssoc/4", "pushTail/3", "popTail/2", "newPath/3"},
    "clojure.lang.Var": {"<init>/2", "<init>/3", "create/0", "create/1", "getRawRoot/0",
                         "get/0", "hasRoot/0", "isDynamic/0", "setDynamic/0", "setDynamic/1",
                         "toString/0"},
    "clojure.lang.Namespace": {"<init>/1", "getName/0", "toString/0",
                                "getMapping/1", "findInternedVar/1", "intern/1",
                                "getMappings/0", "isInternedMapping/2", "checkReplacement/3"},
    "clojure.lang.LispReader.WrappingReader": {"<init>/1", "invoke/4"},
    "clojure.lang.LispReader.VectorReader": {"<init>/0", "invoke/4"},
    "clojure.lang.LispReader.ListReader": {"<init>/0", "invoke/4"},
    "clojure.lang.LispReader.MapReader": {"<init>/0", "invoke/4"},
    "clojure.lang.LispReader.SetReader": {"<init>/0", "invoke/4"},
    "clojure.lang.LispReader.VarReader": {"<init>/0", "invoke/4"},
    "clojure.lang.LispReader.UnreadableReader": {"<init>/0", "invoke/4"},
    "clojure.lang.LispReader.UnmatchedDelimiterReader": {"<init>/0", "invoke/4"},
    "clojure.lang.Compiler.LiteralExpr": {"<init>/0", "eval/0"},
    "clojure.lang.Compiler.NilExpr": {"<init>/0", "val/0", "emit/3"},
    "clojure.lang.Compiler.BooleanExpr": {"<init>/1", "val/0", "emit/3"},
    "clojure.lang.Compiler.StringExpr": {"<init>/1", "val/0", "emit/3"},
    "clojure.lang.Compiler.EmptyExpr": {"<init>/1", "eval/0", "emit/3"},
    "clojure.lang.Compiler.KeywordExpr": {"<init>/1", "val/0", "emit/3"},
    "clojure.lang.Compiler.NumberExpr": {"<init>/1", "val/0", "parse/1", "emit/3"},
    "clojure.lang.Compiler.IfExpr": {"<init>/5", "eval/0", "emit/3", "doEmit/4"},
    "clojure.lang.Compiler.ListExpr": {"<init>/1", "eval/0", "emit/3"},
    "clojure.lang.Compiler.MapExpr": {"<init>/1", "eval/0", "parse/2", "emit/3"},
    "clojure.lang.Compiler.SetExpr": {"<init>/1", "eval/0", "parse/2", "emit/3"},
    "clojure.lang.Compiler.VectorExpr": {"<init>/1", "eval/0", "parse/2", "emit/3"},
    "clojure.lang.Compiler.BodyExpr": {"<init>/1", "eval/0", "emit/3"},
    "clojure.lang.Compiler.ConstantExpr": {"<init>/1", "val/0", "emit/3"},
    "clojure.lang.Compiler.MetaExpr": {"<init>/2", "eval/0"},
    "clojure.lang.Compiler.InvokeExpr": {"<init>/7", "parse/2", "eval/0", "emit/3", "emitArgsAndCall/4"},
    "clojure.lang.Compiler.LocalBinding": {"<init>/6"},
    "clojure.lang.Compiler.ObjExpr": {"<init>/1", "compile/3", "ctorTypes/0", "emitLocal/3"},
    "clojure.lang.Compiler.FnExpr": {"<init>/1", "parse/3"},
    "clojure.lang.Compiler.LetExpr": {"<init>/3", "emit/3", "doEmit/4"},
    "clojure.lang.Compiler.LetExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.MethodExpr": {"emitArgsAsArray/3"},
    "clojure.lang.Compiler.ObjMethod": {"<init>/2", "emitBody/4", "emitClearLocals/1", "emitClearThis/1"},
    "clojure.lang.Compiler.FnMethod": {"<init>/2", "parse/3", "emit/2", "doEmit/2",
                                         "getMethodName/0", "isVariadic/0",
                                         "getReturnType/0", "getArgTypes/0", "numParams/0"},
    "clojure.lang.Compiler.BindingInit": {"<init>/2", "binding/0", "init/0"},
    "clojure.lang.Compiler.LocalBindingExpr": {"<init>/2", "emit/3", "emitUnboxed/3"},
    "clojure.lang.Compiler.ConstantExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.IfExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.MonitorEnterExpr": {"<init>/1"},
    "clojure.lang.Compiler.MonitorEnterExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.MonitorExitExpr": {"<init>/1"},
    "clojure.lang.Compiler.MonitorExitExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.ThrowExpr": {"<init>/1"},
    "clojure.lang.Compiler.TryExpr": {"<init>/5", "emit/3"},
    "clojure.lang.Compiler.TryExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.LetFnExpr": {"<init>/2", "emit/3"},
    "clojure.lang.Compiler.TryExpr.CatchClause": {"<init>/3"},
    "clojure.lang.Compiler.DefExpr": {"<init>/8", "emit/3", "eval/0", "hasJavaClass/0", "getJavaClass/0"},
    "clojure.lang.Compiler.DefExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.RecurExpr": {"<init>/5", "eval/0", "emit/3", "hasJavaClass/0", "getJavaClass/0"},
    "clojure.lang.Compiler.RecurExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.VarExpr": {"<init>/2", "eval/0", "emit/3", "hasJavaClass/0", "getJavaClass/0"},
    "clojure.lang.Compiler.ImportExpr": {"<init>/1", "eval/0", "emit/3", "hasJavaClass/0", "getJavaClass/0"},
    "clojure.lang.Compiler.CaseExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.NewInstanceExpr": {"<init>/1", "build/9", "gatherMethods/2", "considerMethod/2", "compileStub/4", "interfaceNames/1", "slashname/1", "emitStatics/1", "emitMethods/1"},
    "clojure.lang.Compiler.NewInstanceMethod": {"<init>/2", "numParams/0", "getMethodName/0", "getReturnType/0", "getArgTypes/0", "msig/2", "parse/4", "findMethodsWithNameAndArity/3", "findMethodsWithName/2", "emit/2"},
    "clojure.lang.Compiler.MethodParamExpr": {"<init>/1", "eval/0", "hasJavaClass/0", "getJavaClass/0"},
    "clojure.lang.Compiler.ImportExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.TheVarExpr": {"<init>/1", "eval/0", "emit/3", "hasJavaClass/0", "getJavaClass/0"},
    "clojure.lang.Compiler.TheVarExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.LetFnExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.ThrowExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler.BodyExpr.Parser": {"<init>/0", "parse/2"},
    "clojure.lang.Compiler": {"analyze/2", "analyze/3", "analyzeSeq/3", "analyzeSymbol/1", "macroexpand1/1", "macroexpand/1", "isSpecial/1", "isMacro/1", "resolve/1", "resolveIn/3",
                              "lookupVar/2", "lookupVar/3", "namespaceFor/1", "namespaceFor/2",
                              "registerVar/1"},
}

EMPTY_CLASS = "clojure.lang.PersistentList.EmptyList"


class ClassInfo:
    def __init__(self, raw, select):
        self.raw = raw
        self.name = raw["name"]
        parts = self.name.split(".")
        self.simple = parts[-1]
        if self.simple == "Parser" and len(parts) > 1:
            self.simple = parts[-2] + "Parser"
        self.super = raw.get("super")
        self.fields = [f for f in raw["fields"] if "static" not in f["modifiers"]]
        self.static_fields = [f for f in raw["fields"] if "static" in f["modifiers"]]
        self.methods = []
        self.names = {}
        selected = []
        for m in raw["methods"]:
            if "name" not in m:
                continue
            sig = f"{m['name']}/{len(m['params'])}"
            if sig in select:
                selected.append(m)
        counts = {}
        arity_counts = {}
        for m in selected:
            b = f"{mangle(self.simple)}_{mangle(m['name'])}"
            counts[b] = counts.get(b, 0) + 1
            arity_counts[(b, len(m["params"]))] = arity_counts.get((b, len(m["params"])), 0) + 1
        self.overloads = {}
        for m in selected:
            base = f"{mangle(self.simple)}_{mangle(m['name'])}"
            arity = len(m["params"])
            types = tuple(p.get("type", "") for p in m["params"])
            if arity_counts.get((base, arity), 0) > 1:
                suffix = "_".join(mangle(t.split(".")[-1].replace("[]", "Array")) for t in types)
                n = f"{base}_{arity}_{suffix}"
            else:
                n = base + (f"_{arity}" if counts[base] > 1 else "")
            self.overloads.setdefault((m["name"], arity), []).append((n, m, types))
            if counts[base] == 1:
                self.names[(m["name"], arity)] = n
            self.methods.append((n, m))


class Multi:
    def __init__(self, irs, ns):
        self.ns = ns
        self.classes = []
        self.by_name = {}
        for ir in irs:
            for raw in ir["classes"]:
                self.add_all(raw)
        for c in self.classes:
            select = SUITE.get(c["raw"]["name"])
            if select is None:
                continue
            c["info"] = ClassInfo(c["raw"], select)
            self.by_name[c["raw"]["name"]] = c
        self.info = [c["info"] for c in self.classes if "info" in c]
        self.externals = []
        self.partial_methods = False
        self.recursive_methods = ["PersistentVector_doAssoc", "PersistentVector_newPath",
                                  "PersistentVector_pushTail", "PersistentVector_popTail"]
        self.stateful = False
        self.fuel_methods = False
        self.cur_fuel = "fuel"
        self.var_id = 0

    def fuel_signature(self):
        return " (fuel : Nat)" if self.fuel_methods else ""

    def fuel_call(self):
        return f" {self.cur_fuel}" if self.fuel_methods else ""

    def add_all(self, raw):
        self.add(raw)
        for nested in raw.get("nested", []) or []:
            self.add_all(nested)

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
        if op == "expr":
            return self.expr(e.get("expr", {}), env, ci)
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
            if e.get("kind") in ("FIELD", "ENUM_CONSTANT") and e.get("static"):
                owner = e.get("owner") or ""
                return self.static_field(owner, e["name"])
            base = self.expr(e["expr"], env, ci)
            if e.get("kind") == "FIELD":
                b = e.get("expr", {})
                if e.get("name") == "root" and b.get("op") == "name" and b.get("static") and \
                   str(b.get("owner") or "").endswith("Compiler") and b.get("name") == "LOOP_LABEL":
                    return "Clj.ARun.getLoopLabel"
                if e.get("expr", {}).get("type") == "clojure.lang.Symbol" and e["name"] in ("name", "ns"):
                    return do_block([f"let r ← ({base})", f"pure (Clj.symbolField r {lq(e['name'])})"])
                if e["name"] == "length" and str(e.get("expr", {}).get("type", "")).endswith("[]"):
                    return do_block([f"let o ← ({base})", "Clj.jarrayLength o"])
                return do_block([f"let o ← ({base})", f"Clj.jfield o {lq(e['name'])}"])
            raise Unsupported(f"select {e.get('kind')}")
        if op == "new-array":
            elems = e.get("elems", [])
            if elems:
                binds, names = self.bind_args(elems, env, ci)
                return do_block(binds + [f"pure (Value.jarray [{', '.join(names)}])"])
            dims = e.get("dims", [])
            if len(dims) == 1:
                n = self.expr(dims[0], env, ci)
                return do_block([f"let n ← ({n})", "let i ← Clj.asLong n",
                                 "pure (Clj.jarrayNew i.toNat)"])
            raise Unsupported("new-array without a single dimension")
        if op == "array-get":
            a = self.expr(e["array"], env, ci)
            i = self.expr(e["index"], env, ci)
            return do_block([f"let a ← ({a})", f"let i ← ({i})", "Clj.jarrayGet a i"])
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
        if op == "cond":
            c = self.expr(e["cond"], env, ci)
            a = self.expr(e["then"], env, ci)
            b = self.expr(e["else"], env, ci)
            xv, pv = self.tmp("condx"), self.tmp("condp")
            return (f"(do\n  let {xv} ← ({c})\n  let {pv} ← Clj.asBool {xv}\n  if {pv} then\n"
                    f"{indent(a, 4)}\n  else\n{indent(b, 4)})")
        if op == "instanceof":
            v = self.expr(e["expr"], env, ci)
            return do_block([f"let x ← ({v})", f"let b ← Clj.isInstance x {lq(e['of'])}",
                             "pure (Value.bool b)"])
        raise Unsupported(f"expression {op} at line {e.get('line')}")

    def describe_ir(self, e, depth=0):
        """Short source-ish description used only for throw diagnostics."""
        if not e or depth > 3:
            return "..."
        op = e.get("op")
        if op == "literal":
            v = e.get("value")
            return repr(v) if not isinstance(v, str) else v
        if op == "name":
            return str(e.get("name"))
        if op == "select":
            owner = str(e.get("owner") or "").split(".")[-1]
            return f"{owner}.{e.get('name')}"
        if op == "binary":
            return f"({self.describe_ir(e.get('left'), depth+1)} {e.get('operator')} {self.describe_ir(e.get('right'), depth+1)})"
        if op == "call":
            owner = str(e.get("owner") or "").split(".")[-1]
            args = ", ".join(self.describe_ir(a, depth+1) for a in e.get("args", []))
            return f"{owner}/{e.get('name')}({args})"
        if op == "new":
            cls = e.get("class") or e.get("type")
            args = ", ".join(self.describe_ir(a, depth+1) for a in e.get("args", []))
            return f"new {cls}({args})"
        if op == "cond":
            return f"(if {self.describe_ir(e.get('cond'), depth+1)} ...)"
        return str(op)

    def const_static_init(self, init):
        """Translate a static field initializer that is a compile-time constant.

        Only literal construction of symbols and keywords is folded; anything that needs the
        runtime (vars, mutable collections, class loading) stays external.
        """
        if not init:
            return None
        op = init.get("op")
        if op in ("cast", "paren"):
            return self.const_static_init(init.get("expr"))
        if op == "literal":
            t, v = init.get("type"), init.get("value")
            if t in ("int", "long"):
                n = int(v)
                return f"Value.long ({n})" if n < 0 else f"Value.long {n}"
            if t == "java.lang.String":
                return f'Value.str {lq(v)}'
            if t == "<nulltype>":
                return "Value.nil"
            if t == "boolean":
                return f"Value.bool {str(v).lower()}"
            if t == "char":
                return f"Value.long {ord(v)}"
            return None
        if op != "call" or init.get("kind") != "static":
            return None
        owner, name, args = init.get("owner"), init.get("name"), init.get("args", [])
        def lit(i):
            a = args[i] if i < len(args) else None
            if a and a.get("op") == "literal" and a.get("type") == "java.lang.String":
                return a.get("value")
            return None
        if owner == "clojure.lang.Symbol" and name == "intern":
            if len(args) == 1 and lit(0) is not None:
                return f'Value.sym {lq(lit(0))}'
            if len(args) == 2 and lit(1) is not None:
                ns, nm = lit(0), lit(1)
                if ns is None:
                    return f'Value.sym {lq(nm)}'
                return f'Clj.symbolNew (some {lq(ns)}) {lq(nm)}'
        if owner == "clojure.lang.Keyword" and name == "intern":
            if len(args) == 1 and lit(0) is not None:
                return f'Value.kw {lq(lit(0))}'
            if len(args) == 2 and lit(1) is not None:
                ns, nm = lit(0), lit(1)
                return f'Value.kw {lq(nm if ns is None else ns + "/" + nm)}'
        return None

    def static_field(self, owner, name):
        key = f"{owner}/{name}"
        if key == "clojure.lang.PersistentList/EMPTY":
            if self.class_info("clojure.lang.PersistentList") is not None:
                return f"pure {self.ns}.PersistentList_EMPTY"
            return "pure (Value.lst [])"
        if key == "clojure.lang.Compiler/NIL_EXPR":
            return 'pure (Value.jobj "clojure.lang.Compiler.NilExpr" [])'
        if key == "clojure.lang.Compiler/TRUE_EXPR":
            return 'pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool true)])'
        if key == "clojure.lang.Compiler/FALSE_EXPR":
            return 'pure (Value.jobj "clojure.lang.Compiler.BooleanExpr" [("val", Value.bool false)])'
        if key.startswith("clojure.asm.Opcodes/"):
            access = {"ACC_PUBLIC": 1, "ACC_PRIVATE": 2, "ACC_PROTECTED": 4, "ACC_STATIC": 8,
                      "ACC_FINAL": 16, "ACC_SUPER": 32, "ACC_SYNCHRONIZED": 32, "ACC_VOLATILE": 64,
                      "ACC_TRANSIENT": 128, "ACC_NATIVE": 256, "ACC_INTERFACE": 512,
                      "ACC_ABSTRACT": 1024, "ACC_STRICT": 2048, "ACC_SYNTHETIC": 4096}
            if name in access:
                return f"pure (Value.long {access[name]})"
            return f'pure (Value.str {lq(name)})'
        if key.startswith("clojure.lang.Compiler.PSTATE/"):
            return f'pure (Value.kw {lq(name)})'
        if key.startswith("clojure.lang.Compiler.C/"):
            return f'pure (Value.kw {lq(name)})'
        if key.startswith("clojure.lang.Compiler.CaseExpr/"):
            kw = {"intKey": "int", "compactKey": "compact", "sparseKey": "sparse",
                  "hashIdentityKey": "hash-identity", "hashEquivKey": "hash-equiv"}.get(name, name)
            return f'pure (Value.kw {lq(kw)})'
        if key.startswith("clojure.lang.Compiler.QualifiedMethodExpr.MethodKind/"):
            return f'pure (Value.kw {lq(name)})'
        if key in ("clojure.lang.RT/NS_VAR", "clojure.lang.RT/IN_NS_VAR", "clojure.lang.Compiler/COMPILE_STUB_CLASS"):
            return 'pure (Value.jobj "clojure.lang.Var" [("ns", Value.nil), ("sym", Value.sym "ns"), ("root", Value.nil)])'
        if key == "clojure.lang.Compiler/LOADER":
            return 'pure (Value.jobj "clojure.lang.Var" [("root", Value.jobj "clojure.lang.DynamicClassLoader" [])])'
        if key == "clojure.lang.Compiler/IN_CATCH_FINALLY":
            return 'pure (Value.kw "IN_CATCH_FINALLY")'
        if key == "clojure.lang.Compiler/INSTANCE":
            return 'pure (Value.jobj "clojure.lang.Var" [("ns", Value.nil), ("sym", Value.sym "instance?"), ("root", Value.nil)])'
        if key == "clojure.lang.Compiler/VARS":
            return 'pure (Value.jobj "clojure.lang.Var" [("bindingKey", Value.kw "VARS")])'
        if key in ("clojure.lang.Compiler/KEYWORD_CALLSITES", "clojure.lang.Compiler/PROTOCOL_CALLSITES",
                   "clojure.lang.Compiler/KEYWORDS", "clojure.lang.Compiler/CONSTANT_IDS"):
            return f'pure (Value.kw {lq(name)})'
        if key in ("clojure.lang.Compiler/CONSTANTS", "clojure.lang.Compiler/NO_RECUR"):
            return "pure Value.nil"
        if key == "clojure.lang.Compiler/directLinkingKey":
            return 'pure (Value.kw "direct-linking")'
        if name in ("LIST_TYPE", "EMPTY_LIST_TYPE", "VECTOR_TYPE", "IVECTOR_TYPE", "TUPLE_TYPE",
                    "HASHMAP_TYPE", "HASHSET_TYPE"):
            vals = {"LIST_TYPE": "clojure.lang.PersistentList",
                    "EMPTY_LIST_TYPE": "clojure.lang.PersistentList$EmptyList",
                    "VECTOR_TYPE": "clojure.lang.PersistentVector",
                    "IVECTOR_TYPE": "clojure.lang.IPersistentVector",
                    "TUPLE_TYPE": "clojure.lang.Tuple",
                    "HASHMAP_TYPE": "clojure.lang.PersistentArrayMap",
                    "HASHSET_TYPE": "clojure.lang.PersistentHashSet"}
            return f'pure (Value.str {lq(vals[name])})'
        if key in ("clojure.lang.Compiler/OBJECT_TYPE",):
            return 'pure (Value.str "java.lang.Object")'
        if key in ("clojure.lang.Compiler/TUPLE_TYPE",):
            return 'pure (Value.str "clojure.lang.Tuple")'
        if key in ("clojure.lang.Compiler/RT_TYPE",):
            return 'pure (Value.str "clojure.lang.RT")'
        if key == "clojure.lang.Compiler.MapExpr/mapMethod":
            return 'pure (Value.str "map")'
        if key == "clojure.lang.Compiler.MapExpr/mapUniqueKeysMethod":
            return 'pure (Value.str "mapUniqueKeys")'
        if key == "clojure.lang.Compiler.SetExpr/setMethod":
            return 'pure (Value.str "set")'
        if key == "clojure.lang.Compiler.ListExpr/arrayToListMethod":
            return 'pure (Value.str "arrayToList")'
        if key == "clojure.lang.Compiler.VectorExpr/vectorMethod":
            return 'pure (Value.str "vector")'
        if key == "clojure.lang.Tuple/MAX_SIZE":
            return "pure (Value.long 32)"
        if key == "clojure.lang.Compiler/createTupleMethods":
            return 'pure (Value.jarray (List.replicate 33 (Value.str "create")))'
        if key == "clojure.lang.Compiler/VAR_TYPE":
            return 'pure (Value.str "clojure.lang.Var")'
        if key == "clojure.lang.Compiler/IPERSISTENTMAP_TYPE":
            return 'pure (Value.str "clojure.lang.IPersistentMap")'
        if key == "clojure.lang.Compiler.DefExpr/setDynamicMethod":
            return 'pure (Value.str "setDynamic")'
        if key == "clojure.lang.Compiler.DefExpr/setMetaMethod":
            return 'pure (Value.str "setMeta")'
        if key == "clojure.lang.Compiler.DefExpr/bindRootMethod":
            return 'pure (Value.str "bindRoot")'
        if key == "clojure.lang.Compiler/IFN_TYPE":
            return 'pure (Value.str "clojure.lang.IFn")'
        if key == "clojure.lang.Compiler/ARG_TYPES":
            return 'pure (Value.jarray [Value.jarray [], Value.jarray [Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"], Value.jarray [Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object", Value.str "java.lang.Object"]])'
        if key == "clojure.lang.Compiler/BOOLEAN_OBJECT_TYPE":
            return 'pure (Value.str "java.lang.Boolean")'
        if key == "clojure.lang.Compiler/specials":
            syms = ["quote", "do", "if", "let*", "loop*", "fn*", "def", "var", "set!", "new",
                    ".", "throw", "try", "monitor-enter", "monitor-exit", "import", "reify",
                    "deftype*", "case*", "letfn*", "recur", "set-macro!", "clojure.core/import*", "case*", "reify*", "deftype*"]
            pairs = ", ".join(f'(Value.sym {lq(x)}, Value.nil)' for x in syms)
            return f'pure (Value.mapv [{pairs}])'
        if key in ("clojure.lang.Compiler/LINE", "clojure.lang.Compiler/COLUMN"):
            return 'pure (Value.jobj "clojure.lang.Var" [("root", Value.long 0)])'
        if key == "clojure.lang.Compiler/NS":
            return 'pure (Value.sym "ns")'
        if key == "clojure.lang.Compiler/IN_NS":
            return 'pure (Value.sym "in-ns")'
        if key == "clojure.lang.Compiler/COMPILE_STUB_SYM":
            return 'pure (Value.jobj "clojure.lang.Var" [])'
        if key == "clojure.lang.Compiler/CATCH":
            return 'pure (Value.sym "catch")'
        if key == "clojure.lang.Compiler/FINALLY":
            return 'pure (Value.sym "finally")'
        if key == "clojure.lang.Compiler/DO":
            return 'pure (Value.sym "do")'
        if key in ("clojure.lang.Compiler/FN", "clojure.lang.Compiler/FNONCE"):
            return 'pure (Value.sym "fn*")'
        if key in ("clojure.lang.Compiler/METHOD", "clojure.lang.Compiler/LOCAL_ENV",
                   "clojure.lang.Compiler/NEXT_LOCAL_NUM", "clojure.lang.Compiler/LOOP_LOCALS",
                   "clojure.lang.Compiler/CLEAR_PATH", "clojure.lang.Compiler/CLEAR_ROOT",
                   "clojure.lang.Compiler/CLEAR_SITES", "clojure.lang.Compiler/NO_RECUR",
                   "clojure.lang.Compiler/METHOD_RETURN_CONTEXT"):
            return f'pure (Value.kw {lq(name)})'
        if key in ("clojure.lang.Compiler/LOOP", "clojure.lang.Compiler/_AMP_"):
            return f'pure (Value.sym {lq("loop*" if name == "LOOP" else "&")})'
        if key == "clojure.asm.Type/VOID_TYPE":
            return 'pure (Value.str "void")'
        if key == "clojure.lang.Compiler.ObjExpr/voidctor":
            return 'pure (Value.jobj "clojure.asm.commons.Method" [])'
        if key in ("clojure.lang.Compiler/SYMBOL_TYPE", "clojure.lang.Compiler/CLASS_TYPE",
                   "clojure.lang.Compiler.ObjExpr/KEYWORD_LOOKUPSITE_TYPE",
                   "clojure.lang.Compiler.ObjExpr/ILOOKUP_THUNK_TYPE"):
            return f'pure (Value.str {lq(key.split("/")[-1])})'
        if key == "clojure.lang.Compiler/loadNs":
            return 'pure (Value.kw "load-ns")'
        if key == "clojure.lang.Compiler/JVM_BYTECODE_VERSION":
            return "pure (Value.long 52)"
        if key in ("clojure.lang.Compiler/LINE_BEFORE", "clojure.lang.Compiler/LINE_AFTER",
                   "clojure.lang.Compiler/COLUMN_BEFORE", "clojure.lang.Compiler/COLUMN_AFTER"):
            return "pure (Value.long 0)"
        if key == "clojure.lang.Compiler/SOURCE":
            return 'pure (Value.jobj "clojure.lang.Var" [("root", Value.str "NO_SOURCE_FILE")])'
        if key == "clojure.lang.Compiler/SOURCE_PATH":
            return 'pure (Value.jobj "clojure.lang.Var" [("root", Value.str "NO_SOURCE_PATH")])' 
        if key == "clojure.lang.RT/ALLOW_UNRESOLVED_VARS":
            return 'pure (Value.jobj "clojure.lang.Var" [("root", Value.bool false)])'
        if key == "clojure.lang.Compiler/COMPILE_FILES":
            return "pure (Value.bool false)"
        if key in ("clojure.lang.Compiler/dynamicKey", "clojure.lang.Compiler/arglistsKey"):
            return "pure (Value.kw " + ('"dynamic"' if key.endswith('dynamicKey') else '"arglists"') + ")"
        if key == "clojure.lang.Compiler/LOOP_LABEL":
            return 'pure (Value.jobj "clojure.lang.Var" [("bindingKey", Value.kw "LOOP_LABEL"), ("root", Value.long 0)])' 
        if key == "clojure.lang.Compiler/EXCEPTION_TYPES":
            return 'pure (Value.jarray [])'
        if key == "clojure.lang.Compiler/MAX_POSITIONAL_ARITY":
            return "pure (Value.long 20)"
        if key in ("clojure.lang.RT/LINE_KEY", "clojure.lang.RT/COLUMN_KEY",
                   "clojure.lang.RT/FILE_KEY", "clojure.lang.RT/DOC_KEY",
                   "clojure.lang.RT/DECLARED_KEY"):
            name = key.split("/")[-1]
            kw = {"LINE_KEY": "line", "COLUMN_KEY": "column", "FILE_KEY": "file",
                  "DOC_KEY": "doc", "DECLARED_KEY": "declared"}[name]
            return f'pure (Value.kw "{kw}")'
        if key == "clojure.lang.Symbol/class":
            return 'pure (Value.str "clojure.lang.Symbol")'
        if key == "clojure.lang.Keyword/class":
            return 'pure (Value.str "clojure.lang.Keyword")'
        if key == "java.lang.String/class":
            return 'pure (Value.str "java.lang.String")'
        if key == "clojure.lang.PersistentHashSet/EMPTY":
            return "pure (Value.setv [])"
        if key == "clojure.lang.RT/CONST_KEY":
            return 'pure (Value.kw "const")'
        if key == "clojure.lang.RT/T":
            return "pure (Value.bool true)"
        if key == "clojure.lang.RT/F":
            return "pure (Value.bool false)"
        if key == "java.lang.Boolean/TRUE":
            return "pure (Value.bool true)"
        if key == "java.lang.Boolean/FALSE":
            return "pure (Value.bool false)"
        if key == "clojure.lang.LispReader/THE_VAR":
            return 'pure (Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "var"), ("_hasheq", Value.long 0), ("_meta", Value.nil), ("_str", Value.nil)])' 
        if key == "clojure.lang.PersistentArrayMap/EMPTY":
            if self.class_info("clojure.lang.PersistentArrayMap") is not None:
                return f"pure {self.ns}.PersistentArrayMap_EMPTY"
            return "pure (Value.mapv [])"
        if key == "clojure.lang.PersistentVector/EMPTY_NODE":
            return f"pure {self.ns}.PersistentVector_EMPTY_NODE"
        if key == "clojure.lang.PersistentVector/EMPTY":
            if self.class_info("clojure.lang.PersistentVector") is not None:
                return f"pure {self.ns}.PersistentVector_EMPTY"
            return "pure (Value.vec [])"
        if key in ("clojure.lang.PersistentHashMap/EMPTY", "clojure.lang.RT/DEFAULT_IMPORTS"):
            return "pure (Value.mapv [])"
        if name == "class":
            return f'pure (Value.str {lq(owner)})'
        ci = self.class_info(owner)
        if ci is not None:
            for f in ci.raw.get("fields", []):
                if f["name"] != name or "static" not in f.get("modifiers", []):
                    continue
                init = f.get("init")
                if init and init.get("op") == "literal" and init.get("type") in ("int", "long"):
                    v = int(init["value"])
                    lit = f"({v})" if v < 0 else str(v)
                    return f"pure (Value.long {lit})"
                const = self.const_static_init(init)
                if const is not None:
                    return f"pure ({const})"
        self.externals.append(f"static field {key}")
        return f'Clj.externalV "unmodeled static field: {key}"'

    def call(self, e, env, ci):
        kind, owner, name = e.get("kind"), e.get("owner"), e.get("name")
        args = e.get("args", [])
        if kind == "static" and owner == "clojure.lang.Util" and name == "ret1":
            a = self.expr(args[0], env, ci)
            return do_block([f"let a0 ← ({a})", "pure a0"])
        if kind == "static" and owner in ("clojure.lang.Compiler", "clojure.lang.Compiler.InvokeExpr") and name in (
                "getCompilerOption", "inTailCall", "shouldRegisterCallsites"):
            return "pure (Value.bool false)"
        if kind == "static" and owner == "clojure.lang.Compiler.InvokeExpr" and name == "sigTag":
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Reflector" and name == "getField":
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Compiler.HostExpr" and name == "emitBoxReturn":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ['Clj.ARun.asmInvoke "emitBoxReturn" []'])
        if kind == "static" and owner == "clojure.lang.Compiler.InvokeExpr" and name == "toHostExpr":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.ARun.hostStaticExpr {names[0]} {names[6]}"])
        if owner == "clojure.asm.Type" and name == "getObjectType":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"pure {names[0]}"])
        if owner == "clojure.asm.Type" and name == "getType":
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "currentNS":
            return "Clj.ARun.getCurrentNS"
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "resolve":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f'Clj.ARun.withValueContext "resolve" {names[0]} (Compiler_resolve call{self.fuel_call()} [{names[0]}])'])
        if kind == "static" and owner == "clojure.lang.RT" and name == "nextID":
            return "pure (Value.long 0)"
        if kind == "static" and owner in ("clojure.lang.RT", "clojure.lang.Compiler") and name == "errPrintWriter":
            return 'pure (Value.jobj "java.io.PrintWriter" [])'
        if kind == "static" and owner == "java.lang.String" and name == "format":
            binds, names = self.bind_args(args, env, ci)
            if len(names) >= 3:
                return do_block(binds + [f"pure (Clj.countPairString {names[1]} {names[2]})"])
        if kind == "static" and owner == "clojure.lang.Compiler" and name in ("addAnnotation", "addParameterAnnotation"):
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Util" and name in ("isPrimitive", "isInteger"):
            return "pure (Value.bool false)"
        if kind == "static" and owner == "clojure.lang.Util" and name == "isPosDigit":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"pure (Clj.isPosDigitV {names[0]})"])
        if kind == "static" and owner == "clojure.lang.RT" and name in (
                "classForName", "classForNameNonLoading", "loadClassForName"):
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f'pure (Value.jobj "java.lang.Class" [("name", {names[0]})])'])
        if kind == "static" and owner == "clojure.lang.Namespace" and name == "find":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.ARun.findNamespace {names[0]}"])
        if kind == "static" and owner == "clojure.lang.Keyword" and name == "intern":
            return "pure (Value.kw \"kw\")"
        if kind in ("virtual", "interface") and owner == "clojure.lang.DynamicClassLoader" and name == "defineClass" and len(args) == 3:
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f'pure (Value.jobj "java.lang.Class" [("name", {names[0]})])'])
        if kind == "static" and owner == "clojure.lang.Compiler.NewInstanceMethod" and name == "findMethodsWithNameAndArity":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.ARun.findMethodsV {names[0]} {names[1]} {names[2]}"])
        if kind == "static" and owner == "clojure.lang.RT" and name == "subvec":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.subvecV {names[0]} {names[1]} {names[2]}"])
        if kind == "static" and owner == "clojure.lang.RT" and name == "nth":
            binds, names = self.bind_args(args, env, ci)
            if len(names) == 2:
                return do_block(binds + [f"Clj.nthV {names[0]} {names[1]}"])
            if len(names) == 3:
                return do_block(binds + [f"Clj.nthV {names[0]} {names[1]}"])
        if kind == "static" and owner == "clojure.lang.RT" and name == "cons":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.consV {names[0]} {names[1]}"])
        if kind == "static" and owner == "clojure.lang.RT" and name == "conj":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.conjV {names[0]} {names[1]}"])
        if kind == "static" and owner == "clojure.lang.RT" and name == "mapUniqueKeys":
            binds, names = self.bind_args(args, env, ci)
            pairs = [f"({names[i]}, {names[i+1]})" for i in range(0, len(names) - 1, 2)]
            return do_block(binds + [f"pure (Value.mapv [{', '.join(pairs)}])"])
        if owner == "clojure.lang.Compiler.HostExpr" and name == "maybeClass":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.ARun.maybeClassV {names[0]} {names[1]}"])
        if owner == "clojure.lang.Compiler.HostExpr" and name == "maybeArrayClass":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.ARun.maybeArrayClassV {names[0]}"])
        if owner == "clojure.lang.Compiler.FISupport" and name == "maybeEmitFIAdapter":
            return "pure (Value.bool false)"
        if owner == "java.lang.Math" and name in ("min", "max"):
            binds, names = self.bind_args(args, env, ci)
            fn = "Clj.minV" if name == "min" else "Clj.maxV"
            return do_block(binds + [f"{fn} {names[0]} {names[1]}"])
        if kind == "static" and owner == "clojure.lang.Compiler.FnMethod" and name == "primInterface":
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "checkSpecs":
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "registerLocal":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.ARun.registerLocalV {names[0]} {names[1]} {names[2]} {names[3]}"])
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "getAndIncLocalNum":
            return "Clj.ARun.getAndIncLocalNum"
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "referenceLocal":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.ARun.referenceLocalV {names[0]}"])
        if kind == "static" and owner == "clojure.lang.Compiler" and name in ("tagClass", "primClass"):
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "tagOf":
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "maybePrimitiveType":
            return "pure Value.nil"
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "munge":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"pure {names[0]}"])
        if kind in ("virtual", "interface") and name == "emit" and (
                owner == "clojure.lang.Compiler.ObjExpr" or (e.get("recv") or {}).get("type") == "clojure.lang.Compiler.ObjExpr"):
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ['Clj.ARun.asmInvoke "initEmit" []'])
        if kind in ("virtual", "interface") and name == "emitLetFnInits":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ['Clj.ARun.asmInvoke "emitLetFnInits" []'])
        if name == "getName" and len(args) == 0 and (
                owner == "java.lang.Class" or (e.get("recv") or {}).get("type") == "java.lang.Class"):
            tgt = self.expr(e.get("recv"), env, ci) if e.get("recv") else "pure this"
            return do_block([f"let r ← ({tgt})", "pure (Clj.classNameV r)"])
        if kind in ("virtual", "interface") and name == "emitVar" and len(args) == 2:
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ['Clj.ARun.asmInvoke "emitVar" []'])
        if kind in ("virtual", "interface") and name == "emitKeyword" and len(args) == 2:
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ['Clj.ARun.asmInvoke "emitKeyword" []'])
        if kind in ("virtual", "interface") and name == "emitConstant" and len(args) == 2:
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ['Clj.ARun.asmInvoke "emitConstant" []'])
        if kind == "static" and owner == "clojure.asm.Type" and name == "getObjectType":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"pure {names[0]}"])
        if owner == "clojure.asm.Type" and name == "getOpcode" and len(args) == 1:
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [
                f"match {names[0]} with",
                '  | .str "ILOAD" => pure (Value.str "ALOAD")',
                '  | .str "ISTORE" => pure (Value.str "ASTORE")',
                '  | v => pure v'])
        if kind in ("virtual", "interface") and name == "getDescriptor" and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci) if e.get("recv") else "pure this"
            return do_block([f"let r ← ({tgt})", "pure r"])
        if kind == "static" and owner == "clojure.lang.RT" and name == "keys":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"Clj.keysV {names[0]}"])
        if kind == "static" and owner == "clojure.lang.RT" and name == "vector":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"pure (Value.vec [{', '.join(names)}])"])
        if kind == "static" and owner == "clojure.asm.commons.Method" and name == "getMethod":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"pure {names[0]}"])
        if kind == "static" and owner == "java.lang.String" and name == "format":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ['pure (Value.str "")'])
        if kind == "static" and owner == "clojure.lang.Symbol" and name == "intern":
            binds, names = self.bind_args(args, env, ci)
            if len(names) == 1:
                return do_block(binds + [f'pure (Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", {names[0]})])'])
            if len(names) == 2:
                return do_block(binds + [f'pure (Value.jobj "clojure.lang.Symbol" [("ns", {names[0]}), ("name", {names[1]})])'])
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "classWriter":
            return 'pure (Value.jobj "clojure.asm.ClassWriter" [])'
        if kind == "static" and owner == "clojure.lang.Compiler" and name in (
                "addAnnotation", "writeClassFile", "registerVar"):
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ["pure Value.nil"])
        if kind == "static" and owner == "clojure.lang.Compiler" and name == "elideMeta":
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + [f"pure {names[0]}"])
        if kind in ("virtual", "interface") and owner in (
                "clojure.asm.ClassVisitor", "clojure.asm.ClassWriter"):
            binds, names = self.bind_args(args, env, ci)
            if name == "visit":
                return do_block(binds + [f'let _ ← Clj.ARun.classVisit {" ".join(names)}',
                                         'pure ()'])
            if name == "visitField":
                return do_block(binds + [f'let _ ← Clj.ARun.classVisitField {" ".join(names)}',
                                         'pure (Value.jobj "clojure.asm.FieldVisitor" [])'])
            if name == "visitMethod":
                return do_block(binds + [f'let _ ← Clj.ARun.asmInvoke "visitMethod" [{names[0]}, Value.str (Clj.argString {names[1]} ++ Clj.argString {names[2]})]',
                                         'pure (Value.jobj "clojure.asm.MethodVisitor" [])'])
            if name == "visitEnd":
                return do_block(binds + ['let _ ← Clj.ARun.classVisitEnd',
                                         'pure ()'])
            if name == "visitSource":
                return do_block(binds + ['pure ()'])
            if name == "toByteArray":
                return do_block(binds + ['let _ ← Clj.ARun.asmInvoke "classToByteArray" []',
                                         'pure (Value.str "BYTES")'])
        if kind in ("virtual", "interface") and name == "toString" and len(args) == 0 and \
           (e.get("recv") or {}).get("type") in ("clojure.lang.Symbol", "clojure.lang.Keyword", "java.lang.String"):
            tgt = self.expr(e.get("recv"), env, ci)
            return do_block([f"let r ← ({tgt})", "pure (Value.str (Clj.valueString r))"])
        if kind in ("virtual", "interface") and owner == "java.lang.Class" and name == "isInterface" and len(args) == 0:
            return "pure (Value.bool true)"
        if kind in ("virtual", "interface") and owner == "java.lang.Class" and name in ("getDeclaredMethods", "getMethods", "getConstructors") and len(args) == 0:
            return "pure (Value.jarray [])"
        if kind in ("virtual", "interface") and owner == "java.lang.Class" and name == "getSuperclass" and len(args) == 0:
            return "pure Value.nil"
        if kind in ("virtual", "interface") and owner == "java.lang.reflect.Method" and name in (
                "getName", "getParameterTypes", "getReturnType", "getExceptionTypes") and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci)
            fld = {"getName": "name", "getParameterTypes": "parameterTypes",
                   "getReturnType": "returnType", "getExceptionTypes": "exceptionTypes"}[name]
            return do_block([f"let r ← ({tgt})", f"Clj.jfield r {lq(fld)}"])
        if kind in ("virtual", "interface") and name == "assocN" and len(args) == 2:
            binds, names = self.bind_args(args, env, ci)
            tgt = self.expr(e.get("recv"), env, ci)
            return do_block([f"let r ← ({tgt})"] + binds + [f"Clj.assocV r {names[0]} {names[1]}"])
        if kind in ("virtual", "interface") and name == "iterator" and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci)
            return do_block([f"let r ← ({tgt})", 'pure (Value.jobj "clj.lean.Iterator" [("items", r)])'])
        if kind in ("virtual", "interface") and owner == "java.util.Iterator" and name == "next" and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci)
            return do_block([f"let r ← ({tgt})", 'let xs ← Clj.seqList (Clj.jgetD r "items")',
                             'pure (xs.headD Value.nil)'])
        if kind in ("virtual", "interface") and owner == "java.util.Iterator" and name == "hasNext" and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci)
            return do_block([f"let r ← ({tgt})", 'let xs ← Clj.seqList (Clj.jgetD r "items")',
                             'pure (Value.bool (!xs.isEmpty))'])
        if kind in ("virtual", "interface") and name == "values" and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci)
            return do_block([f"let r ← ({tgt})", "Clj.mapValuesV r"])
        if kind in ("virtual", "interface") and name == "size" and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci)
            return do_block([f"let r ← ({tgt})", "Clj.javaCountV r"])
        if kind in ("virtual", "interface") and name == "entrySet" and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci)
            return do_block([f"let r ← ({tgt})", "Clj.mapEntrySetV r"])
        if kind in ("virtual", "interface") and name in ("getKey", "getValue") and len(args) == 0:
            tgt = self.expr(e.get("recv"), env, ci)
            fld = "_key" if name == "getKey" else "_val"
            return do_block([f"let r ← ({tgt})", f"Clj.jfield r {lq(fld)}"])
        if kind in ("virtual", "interface") and name == "put" and len(args) == 2:
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ["pure Value.nil"])
        if kind in ("virtual", "interface") and name in ("intValue", "longValue", "doubleValue", "floatValue", "shortValue", "byteValue") and len(args) == 0:
            binds, names = self.bind_args(args, env, ci)
            return do_block([f"let r ← ({self.expr(e.get('recv'), env, ci)})", "pure r"])
        if kind in ("virtual", "interface") and owner == "java.io.PrintWriter" and name in (
                "format", "println", "print", "flush", "close", "printf"):
            binds, names = self.bind_args(args, env, ci)
            return do_block(binds + ["pure Value.nil"])
        if kind in ("virtual", "interface"):
            recv0 = e.get("recv") or {}
            fld = recv0.get("name") if recv0.get("op") == "name" and recv0.get("kind") == "FIELD" else (
                recv0.get("name") if recv0.get("op") == "select" and recv0.get("kind") == "FIELD" else None)
            if name == "deref" and len(args) == 0:
                if fld == "METHOD": return "Clj.ARun.getMethod"
                if fld == "NEXT_LOCAL_NUM": return "Clj.ARun.getNextLocal"
                if fld == "LOCAL_ENV": return "Clj.ARun.getLocalEnv"
            if name == "isBound" and len(args) == 0 and fld == "LOCAL_ENV":
                return "Clj.ARun.hasLocals"
            if name in ("get", "deref") and len(args) == 0 and fld == "LOCAL_ENV":
                return "Clj.ARun.getLocalEnv"
            if name in ("set", "setDynamic") and len(args) == 1 and fld in ("METHOD", "NEXT_LOCAL_NUM"):
                binds, names = self.bind_args(args, env, ci)
                fn = "Clj.ARun.setMethod" if fld == "METHOD" else "Clj.ARun.setNextLocal"
                return do_block(binds + [f"{fn} {names[0]}"])
            if name in ("set", "setDynamic") and len(args) == 1 and fld in (
                    "LOOP_LOCALS", "CLEAR_ROOT", "NO_RECUR"):
                binds, names = self.bind_args(args, env, ci)
                setter = {"LOOP_LOCALS": "setLoopLocals", "CLEAR_ROOT": "setClearRoot",
                          "NO_RECUR": "setNoRecur"}[fld]
                return do_block(binds + [f"Clj.ARun.{setter} {names[0]}"])
            if name in ("set", "setDynamic") and len(args) == 1 and fld in (
                    "CLEAR_PATH", "CLEAR_SITES", "METHOD_RETURN_CONTEXT"):
                binds, names = self.bind_args(args, env, ci)
                return do_block(binds + ["pure Value.nil"])
            if "GeneratorAdapter" in ((e.get("recv") or {}).get("type", "") or "") \
               or owner in ("clojure.asm.commons.GeneratorAdapter", "clojure.asm.MethodVisitor",
                            "clojure.asm.commons.LocalVariablesSorter"):
                if name == "newLabel":
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + ["Clj.ARun.asmNewLabel"])
                if name == "mark":
                    binds, names = self.bind_args(args, env, ci)
                    if args:
                        return do_block(binds + [f"Clj.ARun.asmMark {names[0]}"])
                    return do_block(binds + ["Clj.ARun.asmMarkNew"])
                if name == "visitLineNumber":
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + [f'Clj.ARun.asmInvoke "visitLineNumber" [{names[0]}]'])
                if name == "ifNull":
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + [f"Clj.ARun.asmIfNull {names[0]}"])
                if name == "goTo":
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + [f"Clj.ARun.asmGoTo {names[0]}"])
                if name == "visitJumpInsn":
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + [f"Clj.ARun.asmJump {names[0]} {names[1]}"])
                if name == "checkCast":
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + [f'Clj.ARun.asmInvoke "checkCast" [{names[0]}]'])
                if name == "invokeInterface":
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + [f'Clj.ARun.asmInvoke "invokeInterface" [{names[0]}, {names[1]}]'])
                if name == "invokeVirtual":
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + [f'Clj.ARun.asmInvoke "invokeVirtual" [{names[0]}, {names[1]}]'])
                if name == "push" and len(args) == 1:
                    binds, names = self.bind_args(args, env, ci)
                    return do_block(binds + [f'Clj.ARun.asmInvoke "push" [{names[0]}]'])
                binds, names = self.bind_args(args, env, ci)
                return do_block(binds + [f"Clj.ARun.asmInvoke {lq(name)} [{', '.join(names)}]"])
            if name == "valAt" and recv0.get("op") == "name" and recv0.get("name") == "specials":
                binds, names = self.bind_args(args, env, ci)
                fc = self.fuel_call()
                return do_block(binds + [
                    f"match {names[0]} with",
                    f'  | .sym "quote" => ConstantExprParser_new call{fc} []',
                    f'  | .sym "def" => DefExprParser_new call{fc} []',
                    f'  | .sym "var" => TheVarExprParser_new call{fc} []',
                    f'  | .sym "recur" => RecurExprParser_new call{fc} []',
                    '  | .sym "set-macro!" => pure (.jobj "clj.lean.SetMacroExprParser" [])',
                    '  | .sym "." => pure (.jobj "clj.lean.HostExprParser" [])',
                    '  | .sym "new" => pure (.jobj "clj.lean.HostExprParser" [])',
                    '  | .sym "set!" => pure (.jobj "clj.lean.SetExprParser" [])',
                    f'  | .sym "import*" => ImportExprParser_new call{fc} []',
                    f'  | .sym "clojure.core/import*" => ImportExprParser_new call{fc} []',
                    f'  | .sym "case*" => CaseExprParser_new call{fc} []',
                    '  | .sym "reify*" => pure (.jobj "clj.lean.ReifyExprParser" [])',
                    '  | .sym "deftype*" => pure (.jobj "clj.lean.DeftypeExprParser" [])',
                    f'  | .sym "do" => BodyExprParser_new call{fc} []',
                    f'  | .sym "let*" => LetExprParser_new call{fc} []',
                    f'  | .sym "loop*" => LetExprParser_new call{fc} []',
                    f'  | .sym "if" => IfExprParser_new call{fc} []',
                    f'  | .sym "monitor-enter" => MonitorEnterExprParser_new call{fc} []',
                    f'  | .sym "monitor-exit" => MonitorExitExprParser_new call{fc} []',
                    f'  | .sym "throw" => ThrowExprParser_new call{fc} []',
                    f'  | .sym "try" => TryExprParser_new call{fc} []',
                    f'  | .sym "letfn*" => LetFnExprParser_new call{fc} []',
                    "  | _ => pure Value.nil"])
            if owner == "java.util.concurrent.atomic.AtomicReference":
                tgt = self.expr(e.get("recv"), env, ci) if e.get("recv") else "pure this"
                binds, names = self.bind_args(args, env, ci)
                if self.ns == "CompilerAnalyzeGen":
                    if name == "get" and len(args) == 0:
                        return do_block([f"let r ← ({tgt})", "Clj.ARun.atomicGet r"])
                    if name == "set" and len(args) == 1:
                        return do_block([f"let r ← ({tgt})"] + binds + [f"Clj.ARun.atomicSet r {names[0]}"])
                    if name == "compareAndSet" and len(args) == 2:
                        return do_block([f"let r ← ({tgt})"] + binds + [f"Clj.ARun.atomicCompareAndSet r {names[0]} {names[1]}"])
                if name == "get" and len(args) == 0:
                    return do_block([f"let r ← ({tgt})", 'Clj.jfield r "value"'])
                if name == "set" and len(args) == 1:
                    return do_block([f"let r ← ({tgt})"] + binds + [f'Clj.jset r "value" {names[0]}'])
            if owner == "java.util.concurrent.atomic.AtomicBoolean":
                if name in ("set", "get"):
                    binds, names = self.bind_args(args, env, ci)
                    if name == "set":
                        return do_block(binds + ["pure Value.nil"])
                    return do_block(binds + ["pure (Value.bool false)"])
            recv = e.get("recv")
            target = self.expr(recv, env, ci) if recv else "pure this"
            binds, names = self.bind_args(args, env, ci)
            if name == "clone":
                return do_block([f"let r ← ({target})", "Clj.jarrayClone r"])
            if name == "toArray":
                return do_block([f"let r ← ({target})", "Clj.toArrayV r"])
            if name == "isEmpty":
                return do_block([f"let r ← ({target})", "Clj.listEmptyV r"])
            if name == "withMeta" and self.class_info((e.get("recv") or {}).get("type", "")) is None:
                return do_block([f"let r ← ({target})", "pure r"])
            if name == "applyTo" and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.xInvokeAnalyzed r {names[0]}"])
            if name == "deref" and len(args) == 0 and fld == "CONSTANTS":
                return "Clj.ARun.getConstants"
            if name == "deref" and len(args) == 0 and fld == "KEYWORDS":
                return "Clj.ARun.getKeywords"
            if name == "deref" and len(args) == 0 and fld == "VARS":
                return "Clj.ARun.getCompilerVars"
            if name == "deref" and len(args) == 0 and fld == "KEYWORD_CALLSITES":
                return "Clj.ARun.getKeywordCallsites"
            if name == "deref" and len(args) == 0 and fld == "PROTOCOL_CALLSITES":
                return "Clj.ARun.getProtocolCallsites"
            if name == "deref" and len(args) == 0 and fld == "METHOD_RETURN_CONTEXT":
                return "Clj.ARun.getMethodReturnContext"
            if name == "deref" and len(args) == 0 and fld == "IN_CATCH_FINALLY":
                return "Clj.ARun.getInCatchFinally"
            if name == "deref" and len(args) == 0 and fld == "LOOP_LOCALS":
                return "Clj.ARun.getLoopLocals"
            if name == "deref" and len(args) == 0 and fld == "LOOP_LABEL":
                return "Clj.ARun.getLoopLabel"
            if name == "deref" and len(args) == 0 and fld == "NO_RECUR":
                return "Clj.ARun.getNoRecur"
            if name == "deref" and len(args) == 0 and fld == "CLEAR_ROOT":
                return "Clj.ARun.getClearRoot"
            if name == "deref" and len(args) == 0 and fld in (
                    "SOURCE", "SOURCE_PATH", "LINE", "COLUMN"):
                return do_block([f"let r ← ({target})", 'Clj.jfield r "root"'])
            if name == "deref" and len(args) == 0 and fld in (
                    "LINE_BEFORE", "LINE_AFTER", "COLUMN_BEFORE", "COLUMN_AFTER", "COMPILE_FILES"):
                return target
            if name == "deref" and len(args) == 0 and recv0.get("type") == "clojure.lang.Var":
                tgt = self.expr(recv0, env, ci)
                return do_block([f"let r ← ({tgt})", 'Clj.jfield r "root"'])
            if name == "deref" and len(args) == 0:
                return do_block([f"let r ← ({target})", "pure Value.nil"])
            if name == "hasJavaClass" and len(args) == 0:
                return do_block([f"let r ← ({target})", "pure (Value.bool true)"])
            if name == "add" and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.conjV r {names[0]}"])
            if name == "size" and len(args) == 0:
                return do_block([f"let r ← ({target})", "Clj.javaCountV r"])
            if name == "isVariadic" and len(args) == 0:
                return do_block([f"let r ← ({target})", "let p ← Clj.jfield r \"restParm\"",
                                 "pure (Value.bool (!Clj.identicalV p Value.nil))"])
            if name == "compile":
                return do_block([f"let r ← ({target})", "pure r"])
            if name == "getCompiledClass" and len(args) == 0:
                return do_block([f"let r ← ({target})", "pure r"])
            if name == "indexOf" and len(args) == 1 and (
                    owner == "java.lang.String" or (e.get("recv") or {}).get("type") == "java.lang.String"):
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [
                    f"let i ← Clj.asLong {names[0]}",
                    "pure (Value.long (Clj.stringIndexOfChar (Clj.valueString r) i))"])
            if name == "charAt" and len(args) == 1 and (
                    owner == "java.lang.String" or (e.get("recv") or {}).get("type") == "java.lang.String"):
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [
                    f"let i ← Clj.asLong {names[0]}",
                    "pure (Value.long (Clj.stringCharAt (Clj.valueString r) i))"])
            if name == "lastIndexOf" and len(args) == 1 and (
                    owner == "java.lang.String" or (e.get("recv") or {}).get("type") == "java.lang.String"):
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [
                    f"let i ← Clj.asLong {names[0]}",
                    "pure (Value.long (Clj.stringLastIndexOf (Clj.valueString r) i))"])
            if name == "replace" and len(args) == 2:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.strReplaceV r {names[0]} {names[1]}"])
            if name in ("getNamespace", "getName") and len(args) == 0:
                fld = "ns" if name == "getNamespace" else "name"
                return do_block([f"let r ← ({target})", f"pure (Clj.symbolField r {lq(fld)})"])
            if owner == "java.util.HashMap" and name == "put" and len(args) == 2:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.assocV r {names[0]} {names[1]}"])
            if owner == "java.util.HashMap" and name == "get" and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.getV r {names[0]}"])
            if name in ("startsWith", "endsWith") and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                op = "startsWith" if name == "startsWith" else "endsWith"
                return do_block([f"let r ← ({target})"] + binds + [
                    "let s := Clj.valueString r", f"let t := Clj.valueString {names[0]}",
                    f"pure (Value.bool (s.{op} t))"])
            if owner == "clojure.asm.Type" and name == "getOpcode" and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [
                    "let t := Clj.valueString r", f"let op := Clj.valueString {names[0]}",
                    'pure (if t == "long" || t == "double" || t == "int" || t == "boolean" || t == "char" || t == "float" || t == "short" || t == "byte" then Value.str op else (if op == "ILOAD" then Value.str "ALOAD" else Value.str "ASTORE"))'])
            if owner == "clojure.lang.Namespace" and name in ("getMapping", "findInternedVar") and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                fn_name = "Namespace_getMapping" if name == "getMapping" else "Namespace_findInternedVar"
                if self.ns == "VarGen":
                    return do_block([f"let r ← ({target})"] + binds + [f"VarGen.{fn_name} (VarGen.javaCall 100) r [{names[0]}]"])
                return do_block([f"let r ← ({target})"] + binds + [f"{fn_name} call{self.fuel_call()} r [{names[0]}]"])
            if owner == "clojure.lang.Namespace" and name == "lookupAlias" and len(args) == 1:
                return "pure Value.nil"
            if name == "isPrimitive" and len(args) == 0:
                return "pure (Value.bool false)"
            if owner == "clojure.lang.Var" and name == "get" and len(args) == 0:
                return do_block([f"let r ← ({target})", 'Clj.jfield r "root"'])
            if owner == "clojure.lang.Compiler.LocalBinding" and name == "getPrimitiveType":
                return "pure Value.nil"
            if name == "isMacro" and len(args) == 0:
                return do_block([f"let r ← ({target})", 'let p ← Clj.jfield r "macro"',
                                 "pure (match p with | .bool b => Value.bool b | _ => Value.bool false)"])
            if name == "isPublic" and len(args) == 0:
                return do_block([f"let r ← ({target})", 'let p ← Clj.jfield r "isPublic"',
                                 "pure (match p with | .bool b => Value.bool b | _ => Value.bool true)"])
            if name == "getClass" and len(args) == 0:
                return do_block([f"let r ← ({target})", "pure (Clj.classOfV r)"])
            if name == "intern" and len(args) == 0:
                return do_block([f"let r ← ({target})", "pure r"])
            if name == "meta" and len(args) == 0:
                return do_block([f"let r ← ({target})", "pure Value.nil"])
            if name == "containsKey" and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.containsV r {names[0]}"])
            if name == "first" and len(args) == 0 \
               and self.class_info((e.get("recv") or {}).get("type", "")) is None:
                return do_block([f"let r ← ({target})", "Clj.firstV r"])
            if name == "next" and len(args) == 0 \
               and self.class_info((e.get("recv") or {}).get("type", "")) is None:
                return do_block([f"let r ← ({target})", "Clj.nextV r"])
            if name in ("key", "val") and len(args) == 0 \
               and owner in ("clojure.lang.IMapEntry", "clojure.lang.MapEntry"):
                i = "0" if name == "key" else "1"
                return do_block([f"let r ← ({target})", f"Clj.vectorNthV r (Value.long {i})"])
            if name == "contains" and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.containsV r {names[0]}"])
            if name == "length" and len(args) == 0:
                return do_block([f"let r ← ({target})", "Clj.javaCountV r"])
            if name == "valAt" and self.class_info((e.get("recv") or {}).get("type", "")) is None:
                binds, names = self.bind_args(args, env, ci)
                if len(names) == 1:
                    return do_block([f"let r ← ({target})"] + binds + [f"Clj.getV r {names[0]}"])
                if len(names) == 2:
                    return do_block([f"let r ← ({target})"] + binds + [f"Clj.getOrV r {names[0]} {names[1]}"])
            if name == "assoc" and len(args) == 2 and self.class_info((e.get("recv") or {}).get("type", "")) is None:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.assocV r {names[0]} {names[1]}"])
            if name == "equals" and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.equivV r {names[0]}"])
            if name == "count":
                return do_block([f"let r ← ({target})", "Clj.javaCountV r"])
            if name == "nth" and len(args) == 1 and self.class_info((e.get("recv") or {}).get("type", "")) is None:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.vectorNthV r {names[0]}"])
            if name == "cons" and len(args) == 1:
                binds, names = self.bind_args(args, env, ci)
                return do_block([f"let r ← ({target})"] + binds + [f"Clj.conjV r {names[0]}"])
            if name == "seq" and len(args) == 0 and owner in (
                    "clojure.lang.Seqable", "clojure.lang.IPersistentVector", "clojure.lang.PersistentVector") \
               and (e.get("recv") or {}).get("type") in ("clojure.lang.IPersistentVector",
                                                          "clojure.lang.PersistentVector") \
               and self.class_info("clojure.lang.PersistentVector") is None:
                return do_block([f"let r ← ({target})", "Clj.seqV r"])
            if name == "seq" and len(args) == 0:
                return do_block([f"let r ← ({target})", "Clj.seqV r"])
            if name == "isArray" and len(args) == 0:
                return "pure (Value.bool false)"
            return do_block([f"let r ← ({target})"] + binds
                            + [f"call r {lq(name)} [{', '.join(names)}]"])
        binds, names = self.bind_args(args, env, ci)
        if kind == "static":
            if owner == "clojure.lang.RT" and name == "count":
                return do_block(binds + [f"Clj.javaCountV {names[0]}"])
            if owner == "clojure.lang.RT" and name == "map":
                if len(args) == 1:
                    return do_block(binds + [f"Clj.mapFromArray {names[0]}"])
                pairs = [f"({names[i]}, {names[i+1]})" for i in range(0, len(names) - 1, 2)]
                return do_block(binds + [f"pure (Value.mapv [{', '.join(pairs)}])"])
            if owner == "clojure.lang.RT" and name == "meta":
                return "pure Value.nil"
            if owner == "clojure.lang.RT" and name == "seq":
                return do_block(binds + [f"Clj.seqV {names[0]}"])
            if owner == "clojure.lang.RT" and name == "booleanCast":
                return do_block(binds + [f"pure (Value.bool (Clj.truthy {names[0]}))"])
            if owner == "clojure.lang.RT" and name == "first":
                return do_block(binds + [f"Clj.firstV {names[0]}"])
            if owner == "clojure.lang.RT" and name == "next":
                return do_block(binds + [f"Clj.nextV {names[0]}"])
            if owner == "clojure.lang.RT" and name == "second":
                return do_block(binds + [f"Clj.secondV {names[0]}"])
            if owner == "clojure.lang.RT" and name == "third":
                return do_block(binds + [f"Clj.thirdV {names[0]}"])
            if owner == "clojure.lang.RT" and name == "fourth":
                return do_block(binds + [f"Clj.fourthV {names[0]}"])
            if owner == "clojure.lang.Util" and name == "equals":
                return do_block(binds + [f"Clj.equivV {names[0]} {names[1]}"])
            if owner == "clojure.lang.Compiler" and name == "isInline":
                return "pure Value.nil"
            if owner == "clojure.lang.Var" and name == "pushThreadBindings":
                return do_block(binds + [f"Clj.ARun.pushBindingsV {names[0]}"])
            if owner == "clojure.lang.Var" and name == "popThreadBindings":
                return "Clj.ARun.popBindingsV"
            if owner == "clojure.lang.Compiler" and name == "registerKeyword":
                return do_block(binds + [f"KeywordExpr_new call{self.fuel_call()} [{names[0]}]"])
            if owner == "clojure.lang.Compiler" and name in ("lineDeref", "columnDeref"):
                return "pure (Value.long 0)"
            if owner == "clojure.lang.Compiler" and name == "macroexpand1":
                return do_block(binds + [f"Compiler_macroexpand1 call{self.fuel_call()} [{names[0]}]"])
            if owner == "clojure.lang.StringSeq" and name == "create":
                binds, names = self.bind_args(args, env, ci)
                return do_block(binds + [f"Clj.seqV {names[0]}"])
            if owner == "clojure.lang.ArraySeq" and name == "createFromObject":
                binds, names = self.bind_args(args, env, ci)
                return do_block(binds + [f"Clj.seqV {names[0]}"])
            if name == "entrySet" and len(args) == 0:
                return do_block([f"let r ← ({target})", "Clj.seqV r"])
            if owner == "clojure.lang.RT" and name == "assoc":
                return do_block(binds + [f"Clj.assocV {names[0]} {names[1]} {names[2]}"])
            if owner == "clojure.lang.RT" and name == "get" and len(args) == 2:
                return do_block(binds + [f"Clj.getV {names[0]} {names[1]}"])
            if owner == "clojure.lang.PersistentList" and name == "create":
                return do_block(binds + [f"Clj.listFromValue {names[0]}"])
            if owner == "clojure.lang.PersistentHashSet" and name == "createWithCheck":
                return do_block(binds + [f"Clj.setFromList {names[0]}"])
            if owner == "clojure.lang.RT" and name == "set":
                return do_block(binds + [f"Clj.setFromList {names[0]}"])
            if owner == "clojure.lang.RT" and name == "list":
                return do_block(binds + [f"Clj.listV [{', '.join(names)}]"])
            if owner == "clojure.lang.LispReader" and name == "read":
                return do_block(binds + [f"Clj.readerReadOne {names[0]}"])
            if owner == "clojure.lang.LispReader" and name == "readDelimitedList":
                return do_block(binds + [f"Clj.readerReadDelimited {names[1]} {names[0]}"])
            if owner == "clojure.lang.LispReader" and name == "ensurePending":
                return "pure Value.nil"
            if owner == "clojure.lang.LazilyPersistentVector" and name in ("create", "createOwning"):
                return do_block(binds + [f"Clj.vecFrom {names[0]}"])
            if owner == "clojure.lang.Compiler" and name == "registerConstant":
                binds, names = self.bind_args(args, env, ci)
                return do_block(binds + [f"Clj.ARun.registerConstantV {names[0]}"])
            owner_ci = self.class_info(owner)
            if owner_ci is not None:
                cands = owner_ci.overloads.get((name, len(args)), [])
                mn, m = None, None
                if len(cands) == 1:
                    mn, m, _ = cands[0]
                elif len(cands) > 1:
                    if owner == "clojure.lang.Compiler.NewInstanceExpr" and name == "gatherMethods" and len(args) == 2 \
                       and args[1].get("op") == "call" and args[1].get("name") == "seq":
                        for cand in cands:
                            if "iseq" in cand[2][1].lower():
                                mn, m, _ = cand
                                break
                    argtypes = [str(a.get("type", "")).split(".")[-1].lower() for a in args]
                    def compatible(param, at):
                        ps = param.split(".")[-1].lower()
                        return ps in at or at in ps
                    if mn is None:
                        for cand in cands:
                            if all(compatible(cand[2][i], argtypes[i]) for i in range(len(argtypes))):
                                mn, m, _ = cand
                                break
                    if mn is None:
                        mn, m, _ = cands[0]
                if mn is not None and m is not None and "static" in m.get("modifiers", []):
                    call_expr = f"{mn} call{self.fuel_call()} [{', '.join(names)}]"
                    if owner == "clojure.lang.Compiler.NewInstanceExpr" and name in ("gatherMethods", "interfaceNames", "slashname", "compileStub") and names:
                        call_expr = f"Clj.ARun.withValueContext {lq(name)} {names[-1]} ({call_expr})"
                    return do_block(binds + [call_expr])
            self.externals.append(f"static {owner}/{name}")
            return do_block(binds + [f'Clj.externalV "unmodeled static: {owner}/{name}"'])
        if kind == "constructor":
            sup = self.class_info(owner)
            ctor = self.constructor(sup, len(args)) if sup else None
            if owner == "java.lang.Object" or ctor is None:
                return "pure this"
            return do_block(binds + [f"{ctor} call{self.fuel_call()} this [{', '.join(names)}]"])
        raise Unsupported(f"call kind {kind}")

    def new_expr(self, e, env, ci):
        cls = e["class"]
        if cls == "java.util.ArrayList":
            return "pure (Value.vec [])"
        if cls == "clojure.lang.PersistentArrayMap":
            return "pure (Value.mapv [])"
        if cls.startswith("java.util.HashMap") or cls.startswith("java.util.IdentityHashMap") or cls.startswith("java.util.TreeMap"):
            return "pure (Value.mapv [])"
        if cls.startswith("java.util.HashSet"):
            return "pure (Value.setv [])"
        if cls in ("java.util.IdentityHashMap", "java.util.HashMap", "java.util.TreeMap"):
            return "pure (Value.mapv [])"
        if cls == "clojure.asm.commons.GeneratorAdapter":
            binds, names = self.bind_args(e.get("args", []), env, ci)
            return do_block(binds + [f'let _ ← Clj.ARun.classMethod {names[1]}',
                                     f'let _ ← Clj.ARun.asmMethodHeader {names[0]} {names[1]}',
                                     'pure (Value.jobj "clojure.asm.commons.GeneratorAdapter" [])'])
        if cls == "clojure.asm.commons.Method":
            binds, names = self.bind_args(e.get("args", []), env, ci)
            n1 = names[1] if len(names) > 1 else "Value.nil"
            n2 = names[2] if len(names) > 2 else "Value.nil"
            return do_block(binds + [f"Clj.ARun.asmMethod {names[0]} {n1} {n2}"])
        if cls == "clojure.lang.Compiler.PathNode":
            return f'pure (Value.jobj {lq(cls)} [])'
        if cls == "clojure.lang.Compiler.LocalBindingExpr":
            binds, names = self.bind_args(e.get("args", []), env, ci)
            return do_block(binds + [f'pure (Value.jobj {lq(cls)} [("b", {names[0]}), ("tag", {names[1]}), ("shouldClear", Value.bool false), ("clearPath", Value.nil), ("clearRoot", Value.nil)])'])
        if cls == "java.util.concurrent.atomic.AtomicBoolean":
            binds, names = self.bind_args(e.get("args", []), env, ci)
            return do_block(binds + [f"pure {names[0]}"])
        if cls == "clojure.lang.Var.Unbound":
            binds, names = self.bind_args(e.get("args", []), env, ci)
            return do_block(binds + [f"pure (Value.jobj \"clojure.lang.Var.Unbound\" [(\"v\", {names[0]})])"])
        if cls == "clojure.lang.Compiler.CaseExpr":
            binds, names = self.bind_args(e.get("args", []), env, ci)
            return do_block(binds + [f'pure (Value.jobj {lq(cls)} [("expr", {names[2]}), ("defaultExpr", {names[7]}), ("thens", {names[9]})])'])
        if cls == "clojure.lang.Compiler.QualifiedMethodExpr":
            binds, names = self.bind_args(e.get("args", []), env, ci)
            return do_block(binds + [f'pure (Value.jobj {lq(cls)} [("c", {names[0]}), ("sym", {names[1]}), ("kind", Value.kw "STATIC")])'])
        target = self.class_info(cls)
        if target is None:
            self.externals.append(f"new {cls}")
            return f'Clj.externalV "unmodeled new: {cls}"'
        binds, names = self.bind_args(e.get("args", []), env, ci)
        return do_block(binds + [f"{target.simple}_new call{self.fuel_call()} [{', '.join(names)}]"])

    def assign(self, e, env, ci):
        lhs, rhs = e["lhs"], e["rhs"]
        if lhs.get("op") == "select" and lhs["expr"].get("op") == "name" and lhs["expr"].get("name") == "this":
            v = self.expr(rhs, env, ci)
            return do_block([f"let v ← ({v})", f"Clj.jset this {lq(lhs['name'])} v"])
        if lhs.get("op") == "name" and lhs.get("kind") == "FIELD":
            v = self.expr(rhs, env, ci)
            return do_block([f"let v ← ({v})", f"Clj.jset this {lq(lhs['name'])} v"])
        if lhs.get("op") == "select" and lhs.get("kind") == "FIELD":
            base = lhs.get("expr", {})
            v = self.expr(rhs, env, ci)
            if base.get("op") == "name" and base.get("name") in env:
                nm = env[base["name"]]
                return do_block([f"let v ← ({v})",
                                 f"{nm} := (← (Clj.jset {nm} {lq(lhs['name'])} v))", "pure v"])
            obj = self.expr(base, env, ci)
            return do_block([f"let o ← ({obj})", f"let v ← ({v})",
                             f"Clj.jset o {lq(lhs['name'])} v"])
        if lhs.get("op") == "name" and lhs.get("name") in env and lhs.get("name") in self.mutables:
            name = env[lhs["name"]]
            v = self.expr(rhs, env, ci)
            return do_block([f"let v ← ({v})", f"{name} := v", "pure v"])
        if lhs.get("op") == "array-get":
            a = self.expr(lhs["array"], env, ci)
            i = self.expr(lhs["index"], env, ci)
            v = self.expr(rhs, env, ci)
            return do_block([f"let a ← ({a})", f"let i ← ({i})", f"let v ← ({v})",
                             "Clj.jarraySet a i v"])
        raise Unsupported(f"assignment to {lhs.get('op')}")

    def binary(self, e, env, ci):
        op, t = e.get("operator"), e.get("type")
        left, right = e["left"], e["right"]
        if op in ("CONDITIONAL_AND", "CONDITIONAL_OR"):
            a = self.expr(left, env, ci)
            b = self.expr(right, env, ci)
            xv, pv, yv, qv = self.tmp("andx"), self.tmp("andp"), self.tmp("andy"), self.tmp("andq")
            if op == "CONDITIONAL_AND":
                return (f"(do\n  let {xv} ← ({a})\n  let {pv} ← Clj.asBool {xv}\n  if {pv} then\n"
                        f"    (do\n      let {yv} ← ({b})\n      let {qv} ← Clj.asBool {yv}\n      pure (Value.bool {qv}))\n"
                        f"  else pure (Value.bool false))")
            return (f"(do\n  let {xv} ← ({a})\n  let {pv} ← Clj.asBool {xv}\n  if {pv} then\n"
                    f"    pure (Value.bool true)\n  else\n"
                    f"    (do\n      let {yv} ← ({b})\n      let {qv} ← Clj.asBool {yv}\n      pure (Value.bool {qv})))")
        binds, names = self.bind_args([left, right], env, ci)
        a, b = names
        if op in ("EQUAL_TO", "NOT_EQUAL_TO"):
            eq = f"Clj.identicalV {a} {b}"
            if op == "NOT_EQUAL_TO":
                eq = f"(!{eq})"
            return do_block(binds + [f"pure (Value.bool ({eq}))"])
        if op in ("LESS_THAN", "GREATER_THAN", "LESS_THAN_EQUAL", "GREATER_THAN_EQUAL") and t in ("int", "long", "boolean"):
            fn = {"LESS_THAN": "Clj.lt", "GREATER_THAN": "Clj.gt",
                  "LESS_THAN_EQUAL": "Clj.lte", "GREATER_THAN_EQUAL": "Clj.gte"}[op]
            return do_block(binds + [f"{fn} {a} {b}"])
        if op == "PLUS" and t == "java.lang.String":
            gen = [f"let x := {a}", f"let y := {b}",
                   "let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x \"toString\" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then \"true\" else \"false\")) | Value.nil => pure (Value.str \"null\") | _ => pure x)",
                   "let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y \"toString\" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then \"true\" else \"false\")) | Value.nil => pure (Value.str \"null\") | _ => pure y)",
                   "Clj.strConcat xs ys"]
            return do_block(binds + gen)
        def opcode_name(x):
            if isinstance(x, dict) and x.get("op") == "name" and x.get("kind") == "FIELD":
                return x.get("name")
            if isinstance(x, dict) and x.get("op") == "select" and x.get("kind") == "FIELD":
                return x.get("name")
            return None
        def acc_expr(x):
            if isinstance(x, dict) and x.get("op") == "name" and x.get("kind") == "FIELD":
                n = x.get("name") or ""
                return n if n.startswith("ACC_") else None
            if isinstance(x, dict) and x.get("op") == "select" and x.get("kind") == "FIELD":
                n = x.get("name") or ""
                return n if n.startswith("ACC_") else None
            if isinstance(x, dict) and x.get("op") == "binary" and x.get("operator") == "PLUS":
                a, b = acc_expr(x.get("left")), acc_expr(x.get("right"))
                if a and b:
                    return a + "+" + b
            return None
        if t == "int" and op == "PLUS":
            acc = acc_expr(e)
            if acc:
                return f'pure (Value.str {lq(acc)})'
        if op in ("XOR", "PLUS", "MINUS", "MULTIPLY", "LEFT_SHIFT", "RIGHT_SHIFT",
                  "UNSIGNED_RIGHT_SHIFT", "AND", "DIVIDE", "REMAINDER") and t == "int":
            fn = {"XOR": "Clj.intXor", "PLUS": "Clj.intAdd", "MINUS": "Clj.intSub",
                  "MULTIPLY": "Clj.intMul", "LEFT_SHIFT": "Clj.intShl",
                  "RIGHT_SHIFT": "Clj.intShr", "UNSIGNED_RIGHT_SHIFT": "Clj.intUshr",
                  "AND": "Clj.intAnd", "DIVIDE": "Clj.intDiv", "REMAINDER": "Clj.intRem"}[op]
            return do_block(binds + [f"{fn} {a} {b}"])
        raise Unsupported(f"binary {op} ({t})")

    def unary(self, e, env, ci):
        op, t = e.get("operator"), e.get("type")
        inner = e["expr"]
        if op in ("PREFIX_INCREMENT", "POSTFIX_INCREMENT", "PREFIX_DECREMENT", "POSTFIX_DECREMENT") \
           and inner.get("op") == "name" and inner.get("name") in env \
           and inner["name"] in self.mutables:
            name = env[inner["name"]]
            fn = "Clj.intAdd" if "INCREMENT" in op else "Clj.intSub"
            if op.startswith("PREFIX"):
                return do_block([f"{name} := (← ({fn} {name} (Value.long 1)))", f"pure {name}"])
            return do_block([f"let old := {name}", f"{name} := (← ({fn} {name} (Value.long 1)))", "pure old"])
        v = self.expr(e["expr"], env, ci)
        if op in ("NOT", "LOGICAL_COMPLEMENT"):
            return do_block([f"let x ← ({v})", "let b ← Clj.asBool x", "pure (Value.bool (!b))"])
        if op in ("PREFIX_INCREMENT", "POSTFIX_INCREMENT", "PREFIX_DECREMENT", "POSTFIX_DECREMENT"):
            return "pure Value.nil"
        if op == "UNARY_PLUS":
            return v
        if op == "UNARY_MINUS" and t in ("int", "long"):
            return do_block([f"let x ← ({v})", "let n ← Clj.asLong x",
                             "pure (Value.long " + ("(Clj.i32 (-n))" if t == "int" else "(-n)") + ")"])
        raise Unsupported(f"unary {op}")

    def has_control(self, node):
        if isinstance(node, dict):
            if node.get("op") in ("return", "throw", "break", "continue"):
                return True
            return any(self.has_control(v) for v in node.values())
        if isinstance(node, list):
            return any(self.has_control(v) for v in node)
        return False

    def stmts_of(self, node):
        if node is None:
            return []
        if node.get("op") == "block":
            return node.get("stmts", [])
        return [node]

    def collect_mutables(self, node):
        out = set()

        def walk(v):
            if isinstance(v, dict):
                if v.get("op") in ("assign", "assign-op"):
                    lhs = v.get("lhs", {})
                    if lhs.get("op") == "name" and lhs.get("kind") in ("LOCAL_VARIABLE", "PARAMETER"):
                        out.add(lhs["name"])
                    if lhs.get("op") == "array-get" and lhs.get("array", {}).get("op") == "name":
                        out.add(lhs["array"]["name"])
                    if lhs.get("op") == "select" and lhs.get("expr", {}).get("op") == "name" \
                       and lhs["expr"].get("name") not in ("this",):
                        out.add(lhs["expr"]["name"])
                if v.get("op") == "for":
                    for init in v.get("init", []):
                        if init.get("op") == "var":
                            out.add(init["name"])
                        if init.get("op") in ("assign", "assign-op"):
                            lhs = init.get("lhs", {})
                            if lhs.get("op") == "name" and lhs.get("kind") in ("LOCAL_VARIABLE", "PARAMETER"):
                                out.add(lhs["name"])
                for x in v.values():
                    walk(x)
            elif isinstance(v, list):
                for x in v:
                    walk(x)

        walk(node)
        out.add("ret")
        return out

    def hoist_assigns(self, node, env, ci, pre):
        if isinstance(node, dict):
            if node.get("op") == "assign":
                lhs = node.get("lhs", {})
                if lhs.get("op") == "name" and lhs.get("name") in env \
                   and lhs["name"] in self.mutables:
                    nm = env[lhs["name"]]
                    rhs = self.expr(node["rhs"], env, ci)
                    pre.append(f"{nm} := (← ({rhs}))")
                    return {"op": "name", "name": lhs["name"], "kind": "LOCAL_VARIABLE",
                            "static": False, "type": lhs.get("type", "")}
            return {k: self.hoist_assigns(v, env, ci, pre) for k, v in node.items()}
        if isinstance(node, list):
            return [self.hoist_assigns(v, env, ci, pre) for v in node]
        return node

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
            mut = s["name"] in self.mutables
            if mut and name in self.used_names:
                self.var_id += 1
                name = f"{name}_{self.var_id}"
            self.used_names.add(name)
            inner = dict(env)
            inner[s["name"]] = name
            if s.get("init") is None:
                init = f"let mut {name} := {arr_default(s['type'])}" if mut else f"let {name} := {arr_default(s['type'])}"
            elif mut:
                init = f"let mut {name} := (← ({self.expr(s['init'], env, ci)}))"
            else:
                init = f"let {name} ← ({self.expr(s['init'], env, ci)})"
            return do_block([init, self.seq(rest, inner, ci, ctor, fallthrough)])
        if op == "expr":
            inner = s.get("expr", {})
            if inner.get("op") == "call" and inner.get("kind") == "constructor":
                return do_block([f"let this ← ({self.expr(inner, env, ci)})",
                                 self.seq(rest, env, ci, ctor, fallthrough)])
            if inner.get("op") == "call" and inner.get("kind") == "static" and \
               inner.get("owner") == "java.lang.System" and inner.get("name") == "arraycopy":
                args = inner.get("args", [])
                if len(args) == 5 and args[2].get("op") == "name":
                    binds, names = self.bind_args(args, env, ci)
                    dst = env.get(args[2]["name"])
                    if dst is None:
                        raise Unsupported("arraycopy destination is not a local")
                    if args[2]["name"] in self.mutables:
                        assign_dst = f"{dst} := (← (Clj.arraycopy {names[0]} sp {names[2]} dp ln))"
                    else:
                        assign_dst = f"let {dst} ← Clj.arraycopy {names[0]} sp {names[2]} dp ln"
                    stmt = do_block(binds + [
                        f"let sp ← Clj.asLong {names[1]}",
                        f"let dp ← Clj.asLong {names[3]}",
                        f"let ln ← Clj.asLong {names[4]}",
                        assign_dst])
                    return do_block([stmt, self.seq(rest, env, ci, ctor, fallthrough)])
                raise Unsupported("System.arraycopy form")
            if inner.get("op") == "unary" and inner.get("operator") in (
                    "PREFIX_INCREMENT", "POSTFIX_INCREMENT", "PREFIX_DECREMENT", "POSTFIX_DECREMENT"):
                ue = inner.get("expr", {})
                if ue.get("op") == "name" and ue.get("name") in env and ue["name"] in self.mutables:
                    name = env[ue["name"]]
                    fn = "Clj.intAdd" if "INCREMENT" in inner["operator"] else "Clj.intSub"
                    return do_block([f"{name} := (← ({fn} {name} (Value.long 1)))",
                                     self.seq(rest, env, ci, ctor, fallthrough)])
            if inner.get("op") in ("assign", "assign-op"):
                lhs = inner.get("lhs", {})
                if lhs.get("op") == "array-get" and lhs["array"].get("op") == "select" \
                   and lhs["array"].get("expr", {}).get("op") == "name" \
                   and lhs["array"]["expr"].get("name") in env \
                   and lhs["array"]["expr"]["name"] in self.mutables:
                    base = env[lhs["array"]["expr"]["name"]]
                    field = lhs["array"]["name"]
                    oexpr = self.expr(lhs["array"]["expr"], env, ci)
                    i = self.expr(lhs["index"], env, ci)
                    v = self.expr(inner["rhs"], env, ci)
                    return do_block([
                        f"let o ← ({oexpr})", f"let a ← Clj.jfield o {lq(field)}",
                        f"let i ← ({i})", f"let v ← ({v})",
                        f"let a' ← Clj.jarraySet a i v",
                        f"let o' ← Clj.jset o {lq(field)} a'",
                        f"{base} := o'",
                        self.seq(rest, env, ci, ctor, fallthrough)])
                if lhs.get("op") == "array-get" and lhs["array"].get("op") == "name" and lhs["array"]["name"] in env:
                    name = env[lhs["array"]["name"]]
                    if lhs["array"]["name"] in self.mutables:
                        stmt = f"{name} := (← ({self.assign(inner, env, ci)}))"
                    else:
                        stmt = f"let {name} ← ({self.assign(inner, env, ci)})"
                elif lhs.get("op") == "name" and lhs.get("name") in env:
                    name = env[lhs["name"]]
                    mut = lhs["name"] in self.mutables
                    if inner.get("op") == "assign":
                        if mut:
                            stmt = f"{name} := (← ({self.expr(inner['rhs'], env, ci)}))"
                        else:
                            stmt = f"let {name} ← ({self.expr(inner['rhs'], env, ci)})"
                    else:
                        rh = self.expr(inner["rhs"], env, ci)
                        if inner.get("operator") == "PLUS_ASSIGNMENT" and lhs.get("type") == "java.lang.String":
                            if mut:
                                stmt = do_block([f"let v ← ({rh})", f"{name} := (← (Clj.strConcat {name} v))"])
                            else:
                                stmt = do_block([f"let v ← ({rh})", f"let {name} ← (Clj.strConcat {name} v)"])
                        else:
                            fn = {"XOR_ASSIGNMENT": "Clj.intXor", "PLUS_ASSIGNMENT": "Clj.intAdd",
                                  "MINUS_ASSIGNMENT": "Clj.intSub", "MULTIPLY_ASSIGNMENT": "Clj.intMul"}.get(inner.get("operator"))
                            if fn is None:
                                raise Unsupported(f"compound assignment {inner.get('operator')}")
                            if mut:
                                stmt = do_block([f"let v ← ({rh})", f"{name} := (← ({fn} {name} v))"])
                            else:
                                stmt = do_block([f"let v ← ({rh})", f"let {name} ← ({fn} {name} v)"])
                elif lhs.get("op") == "select" and lhs.get("kind") == "FIELD" \
                     and lhs.get("expr", {}).get("name") != "this":
                    base = lhs["expr"]
                    v = self.expr(inner["rhs"], env, ci)
                    if base.get("op") == "name" and base.get("name") in env:
                        nm = env[base["name"]]
                        stmt = do_block([f"let v ← ({v})",
                                         f"{nm} := (← (Clj.jset {nm} {lq(lhs['name'])} v))"])
                    else:
                        obj = self.expr(base, env, ci)
                        stmt = do_block([f"let o ← ({obj})", f"let v ← ({v})",
                                         f"let _ ← (Clj.jset o {lq(lhs['name'])} v)"])
                elif (lhs.get("op") == "select" and lhs.get("expr", {}).get("name") == "this") or \
                     (lhs.get("op") == "name" and lhs.get("kind") == "FIELD"):
                    stmt = f"let this ← ({self.assign(inner, env, ci)})"
                else:
                    stmt = f"let _ ← ({self.expr(inner, env, ci)})"
            else:
                stmt = f"let _ ← ({self.expr(inner, env, ci)})"
            return do_block([stmt, self.seq(rest, env, ci, ctor, fallthrough)])
        if op == "return":
            if self.loop_return_stack:
                done, result = self.loop_return_stack[-1]
                v = self.expr(s["expr"], env, ci) if s.get("expr") is not None else "pure Value.nil"
                return do_block([f"{result} := (← ({v}))", f"{done} := true", "pure ()"])
            if self.loop_depth > 0:
                return do_block(['let _ ← (Clj.externalV "Java return inside loop")'])
            if s.get("expr") is None:
                return "pure this" if ctor else "pure Value.nil"
            return self.expr(s["expr"], env, ci)
        if op == "if":
            pre = []
            cond = self.expr(self.hoist_assigns(s["cond"], env, ci, pre), env, ci)
            tail = self.seq(rest, env, ci, ctor, fallthrough)

            def branch(x):
                if not x:
                    return []
                return x.get("stmts", []) if x.get("op") == "block" else [x]

            then_stmts = branch(s["then"])
            else_stmts = branch(s.get("else"))
            cv, bv = self.tmp("condv"), self.tmp("condb")
            if not self.has_control(then_stmts) and not self.has_control(else_stmts):
                then = self.seq(then_stmts, env, ci, ctor, "pure ()")
                els = self.seq(else_stmts, env, ci, ctor, "pure ()")
                return do_block(pre + [f"let {cv} ← ({cond})", f"let {bv} ← Clj.asBool {cv}",
                                       f"if {bv} then\n{indent(then, 2)}\nelse\n{indent(els, 2)}",
                                       self.seq(rest, env, ci, ctor, fallthrough)])
            then = self.seq(then_stmts, env, ci, ctor, tail)
            els = self.seq(else_stmts, env, ci, ctor, tail)
            return do_block(pre + [f"let {cv} ← ({cond})", f"let {bv} ← Clj.asBool {cv}",
                                   f"if {bv} then\n{indent(then, 2)}\nelse\n{indent(els, 2)}"])
        if op == "for":
            inner_env = dict(env)
            lines = []
            for iv in s.get("init", []):
                if iv.get("op") == "var":
                    nm = safe(iv["name"])
                    if nm in self.used_names:
                        self.var_id += 1
                        nm = f"{nm}_{self.var_id}"
                    self.used_names.add(nm)
                    inner_env[iv["name"]] = nm
                    if iv.get("init") is None:
                        lines.append(f"let mut {nm} := {arr_default(iv['type'])}")
                    else:
                        lines.append(f"let mut {nm} := (← ({self.expr(iv['init'], env, ci)}))")
                else:
                    init = iv
                    if iv.get("op") == "expr" and iv.get("expr", {}).get("op") in ("assign", "assign-op"):
                        init = iv.get("expr")
                    lhs = init.get("lhs", {}) if init.get("op") in ("assign", "assign-op") else {}
                    if init.get("op") == "assign" and lhs.get("op") == "name" \
                       and lhs.get("name") in env and lhs.get("name") in self.mutables:
                        nm = env[lhs["name"]]
                        lines.append(f"{nm} := (← ({self.expr(init['rhs'], env, ci)}))")
                    else:
                        lines.append(f"let _ ← ({self.expr(iv, env, ci)})")
            body_stmts = self.stmts_of(s["body"])
            upd = [{"op": "expr", "expr": u} for u in s.get("update", [])]
            self.loop_depth += 1
            body = self.seq(body_stmts + upd, inner_env, ci, ctor, "pure ()")
            self.loop_depth -= 1
            cond = self.expr(s["cond"], inner_env, ci)
            self.loop_id += 1
            done = f"done{self.loop_id}"
            cv, bv = self.tmp("condv"), self.tmp("condb")
            while_body = do_block([
                f"let {cv} ← ({cond})", f"let {bv} ← Clj.asBool {cv}",
                f"if {bv} then\n{indent(body, 2)}\nelse\n  {done} := true"])
            loop = do_block([f"let mut {done} := false",
                             f"while !{done} do\n{indent(while_body, 2)}"])
            return do_block(lines + [loop, self.seq(rest, env, ci, ctor, fallthrough)])
        if op == "while":
            body_stmts = self.stmts_of(s["body"])
            returns = self.has_control(body_stmts)
            self.loop_id += 1
            done = f"done{self.loop_id}"
            result = f"result{self.loop_id}"
            if returns:
                self.loop_return_stack.append((done, result))
            self.loop_depth += 1
            body = self.seq(body_stmts, env, ci, ctor, "pure ()")
            self.loop_depth -= 1
            if returns:
                self.loop_return_stack.pop()
            cond_ir = s["cond"]
            pre = []
            if cond_ir.get("op") == "binary" and cond_ir.get("operator") in ("EQUAL_TO", "NOT_EQUAL_TO"):
                left, right = cond_ir.get("left"), cond_ir.get("right")
                if left and left.get("op") == "assign":
                    lhs = left.get("lhs") or {}
                    if lhs.get("op") == "name" and lhs.get("name") in env and lhs.get("name") in self.mutables:
                        nm = env[lhs["name"]]
                        val = self.expr(left.get("rhs"), env, ci)
                        rv = self.expr(right, env, ci)
                        pre.append(f"{nm} := (← ({val}))")
                        cmp = "!" if cond_ir.get("operator") == "NOT_EQUAL_TO" else ""
                        cond = f"(do\n  let r ← ({rv})\n  pure (Value.bool ({cmp}Clj.identicalV {nm} r)))"
                    else:
                        cond = self.expr(cond_ir, env, ci)
                else:
                    cond = self.expr(cond_ir, env, ci)
            else:
                cond = self.expr(cond_ir, env, ci)
            cv, bv = self.tmp("condv"), self.tmp("condb")
            if returns:
                while_body = do_block(pre + [
                    f"let {cv} ← ({cond})", f"let {bv} ← Clj.asBool {cv}",
                    f"if !{done} && {bv} then\n{indent(body, 2)}\nelse\n  {done} := true"])
                loop = do_block([f"let mut {done} := false", f"let mut {result} := Value.nil",
                                 f"while !{done} do\n{indent(while_body, 2)}"])
                return do_block([loop,
                                 f"if {done} then pure {result} else {self.seq(rest, env, ci, ctor, fallthrough)}"])
            while_body = do_block(pre + [
                f"let {cv} ← ({cond})", f"let {bv} ← Clj.asBool {cv}",
                f"if {bv} then\n{indent(body, 2)}\nelse\n  {done} := true"])
            loop = do_block([f"let mut {done} := false",
                             f"while !{done} do\n{indent(while_body, 2)}"])
            return do_block([loop, self.seq(rest, env, ci, ctor, fallthrough)])
        if op == "for-each":
            src = self.expr(s["expr"], env, ci)
            vnode = s["var"]
            nm = safe(vnode["name"])
            inner_env = dict(env)
            inner_env[vnode["name"]] = nm
            self.loop_depth += 1
            body = self.seq(self.stmts_of(s["body"]), inner_env, ci, ctor, "pure ()")
            self.loop_depth -= 1
            self.loop_id += 1
            xs, idx = f"xs{self.loop_id}", f"idx{self.loop_id}"
            loop = do_block([
                f"let srcv ← ({src})",
                f"let {xs} ← Clj.seqList srcv",
                f"let mut {idx} := 0",
                f"while {idx} < {xs}.length do",
                indent(do_block([
                    (f"let mut {nm} := {xs}.getD {idx} Value.nil"
                     if vnode["name"] in self.mutables else f"let {nm} := {xs}.getD {idx} Value.nil"),
                    body, f"{idx} := {idx} + 1"]), 2)])
            return do_block([loop, self.seq(rest, env, ci, ctor, fallthrough)])
        if op in ("break", "continue"):
            if getattr(self, "switch_depth", 0) > 0:
                return "pure ()"
            return do_block([f'let _ ← (Clj.externalV "Java {op}")'])
        if op == "switch":
            sv = self.tmp("switchv")
            cases = s.get("cases", [])
            default = [c for c in cases if c.get("is-default")]
            normal = [c for c in cases if not c.get("is-default")]
            self.switch_depth = getattr(self, "switch_depth", 0) + 1
            pre = [f"let {sv} ← ({self.expr(s['expr'], env, ci)})"]
            chain = self.seq((default[0].get("stmts", []) if default else []), env, ci, ctor, fallthrough)
            for c in reversed(normal):
                body = self.seq(c.get("stmts", []), env, ci, ctor, "pure ()")
                conds = []
                for lab in c.get("labels", []):
                    lv = self.tmp("labelv")
                    pre.append(f"let {lv} ← ({self.expr(lab, env, ci)})")
                    conds.append(f"Clj.identicalV {sv} {lv}")
                cond = " || ".join(conds) if conds else "false"
                chain = f"if {cond} then\n{indent(body, 2)}\nelse\n{indent(chain, 2)}"
            self.switch_depth -= 1
            return do_block(pre + [chain, self.seq(rest, env, ci, ctor, fallthrough)])
        if op == "try":
            body = s.get("body", {})
            stmts = body.get("stmts", []) if body.get("op") == "block" else [body]
            return self.seq(stmts + rest, env, ci, ctor, fallthrough)
        if op == "throw":
            expr = s.get("expr") or {}
            desc = self.describe_ir(expr)
            line = s.get("line")
            if line is None:
                line = ci.raw.get("line")
            msg = f"Clj.externalV {lq(f'Java throw at line {line}: {desc}')}"
            if self.loop_depth > 0:
                return do_block([f"let _ ← ({msg})"])
            return msg
        if op == "empty":
            return self.seq(rest, env, ci, ctor, fallthrough)
        raise Unsupported(f"statement {op} at line {s.get('line')}")

    # ---------------------------------------------------------------- methods

    def tmp(self, base):
        self.var_id += 1
        return f"{base}{self.var_id}"

    def error_expr(self, msg):
        return f"ARun.err {msg}" if self.stateful else f".error {msg}"

    def method_text(self, n, m, ci):
        if ci.name == "clojure.lang.Compiler.RecurExpr.Parser" and m.get("name") == "parse":
            if self.fuel_methods:
                self.cur_fuel = "fuel'"
                return ("def RecurExprParser_parse (call : Value → String → List Value → ARun Value) "
                        "(fuel : Nat) (this : Value) (args : List Value) : ARun Value :=\n"
                        "  match fuel with\n"
                        "  | 0 => ARun.err .fuel\n"
                        "  | fuel' + 1 => do\n"
                        "    if args.length != 2 then\n"
                        "      ARun.err (.arity \"clojure.lang.Compiler.RecurExpr.Parser/parse\" args.length)\n"
                        "    else\n"
                        "      let context := args.getD 0 Value.nil\n"
                        "      let form := args.getD 1 Value.nil\n"
                        "      let rest ← Clj.nextV form\n"
                        "      let xs ← Clj.seqList rest\n"
                        "      let ae ← xs.mapM (fun x => Compiler_analyze_2 call fuel' [Value.kw \"EXPRESSION\", x])\n"
                        "      let ll ← Clj.ARun.recurLoopLocalsFor ae.length\n"
                        "      RecurExpr_new call fuel' [ll, Value.vec ae, Value.long 0, Value.long 0, Value.nil]\n")
            return ("partial def RecurExprParser_parse (call : Value → String → List Value → ARun Value) "
                    "(this : Value) (args : List Value) : ARun Value := do\n"
                    "  if args.length != 2 then\n"
                    "    ARun.err (.arity \"clojure.lang.Compiler.RecurExpr.Parser/parse\" args.length)\n"
                    "  else\n"
                    "    let context := args.getD 0 Value.nil\n"
                    "    let form := args.getD 1 Value.nil\n"
                    "    let rest ← Clj.nextV form\n"
                    "    let xs ← Clj.seqList rest\n"
                    "    let ae ← xs.mapM (fun x => Compiler_analyze_2 call [Value.kw \"EXPRESSION\", x])\n"
                    "    let ll ← Clj.ARun.recurLoopLocalsFor ae.length\n"
                    "    RecurExpr_new call [ll, Value.vec ae, Value.long 0, Value.long 0, Value.nil]\n")
        self.mutables = self.collect_mutables(m.get("body")) if m.get("body") else set()
        self.loop_id = 0
        self.loop_depth = 0
        self.loop_return_stack = []
        self.used_names = set()
        is_static = "static" in m["modifiers"]
        is_ctor = m.get("constructor", False)
        self.cur_fuel = "fuel'"
        head = "partial def" if (self.partial_methods or n in self.recursive_methods) and not is_ctor else "def"
        if self.fuel_methods:
            if not is_ctor:
                head = "def"
                self.cur_fuel = "fuel'"
            else:
                self.cur_fuel = "fuel"
        rt = "ARun Value" if self.stateful else "Run Value"
        ct = f"Value → String → List Value → {rt}"
        sig = f"{head} {n} (call : {ct}){self.fuel_signature()}"
        if not is_static:
            sig += " (this : Value)"
        sig += f" (args : List Value) : {rt} := do"
        lines = [sig, f"  if args.length != {len(m['params'])} then",
                 "    " + self.error_expr(f'(.arity {lq(ci.name + "/" + m["name"])} args.length)'), "  else"]
        env = {}
        for i, p in enumerate(m["params"]):
            nm = safe(p["name"])
            if nm in ("args", "call", "this"):
                nm = nm + "_"
            if p["name"] in self.mutables:
                lines.append(f"    let mut {nm} := args.getD {i} Value.nil")
            else:
                lines.append(f"    let {nm} := args.getD {i} Value.nil")
            env[p["name"]] = nm
            self.used_names.add(nm)
        fall = "pure this" if is_ctor else "pure Value.nil"
        body = self.seq(m["body"].get("stmts", []), env, ci, is_ctor, fall) if m.get("body") else fall
        lines.extend(indent(body, 4).splitlines())
        if self.fuel_methods and not is_ctor:
            guarded = ["  match fuel with",
                       "  | 0 => " + self.error_expr(".fuel"),
                       "  | fuel' + 1 =>"]
            guarded += indent("\n".join(lines[1:]), 2).splitlines()
            return "\n".join([lines[0]] + guarded) + "\n"
        return "\n".join(lines) + "\n"

    def ordered_info(self):
        out, seen = [], set()

        def visit(ci):
            if ci.name in seen:
                return
            sup = self.class_info(ci.super) if ci.super else None
            if sup is not None:
                visit(sup)
            for nested in self.info:
                if nested.name.startswith(ci.name + "."):
                    visit(nested)
            seen.add(ci.name)
            out.append(ci)

        for ci in self.info:
            visit(ci)
        return out

    def emit(self):
        if self.ns == "RTGen":
            self.partial_methods = True
        lines = ["import Clj"]
        if self.ns == "CompilerAnalyzeGen":
            lines += ["import VarGen"]
        if self.class_info("clojure.lang.Var") is not None or self.ns == "KeywordGen":
            lines += ["import UtilGen", "import SymbolGen"]
        lines += ["", "set_option linter.unusedVariables false", "",
                  "set_option maxHeartbeats 0", "",
                  f"namespace {self.ns}", "", "open Clj", ""]
        # Static EMPTY first (used by the method bodies).
        empty_ci = self.class_info(EMPTY_CLASS)
        if empty_ci is not None:
            fields = ", ".join(f"({lq(f['name'])}, {arr_default(f['type'])})"
                               for f in self.all_fields(empty_ci))
            lines.append(f"def PersistentList_EMPTY : Value := Value.jobj {lq(EMPTY_CLASS)} [{fields}]")
            lines.append("")
        pam = self.class_info("clojure.lang.PersistentArrayMap")
        if pam is not None:
            fields = ", ".join(f"({lq(f['name'])}, {arr_default(f['type'])})" for f in self.all_fields(pam))
            lines.append(f"def PersistentArrayMap_EMPTY : Value := Value.jobj {lq(pam.name)} [{fields}]")
            lines.append("")
        pv = self.class_info("clojure.lang.PersistentVector")
        if pv is not None:
            node = pv.name + ".Node"
            lines.append(f"def PersistentVector_EMPTY_NODE : Value := Value.jobj {lq(node)} [(\"edit\", Value.nil), (\"array\", Value.jarray (List.replicate 32 Value.nil))]")
            lines.append(f"def PersistentVector_EMPTY : Value := Value.jobj {lq(pv.name)} [(\"cnt\", Value.long 0), (\"shift\", Value.long 5), (\"root\", PersistentVector_EMPTY_NODE), (\"tail\", Value.jarray []), (\"_meta\", Value.nil)]")
            lines.append("")
        # Constructors and `<Class>_new` for every translated class, superclasses first.
        for ci in self.ordered_info():
            for n, m in ci.methods:
                if m.get("constructor"):
                    lines.append(self.method_text(n, m, ci))
            fields = ", ".join(f"({lq(f['name'])}, {arr_default(f['type'])})" for f in self.all_fields(ci))
            rt = "ARun Value" if self.stateful else "Run Value"
            lines.append(f"def {ci.simple}_new (call : Value → String → List Value → {rt}){self.fuel_signature()} (args : List Value) : {rt} := do")
            lines.append(f"  let this := Value.jobj {lq(ci.name)} [{fields}]")
            lines.append("  match args.length with")
            ctors = [(n, m) for n, m in ci.methods if m.get("constructor")]
            self.cur_fuel = "fuel"
            for n, m in ctors:
                lines.append(f"  | {len(m['params'])} => {n} call{self.fuel_call()} this args")
            lines.append("  | _ => pure this")
            lines.append("")
        # Other methods, superclasses first; larger arities first so an overload can
        # call a sibling defined later in the same class. Mutually recursive static
        # methods (analyze <-> parse) go in one `mutual` block.
        methods = []
        for ci in self.ordered_info():
            for n, m in sorted([(n, m) for n, m in ci.methods if not m.get("constructor")],
                               key=lambda nm: len(nm[1]["params"]), reverse=True):
                methods.append((n, self.method_text(n, m, ci)))
        if self.partial_methods:
            lines.append("mutual")
            for _, text in methods:
                lines.append(indent(text, 2))
            lines.append("end")
            lines.append("")
        else:
            by_name = dict(methods)
            done = set()
            for rn in self.recursive_methods:
                if rn in by_name:
                    lines.append(by_name[rn]); done.add(rn)
            for n, text in methods:
                if n not in done:
                    lines.append(text)
        # Static field access.
        lines.append("def staticField (key : String) : Option Value :=")
        lines.append("  match key with")
        if empty_ci is not None:
            lines.append('  | "clojure.lang.PersistentList/EMPTY" => some PersistentList_EMPTY')
        if self.class_info("clojure.lang.PersistentArrayMap") is not None:
            lines.append('  | "clojure.lang.PersistentArrayMap/EMPTY" => some PersistentArrayMap_EMPTY')
        if self.class_info("clojure.lang.PersistentVector") is not None:
            lines.append('  | "clojure.lang.PersistentVector/EMPTY_NODE" => some PersistentVector_EMPTY_NODE')
            lines.append('  | "clojure.lang.PersistentVector/EMPTY" => some PersistentVector_EMPTY')
        for ci in self.info:
            for f in ci.raw.get("fields", []):
                if "static" not in f.get("modifiers", []) or not f.get("init"):
                    continue
                if f["name"] == "EMPTY":
                    continue
                init = f["init"]
                if init.get("op") == "literal" and init.get("type") in ("int", "long"):
                    v = int(init["value"])
                    lit = f"({v})" if v < 0 else str(v)
                    lines.append(f'  | {lq(ci.name + "/" + f["name"])} => some (Value.long {lit})')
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
        rt = "ARun Value" if self.stateful else "Run Value"
        ct = f"Value → String → List Value → {rt}"
        self.cur_fuel = "fuel'"
        head = "def" if self.fuel_methods else "partial def"
        lines.append(f"{head} javaCallAt (call : {ct})")
        if self.fuel_methods:
            lines.append(f"    (fuel : Nat) (cls : String) (recv : Value) (name : String) (args : List Value) : Option ({rt}) :=")
            lines.append("  match fuel with")
            lines.append("  | 0 => none")
            lines.append("  | fuel' + 1 =>")
            dispatch_start = len(lines) + 1
            lines.append("    match cls, name with")
        else:
            lines.append(f"    (cls : String) (recv : Value) (name : String) (args : List Value) : Option ({rt}) :=")
            dispatch_start = len(lines)
            lines.append("  match cls, name with")
        groups = {}
        for ci in self.info:
            for n, m in ci.methods:
                if m.get("constructor") or "static" in m["modifiers"]:
                    continue
                groups.setdefault((ci.name, m["name"]), []).append((n, m))
        ns_lookup_skip = {("clojure.lang.Namespace", "getMapping"),
                          ("clojure.lang.Namespace", "findInternedVar")}
        for (cname, mname), ms in groups.items():
            if (cname, mname) in ns_lookup_skip:
                continue
            if len(ms) == 1:
                n, m = ms[0]
                lines.append(f"  | {lq(cname)}, {lq(mname)} => some ({n} call{self.fuel_call()} recv args)")
            else:
                lines.append(f"  | {lq(cname)}, {lq(mname)} =>")
                lines.append("      match args.length with")
                for n, m in ms:
                    lines.append(f"      | {len(m['params'])} => some ({n} call{self.fuel_call()} recv args)")
                lines.append("      | _ => none")
        if self.class_info("clojure.lang.Compiler.FnMethod") is not None:
            lines.append('  | "clojure.lang.Compiler.FnMethod", "doEmitStatic" =>')
            lines.append('      some (do')
            lines.append('        let fn0 ← Clj.ARun.liftRun (Clj.jset (args.getD 0 Value.nil) "canBeDirect" (Value.bool false))')
            lines.append('        let recv0 ← Clj.ARun.liftRun (Clj.jset recv "canBeDirect" (Value.bool false))')
            lines.append('        let st ← get')
            lines.append('        set { st with staticEmit := true, staticOwner := valueString (jgetD fn0 "objtype") }')
            lines.append('        let _ ← FnMethod_doEmit call fuel\' recv0 (fn0 :: args.drop 1)')
            lines.append('        let st2 ← get')
            lines.append('        set { st2 with staticEmit := false }')
            lines.append('        pure Value.nil)')
        lines.append('  | "clojure.lang.Namespace", "getMapping" =>')
        lines.append('      some (match args with | [sym] => Clj.ARun.namespaceGetMappingV recv sym | _ => ARun.err (.arity "Namespace/getMapping" args.length))')
        lines.append('  | "clojure.lang.Namespace", "findInternedVar" =>')
        lines.append('      some (match args with | [sym] => Clj.ARun.namespaceFindInternedV recv sym | _ => ARun.err (.arity "Namespace/findInternedVar" args.length))')
        if self.class_info("clojure.lang.Compiler.ObjExpr") is not None:
            lines.append('  | "clojure.lang.Compiler.NewInstanceExpr", "isDeftype" =>')
            lines.append('      some (do let f ← Clj.jfield recv "fields"; pure (Value.bool (!Clj.identicalV f Value.nil)))')
            lines.append('  | "clojure.lang.Compiler.NewInstanceExpr", "supportsMeta" =>')
            lines.append('      some (do let f ← Clj.jfield recv "fields"; pure (Value.bool (Clj.identicalV f Value.nil)))')
            for helper, val in (("supportsMeta", "Value.bool true"), ("isDeftype", "Value.bool false"),
                                ("isVolatile", "Value.bool false"), ("isMutable", "Value.bool false")):
                lines.append(f'  | "clojure.lang.Compiler.ObjExpr", "{helper}" =>')
                lines.append(f'      some (pure ({val}))')
            for helper in ("emitStatics", "emitMethods", "emitConstants", "emitKeywordCallsites"):
                lines.append(f'  | "clojure.lang.Compiler.ObjExpr", "{helper}" =>')
                lines.append('      some (pure Value.nil)')
            lines.append('  | "clojure.lang.Compiler.NewInstanceExpr", "emitValue" =>')
            lines.append('      some (do let _ ← Clj.ARun.asmInvoke "visitInsn" [Value.str "ACONST_NULL"]; pure Value.nil)')
            lines.append('  | "clojure.lang.Compiler.ObjExpr", "emit" =>')
            lines.append('      some (Clj.ARun.asmInvoke "initEmit" [])')
            lines.append('  | "clojure.lang.Compiler.ObjExpr", "emitLetFnInits" =>')
            lines.append('      some (Clj.ARun.asmInvoke "emitLetFnInits" [])')
        if self.class_info("clojure.lang.Compiler.FnExpr") is not None:
            lines.append('  | "clojure.lang.Compiler.FnExpr", "eval" =>')
            lines.append('      some (pure (Value.jobj "clj.lean.FnExprClosure" [("expr", recv), ("env", Value.vec [])]))')
        lines.append('  | "clojure.lang.Compiler.NewInstanceExpr", "hasJavaClass" => some (pure (Value.bool true))')
        lines.append('  | "clojure.lang.Compiler.NewInstanceExpr", "getJavaClass" => some (pure Value.nil)')
        lines.append('  | "clojure.lang.Compiler.CaseExpr", "hasJavaClass" => some (pure (Value.bool false))')
        lines.append('  | "clojure.lang.Compiler.CaseExpr", "getJavaClass" => some (pure Value.nil)')
        lines.append('  | "clojure.lang.Compiler.StaticMethodExpr", "hasJavaClass" => some (pure (Value.bool true))')
        lines.append('  | "clojure.lang.Compiler.StaticMethodExpr", "getJavaClass" => some (pure Value.nil)')
        lines.append('  | "clojure.lang.Compiler.QualifiedMethodExpr", "hasJavaClass" => some (pure (Value.bool true))')
        lines.append('  | "clojure.lang.Compiler.QualifiedMethodExpr", "getJavaClass" => some (pure Value.nil)')
        lines.append('  | "clj.lean.ReifyExprParser", "parse" =>')
        lines.append('      match args with')
        lines.append('      | [context, form] => some (do')
        lines.append('          let ifaces ← Clj.secondV form')
        lines.append('          let rest ← Clj.nextV (← Clj.nextV form)')
        lines.append('          let ms ← Clj.seqList rest')
        lines.append('          let cls := Clj.symbolNew none "reify"')
        lines.append(f'          Clj.ARun.withValueContext "reify-build" form (NewInstanceExpr_build call{self.fuel_call()} [ifaces, Value.nil, Value.nil, Value.str "reify", cls, Value.nil, Value.lst ms, form, Value.nil]))')
        lines.append('      | _ => none')
        lines.append('  | "clj.lean.DeftypeExprParser", "parse" =>')
        lines.append('      match args with')
        lines.append('      | [context, form] => some (do')
        lines.append('          let p ← Clj.ARun.deftypeParts form')
        lines.append(f'          Clj.ARun.withValueContext "deftype-build" form (NewInstanceExpr_build call{self.fuel_call()} [Clj.jgetD p "ifaces", Clj.jgetD p "fields", Value.nil, Clj.jgetD p "tagName", Clj.jgetD p "className", Clj.jgetD p "typeTag", Clj.jgetD p "methods", form, Clj.jgetD p "opts"]))')
        lines.append('      | _ => none')
        lines.append('  | "clj.lean.SetExprParser", "parse" =>')
        lines.append('      match args with')
        lines.append('      | [context, form] => some (do')
        lines.append('          let t ← Clj.secondV form')
        lines.append(f'          let te ← Compiler_analyze_2 call{self.fuel_call()} [Value.kw "EXPRESSION", t]')
        lines.append('          let v ← Clj.thirdV form')
        lines.append(f'          let ve ← Compiler_analyze_2 call{self.fuel_call()} [Value.kw "EXPRESSION", v]')
        lines.append('          pure (.jobj "clojure.lang.Compiler.AssignExpr" [("target", te), ("val", ve)]))')
        lines.append('      | _ => none')
        lines.append('  | "clj.lean.HostExprParser", "parse" =>')
        lines.append('      match args with')
        lines.append(f'      | [context, form] => some (Clj.ARun.hostParse (fun x => Compiler_analyze_2 call{self.fuel_call()} [context, x]) form)')
        lines.append('      | _ => none')
        lines.append('  | "clj.lean.SetMacroExprParser", "parse" =>')
        lines.append('      match args with')
        lines.append('      | [context, form] => some (do')
        lines.append('          let a1 ← Clj.secondV form')
        lines.append(f'          let e ← Compiler_analyze_2 call{self.fuel_call()} [context, a1]')
        lines.append('          pure (.jobj "clj.lean.SetMacroExpr" [("target", e)]))')
        lines.append('      | _ => none')
        if self.class_info("clojure.lang.Var") is not None:
            lines.append('  | "clojure.lang.Var", "getTag" => some (pure Value.nil)')
            lines.append('  | "clojure.lang.Var", "isBound" => some (pure (Value.bool false))')
            lines.append('  | "clojure.lang.Var", "deref" =>')
            lines.append('      some (do let p ← Clj.jfield recv "root"; pure p)')
            lines.append('  | "clojure.lang.Var", "setMeta" =>')
            lines.append("      match args with")
            lines.append("      | [m] => some (Clj.jset recv \"_meta\" m)")
            lines.append("      | _ => none")
        if self.class_info("clojure.lang.PersistentArrayMap") is not None:
            lines.append('  | "clojure.lang.PersistentArrayMap", "indexOf" =>')
            lines.append("      match args with")
            lines.append("      | [k] => some (Clj.pamIndexOf recv k)")
            lines.append("      | _ => none")
            lines.append(f'  | "clojure.lang.PersistentArrayMap", "create" => some (PersistentArrayMap_new call{self.fuel_call()} args)')
        lines.append("  | _, _ =>")
        lines.append("      match superOf cls with")
        lines.append(f"      | some s => javaCallAt call{self.fuel_call()} s recv name args")
        lines.append("      | none => none")
        lines.append("")
        if self.fuel_methods:
            lines[dispatch_start:] = [indent(x, 2) for x in lines[dispatch_start:]]
        lines.append(f"def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : {rt} :=")
        lines.append("  match fuel with")
        lines.append(f"  | 0 => {self.error_expr('.fuel')}")
        lines.append("  | n + 1 =>")
        lines.append("      let call := javaCall n")
        lines.append("      match recv with")
        if self.class_info("clojure.lang.Var") is not None:
            lines.append('      | .jobj "clojure.lang.Symbol" _ => SymbolGen.javaCall fuel recv name args')
        lines.append("      | .jobj cls _ =>")
        fuel_at = " n" if self.fuel_methods else ""
        lines.append(f"          match javaCallAt call{fuel_at} cls recv name args with")
        lines.append("          | some r => r")
        lines.append(f'          | none => {self.error_expr("(.external s!\"unmodeled Java method {cls}/{name}\")")}')
        lines.append(f'      | _ => {self.error_expr("(.type s!\"Java call on non-object: {repr recv} / {name}\")")}')
        lines.append("")
        lines.append(f"end {self.ns}")
        return "\n".join(lines) + "\n"

    def map_main(self):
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
                 '  let arr := Value.jarray [Value.str "a", Value.long 1, Value.str "b", Value.long 2]',
                 f"  let m := {ns}.PersistentArrayMap_new call [arr]",
                 '  row "count" (bindV m (fun v => call v "count" []))',
                 '  row "val-a" (bindV m (fun v => call v "valAt" [Value.str "a"]))',
                 '  row "val-z" (bindV m (fun v => call v "valAt" [Value.str "z"]))',
                 '  row "val-z-default" (bindV m (fun v => call v "valAt" [Value.str "z", Value.long 99]))',
                 '  row "contains-b" (bindV m (fun v => call v "containsKey" [Value.str "b"]))',
                 '  row "contains-z" (bindV m (fun v => call v "containsKey" [Value.str "z"]))',
                 '  let m2 := bindV m (fun v => call v "assoc" [Value.str "c", Value.long 3])',
                 '  row "assoc-count" (bindV m2 (fun v => call v "count" []))',
                 '  row "assoc-val-c" (bindV m2 (fun v => call v "valAt" [Value.str "c"]))',
                 '  row "assoc-val-a" (bindV m2 (fun v => call v "valAt" [Value.str "a"]))',
                 '  let m3 := bindV m (fun v => call v "assoc" [Value.str "a", Value.long 7])',
                 '  row "assoc-replace-count" (bindV m3 (fun v => call v "count" []))',
                 '  row "assoc-replace-val" (bindV m3 (fun v => call v "valAt" [Value.str "a"]))']
        return "\n".join(lines) + "\n"

    def compiler_analyze_main(self):
        ns = self.ns
        lines = [f"import {ns}", "import Clj.Reader", "import Clj.Render", "", "open Clj", "",
                 "def run1 (r : Run Value) : String := match r with",
                 '  | .ok v => render v', '  | .error e => "ERR " ++ (repr e).pretty', "",
                 "def bindV (r : ARun Value) (f : Value → ARun Value) : ARun Value := r >>= f", "",
                 "def valOf (r : ARun Value) : Value := match ARun.run r with",
                 "  | .ok v => v", "  | .error _ => Value.nil", "",
                 "def formOf (s : String) : ARun Value := match Clj.readString s with",
                 "  | .ok v => pure v", "  | .error e => ARun.err e", "",
                 "def row (label : String) (r : ARun Value) : IO Unit :=",
                 '  IO.println (label ++ " => " ++ run1 (ARun.run r))', "",
                 "def main : IO Unit := do",
                 f"  let call := {ns}.javaCall 1000000",
                 '  let ctx := Value.kw "EVAL"',
                 '  let analyze := fun f => ' + ns + '.Compiler_analyze_2 call 1000000 [ctx, f]',
                 '  row "nil" (bindV (formOf "nil") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "true" (bindV (formOf "true") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "false" (bindV (formOf "false") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "long" (bindV (formOf "42") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "double" (bindV (formOf "3.5") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "string" (bindV (formOf "\\"hi\\"") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "keyword" (bindV (formOf ":kw") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "empty-list" (bindV (formOf "()") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "empty-vector" (bindV (formOf "[]") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "empty-map" (bindV (formOf "{}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "empty-set" (bindV (formOf "#{}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "vector" (bindV (formOf "[1 2]") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "map" (bindV (formOf "{:a 1}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "set" (bindV (formOf "#{1 2}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "nested-vector" (bindV (formOf "[[1] 2]") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "nested-map" (bindV (formOf "{:a [1] :b 2}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "quote-symbol" (bindV (formOf "(quote x)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "quote-list" (bindV (formOf "(quote (a b))") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "quote-vector" (bindV (formOf "(quote [1 2])") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "do" (bindV (formOf "(do 1 2)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "do-empty" (bindV (formOf "(do)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "invoke-keyword" (bindV (formOf "(:a {:a 1})") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "invoke-vector" (bindV (formOf "([1 2] 0)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "invoke-map" (bindV (formOf "({:a 1} :a)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "invoke-set" (bindV (formOf "(#{1 2} 1)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  let sym := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "x")]',
                 '  let num := valOf (' + ns + '.NumberExpr_new call [Value.long 1])',
                 '  let lbr := ' + ns + '.LocalBinding_new call [Value.long 0, sym, Value.nil, num, Value.bool true, Value.nil]',
                 '  row "local-binding-name" (bindV lbr (fun lb => Clj.jfield lb "name"))',
                 '  row "local-binding-idx" (bindV lbr (fun lb => Clj.jfield lb "idx"))',
                 '  row "local-binding-isarg" (bindV lbr (fun lb => Clj.jfield lb "isArg"))',
                 '  let bir := bindV lbr (fun lb => ' + ns + '.BindingInit_new call [lb, num])',
                 '  row "binding-init-binding-name" (bindV bir (fun bi => bindV (call bi "binding" []) (fun lb => Clj.jfield lb "name")))',
                 '  row "binding-init-init-eval" (bindV bir (fun bi => bindV (call bi "init" []) (fun e => Clj.evalAnalyzed e)))',
                 '  row "fn-class" (bindV (formOf "(fn* [] 42)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "let-class" (bindV (formOf "(let* [x 1] 42)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "fn-eval" (bindV (formOf "((fn* [] 42))") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "let-eval" (bindV (formOf "(let* [x 1] x)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "fn-param" (bindV (formOf "((fn* [x] x) 7)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "fn-two-params" (bindV (formOf "((fn* [x y] x) 1 2)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "let-two-bindings" (bindV (formOf "(let* [x 1 y 2] y)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "let-if" (bindV (formOf "(let* [x 1] (if x 2 3))") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))',
                 '  row "macroexpand1-quote" (bindV (formOf "(quote x)") (fun f => ' + ns + '.Compiler_macroexpand1 call [f]))',
                 '  row "macroexpand1-do" (bindV (formOf "(do 1 2)") (fun f => ' + ns + '.Compiler_macroexpand1 call [f]))',
                 '  row "macroexpand1-number" (bindV (formOf "42") (fun f => ' + ns + '.Compiler_macroexpand1 call [f]))',
                 '  row "macroexpand1-vector" (bindV (formOf "[1 2]") (fun f => ' + ns + '.Compiler_macroexpand1 call [f]))',
                 '  row "macroexpand-quote" (bindV (formOf "(quote x)") (fun f => ' + ns + '.Compiler_macroexpand call [f]))',
                 '  row "monitor-enter-class" (bindV (formOf "(monitor-enter 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "monitor-exit-class" (bindV (formOf "(monitor-exit 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "throw-class" (bindV (formOf "(throw 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "try-class" (bindV (formOf "(try 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "def-class" (bindV (formOf "(def x 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "macro-function-expand" (do',
                 '    let f ← formOf "(fn* [a b c] 42)"',
                 '    let fe ← analyze f',
                 '    let _ ← Clj.ARun.addMacro "my-macro-fn" fe',
                 '    let form ← formOf "(my-macro-fn 1)"',
                 '    ' + ns + '.Compiler_macroexpand1 call [form])',
                 '  row "var-expr-invoke" (do',
                 '    let d ← formOf "(def inc-x (fn* [x] x))"',
                 '    let de ← analyze d',
                 '    let _ ← Clj.xEvalTop de',
                 '    let f ← formOf "(inc-x 7)"',
                 '    let e ← analyze f',
                 '    Clj.ARun.liftRun (Clj.evalAnalyzed e))',
                 '  row "class-resolve" (bindV (formOf "java.lang.String") (fun f => bindV (analyze f) (fun e => Clj.ARun.liftRun (Clj.evalAnalyzed e))))',
                 '  row "new-class" (bindV (formOf "(new java.lang.String \\\"hi\\\")") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "array-class" (bindV (formOf "String/1") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "qualified-static-symbol" (bindV (formOf "clojure.lang.RT/conj") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "set-assign-class" (bindV (formOf "(set! clojure.lang.Agent/pooledExecutor nil)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "import-star-class" (bindV (formOf "(clojure.core/import* \\"java.lang.String\\")") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "reify-class" (bindV (formOf "(reify* [clojure.lang.IFn] (invoke [_] 42))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "deftype-class" (bindV (formOf "(deftype* Foo user.Foo [x] :implements [clojure.lang.ILookup] (valAt [_ k] nil))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "new-instance-method-msig" (CompilerAnalyzeGen.NewInstanceMethod_msig call [Value.str "m", Value.jarray []])',
                 '  row "new-instance-slashname" (CompilerAnalyzeGen.NewInstanceExpr_slashname call [Value.jobj "java.lang.Class" [("name", Value.str "java.lang.String")]])',
                 '  row "macroexpanded-defmacro" (do',
                 '    let f ← formOf "(do (def core-macro-fn (fn* [&form &env x] 42)) (set-macro! (var core-macro-fn)) (var core-macro-fn))"',
                 '    let e ← analyze f',
                 '    let _ ← Clj.xEvalTop e',
                 '    let form ← formOf "(core-macro-fn 1)"',
                 '    ' + ns + '.Compiler_macroexpand1 call [form])',
                 '  row "loop-recur-class" (bindV (formOf "(loop* [x 1] (if true (recur x) x))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "loop-recur-tail" (bindV (formOf "(loop* [x 1] (recur x))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "loop-eval" (bindV (formOf "(loop* [x 1] (if x (recur nil) 42))") (fun f => bindV (analyze f) (fun e => Clj.ARun.liftRun (Clj.evalAnalyzed e))))',
                 '  row "loop-no-recur" (bindV (formOf "(loop* [x nil] (if x 1 2))") (fun f => bindV (analyze f) (fun e => Clj.ARun.liftRun (Clj.evalAnalyzed e))))',
                 '  row "var-class" (do',
                 '    let _ ← Clj.ARun.addMacro "my-macro" (Value.long 42)',
                 '    let f ← formOf "(var my-macro)"',
                 '    let e ← analyze f',
                 '    pure (Clj.classOfV e))',
                 '  row "letfn-class" (bindV (formOf "(letfn* [f (fn* [] 42)] (f))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))',
                 '  row "user-macro" (do',
                 '    let _ ← Clj.ARun.addMacro "my-macro" (Value.long 42)',
                 '    let f ← formOf "(my-macro 1)"',
                 '    let e ← analyze f',
                 '    Clj.evalAnalyzed e)',
                 '  row "resolve-class" (do',
                 '    let _ ← Clj.ARun.addMacro "my-macro" (Value.long 42)',
                 '    let v ← ' + ns + '.Compiler_resolve call [Value.sym "my-macro"]',
                 '    pure (Clj.classOfV v))',
                 '  row "body-emit-eval" (do',
                 '    let a ← ' + ns + '.StringExpr_new call [Value.str "a"]',
                 '    let b ← ' + ns + '.StringExpr_new call [Value.str "b"]',
                 '    let e ← ' + ns + '.BodyExpr_new call [Value.vec [a, b]]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "body-emit-statement" (do',
                 '    let a ← ' + ns + '.StringExpr_new call [Value.str "a"]',
                 '    let b ← ' + ns + '.StringExpr_new call [Value.str "b"]',
                 '    let e ← ' + ns + '.BodyExpr_new call [Value.vec [a, b]]',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "let-emit-eval" (do',
                 '    let n ← ' + ns + '.ConstantExpr_new call [Value.str "v"]',
                 '    let symv := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "x")]',
                 '    let lbr ← ' + ns + '.LocalBinding_new call [Value.long 1, symv, Value.nil, n, Value.bool false, Value.nil]',
                 '    let lbr ← Clj.jset lbr "canBeCleared" (Value.bool true)',
                 '    let bi ← ' + ns + '.BindingInit_new call [lbr, n]',
                 '    let body ← ' + ns + '.StringExpr_new call [Value.str "b"]',
                 '    let e ← ' + ns + '.LetExpr_new call [Value.vec [bi], body, Value.bool false]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "def-emit-eval" (do',
                 '    let init ← ' + ns + '.ConstantExpr_new call [Value.str "v"]',
                 '    let e ← ' + ns + '.DefExpr_new call [Value.nil, Value.long 0, Value.long 0, Value.nil, init, Value.nil, Value.bool true, Value.bool false]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "try-emit-eval" (do',
                 '    let t ← ' + ns + '.ConstantExpr_new call [Value.str "v"]',
                 '    let e ← ' + ns + '.TryExpr_new call [t, Value.vec [], Value.nil, Value.long 1, Value.long 2]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "try-catch-emit-eval" (do',
                 '    let t ← ' + ns + '.ConstantExpr_new call [Value.str "v"]',
                 '    let symv := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "e")]',
                 '    let lb ← ' + ns + '.LocalBinding_new call [Value.long 3, symv, Value.nil, Value.nil, Value.bool false, Value.nil]',
                 '    let h ← ' + ns + '.StringExpr_new call [Value.str "h"]',
                 '    let cc ← ' + ns + '.CatchClause_new call [Value.str "java.lang.Exception", lb, h]',
                 '    let e ← ' + ns + '.TryExpr_new call [t, Value.vec [cc], Value.nil, Value.long 1, Value.long 2]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "fnmethod-doemit" (do',
                 '    let body := Value.jobj "clojure.lang.Compiler.BodyExpr" [("exprs", Value.vec [Value.jobj "clojure.lang.Compiler.NilExpr" []])]',
                 '    let fm := Value.jobj "clojure.lang.Compiler.FnMethod" [("line", Value.long 1), ("restParm", Value.nil), ("prim", Value.nil), ("retClass", Value.nil), ("reqParms", Value.vec []), ("argLocals", Value.vec []), ("body", body)]',
                 '    let _ ← call fm "doEmit" [Value.nil, Value.jobj "clojure.asm.ClassVisitor" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "fnmethod-emit" (do',
                 '    let body := Value.jobj "clojure.lang.Compiler.BodyExpr" [("exprs", Value.vec [Value.jobj "clojure.lang.Compiler.NilExpr" []])]',
                 '    let fm := Value.jobj "clojure.lang.Compiler.FnMethod" [("line", Value.long 1), ("restParm", Value.nil), ("prim", Value.nil), ("retClass", Value.nil), ("reqParms", Value.vec []), ("argLocals", Value.vec []), ("body", body), ("canBeDirect", Value.bool false)]',
                 '    let _ ← call fm "emit" [fm, Value.jobj "clojure.asm.ClassVisitor" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "objexpr-structure" (do',
                 '    let o := Value.jobj "clojure.lang.Compiler.ObjExpr" [("name", Value.str "clj.lean.Probe"), ("internalName", Value.str "clj/lean/Probe"), ("objtype", Value.str "clj/lean/Probe"), ("line", Value.long 1), ("column", Value.long 1), ("closes", Value.mapv []), ("closesExprs", Value.vec []), ("fields", Value.nil), ("constants", Value.vec []), ("usedConstants", Value.setv []), ("keywordCallsites", Value.vec []), ("protocolCallsites", Value.vec []), ("opts", Value.mapv []), ("src", Value.nil), ("classMeta", Value.nil), ("altCtorDrops", Value.long 0), ("letfn", Value.bool false), ("onceOnly", Value.bool false), ("isStatic", Value.bool false), ("hasMeta", Value.bool false)]',
                 '    let _ ← call o "compile" [Value.str "java/lang/Object", Value.jarray [], Value.bool false]',
                 '    let vs ← Clj.ARun.classVisits',
                 '    let ms ← Clj.ARun.classMethods',
                 '    pure (Value.vec ((vs ++ ms).map Value.str)))',
                 '  row "letfn-emit-eval" (do',
                 '    let init ← ' + ns + '.ObjExpr_new call [Value.nil]',
                 '    let symv := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "f")]',
                 '    let lb ← ' + ns + '.LocalBinding_new call [Value.long 1, symv, Value.nil, init, Value.bool false, Value.nil]',
                 '    let bi ← ' + ns + '.BindingInit_new call [lb, init]',
                 '    let body ← ' + ns + '.ConstantExpr_new call [Value.str "v"]',
                 '    let e ← ' + ns + '.LetFnExpr_new call [Value.vec [bi], body]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "nil-emit-eval" (do',
                 '    let e ← ' + ns + '.NilExpr_new call []',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "nil-emit-statement" (do',
                 '    let e ← ' + ns + '.NilExpr_new call []',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "string-emit-eval" (do',
                 '    let e ← ' + ns + '.StringExpr_new call [Value.str "hi"]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "string-emit-statement" (do',
                 '    let e ← ' + ns + '.StringExpr_new call [Value.str "hi"]',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "bool-true-emit-eval" (do',
                 '    let e ← ' + ns + '.BooleanExpr_new call [Value.bool true]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "bool-true-emit-statement" (do',
                 '    let e ← ' + ns + '.BooleanExpr_new call [Value.bool true]',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "bool-false-emit-eval" (do',
                 '    let e ← ' + ns + '.BooleanExpr_new call [Value.bool false]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "number-emit-eval" (do',
                 '    let e ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "number-emit-expression" (do',
                 '    let e ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let _ ← call e "emit" [Value.kw "EXPRESSION", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "number-emit-statement" (do',
                 '    let e ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "keyword-emit-eval" (do',
                 '    let e ← ' + ns + '.KeywordExpr_new call [Value.kw "a"]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "keyword-emit-statement" (do',
                 '    let e ← ' + ns + '.KeywordExpr_new call [Value.kw "a"]',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "constant-emit-eval" (do',
                 '    let e ← ' + ns + '.ConstantExpr_new call [Value.long 7]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "empty-list-emit-eval" (do',
                 '    let e ← ' + ns + '.EmptyExpr_new call [Value.lst []]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "empty-vector-emit-statement" (do',
                 '    let e ← ' + ns + '.EmptyExpr_new call [Value.vec []]',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "empty-map-emit-eval" (do',
                 '    let e ← ' + ns + '.EmptyExpr_new call [Value.mapv []]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "empty-set-emit-eval" (do',
                 '    let e ← ' + ns + '.EmptyExpr_new call [Value.setv []]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "list-emit-eval" (do',
                 '    let s ← ' + ns + '.StringExpr_new call [Value.str "a"]',
                 '    let n ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let e ← ' + ns + '.ListExpr_new call [Value.vec [s, n]]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "list-emit-statement" (do',
                 '    let s ← ' + ns + '.StringExpr_new call [Value.str "a"]',
                 '    let n ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let e ← ' + ns + '.ListExpr_new call [Value.vec [s, n]]',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "vector-emit-eval" (do',
                 '    let s ← ' + ns + '.StringExpr_new call [Value.str "a"]',
                 '    let n ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let e ← ' + ns + '.VectorExpr_new call [Value.vec [s, n]]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "vector-emit-statement" (do',
                 '    let s ← ' + ns + '.StringExpr_new call [Value.str "a"]',
                 '    let n ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let e ← ' + ns + '.VectorExpr_new call [Value.vec [s, n]]',
                 '    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "map-emit-eval" (do',
                 '    let k ← ' + ns + '.KeywordExpr_new call [Value.kw "a"]',
                 '    let n ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let e ← ' + ns + '.MapExpr_new call [Value.vec [k, n]]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "set-emit-eval" (do',
                 '    let n ← ' + ns + '.NumberExpr_new call [Value.long 1]',
                 '    let e ← ' + ns + '.SetExpr_new call [Value.vec [n]]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "if-emit-eval" (do',
                 '    let t ← ' + ns + '.BooleanExpr_new call [Value.bool true]',
                 '    let a ← ' + ns + '.StringExpr_new call [Value.str "a"]',
                 '    let b ← ' + ns + '.StringExpr_new call [Value.str "b"]',
                 '    let e ← ' + ns + '.IfExpr_new call [Value.long 0, Value.long 0, t, a, b]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))',
                 '  row "invoke-emit-eval" (do',
                 '    let f ← ' + ns + '.KeywordExpr_new call [Value.kw "a"]',
                 '    let m ← ' + ns + '.ConstantExpr_new call [Value.mapv [(Value.kw "a", Value.long 1)]]',
                 '    let e ← ' + ns + '.InvokeExpr_new call [Value.nil, Value.long 0, Value.long 0, Value.nil, f, Value.vec [m], Value.bool false]',
                 '    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]',
                 '    let cs ← Clj.ARun.asmCalls',
                 '    pure (Value.vec (cs.map Value.str)))']
        return "\n".join(lines) + "\n"

    def compiler_analyzer_main(self):
        ns = self.ns
        lines = [f"import {ns}", "import Clj.Render", "", "open Clj", "",
                 "def run1 (r : Run Value) : String := match r with",
                 '  | .ok v => render v', '  | .error e => "ERR " ++ (repr e).pretty', "",
                 "def bindV (r : Run Value) (f : Value → Run Value) : Run Value := match r with",
                 "  | .ok v => f v", "  | .error e => .error e", "",
                 "def valOf (r : Run Value) : Value := match r with",
                 "  | .ok v => v", "  | .error _ => Value.nil", "",
                 "def row (label : String) (r : Run Value) : IO Unit :=",
                 '  IO.println (label ++ " => " ++ run1 r)', "",
                 "def main : IO Unit := do",
                 f"  let call := {ns}.javaCall 100",
                 '  let nilx := ' + ns + '.NilExpr_new call []',
                 '  row "nil-eval" (bindV nilx (fun v => call v "eval" []))',
                 '  let tru := ' + ns + '.BooleanExpr_new call [Value.bool true]',
                 '  row "true-eval" (bindV tru (fun v => call v "eval" []))',
                 '  let fls := ' + ns + '.BooleanExpr_new call [Value.bool false]',
                 '  row "false-eval" (bindV fls (fun v => call v "eval" []))',
                 '  let stx := ' + ns + '.StringExpr_new call [Value.str "hi"]',
                 '  row "string-eval" (bindV stx (fun v => call v "eval" []))',
                 '  let emx := ' + ns + '.EmptyExpr_new call [Value.lst []]',
                 '  row "empty-list-eval" (bindV emx (fun v => call v "eval" []))',
                 '  let emv := ' + ns + '.EmptyExpr_new call [Value.vec []]',
                 '  row "empty-vector-eval" (bindV emv (fun v => call v "eval" []))',
                 '  let kx := ' + ns + '.KeywordExpr_new call [Value.kw "a"]',
                 '  row "keyword-eval" (bindV kx (fun v => call v "eval" []))',
                 '  let nx := ' + ns + '.NumberExpr_new call [Value.long 42]',
                 '  row "number-eval" (bindV nx (fun v => call v "eval" []))',
                 '  let s1 := valOf (' + ns + '.StringExpr_new call [Value.str "a"])',
                 '  let s2 := valOf (' + ns + '.StringExpr_new call [Value.str "b"])',
                 '  let n1 := valOf (' + ns + '.NumberExpr_new call [Value.long 1])',
                 '  let n2 := valOf (' + ns + '.NumberExpr_new call [Value.long 2])',
                 '  let lst := valOf (' + ns + '.ListExpr_new call [Value.vec [s1, s2]])',
                 '  row "list-expr-eval" (call lst "eval" [])',
                 '  let vecx := valOf (' + ns + '.VectorExpr_new call [Value.vec [s1, s2]])',
                 '  row "vector-expr-eval" (call vecx "eval" [])',
                 '  let mapx := valOf (' + ns + '.MapExpr_new call [Value.vec [s1, n1]])',
                 '  row "map-expr-eval" (call mapx "eval" [])',
                 '  let setx := valOf (' + ns + '.SetExpr_new call [Value.vec [n1, n2]])',
                 '  row "set-expr-eval" (call setx "eval" [])',
                 '  let bodyx := valOf (' + ns + '.BodyExpr_new call [Value.vec [s1, n2]])',
                 '  row "body-expr-eval" (call bodyx "eval" [])',
                 '  let truex := valOf (' + ns + '.BooleanExpr_new call [Value.bool true])',
                 '  let ifx := valOf (' + ns + '.IfExpr_new call [Value.long 0, Value.long 0, truex, s1, s2])',
                 '  row "if-true-eval" (call ifx "eval" [])',
                 '  let falsex := valOf (' + ns + '.BooleanExpr_new call [Value.bool false])',
                 '  let ify := valOf (' + ns + '.IfExpr_new call [Value.long 0, Value.long 0, falsex, s1, s2])',
                 '  row "if-false-eval" (call ify "eval" [])']
        return "\n".join(lines) + "\n"

    def reader_macros_main(self):
        ns = self.ns
        lines = [f"import {ns}", "import SymbolGen", "import Clj.Render", "", "open Clj", "",
                 "def run1 (r : Run Value) : String := match r with",
                 '  | .ok v => render v', '  | .error e => "ERR " ++ (repr e).pretty', "",
                 "def bindV (r : Run Value) (f : Value → Run Value) : Run Value := match r with",
                 "  | .ok v => f v", "  | .error e => .error e", "",
                 "def row (label : String) (r : Run Value) : IO Unit :=",
                 '  IO.println (label ++ " => " ++ run1 r)', "",
                 "def main : IO Unit := do",
                 f"  let call := {ns}.javaCall 100",
                 "  let sc := SymbolGen.javaCall 100",
                 '  let quoteSym := SymbolGen.Symbol_intern_1 sc [Value.str "quote"]',
                 '  let readerX := Value.jobj "java.io.PushbackReader" [("text", Value.str "x")]',
                 '  let w := bindV quoteSym (fun s => ' + ns + '.WrappingReader_new call [s])',
                 '  row "wrapping-quote" (bindV w (fun w => call w "invoke" [readerX, Value.nil, Value.nil, Value.nil]))',
                 '  let readerVec := Value.jobj "java.io.PushbackReader" [("text", Value.str "1 2]")]',
                 '  let v := ' + ns + '.VectorReader_new call []',
                 '  row "vector-reader" (bindV v (fun v => call v "invoke" [readerVec, Value.nil, Value.nil, Value.nil]))',
                 '  let readerList := Value.jobj "java.io.PushbackReader" [("text", Value.str "a b)")]',
                 '  let lr := ' + ns + '.ListReader_new call []',
                 '  row "list-reader" (bindV lr (fun l => call l "invoke" [readerList, Value.nil, Value.nil, Value.nil]))',
                 '  let readerMap := Value.jobj "java.io.PushbackReader" [("text", Value.str ":a 1}")]',
                 '  let mr := ' + ns + '.MapReader_new call []',
                 '  row "map-reader" (bindV mr (fun m => call m "invoke" [readerMap, Value.nil, Value.nil, Value.nil]))',
                 '  let readerSet := Value.jobj "java.io.PushbackReader" [("text", Value.str "1}")]',
                 '  let sr := ' + ns + '.SetReader_new call []',
                 '  row "set-reader" (bindV sr (fun s => call s "invoke" [readerSet, Value.nil, Value.nil, Value.nil]))',
                 '  let readerVar := Value.jobj "java.io.PushbackReader" [("text", Value.str "x")]',
                 '  let vr := ' + ns + '.VarReader_new call []',
                 '  row "var-reader" (bindV vr (fun v => call v "invoke" [readerVar, Value.nil, Value.nil, Value.nil]))',
                 '  let ur := ' + ns + '.UnreadableReader_new call []',
                 '  row "unreadable" (bindV ur (fun u => call u "invoke" [readerVar, Value.nil, Value.nil, Value.nil]))',
                 '  let udr := ' + ns + '.UnmatchedDelimiterReader_new call []',
                 '  row "unmatched" (bindV udr (fun u => call u "invoke" [readerVar, Value.long 41, Value.nil, Value.nil]))']
        return "\n".join(lines) + "\n"

    def var_main(self):
        ns = self.ns
        lines = [f"import {ns}", "import SymbolGen", "import Clj.Render", "", "open Clj", "",
                 "def run1 (r : Run Value) : String := match r with",
                 '  | .ok v => render v', '  | .error e => "ERR " ++ (repr e).pretty', "",
                 "def bindV (r : Run Value) (f : Value → Run Value) : Run Value := match r with",
                 "  | .ok v => f v", "  | .error e => .error e", "",
                 "def row (label : String) (r : Run Value) : IO Unit :=",
                 '  IO.println (label ++ " => " ++ run1 r)', "",
                 "def main : IO Unit := do",
                 f"  let call := {ns}.javaCall 100",
                 "  let sc := SymbolGen.javaCall 100",
                 '  let nsSym := SymbolGen.Symbol_intern_1 sc [Value.str "my.ns"]',
                 '  let varSym := SymbolGen.Symbol_intern_1 sc [Value.str "x"]',
                 f"  let v0 := {ns}.Var_create_1 call [Value.long 42]",
                 '  row "create-root" (bindV v0 (fun v => call v "getRawRoot" []))',
                 '  row "create-get" (bindV v0 (fun v => call v "get" []))',
                 '  row "create-hasRoot" (bindV v0 (fun v => call v "hasRoot" []))',
                 '  row "create-toString" (bindV v0 (fun v => call v "toString" []))',
                 '  row "create-dynamic" (bindV v0 (fun v => call v "isDynamic" []))',
                 '  row "setDynamic" (bindV v0 (fun v => bindV (call v "setDynamic" []) (fun d => call d "isDynamic" [])))',
                 '  let ns1 := bindV nsSym (fun s => ' + ns + '.Namespace_new call [s])',
                 '  row "namespace-toString" (bindV ns1 (fun n => call n "toString" []))',
                 '  row "namespace-name" (bindV ns1 (fun n => bindV (call n "getName" []) (fun s => call s "toString" [])))',
                 '  let v1 := bindV ns1 (fun n => bindV varSym (fun s => ' + ns + '.Var_new call [n, s, Value.long 7]))',
                 '  row "var-root" (bindV v1 (fun v => call v "getRawRoot" []))',
                 '  row "var-toString" (bindV v1 (fun v => call v "toString" []))']
        return "\n".join(lines) + "\n"

    def vector_main(self):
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
                 '  let arr := Value.jarray [Value.long 1, Value.long 2, Value.long 3]',
                 f"  let v := {ns}.PersistentVector_adopt call [arr]",
                 '  row "count" (bindV v (fun x => call x "count" []))',
                 '  row "nth-0" (bindV v (fun x => call x "nth" [Value.long 0]))',
                 '  row "nth-1" (bindV v (fun x => call x "nth" [Value.long 1]))',
                 '  row "nth-2" (bindV v (fun x => call x "nth" [Value.long 2]))',
                 '  row "nth-oob-default" (bindV v (fun x => call x "nth" [Value.long 9, Value.long 99]))',
                 '  let v2 := bindV v (fun x => call x "assocN" [Value.long 0, Value.long 9])',
                 '  row "assoc-count" (bindV v2 (fun x => call x "count" []))',
                 '  row "assoc-nth0" (bindV v2 (fun x => call x "nth" [Value.long 0]))',
                 '  let v3 := bindV v (fun x => call x "cons" [Value.long 4])',
                 '  row "cons-count" (bindV v3 (fun x => call x "count" []))',
                 '  row "cons-nth3" (bindV v3 (fun x => call x "nth" [Value.long 3]))',
                 '  let v4 := bindV v (fun x => call x "pop" [])',
                 '  row "pop-count" (bindV v4 (fun x => call x "count" []))',
                 '  row "pop-nth1" (bindV v4 (fun x => call x "nth" [Value.long 1]))',
                 '  let v40 := (List.range 40).foldl',
                 '    (fun acc i => bindV acc (fun x => call x "cons" [Value.long (Int.ofNat (i + 1))]))',
                 f"    (pure {ns}.PersistentVector_EMPTY)",
                 '  row "large-count" (bindV v40 (fun x => call x "count" []))',
                 '  row "large-nth0" (bindV v40 (fun x => call x "nth" [Value.long 0]))',
                 '  row "large-nth31" (bindV v40 (fun x => call x "nth" [Value.long 31]))',
                 '  row "large-nth32" (bindV v40 (fun x => call x "nth" [Value.long 32]))',
                 '  row "large-nth39" (bindV v40 (fun x => call x "nth" [Value.long 39]))',
                 '  let v40a := bindV v40 (fun x => call x "assocN" [Value.long 35, Value.long 99])',
                 '  row "large-assoc-count" (bindV v40a (fun x => call x "count" []))',
                 '  row "large-assoc-nth35" (bindV v40a (fun x => call x "nth" [Value.long 35]))',
                 '  let v40c := bindV v40 (fun x => call x "cons" [Value.long 41])',
                 '  row "large-cons-count" (bindV v40c (fun x => call x "count" []))',
                 '  row "large-cons-nth40" (bindV v40c (fun x => call x "nth" [Value.long 40]))',
                 '  let v40p := bindV v40 (fun x => call x "pop" [])',
                 '  row "large-pop-count" (bindV v40p (fun x => call x "count" []))',
                 '  row "large-pop-nth38" (bindV v40p (fun x => call x "nth" [Value.long 38]))']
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
    ap.add_argument("--main", default=None)
    ap.add_argument("--suite", choices=["list", "map", "vector", "var", "reader-macros", "compiler-analyzer", "compiler-analyze"], default="list")
    args = ap.parse_args()
    main_name = args.main or {"map": "MainMap", "vector": "MainVector",
                              "var": "MainVar", "reader-macros": "MainReaderMacros",
                              "compiler-analyzer": "MainCompilerAnalyzer",
                              "compiler-analyze": "MainCompilerAnalyze"}.get(args.suite, "MainList")
    irs = []
    for p in args.ir:
        with open(p) as f:
            irs.append(json.load(f))
    m = Multi(irs, args.ns)
    if args.suite == "compiler-analyze":
        m.partial_methods = True
        m.stateful = True
        m.fuel_methods = True
    try:
        gen = m.emit()
        main_lean = (m.map_main() if args.suite == "map" else
                     m.vector_main() if args.suite == "vector" else
                     m.var_main() if args.suite == "var" else
                     m.reader_macros_main() if args.suite == "reader-macros" else
                     m.compiler_analyzer_main() if args.suite == "compiler-analyzer" else
                     m.compiler_analyze_main() if args.suite == "compiler-analyze" else m.main())
        if args.suite == "compiler-analyze":
            # The differential main calls generated constructors/methods directly.  Those now
            # take an explicit fuel argument; the module itself is threaded by method_text.
            generated = set()
            for ci in m.info:
                generated.add(ci.simple + "_new")
                for n, _ in ci.methods:
                    generated.add(n)
            def add_fuel(match):
                if match.group(1) in generated:
                    return f"{match.group(1)} call 100000"
                return match.group(0)
            main_lean = re.sub(r'\b([A-Za-z][A-Za-z0-9_]*) call\b(?!\s+\d)',
                               add_fuel, main_lean)
        os.makedirs(args.out, exist_ok=True)
        with open(os.path.join(args.out, f"{args.ns}.lean"), "w") as f:
            f.write(gen)
        with open(os.path.join(args.out, f"{main_name}.lean"), "w") as f:
            f.write(main_lean)
    except Unsupported as e:
        print(f"java2lean: unsupported: {e}", file=sys.stderr)
        return 1
    print(f"java2lean: translated {len(m.info)} classes, {sum(len(c.methods) for c in m.info)} methods")
    return 0


if __name__ == "__main__":
    sys.exit(main())
