import CompilerAnalyzeGen
import Clj.Reader
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error e => "ERR " ++ (repr e).pretty

def bindV (r : ARun Value) (f : Value → ARun Value) : ARun Value := r >>= f

def valOf (r : ARun Value) : Value := match ARun.run r with
  | .ok v => v
  | .error _ => Value.nil

def formOf (s : String) : ARun Value := match Clj.readString s with
  | .ok v => pure v
  | .error e => ARun.err e

def row (label : String) (r : ARun Value) : IO Unit :=
  IO.println (label ++ " => " ++ run1 (ARun.run r))

def main : IO Unit := do
  let call := CompilerAnalyzeGen.javaCall 1000000
  let ctx := Value.kw "EVAL"
  let analyze := fun f => CompilerAnalyzeGen.Compiler_analyze_2 call 1000000 [ctx, f]
  row "nil" (bindV (formOf "nil") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "true" (bindV (formOf "true") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "false" (bindV (formOf "false") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "long" (bindV (formOf "42") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "double" (bindV (formOf "3.5") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "string" (bindV (formOf "\"hi\"") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "keyword" (bindV (formOf ":kw") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "empty-list" (bindV (formOf "()") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "empty-vector" (bindV (formOf "[]") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "empty-map" (bindV (formOf "{}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "empty-set" (bindV (formOf "#{}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "vector" (bindV (formOf "[1 2]") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "map" (bindV (formOf "{:a 1}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "set" (bindV (formOf "#{1 2}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "nested-vector" (bindV (formOf "[[1] 2]") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "nested-map" (bindV (formOf "{:a [1] :b 2}") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "quote-symbol" (bindV (formOf "(quote x)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "quote-list" (bindV (formOf "(quote (a b))") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "quote-vector" (bindV (formOf "(quote [1 2])") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "do" (bindV (formOf "(do 1 2)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "do-empty" (bindV (formOf "(do)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "invoke-keyword" (bindV (formOf "(:a {:a 1})") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "invoke-vector" (bindV (formOf "([1 2] 0)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "invoke-map" (bindV (formOf "({:a 1} :a)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "invoke-set" (bindV (formOf "(#{1 2} 1)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  let sym := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "x")]
  let num := valOf (CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1])
  let lbr := CompilerAnalyzeGen.LocalBinding_new call 100000 [Value.long 0, sym, Value.nil, num, Value.bool true, Value.nil]
  row "local-binding-name" (bindV lbr (fun lb => Clj.jfield lb "name"))
  row "local-binding-idx" (bindV lbr (fun lb => Clj.jfield lb "idx"))
  row "local-binding-isarg" (bindV lbr (fun lb => Clj.jfield lb "isArg"))
  let bir := bindV lbr (fun lb => CompilerAnalyzeGen.BindingInit_new call 100000 [lb, num])
  row "binding-init-binding-name" (bindV bir (fun bi => bindV (call bi "binding" []) (fun lb => Clj.jfield lb "name")))
  row "binding-init-init-eval" (bindV bir (fun bi => bindV (call bi "init" []) (fun e => Clj.evalAnalyzed e)))
  row "fn-class" (bindV (formOf "(fn* [] 42)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "let-class" (bindV (formOf "(let* [x 1] 42)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "fn-eval" (bindV (formOf "((fn* [] 42))") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "let-eval" (bindV (formOf "(let* [x 1] x)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "fn-param" (bindV (formOf "((fn* [x] x) 7)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "fn-two-params" (bindV (formOf "((fn* [x y] x) 1 2)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "let-two-bindings" (bindV (formOf "(let* [x 1 y 2] y)") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "let-if" (bindV (formOf "(let* [x 1] (if x 2 3))") (fun f => bindV (analyze f) (fun e => Clj.evalAnalyzed e)))
  row "macroexpand1-quote" (bindV (formOf "(quote x)") (fun f => CompilerAnalyzeGen.Compiler_macroexpand1 call 100000 [f]))
  row "macroexpand1-do" (bindV (formOf "(do 1 2)") (fun f => CompilerAnalyzeGen.Compiler_macroexpand1 call 100000 [f]))
  row "macroexpand1-number" (bindV (formOf "42") (fun f => CompilerAnalyzeGen.Compiler_macroexpand1 call 100000 [f]))
  row "macroexpand1-vector" (bindV (formOf "[1 2]") (fun f => CompilerAnalyzeGen.Compiler_macroexpand1 call 100000 [f]))
  row "macroexpand-quote" (bindV (formOf "(quote x)") (fun f => CompilerAnalyzeGen.Compiler_macroexpand call 100000 [f]))
  row "monitor-enter-class" (bindV (formOf "(monitor-enter 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "monitor-exit-class" (bindV (formOf "(monitor-exit 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "throw-class" (bindV (formOf "(throw 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "try-class" (bindV (formOf "(try 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "def-class" (bindV (formOf "(def x 1)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "macro-function-expand" (do
    let f ← formOf "(fn* [a b c] 42)"
    let fe ← analyze f
    let _ ← Clj.ARun.addMacro "my-macro-fn" fe
    let form ← formOf "(my-macro-fn 1)"
    CompilerAnalyzeGen.Compiler_macroexpand1 call 100000 [form])
  row "var-expr-invoke" (do
    let d ← formOf "(def inc-x (fn* [x] x))"
    let de ← analyze d
    let _ ← Clj.xEvalTop de
    let f ← formOf "(inc-x 7)"
    let e ← analyze f
    Clj.ARun.liftRun (Clj.evalAnalyzed e))
  row "class-resolve" (bindV (formOf "java.lang.String") (fun f => bindV (analyze f) (fun e => Clj.ARun.liftRun (Clj.evalAnalyzed e))))
  row "new-class" (bindV (formOf "(new java.lang.String \"hi\")") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "array-class" (bindV (formOf "String/1") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "qualified-static-symbol" (bindV (formOf "clojure.lang.RT/conj") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "set-assign-class" (bindV (formOf "(set! clojure.lang.Agent/pooledExecutor nil)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "import-star-class" (bindV (formOf "(clojure.core/import* \"java.lang.String\")") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "reify-class" (bindV (formOf "(reify* [clojure.lang.IFn] (invoke [_] 42))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "deftype-class" (bindV (formOf "(deftype* Foo user.Foo [x] :implements [clojure.lang.ILookup] (valAt [_ k] nil))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "new-instance-method-msig" (CompilerAnalyzeGen.NewInstanceMethod_msig call 100000 [Value.str "m", Value.jarray []])
  row "new-instance-slashname" (CompilerAnalyzeGen.NewInstanceExpr_slashname call 100000 [Value.jobj "java.lang.Class" [("name", Value.str "java.lang.String")]])
  row "macroexpanded-defmacro" (do
    let f ← formOf "(do (def core-macro-fn (fn* [&form &env x] 42)) (set-macro! (var core-macro-fn)) (var core-macro-fn))"
    let e ← analyze f
    let _ ← Clj.xEvalTop e
    let form ← formOf "(core-macro-fn 1)"
    CompilerAnalyzeGen.Compiler_macroexpand1 call 100000 [form])
  row "loop-recur-class" (bindV (formOf "(loop* [x 1] (if true (recur x) x))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "loop-recur-tail" (bindV (formOf "(loop* [x 1] (recur x))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "loop-eval" (bindV (formOf "(loop* [x 1] (if x (recur nil) 42))") (fun f => bindV (analyze f) (fun e => Clj.ARun.liftRun (Clj.evalAnalyzed e))))
  row "loop-no-recur" (bindV (formOf "(loop* [x nil] (if x 1 2))") (fun f => bindV (analyze f) (fun e => Clj.ARun.liftRun (Clj.evalAnalyzed e))))
  row "var-class" (do
    let _ ← Clj.ARun.addMacro "my-macro" (Value.long 42)
    let f ← formOf "(var my-macro)"
    let e ← analyze f
    pure (Clj.classOfV e))
  row "letfn-class" (bindV (formOf "(letfn* [f (fn* [] 42)] (f))") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "user-macro" (do
    let _ ← Clj.ARun.addMacro "my-macro" (Value.long 42)
    let f ← formOf "(my-macro 1)"
    let e ← analyze f
    Clj.evalAnalyzed e)
  row "resolve-class" (do
    let _ ← Clj.ARun.addMacro "my-macro" (Value.long 42)
    let v ← CompilerAnalyzeGen.Compiler_resolve call 100000 [Value.sym "my-macro"]
    pure (Clj.classOfV v))
  row "body-emit-eval" (do
    let a ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "a"]
    let b ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "b"]
    let e ← CompilerAnalyzeGen.BodyExpr_new call 100000 [Value.vec [a, b]]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "body-emit-statement" (do
    let a ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "a"]
    let b ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "b"]
    let e ← CompilerAnalyzeGen.BodyExpr_new call 100000 [Value.vec [a, b]]
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "let-emit-eval" (do
    let n ← CompilerAnalyzeGen.ConstantExpr_new call 100000 [Value.str "v"]
    let symv := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "x")]
    let lbr ← CompilerAnalyzeGen.LocalBinding_new call 100000 [Value.long 1, symv, Value.nil, n, Value.bool false, Value.nil]
    let lbr ← Clj.jset lbr "canBeCleared" (Value.bool true)
    let bi ← CompilerAnalyzeGen.BindingInit_new call 100000 [lbr, n]
    let body ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "b"]
    let e ← CompilerAnalyzeGen.LetExpr_new call 100000 [Value.vec [bi], body, Value.bool false]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "def-emit-eval" (do
    let init ← CompilerAnalyzeGen.ConstantExpr_new call 100000 [Value.str "v"]
    let e ← CompilerAnalyzeGen.DefExpr_new call 100000 [Value.nil, Value.long 0, Value.long 0, Value.nil, init, Value.nil, Value.bool true, Value.bool false]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "try-emit-eval" (do
    let t ← CompilerAnalyzeGen.ConstantExpr_new call 100000 [Value.str "v"]
    let e ← CompilerAnalyzeGen.TryExpr_new call 100000 [t, Value.vec [], Value.nil, Value.long 1, Value.long 2]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "try-catch-emit-eval" (do
    let t ← CompilerAnalyzeGen.ConstantExpr_new call 100000 [Value.str "v"]
    let symv := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "e")]
    let lb ← CompilerAnalyzeGen.LocalBinding_new call 100000 [Value.long 3, symv, Value.nil, Value.nil, Value.bool false, Value.nil]
    let h ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "h"]
    let cc ← CompilerAnalyzeGen.CatchClause_new call 100000 [Value.str "java.lang.Exception", lb, h]
    let e ← CompilerAnalyzeGen.TryExpr_new call 100000 [t, Value.vec [cc], Value.nil, Value.long 1, Value.long 2]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "fnmethod-doemit" (do
    let body := Value.jobj "clojure.lang.Compiler.BodyExpr" [("exprs", Value.vec [Value.jobj "clojure.lang.Compiler.NilExpr" []])]
    let fm := Value.jobj "clojure.lang.Compiler.FnMethod" [("line", Value.long 1), ("restParm", Value.nil), ("prim", Value.nil), ("retClass", Value.nil), ("reqParms", Value.vec []), ("argLocals", Value.vec []), ("body", body)]
    let _ ← call fm "doEmit" [Value.nil, Value.jobj "clojure.asm.ClassVisitor" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "fnmethod-emit" (do
    let body := Value.jobj "clojure.lang.Compiler.BodyExpr" [("exprs", Value.vec [Value.jobj "clojure.lang.Compiler.NilExpr" []])]
    let fm := Value.jobj "clojure.lang.Compiler.FnMethod" [("line", Value.long 1), ("restParm", Value.nil), ("prim", Value.nil), ("retClass", Value.nil), ("reqParms", Value.vec []), ("argLocals", Value.vec []), ("body", body), ("canBeDirect", Value.bool false)]
    let _ ← call fm "emit" [fm, Value.jobj "clojure.asm.ClassVisitor" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "objexpr-structure" (do
    let o := Value.jobj "clojure.lang.Compiler.ObjExpr" [("name", Value.str "clj.lean.Probe"), ("internalName", Value.str "clj/lean/Probe"), ("objtype", Value.str "clj/lean/Probe"), ("line", Value.long 1), ("column", Value.long 1), ("closes", Value.mapv []), ("closesExprs", Value.vec []), ("fields", Value.nil), ("constants", Value.vec []), ("usedConstants", Value.setv []), ("keywordCallsites", Value.vec []), ("protocolCallsites", Value.vec []), ("opts", Value.mapv []), ("src", Value.nil), ("classMeta", Value.nil), ("altCtorDrops", Value.long 0), ("letfn", Value.bool false), ("onceOnly", Value.bool false), ("isStatic", Value.bool false), ("hasMeta", Value.bool false)]
    let _ ← call o "compile" [Value.str "java/lang/Object", Value.jarray [], Value.bool false]
    let vs ← Clj.ARun.classVisits
    let ms ← Clj.ARun.classMethods
    pure (Value.vec ((vs ++ ms).map Value.str)))
  row "letfn-emit-eval" (do
    let init ← CompilerAnalyzeGen.ObjExpr_new call 100000 [Value.nil]
    let symv := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "f")]
    let lb ← CompilerAnalyzeGen.LocalBinding_new call 100000 [Value.long 1, symv, Value.nil, init, Value.bool false, Value.nil]
    let bi ← CompilerAnalyzeGen.BindingInit_new call 100000 [lb, init]
    let body ← CompilerAnalyzeGen.ConstantExpr_new call 100000 [Value.str "v"]
    let e ← CompilerAnalyzeGen.LetFnExpr_new call 100000 [Value.vec [bi], body]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "nil-emit-eval" (do
    let e ← CompilerAnalyzeGen.NilExpr_new call 100000 []
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "nil-emit-statement" (do
    let e ← CompilerAnalyzeGen.NilExpr_new call 100000 []
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "string-emit-eval" (do
    let e ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "hi"]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "string-emit-statement" (do
    let e ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "hi"]
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "bool-true-emit-eval" (do
    let e ← CompilerAnalyzeGen.BooleanExpr_new call 100000 [Value.bool true]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "bool-true-emit-statement" (do
    let e ← CompilerAnalyzeGen.BooleanExpr_new call 100000 [Value.bool true]
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "bool-false-emit-eval" (do
    let e ← CompilerAnalyzeGen.BooleanExpr_new call 100000 [Value.bool false]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "number-emit-eval" (do
    let e ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "number-emit-expression" (do
    let e ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let _ ← call e "emit" [Value.kw "EXPRESSION", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "number-emit-statement" (do
    let e ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "keyword-emit-eval" (do
    let e ← CompilerAnalyzeGen.KeywordExpr_new call 100000 [Value.kw "a"]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "keyword-emit-statement" (do
    let e ← CompilerAnalyzeGen.KeywordExpr_new call 100000 [Value.kw "a"]
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "constant-emit-eval" (do
    let e ← CompilerAnalyzeGen.ConstantExpr_new call 100000 [Value.long 7]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "empty-list-emit-eval" (do
    let e ← CompilerAnalyzeGen.EmptyExpr_new call 100000 [Value.lst []]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "empty-vector-emit-statement" (do
    let e ← CompilerAnalyzeGen.EmptyExpr_new call 100000 [Value.vec []]
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "empty-map-emit-eval" (do
    let e ← CompilerAnalyzeGen.EmptyExpr_new call 100000 [Value.mapv []]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "empty-set-emit-eval" (do
    let e ← CompilerAnalyzeGen.EmptyExpr_new call 100000 [Value.setv []]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "list-emit-eval" (do
    let s ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "a"]
    let n ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let e ← CompilerAnalyzeGen.ListExpr_new call 100000 [Value.vec [s, n]]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "list-emit-statement" (do
    let s ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "a"]
    let n ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let e ← CompilerAnalyzeGen.ListExpr_new call 100000 [Value.vec [s, n]]
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "vector-emit-eval" (do
    let s ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "a"]
    let n ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let e ← CompilerAnalyzeGen.VectorExpr_new call 100000 [Value.vec [s, n]]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "vector-emit-statement" (do
    let s ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "a"]
    let n ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let e ← CompilerAnalyzeGen.VectorExpr_new call 100000 [Value.vec [s, n]]
    let _ ← call e "emit" [Value.kw "STATEMENT", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "map-emit-eval" (do
    let k ← CompilerAnalyzeGen.KeywordExpr_new call 100000 [Value.kw "a"]
    let n ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let e ← CompilerAnalyzeGen.MapExpr_new call 100000 [Value.vec [k, n]]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "set-emit-eval" (do
    let n ← CompilerAnalyzeGen.NumberExpr_new call 100000 [Value.long 1]
    let e ← CompilerAnalyzeGen.SetExpr_new call 100000 [Value.vec [n]]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "if-emit-eval" (do
    let t ← CompilerAnalyzeGen.BooleanExpr_new call 100000 [Value.bool true]
    let a ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "a"]
    let b ← CompilerAnalyzeGen.StringExpr_new call 100000 [Value.str "b"]
    let e ← CompilerAnalyzeGen.IfExpr_new call 100000 [Value.long 0, Value.long 0, t, a, b]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
  row "invoke-emit-eval" (do
    let f ← CompilerAnalyzeGen.KeywordExpr_new call 100000 [Value.kw "a"]
    let m ← CompilerAnalyzeGen.ConstantExpr_new call 100000 [Value.mapv [(Value.kw "a", Value.long 1)]]
    let e ← CompilerAnalyzeGen.InvokeExpr_new call 100000 [Value.nil, Value.long 0, Value.long 0, Value.nil, f, Value.vec [m], Value.bool false]
    let _ ← call e "emit" [Value.kw "EVAL", Value.nil, Value.jobj "clojure.asm.commons.GeneratorAdapter" []]
    let cs ← Clj.ARun.asmCalls
    pure (Value.vec (cs.map Value.str)))
