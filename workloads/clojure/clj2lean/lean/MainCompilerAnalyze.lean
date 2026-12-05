import CompilerAnalyzeGen
import Clj.Reader
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error _ => "ERR"

def bindV (r : Run Value) (f : Value → Run Value) : Run Value := match r with
  | .ok v => f v
  | .error e => .error e

def valOf (r : Run Value) : Value := match r with
  | .ok v => v
  | .error _ => Value.nil

def formOf (s : String) : Run Value := match Clj.readString s with
  | .ok v => pure v
  | .error e => .error e

def row (label : String) (r : Run Value) : IO Unit :=
  IO.println (label ++ " => " ++ run1 r)

def main : IO Unit := do
  let call := CompilerAnalyzeGen.javaCall 100
  let ctx := Value.kw "EVAL"
  let analyze := fun f => CompilerAnalyzeGen.Compiler_analyze_2 call [ctx, f]
  row "nil" (bindV (formOf "nil") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "true" (bindV (formOf "true") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "false" (bindV (formOf "false") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "long" (bindV (formOf "42") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "double" (bindV (formOf "3.5") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "string" (bindV (formOf "\"hi\"") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "keyword" (bindV (formOf ":kw") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "empty-list" (bindV (formOf "()") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "empty-vector" (bindV (formOf "[]") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "empty-map" (bindV (formOf "{}") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "empty-set" (bindV (formOf "#{}") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "vector" (bindV (formOf "[1 2]") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "map" (bindV (formOf "{:a 1}") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "set" (bindV (formOf "#{1 2}") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "nested-vector" (bindV (formOf "[[1] 2]") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "nested-map" (bindV (formOf "{:a [1] :b 2}") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "quote-symbol" (bindV (formOf "(quote x)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "quote-list" (bindV (formOf "(quote (a b))") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "quote-vector" (bindV (formOf "(quote [1 2])") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "do" (bindV (formOf "(do 1 2)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "do-empty" (bindV (formOf "(do)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "invoke-keyword" (bindV (formOf "(:a {:a 1})") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "invoke-vector" (bindV (formOf "([1 2] 0)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "invoke-map" (bindV (formOf "({:a 1} :a)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "invoke-set" (bindV (formOf "(#{1 2} 1)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  let sym := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "x")]
  let num := valOf (CompilerAnalyzeGen.NumberExpr_new call [Value.long 1])
  let lbr := CompilerAnalyzeGen.LocalBinding_new call [Value.long 0, sym, Value.nil, num, Value.bool true, Value.nil]
  row "local-binding-name" (bindV lbr (fun lb => Clj.jfield lb "name"))
  row "local-binding-idx" (bindV lbr (fun lb => Clj.jfield lb "idx"))
  row "local-binding-isarg" (bindV lbr (fun lb => Clj.jfield lb "isArg"))
  let bir := bindV lbr (fun lb => CompilerAnalyzeGen.BindingInit_new call [lb, num])
  row "binding-init-binding-name" (bindV bir (fun bi => bindV (call bi "binding" []) (fun lb => Clj.jfield lb "name")))
  row "binding-init-init-eval" (bindV bir (fun bi => bindV (call bi "init" []) (fun e => call e "eval" [])))
  row "fn-class" (bindV (formOf "(fn* [] 42)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "let-class" (bindV (formOf "(let* [x 1] 42)") (fun f => bindV (analyze f) (fun e => pure (Clj.classOfV e))))
  row "fn-eval" (bindV (formOf "((fn* [] 42))") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "let-eval" (bindV (formOf "(let* [x 1] x)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "fn-param" (bindV (formOf "((fn* [x] x) 7)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "fn-two-params" (bindV (formOf "((fn* [x y] x) 1 2)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "let-two-bindings" (bindV (formOf "(let* [x 1 y 2] y)") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
  row "let-if" (bindV (formOf "(let* [x 1] (if x 2 3))") (fun f => bindV (analyze f) (fun e => call e "eval" [])))
