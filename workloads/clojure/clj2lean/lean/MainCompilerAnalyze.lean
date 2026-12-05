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
