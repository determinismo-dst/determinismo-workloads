import CompilerAnalyzerGen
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

def row (label : String) (r : Run Value) : IO Unit :=
  IO.println (label ++ " => " ++ run1 r)

def main : IO Unit := do
  let call := CompilerAnalyzerGen.javaCall 100
  let nilx := CompilerAnalyzerGen.NilExpr_new call []
  row "nil-eval" (bindV nilx (fun v => call v "eval" []))
  let tru := CompilerAnalyzerGen.BooleanExpr_new call [Value.bool true]
  row "true-eval" (bindV tru (fun v => call v "eval" []))
  let fls := CompilerAnalyzerGen.BooleanExpr_new call [Value.bool false]
  row "false-eval" (bindV fls (fun v => call v "eval" []))
  let stx := CompilerAnalyzerGen.StringExpr_new call [Value.str "hi"]
  row "string-eval" (bindV stx (fun v => call v "eval" []))
  let emx := CompilerAnalyzerGen.EmptyExpr_new call [Value.lst []]
  row "empty-list-eval" (bindV emx (fun v => call v "eval" []))
  let emv := CompilerAnalyzerGen.EmptyExpr_new call [Value.vec []]
  row "empty-vector-eval" (bindV emv (fun v => call v "eval" []))
  let kx := CompilerAnalyzerGen.KeywordExpr_new call [Value.kw "a"]
  row "keyword-eval" (bindV kx (fun v => call v "eval" []))
  let nx := CompilerAnalyzerGen.NumberExpr_new call [Value.long 42]
  row "number-eval" (bindV nx (fun v => call v "eval" []))
  let s1 := valOf (CompilerAnalyzerGen.StringExpr_new call [Value.str "a"])
  let s2 := valOf (CompilerAnalyzerGen.StringExpr_new call [Value.str "b"])
  let n1 := valOf (CompilerAnalyzerGen.NumberExpr_new call [Value.long 1])
  let n2 := valOf (CompilerAnalyzerGen.NumberExpr_new call [Value.long 2])
  let lst := valOf (CompilerAnalyzerGen.ListExpr_new call [Value.vec [s1, s2]])
  row "list-expr-eval" (call lst "eval" [])
  let vecx := valOf (CompilerAnalyzerGen.VectorExpr_new call [Value.vec [s1, s2]])
  row "vector-expr-eval" (call vecx "eval" [])
  let mapx := valOf (CompilerAnalyzerGen.MapExpr_new call [Value.vec [s1, n1]])
  row "map-expr-eval" (call mapx "eval" [])
  let setx := valOf (CompilerAnalyzerGen.SetExpr_new call [Value.vec [n1, n2]])
  row "set-expr-eval" (call setx "eval" [])
  let bodyx := valOf (CompilerAnalyzerGen.BodyExpr_new call [Value.vec [s1, n2]])
  row "body-expr-eval" (call bodyx "eval" [])
  let truex := valOf (CompilerAnalyzerGen.BooleanExpr_new call [Value.bool true])
  let ifx := valOf (CompilerAnalyzerGen.IfExpr_new call [Value.long 0, Value.long 0, truex, s1, s2])
  row "if-true-eval" (call ifx "eval" [])
  let falsex := valOf (CompilerAnalyzerGen.BooleanExpr_new call [Value.bool false])
  let ify := valOf (CompilerAnalyzerGen.IfExpr_new call [Value.long 0, Value.long 0, falsex, s1, s2])
  row "if-false-eval" (call ify "eval" [])
