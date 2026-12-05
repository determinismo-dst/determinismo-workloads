import VarGen
import SymbolGen
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error e => "ERR " ++ (repr e).pretty

def bindV (r : Run Value) (f : Value → Run Value) : Run Value := match r with
  | .ok v => f v
  | .error e => .error e

def row (label : String) (r : Run Value) : IO Unit :=
  IO.println (label ++ " => " ++ run1 r)

def main : IO Unit := do
  let call := VarGen.javaCall 100
  let sc := SymbolGen.javaCall 100
  let nsSym := SymbolGen.Symbol_intern_1 sc [Value.str "my.ns"]
  let varSym := SymbolGen.Symbol_intern_1 sc [Value.str "x"]
  let v0 := VarGen.Var_create_1 call [Value.long 42]
  row "create-root" (bindV v0 (fun v => call v "getRawRoot" []))
  row "create-get" (bindV v0 (fun v => call v "get" []))
  row "create-hasRoot" (bindV v0 (fun v => call v "hasRoot" []))
  row "create-toString" (bindV v0 (fun v => call v "toString" []))
  row "create-dynamic" (bindV v0 (fun v => call v "isDynamic" []))
  row "setDynamic" (bindV v0 (fun v => bindV (call v "setDynamic" []) (fun d => call d "isDynamic" [])))
  let ns1 := bindV nsSym (fun s => VarGen.Namespace_new call [s])
  row "namespace-toString" (bindV ns1 (fun n => call n "toString" []))
  row "namespace-name" (bindV ns1 (fun n => bindV (call n "getName" []) (fun s => call s "toString" [])))
  let v1 := bindV ns1 (fun n => bindV varSym (fun s => VarGen.Var_new call [n, s, Value.long 7]))
  row "var-root" (bindV v1 (fun v => call v "getRawRoot" []))
  row "var-toString" (bindV v1 (fun v => call v "toString" []))
