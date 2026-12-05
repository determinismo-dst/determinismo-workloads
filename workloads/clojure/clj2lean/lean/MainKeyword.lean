import KeywordGen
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
  let call := KeywordGen.javaCall 100
  let symR := SymbolGen.Symbol_intern_2 call [Value.str "ns", Value.str "name"]
  let kw := bindV symR (fun s => KeywordGen.Keyword_new call [s])
  row "toString" (bindV kw (fun v => call v "toString" []))
  row "getName" (bindV kw (fun v => call v "getName" []))
  row "getNamespace" (bindV kw (fun v => call v "getNamespace" []))
  row "hashCode" (bindV kw (fun v => call v "hashCode" []))
  row "hasheq" (bindV kw (fun v => call v "hasheq" []))
