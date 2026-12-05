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
  let call := SymbolGen.javaCall 100
  let a := SymbolGen.Symbol_intern_1 call [Value.str "a"]
  let b := SymbolGen.Symbol_intern_1 call [Value.str "b"]
  let nsname := SymbolGen.Symbol_intern_1 call [Value.str "ns/name"]
  row "a-toString" (bindV a (fun v => call v "toString" []))
  row "a-name" (bindV a (fun v => call v "getName" []))
  row "a-ns" (bindV a (fun v => call v "getNamespace" []))
  row "a-hash" (bindV a (fun v => call v "hashCode" []))
  row "a-hasheq" (bindV a (fun v => call v "hasheq" []))
  row "a-equals-a" (bindV a (fun x => bindV a (fun y => call x "equals" [y])))
  row "a-equals-b" (bindV a (fun x => bindV b (fun y => call x "equals" [y])))
  row "nsname-toString" (bindV nsname (fun v => call v "toString" []))
  row "nsname-name" (bindV nsname (fun v => call v "getName" []))
  row "nsname-ns" (bindV nsname (fun v => call v "getNamespace" []))
  row "nsname-hash" (bindV nsname (fun v => call v "hashCode" []))
  row "nsname-hasheq" (bindV nsname (fun v => call v "hasheq" []))
