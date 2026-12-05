import VectorGen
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
  let call := VectorGen.javaCall 100
  let arr := Value.jarray [Value.long 1, Value.long 2, Value.long 3]
  let v := VectorGen.PersistentVector_adopt call [arr]
  row "count" (bindV v (fun x => call x "count" []))
  row "nth-0" (bindV v (fun x => call x "nth" [Value.long 0]))
  row "nth-1" (bindV v (fun x => call x "nth" [Value.long 1]))
  row "nth-2" (bindV v (fun x => call x "nth" [Value.long 2]))
  row "nth-oob-default" (bindV v (fun x => call x "nth" [Value.long 9, Value.long 99]))
  let v2 := bindV v (fun x => call x "assocN" [Value.long 0, Value.long 9])
  row "assoc-count" (bindV v2 (fun x => call x "count" []))
  row "assoc-nth0" (bindV v2 (fun x => call x "nth" [Value.long 0]))
  let v3 := bindV v (fun x => call x "cons" [Value.long 4])
  row "cons-count" (bindV v3 (fun x => call x "count" []))
  row "cons-nth3" (bindV v3 (fun x => call x "nth" [Value.long 3]))
  let v4 := bindV v (fun x => call x "pop" [])
  row "pop-count" (bindV v4 (fun x => call x "count" []))
  row "pop-nth1" (bindV v4 (fun x => call x "nth" [Value.long 1]))
