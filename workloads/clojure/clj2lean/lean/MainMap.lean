import MapGen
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
  let call := MapGen.javaCall 100
  let arr := Value.jarray [Value.str "a", Value.long 1, Value.str "b", Value.long 2]
  let m := MapGen.PersistentArrayMap_new call [arr]
  row "count" (bindV m (fun v => call v "count" []))
  row "val-a" (bindV m (fun v => call v "valAt" [Value.str "a"]))
  row "val-z" (bindV m (fun v => call v "valAt" [Value.str "z"]))
  row "val-z-default" (bindV m (fun v => call v "valAt" [Value.str "z", Value.long 99]))
  row "contains-b" (bindV m (fun v => call v "containsKey" [Value.str "b"]))
  row "contains-z" (bindV m (fun v => call v "containsKey" [Value.str "z"]))
  let m2 := bindV m (fun v => call v "assoc" [Value.str "c", Value.long 3])
  row "assoc-count" (bindV m2 (fun v => call v "count" []))
  row "assoc-val-c" (bindV m2 (fun v => call v "valAt" [Value.str "c"]))
  row "assoc-val-a" (bindV m2 (fun v => call v "valAt" [Value.str "a"]))
  let m3 := bindV m (fun v => call v "assoc" [Value.str "a", Value.long 7])
  row "assoc-replace-count" (bindV m3 (fun v => call v "count" []))
  row "assoc-replace-val" (bindV m3 (fun v => call v "valAt" [Value.str "a"]))
