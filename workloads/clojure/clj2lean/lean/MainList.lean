import ListGen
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
  let call := ListGen.javaCall 100
  let empty := ListGen.PersistentList_EMPTY
  let l1 := call empty "cons" [Value.long 1]
  let l2 := bindV l1 (fun v => call v "cons" [Value.long 2])
  let l3 := bindV l2 (fun v => call v "cons" [Value.long 3])
  row "empty-count" (call empty "count" [])
  row "empty-cons-first" (bindV (call empty "cons" [Value.long 9]) (fun v => call v "first" []))
  row "list-first" (bindV l3 (fun v => call v "first" []))
  row "list-count" (bindV l3 (fun v => call v "count" []))
  row "list-next-first" (bindV l3 (fun v => bindV (call v "next" []) (fun n => call n "first" [])))
  row "list-more-first" (bindV l3 (fun v => bindV (call v "more" []) (fun n => call n "first" [])))
  row "list-peek" (bindV l3 (fun v => call v "peek" []))
  row "list-pop-first" (bindV l3 (fun v => bindV (call v "pop" []) (fun n => call n "first" [])))
  row "list-empty-count" (bindV l3 (fun v => bindV (call v "empty" []) (fun n => call n "count" [])))
  let c1 := bindV l3 (fun l => ListGen.Cons_new call [Value.long 7, l])
  row "cons-first" (bindV c1 (fun v => call v "first" []))
  row "cons-count" (bindV c1 (fun v => call v "count" []))
  row "cons-next-first" (bindV c1 (fun v => bindV (call v "next" []) (fun n => call n "first" [])))
