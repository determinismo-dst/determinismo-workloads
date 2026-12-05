import JavaGen
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error e => "ERR " ++ (repr e).pretty

def main : IO Unit := do
  let call := JavaGen.javaCall 100
  match JavaGen.MapEntry_new call [Value.long 1, Value.str "a"] with
  | .ok o =>
      let rkey := call o "key" []
      let rval := call o "val" []
      let rgetKey := call o "getKey" []
      let rgetValue := call o "getValue" []
      IO.println (run1 rkey ++ "|" ++ run1 rval ++ "|" ++ run1 rgetKey ++ "|" ++ run1 rgetValue)
  | .error e => IO.println ("ERR " ++ (repr e).pretty)
  match JavaGen.MapEntry_create call [Value.nil, Value.long 2] with
  | .ok o =>
      let rkey := call o "key" []
      let rval := call o "val" []
      let rgetKey := call o "getKey" []
      let rgetValue := call o "getValue" []
      IO.println (run1 rkey ++ "|" ++ run1 rval ++ "|" ++ run1 rgetKey ++ "|" ++ run1 rgetValue)
  | .error e => IO.println ("ERR " ++ (repr e).pretty)
