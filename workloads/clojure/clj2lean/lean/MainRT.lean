import RTGen
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error e => "ERR " ++ (repr e).pretty

def row (label : String) (r : Run Value) : IO Unit :=
  IO.println (label ++ " => " ++ run1 r)

def main : IO Unit := do
  let call := RTGen.javaCall 100
  row "count-nil" (RTGen.RT_count call [Value.nil])
  row "seq-nil" (RTGen.RT_seq call [Value.nil])
  row "count-vec" (RTGen.RT_count call [Value.vec [Value.long 1, Value.long 2, Value.long 3]])
  row "seq-vec" (RTGen.RT_seq call [Value.vec [Value.long 1, Value.long 2, Value.long 3]])
  row "count-list" (RTGen.RT_count call [Value.lst [Value.long 1, Value.long 2]])
  row "seq-list" (RTGen.RT_seq call [Value.lst [Value.long 1, Value.long 2]])
  row "count-map" (RTGen.RT_count call [Value.mapv [(Value.kw "a", Value.long 1)]])
  row "seq-map" (RTGen.RT_seq call [Value.mapv [(Value.kw "a", Value.long 1)]])
  row "count-set" (RTGen.RT_count call [Value.setv [Value.long 1, Value.long 2]])
  row "seq-set" (RTGen.RT_seq call [Value.setv [Value.long 1, Value.long 2]])
  row "count-str" (RTGen.RT_count call [Value.str "ab"])
  row "seq-str" (RTGen.RT_seq call [Value.str "ab"])
