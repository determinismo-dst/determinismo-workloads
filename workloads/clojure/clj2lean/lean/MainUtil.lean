import UtilGen
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error e => "ERR " ++ (repr e).pretty

def row (label : String) (r : Run Value) : IO Unit :=
  IO.println (label ++ " => " ++ run1 r)

def main : IO Unit := do
  let call := UtilGen.javaCall 10
  row "equals-ss" (UtilGen.Util_equals call [Value.str "a", Value.str "a"])
  row "equals-sb" (UtilGen.Util_equals call [Value.str "a", Value.str "b"])
  row "equals-nn" (UtilGen.Util_equals call [Value.nil, Value.nil])
  row "equals-ns" (UtilGen.Util_equals call [Value.nil, Value.str "a"])
  row "equals-ll" (UtilGen.Util_equals call [Value.long 1, Value.long 1])
  row "equals-l2" (UtilGen.Util_equals call [Value.long 1, Value.long 2])
  row "identical-ss" (UtilGen.Util_identical call [Value.str "a", Value.str "a"])
  row "identical-l2" (UtilGen.Util_identical call [Value.long 1, Value.long 2])
  row "hash-s" (UtilGen.Util_hash call [Value.str "abc"])
  row "hash-l" (UtilGen.Util_hash call [Value.long 1])
  row "hash-nil" (UtilGen.Util_hash call [Value.nil])
  row "hashCombine-1-2" (UtilGen.Util_hashCombine call [Value.long 1, Value.long 2])
  row "hashCombine-0-0" (UtilGen.Util_hashCombine call [Value.long 0, Value.long 0])
  row "isInteger-l" (UtilGen.Util_isInteger call [Value.long 1])
  row "isInteger-s" (UtilGen.Util_isInteger call [Value.str "a"])
  row "isInteger-d" (UtilGen.Util_isInteger call [Value.double 1.0])
  row "isInteger-nil" (UtilGen.Util_isInteger call [Value.nil])
