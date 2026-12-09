import GenTotal
import Clj.Render

open Clj

def cases : List (String × List Value) := [
  ("total/sum", [Value.vec [Value.long 1, Value.long 2, Value.long 3]]),
  ("total/sum", [Value.vec []]),
  ("total/sum-squares", [Value.vec [Value.long 1, Value.long 2, Value.long 3]]),
  ("total/count-positives", [Value.vec [Value.long (-1), Value.long 0, Value.long 2, Value.long 3]]),
  ("total/add-if", [Value.bool true, Value.long 3, Value.long 4]),
  ("total/add-if", [Value.bool false, Value.long 3, Value.long 4]),
  ("total/normalize", [Value.long 5]),
  ("total/pair", [Value.long 1, Value.long 2]),
  ("total/sum-pairs", [Value.vec [Value.vec [Value.long 1, Value.long 2], Value.vec [Value.long 3, Value.long 4]]])
]

def main : IO Unit := do
  for (name, args) in cases do
    match GenTotal.lookup name with
    | some id =>
        let call := GenTotal.call 1000000
        match (do let v ← call (Value.closure id []) args; Clj.realizeDeep call 100000 v).toExcept with
        | .ok v => IO.println s!"{name} => {render v}"
        | .error e => IO.println s!"{name} => ERROR {repr e}"
    | none => IO.println s!"{name} => ERROR unknown function"
