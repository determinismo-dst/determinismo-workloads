import GenSet
import Clj.Render

open Clj

def cases : List (String × List Value) := [
  ("set-slice/union-count", [Value.setv [Value.long 1, Value.long 2], Value.setv [Value.long 2, Value.long 3]]),
  ("set-slice/union-count", [Value.setv [], Value.setv []]),
  ("set-slice/union-has", [Value.setv [Value.long 1, Value.long 2], Value.setv [Value.long 2, Value.long 3], Value.long 3]),
  ("set-slice/union-has", [Value.setv [Value.long 1, Value.long 2], Value.setv [Value.long 2, Value.long 3], Value.long 5]),
  ("set-slice/union-empty-count", []),
  ("set-slice/union-one-count", [Value.setv [Value.long 1, Value.long 2, Value.long 3]]),
  ("set-slice/difference-count", [Value.setv [Value.long 1, Value.long 2, Value.long 3], Value.setv [Value.long 2]]),
  ("set-slice/difference-count", [Value.setv [], Value.setv [Value.long 1, Value.long 2]]),
  ("set-slice/subset?", [Value.setv [Value.long 1, Value.long 2], Value.setv [Value.long 1, Value.long 2, Value.long 3]]),
  ("set-slice/subset?", [Value.setv [Value.long 1, Value.long 4], Value.setv [Value.long 1, Value.long 2, Value.long 3]]),
  ("set-slice/superset?", [Value.setv [Value.long 1, Value.long 2, Value.long 3], Value.setv [Value.long 1, Value.long 2]]),
  ("set-slice/superset?", [Value.setv [Value.long 1, Value.long 2], Value.setv [Value.long 1, Value.long 2, Value.long 3]]),
  ("set-slice/select-positive-count", [Value.setv [Value.long (-2), Value.long (-1), Value.long 0, Value.long 1, Value.long 2, Value.long 3]]),
  ("set-slice/intersection-count", [Value.setv [Value.long 1, Value.long 2, Value.long 3], Value.setv [Value.long 1, Value.long 2]]),
  ("set-slice/intersection-count", [Value.setv [Value.long 1, Value.long 2], Value.setv [Value.long 1, Value.long 2, Value.long 3]]),
  ("set-slice/intersection-count", [Value.setv [], Value.setv [Value.long 1]]),
  ("set-slice/intersection-count", [Value.setv [Value.long 1], Value.setv []]),
  ("set-slice/index-count", [Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "b", Value.long 20)]], Value.vec [Value.kw "a"]]),
  ("set-slice/index-contains", [Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "b", Value.long 20)]], Value.vec [Value.kw "a"], Value.mapv [(Value.kw "a", Value.long 1)]]),
  ("set-slice/index-contains", [Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "b", Value.long 20)]], Value.vec [Value.kw "a"], Value.mapv [(Value.kw "a", Value.long 9)]]),
  ("set-slice/join-count", [Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "b", Value.long 20)]], Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "c", Value.long 100)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "c", Value.long 200)]]]),
  ("set-slice/join-has", [Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "b", Value.long 20)]], Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "c", Value.long 100)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "c", Value.long 200)]], Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10), (Value.kw "c", Value.long 100)]]),
  ("set-slice/join-has", [Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "b", Value.long 20)]], Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "c", Value.long 100)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "c", Value.long 200)]], Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10), (Value.kw "c", Value.long 9)]]),
  ("set-slice/rename-get", [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 2)], Value.kw "x"]),
  ("set-slice/rename-get", [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 2)], Value.kw "a"]),
  ("set-slice/invert-get", [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 2)], Value.long 1]),
  ("set-slice/join-keymap-count", [Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "b", Value.long 20)]], Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "c", Value.long 100)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "c", Value.long 200)]], Value.mapv [(Value.kw "a", Value.kw "a")]]),
  ("set-slice/join-keymap-has", [Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "b", Value.long 20)]], Value.setv [Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "c", Value.long 100)], Value.mapv [(Value.kw "a", Value.long 2), (Value.kw "c", Value.long 200)]], Value.mapv [(Value.kw "a", Value.kw "a")], Value.mapv [(Value.kw "a", Value.long 1), (Value.kw "b", Value.long 10), (Value.kw "c", Value.long 100)]]),
  ("set-slice/difference-three-count", [Value.setv [Value.long 1, Value.long 2, Value.long 3, Value.long 4], Value.setv [Value.long 1], Value.setv [Value.long 2, Value.long 9]])
]

def main : IO Unit := do
  for (name, args) in cases do
    match GenSet.lookup name with
    | some id =>
        let call := GenSet.call 1000000
        match (do let v ← call (Value.closure id []) args; Clj.realizeDeep call 100000 v).toExcept with
        | .ok v => IO.println s!"{name} => {render v}"
        | .error e => IO.println s!"{name} => ERROR {repr e}"
    | none => IO.println s!"{name} => ERROR unknown function"
