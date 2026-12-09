import GenBclj
import Clj.Render

open Clj

def cases : List (String × List Value) := [
  ("bclj/map-put-get", []),
  ("bclj/map-from-size", []),
  ("bclj/map-remove", []),
  ("bclj/map-update", []),
  ("bclj/map-datafy", []),
  ("bclj/list-ops", []),
  ("bclj/list-seq", []),
  ("bclj/set-ops", [])
]

def main : IO Unit := do
  for (name, args) in cases do
    match GenBclj.lookup name with
    | some id =>
        let call := GenBclj.call 1000000
        let prog := do let v ← call (Value.closure id []) args; Clj.realizeDeep call 100000 v
        match (Java.runSolo call ({ threads := [] } : W) prog 100000000).2 with
        | .ok v => IO.println s!"{name} => {render v}"
        | .error e =>
          match e.exception with
          | some (cls, _, true) => IO.println s!"{name} => ERROR {cls}"
          | _ => IO.println s!"{name} => ERROR {repr e}"
    | none => IO.println s!"{name} => ERROR unknown function"
