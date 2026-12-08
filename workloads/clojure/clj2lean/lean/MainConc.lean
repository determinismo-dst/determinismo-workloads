import GenConc
import Clj.Render
import Clj.Sched

open Clj

def cases : List (String × List Value) := [
  ("conc/atomic-incs", []),
  ("conc/racy-incs", []),
  ("conc/handoff", [])
]

def showOutcome (o : W × Bool) : String :=
  if !o.2 then "CUT" else
  match o.1.mainResult with
  | .ok v => render v
  | .error (.unsupported "waiting") => "DEADLOCK"
  | .error e => s!"ERROR {e.brief}"

def main : IO Unit := do
  for (name, args) in cases do
    match GenConc.lookup name with
    | some id =>
        let call := GenConc.call 100000
        let os := (W.start call (Value.closure id []) args).outcomes call 500
        let strs := (os.map showOutcome).eraseDups.mergeSort (fun a b => decide (a < b) || a == b)
        IO.println s!"{name} => {String.intercalate " | " strs}"
    | none => IO.println s!"{name} => ERROR unknown function"
