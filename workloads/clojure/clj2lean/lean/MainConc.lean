import GenConc
import Clj.Render
import Clj.Sched

open Clj

def cases : List (String × List Value) := [
  ("conc/atomic-incs", []),
  ("conc/racy-incs", []),
  ("conc/handoff", []),
  ("conc/transfer-total", []),
  ("conc/commute-view", []),
  ("conc/pingpong", []),
  ("conc/closed-drain", []),
  ("conc/alts-closed-put", []),
  ("conc/go-pingpong", []),
  ("conc/go-value", []),
  ("conc/go-alts-twice", [])
]

def showEnd (call : Value → List Value → M Value) (w : W) : String :=
  match w.mainResult with
  | .ok v =>
    match (Clj.realizeDeep call 100000 v).toExcept with
    | .ok v => render v
    | .error e => e.shown
  | .error (.unsupported "waiting") => "DEADLOCK"
  | .error e => e.shown

/-- `conc-model [fix] [attempts N]`: every world each case can reach; `fix` runs the STM with S1's fix and core.async with A1's, `attempts` bounds a transaction's attempts (3). -/
def main (argv : List String) : IO Unit := do
  let fix := argv.contains "fix"
  let attempts := ((argv.dropWhile (· != "attempts")).drop 1).head?.bind String.toNat? |>.getD 3
  for (name, args) in cases do
    match GenConc.lookup name with
    | some id =>
        let call := GenConc.call 100000
        let w0 := W.start (Value.closure id []) args (fixCommute := fix) (maxAttempts := attempts) (fixAlts := fix)
        match W.explore call 1000000 (WSet.leaf.insert w0) [w0] with
        | some s =>
          let ends := s.toList.filter (fun w => (w.next call).isEmpty)
          let strs := (ends.map (showEnd call)).eraseDups.mergeSort (fun a b => decide (a < b) || a == b)
          IO.println s!"{name} => {String.intercalate " | " strs}"
          IO.eprintln s!"{name}: {s.size} worlds, {ends.length} ends"
        | none => IO.println s!"{name} => CUT"
    | none => IO.println s!"{name} => ERROR unknown function"
