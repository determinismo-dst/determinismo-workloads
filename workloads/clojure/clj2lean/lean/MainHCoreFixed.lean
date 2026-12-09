import GenHCoreFixed
import Clj.Render
import Clj.Sched

open Clj

def cases : List (String × List Value) := [
  ("hcore/sv-count", []),
  ("hcore/sv-nth", []),
  ("hcore/sv-nth-default", []),
  ("hcore/sv-seq", []),
  ("hcore/sv-get", []),
  ("hcore/sv-invoke", []),
  ("hcore/sv-vector?", []),
  ("hcore/sv-eq", []),
  ("hcore/sv-peek", []),
  ("hcore/sv-chunks", []),
  ("hcore/sv-loads-once", []),
  ("hcore/sv-reduce", []),
  ("hcore/sv-reduce-init", []),
  ("hcore/sv-into", []),
  ("hcore/sv-conj", []),
  ("hcore/sv-eq-left", []),
  ("hcore/chunked-reduce", []),
  ("hcore/chunks-vec", []),
  ("hcore/scv-nth", []),
  ("hcore/scv-count", []),
  ("hcore/scv-reduce", []),
  ("hcore/scv-seq", []),
  ("hcore/scv-into", []),
  ("hcore/scv-eq", []),
  ("hcore/chunk-id", [])
]

def showEnd (call : Value → List Value → M Value) (w : W) : String :=
  match w.mainResult with
  | .ok v => render v
  | .error (.unsupported "waiting") => "DEADLOCK"
  | .error e => e.shown

/-- `conc-model [fix] [attempts N]`: every world each case can reach; `fix` runs the STM with S1's fix and core.async with A1's, `attempts` bounds a transaction's attempts (3). -/
def main (argv : List String) : IO Unit := do
  let fix := argv.contains "fix"
  let attempts := ((argv.dropWhile (· != "attempts")).drop 1).head?.bind String.toNat? |>.getD 3
  for (name, args) in cases do
    match GenHCoreFixed.lookup name with
    | some id =>
        let call := GenHCoreFixed.call 100000
        let w0 := W.start (realizedFn (Value.closure id [])) args (fixCommute := fix) (maxAttempts := attempts) (fixAlts := fix)
        match W.explore call 1000000 (WSet.leaf.insert w0) [w0] with
        | some s =>
          let ends := s.toList.filter (fun w => (w.next call).isEmpty)
          let strs := (ends.map (showEnd call)).eraseDups.mergeSort (fun a b => decide (a < b) || a == b)
          IO.println s!"{name} => {String.intercalate " | " strs}"
          IO.eprintln s!"{name}: {s.size} worlds, {ends.length} ends"
        | none => IO.println s!"{name} => CUT"
    | none => IO.println s!"{name} => ERROR unknown function"
