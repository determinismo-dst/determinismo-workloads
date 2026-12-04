import Diff
import ClangRepl.Props

open Determinismo ClangRepl

/-- Every sequence of the searched `Value` operations, up to a length, run on the hand replica and
on the code cpp2lean generated from Value.cpp, compared after every operation. -/
def main (args : List String) : IO Unit := do
  let maxLen := (args.head?.bind String.toNat?).getD 3
  -- a few fixed cases first
  let cases : List (String × List ClangRepl.Value.Op) := [
    ("create, destroy", [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .destroy 0]),
    ("copy, destroy both", [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0, .destroy 0, .destroy 1]),
    ("small array", [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)], .destroy 0]),
    ("self copy-assignment", [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyAssign 0 0])]
  for (name, ops) in cases do
    IO.println s!"{name}: {(Diff.diff 2 ops).getD "agree"}"
  let run (n : Nat) (src : Source) : Ended :=
    match (Props.genOps Props.valueOps n).run { source := src } with
    | .ok os d => { taken := d.taken, violation := (Diff.diff 2 os).map fun m => ("refines", m) }
    | .error _ d => { taken := d.taken, violation := none }
  let (r, total) := Props.byLength run maxLen
  match r with
  | some (c, n) => IO.println s!"== the generated code and the hand replica disagree at length {n}, after {total} sequences: {c.detail}"
  | none => IO.println s!"== the generated code and the hand replica agree on all {total} sequences of up to {maxLen} operations"
