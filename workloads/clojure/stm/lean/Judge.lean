import Stm

/-!
# `stm-judge model`: a JVM history (tests/stm_history.clj, on stdin) judged by the Lean Elle
-/

open Stm

def parseInts (s : String) : List Int :=
  if s.isEmpty then [] else (s.splitOn ",").map String.toInt!

def parseObs (tok : String) : Option Obs :=
  match tok.splitOn ":" with
  | ["r", k, vs] => some (.read k.toNat! (parseInts vs))
  | ["a", k, x] => some (.append k.toNat! x.toInt!)
  | _ => none

def parseLine (l : String) : Option Ev :=
  match (l.splitOn " ").filter (!·.isEmpty) with
  | ["invoke", t] => some (.invoke t.toNat!)
  | "ok" :: t :: toks => some (.ok t.toNat! (toks.filterMap parseObs))
  | _ => none

def main (args : List String) : IO UInt32 := do
  let model := args.headD "snapshot-isolation"
  let stdin ← IO.getStdin
  let mut evs : Array Ev := #[]
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    if let some e := parseLine (l.replace "\n" "") then evs := evs.push e
  let oks := evs.toList.filter fun | .ok .. => true | _ => false
  match judge evs.toList model with
  | none =>
    IO.println s!"{model}: valid ({oks.length} transactions)"
    return 0
  | some as =>
    IO.println s!"{model}: NOT valid ({oks.length} transactions): {as}"
    return 1
