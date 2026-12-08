import Async
import Std.Data.HashSet

/-!
# The search

Every program of up to three operations over one or two channels, run by up to two threads, in
every interleaving the replica allows; each channel unbuffered or with a buffer of one (fixed,
dropping, sliding), open or already closed. For each kind of violation, the shortest program and
schedule are printed: over all programs; with each `alts!!`'s ports on different channels (an
`alts!!` that both puts to and takes from one channel is a known report, ask.clojure.org 338);
and the same with `put!` fixed (`St.fix`).
-/

open Async

/-- Explore every interleaving from `w`; the first final state with a violation, with the
schedule (thread per step). -/
partial def explore (w : W) (sched : List Nat) (seen : IO.Ref (Std.HashSet W)) :
    IO (Option (W × List Nat × List String)) := do
  if (← seen.get).contains w then return none
  seen.modify (·.insert w)
  let next := (List.range w.ths.length).filterMap fun t => (w.step t).map (t, ·)
  if next.isEmpty then
    let v := w.violations
    return if v.isEmpty then none else some (w, sched.reverse, v)
  for (t, w') in next do
    if let some r ← explore w' (t :: sched) seen then return some r
  return none

def chanConfigs : List Chan := Id.run do
  let mut cs := []
  for closed in [false, true] do
    cs := cs ++ [{ buf := none, takes := [], puts := [], closed }]
    for k in [BufKind.fixed, .dropping, .sliding] do
      cs := cs ++ [{ buf := some { kind := k, n := 1, items := [] }, takes := [], puts := [], closed }]
  return cs

def ports (nc : Nat) : List Port :=
  (List.range nc).flatMap fun c => [Port.take c, .put c 0]

/-- The operations over `nc` channels; put values are filled in later. -/
def ops (nc : Nat) (distinct : Bool) : List Op :=
  let basic := (List.range nc).flatMap fun c => [Op.put c 0, .take c, .close c, .offer c 0, .poll c]
  let ps := ports nc
  let pairs := ps.flatMap fun a => ps.filterMap fun b =>
    let ca := match a with | .take c => c | .put c _ => c
    let cb := match b with | .take c => c | .put c _ => c
    if a == b then none else if distinct && ca == cb then none else some (a, b)
  basic ++ pairs.flatMap fun (a, b) => [Op.alts [a, b] false, .alts [a, b] true]

/-- Number the puts' values 1, 2, ... so each value is distinct. -/
def number (prog : List (List Op)) : List (List Op) := Id.run do
  let mut n := 0
  let mut out := []
  for th in prog do
    let mut th' := []
    for op in th do
      match op with
      | .put c _ => n := n + 1; th' := th' ++ [.put c n]
      | .offer c _ => n := n + 1; th' := th' ++ [.offer c n]
      | .alts ps d =>
        let mut ps' := []
        for p in ps do
          match p with
          | .put c _ => n := n + 1; ps' := ps' ++ [.put c n]
          | p => ps' := ps' ++ [p]
        th' := th' ++ [.alts ps' d]
      | op => th' := th' ++ [op]
    out := out ++ [th']
  return out

/-- Thread shapes of a program with `size` operations, at most two threads. -/
def shapes (size : Nat) : List (List Nat) :=
  (List.range (size + 1)).filterMap fun a =>
    let b := size - a
    if a = 0 then none else if b = 0 then some [a] else if a ≥ b then some [a, b] else none

def seqs (alpha : List Op) : Nat → List (List Op)
  | 0 => [[]]
  | n + 1 => alpha.flatMap fun o => (seqs alpha n).map (o :: ·)

def search (distinct : Bool) (maxSize : Nat) (fix : Bool := false) : IO Unit := do
  let mut found : List String := []
  for size in List.range (maxSize + 1) do
    if size = 0 then continue
    for nc in [1, 2] do
      let alpha := ops nc distinct
      for shape in shapes size do
        let progs : List (List (List Op)) := match shape with
          | [a] => (seqs alpha a).map ([·])
          | [a, b] => (seqs alpha a).flatMap fun x => (seqs alpha b).map ([x, ·])
          | _ => []
        let configs : List (List Chan) := match nc with
          | 1 => chanConfigs.map ([·])
          | _ => chanConfigs.flatMap fun c0 => chanConfigs.map ([c0, ·])
        for prog in progs do
          let prog := number prog
          for chans in configs do
            let w : W := { s := { chans, flags := [], calls := [], evs := [], fix }, ths := prog.map ({ prog := · }) }
            let seen ← IO.mkRef ({} : Std.HashSet W)
            if let some (wf, sched, vs) ← explore w [] seen then
              -- one report per kind: the properties broken, and what the unseen callbacks carried
              let tags := [("unseen", !wf.unseenCalls.isEmpty), ("alts", !wf.altsMismatch.isEmpty),
                ("fifo", !wf.fifoViolations.isEmpty), ("accept", !wf.unacceptedPuts.isEmpty)]
              let payloads := wf.unseenCalls.map fun (_, p) => match p with
                | .val (some _) => "value" | .val none => "nil" | .ok b => s!"{b}"
              let kinds := ["value", "nil", "true", "false"].filter payloads.contains
              let key := String.intercalate "," ((tags.filter (·.2)).map (·.1) ++ kinds)
              if !found.contains key then
                found := found ++ [key]
                IO.println s!"-- {key}: {size} operation(s)"
                for v in vs do IO.println s!"   {v}"
                IO.println s!"   channels: {repr chans}"
                for (t, th) in (List.range prog.length).zip prog do
                  IO.println s!"   thread {t}: {repr th}"
                IO.println s!"   schedule (thread per step): {sched}"
                IO.println s!"   results: {repr (wf.ths.map (·.results))}"
  IO.println s!"== {found.length} kind(s) of violation up to {maxSize} operations"

def main (args : List String) : IO Unit := do
  let maxSize := (args.headD "3").toNat!
  IO.println "== all programs"
  search false maxSize
  IO.println "== alts!! ports on different channels"
  search true maxSize
  IO.println "== alts!! ports on different channels, put! with the fix (Async/Chan.lean, St.put)"
  search true maxSize (fix := true)
