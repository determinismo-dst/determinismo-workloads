import Async
import Std.Data.HashSet

/-!
# The search

Every program of up to three operations over one or two channels, run by up to two threads, in
every interleaving the replica allows; each channel unbuffered or with a buffer of one (fixed,
dropping, sliding), open or already closed. For each kind of violation, the shortest program and
schedule are printed: over all programs; with each `alts!!`'s ports on different channels (an
`alts!!` that both puts to and takes from one channel is a known report, ask.clojure.org 338);
and the same with `put!` fixed (`St.fix`). Then channels with transducers and promise channels
(channel 0), the second channel unbuffered or with a fixed buffer of one, with `put!` fixed and
the completion called once (`St.fixComplete`): calling it on every take from a drained closed
channel is known (ASYNC-183, `Counterexamples.lean`) and would hide the rest.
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

/-- Channel 0 of the transducer search: a buffer of one (fixed, dropping, sliding) or a promise
buffer, with each transducer (the promise buffer also without), open or closed. -/
def xfConfigs : List Chan := Id.run do
  let mut cs := []
  for closed in [false, true] do
    for k in [BufKind.fixed, .dropping, .sliding, .promise] do
      let xfs : List (Option Xf) :=
        (if k == .promise then [none] else []) ++ [Xf.inc, .odd, .take 1, .take 2, .dup, .sum].map some
      for xf in xfs do
        cs := cs ++ [{ buf := some { kind := k, n := 1, items := [] }, takes := [], puts := [], closed,
                       xf, xst := (xf.map Xf.init).getD 0 }]
  return cs

def plainConfigs : List Chan :=
  [{ buf := none, takes := [], puts := [], closed := false },
   { buf := some { kind := .fixed, n := 1, items := [] }, takes := [], puts := [], closed := false }]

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

/-- One run: every interleaving of `prog` over `chans`; the kind of the first violation found and
its report. -/
def runOne (prog : List (List Op)) (chans : List Chan) (fix fixComplete : Bool) :
    IO (Option (String × String)) := do
  let w : W := { s := { chans, flags := [], calls := [], evs := [], fix, fixComplete }, ths := prog.map ({ prog := · }) }
  let seen ← IO.mkRef ({} : Std.HashSet W)
  let some (wf, sched, vs) ← explore w [] seen | return none
  -- the kind: the properties broken, and what the unseen callbacks carried
  let tags := [("unseen", !wf.unseenCalls.isEmpty), ("alts", !wf.altsMismatch.isEmpty),
    ("fifo", !wf.fifoViolations.isEmpty), ("accept", !wf.unacceptedPuts.isEmpty),
    ("complete2", !wf.completeTwice.isEmpty), ("bypass", !wf.bypass.isEmpty),
    ("promise", !wf.promiseViolations.isEmpty), ("stranded", !wf.stranded.isEmpty)]
  let payloads := wf.unseenCalls.map fun (_, p) => match p with
    | .val (some _) => "value" | .val none => "nil" | .ok b => s!"{b}"
  let kinds := ["value", "nil", "true", "false"].filter payloads.contains
  let key := String.intercalate "," ((tags.filter (·.2)).map (·.1) ++ kinds)
  let mut out := ""
  for v in vs do out := out ++ s!"   {v}\n"
  out := out ++ s!"   channels: {repr chans}\n"
  for (t, th) in (List.range prog.length).zip prog do
    out := out ++ s!"   thread {t}: {repr th}\n"
  out := out ++ s!"   schedule (thread per step): {sched}\n"
  out := out ++ s!"   results: {repr (wf.ths.map (·.results))}\n"
  return some (key, out)

/-- Run `jobs` on `n` threads, thread `k` taking jobs `k`, `k + n`, ...; for each kind, the first
job (in order) that has it. The result is the same as one thread's. -/
def runAll (jobs : Array (List (List Op) × List Chan)) (fix fixComplete : Bool) (n : Nat) :
    IO (List (Nat × String × String)) := do
  let mut tasks := #[]
  for k in List.range n do
    tasks := tasks.push (← IO.asTask (prio := .dedicated) do
      let mut firsts : List (Nat × String × String) := []
      for j in List.range ((jobs.size + n - 1 - k) / n) do
        let i := k + j * n
        let (prog, chans) := jobs[i]!
        if let some (key, text) ← runOne prog chans fix fixComplete then
          if !(firsts.any (·.2.1 == key)) then firsts := firsts ++ [(i, key, text)]
      return firsts)
  let mut all := []
  for t in tasks do
    match ← IO.wait t with
    | .ok r => all := all ++ r
    | .error e => throw e
  return all.mergeSort (fun a b => a.1 ≤ b.1)

def search (distinct : Bool) (maxSize : Nat) (fix : Bool := false) (xf : Bool := false) (n : Nat := 1) : IO Unit := do
  let fixComplete := xf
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
        let configs : List (List Chan) := match xf, nc with
          | false, 1 => chanConfigs.map ([·])
          | false, _ => chanConfigs.flatMap fun c0 => chanConfigs.map ([c0, ·])
          | true, 1 => xfConfigs.map ([·])
          | true, _ => xfConfigs.flatMap fun c0 => plainConfigs.map ([c0, ·])
        let jobs := (progs.flatMap fun prog => configs.map (number prog, ·)).toArray
        for (_, key, text) in ← runAll jobs fix fixComplete n do
          if !found.contains key then
            found := found ++ [key]
            IO.println s!"-- {key}: {size} operation(s)"
            IO.print text
  IO.println s!"== {found.length} kind(s) of violation up to {maxSize} operations"

/-- `async-search [size] [threads]` -/
def main (args : List String) : IO Unit := do
  let maxSize := (args.headD "3").toNat!
  let n := ((args.drop 1).headD "4").toNat!
  IO.println "== all programs"
  search false maxSize (n := n)
  IO.println "== alts!! ports on different channels"
  search true maxSize (n := n)
  IO.println "== alts!! ports on different channels, put! with the fix (Async/Chan.lean, St.put)"
  search true maxSize (fix := true) (n := n)
  IO.println "== transducers and promise channels (channel 0), put! with the fix, completion called once (ASYNC-183)"
  search true maxSize (fix := true) (xf := true) (n := n)
