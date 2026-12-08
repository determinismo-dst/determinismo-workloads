import Stm
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# The search: every interleaving of small `dosync` programs, judged by Elle

Two threads, one transaction each, at most four operations in all, over two refs (`(ref [])`):
`@r`, `(alter r conj x)`, `(commute r conj x)`, `(ensure r)`, every `x` distinct. Every
interleaving of the replica's steps (each lock taken or given up, each barge done or not), up
to two attempts per transaction. In each end state: every read of a committed transaction is
its snapshot plus its own changes (`W.observe`), and no other transaction committed to a ref it
altered or ensured between its read point and its commit point, what clojure.org/reference/refs
promises; and,
for programs without `commute`, the history is judged by the Lean replica of Elle against
snapshot isolation ("The Clojure STM uses multiversion concurrency control with adaptive
history queues for snapshot isolation"), and a program whose reads are all `ensure`s also
against serializability (`ensure` "Protects the ref from modification by other
transactions"). The shortest program and schedule for each kind of violation are printed.
-/

open Stm

/-- Every end state reachable from `w`: the first violation found, with its schedule. `judge'`
judges a history (memoized by the caller). -/
partial def explore (w : W) (sched : List Nat) (seen : IO.Ref (Std.HashSet W))
    (judge' : List Ev → IO (Option String)) : IO (Option (W × List Nat × String)) := do
  if (← seen.get).contains w then return none
  seen.modify (·.insert w)
  let mut any := false
  for t in List.range w.ths.length do
    for w' in w.stepT t do
      any := true
      if let some r ← explore w' (sched ++ [t]) seen judge' then return some r
  if any then return none
  -- an end state
  if w.ths.any (·.pc == .stuck) then return none
  if !w.ths.all (·.pc == .done) then return some (w, sched, "deadlock")
  if !w.snapshotViolations.isEmpty then return some (w, sched, "a read not of the snapshot plus the transaction's own changes")
  if !w.protectViolations.isEmpty then return some (w, sched, "another transaction committed to a ref this one altered or ensured")
  match ← judge' w.hist with
  | some v => return some (w, sched, v)
  | none => return none

def number (prog : List (List Op)) : List (List Op) := Id.run do
  let mut n : Int := 0
  let mut out := []
  for txn in prog do
    let mut t := []
    for o in txn do
      match o with
      | .alter r _ => n := n + 1; t := t ++ [Op.alter r n]
      | .commute r _ => n := n + 1; t := t ++ [Op.commute r n]
      | o => t := t ++ [o]
    out := out ++ [t]
  return out

def alphabet : List Op :=
  [0, 1].flatMap fun r => [Op.read r, .alter r 0, .commute r 0, .ensure r]

def seqs (n : Nat) : List (List Op) :=
  match n with
  | 0 => [[]]
  | n + 1 => (seqs n).flatMap fun s => alphabet.map (s ++ [·])

/-- `alter` after `commute` of the same ref throws ("Can't set after commute", 427-428). -/
def legal (txn : List Op) : Bool :=
  (List.range txn.length).all fun i =>
    match txn[i]? with
    | some (.alter r _) => !((txn.take i).any fun | .commute r' _ => r' == r | _ => false)
    | _ => true

def isSerialCandidate (prog : List (List Op)) : Bool :=
  prog.all fun txn => txn.all fun | .read _ => false | .commute _ _ => false | _ => true

/-- Elle judges programs without `commute`. A commute's write lands at the commit point with no
write conflict ("At the commit point of the transaction, sets the value of ref to be: (apply fun
most-recently-committed-value-of-ref args). Thus fun should be commutative, or, failing that,
you must accept last-one-in-wins behavior"); `conj` is not commutative, so Elle would report the
documented behavior. Commutes are checked by the snapshot property (`W.observe`). -/
def elleScope (prog : List (List Op)) : Bool :=
  prog.all fun txn => txn.all fun | .commute _ _ => false | _ => true

/-- One program: its first violation, printed. -/
def runOne (prog : List (List (List Op))) (fix : Bool) : IO (Option (String × String)) := do
  let serial := isSerialCandidate (prog.map (·.flatten))
  let inScope := elleScope (prog.map (·.flatten))
  let memo ← IO.mkRef ({} : Std.HashMap (List Ev) (Option String))
  let judge' := fun (evs : List Ev) => do
    if let some r := (← memo.get)[evs]? then return r
    let r := if !inScope then none else match judge evs "snapshot-isolation" with
      | some as => some s!"snapshot-isolation: {as}"
      | none =>
        if serial then (judge evs "serializable").map fun as => s!"serializable: {as}"
        else none
    memo.modify (·.insert evs r)
    return r
  let seen ← IO.mkRef ({} : Std.HashSet W)
  match ← explore (W.start 2 prog (fixCommute := fix)) [] seen judge' with
  | none => return none
  | some (w, sched, v) =>
    let mut out := ""
    for (t, p) in (List.range prog.length).zip prog do
      out := out ++ s!"   thread {t}: {repr p}\n"
    out := out ++ s!"   schedule (thread per step): {sched}\n"
    out := out ++ s!"   history: {repr w.hist}\n"
    if !w.snapshotViolations.isEmpty then
      out := out ++ s!"   reads (thread, ref, got, snapshot plus own changes): {w.snapshotViolations}\n"
    if !w.protectViolations.isEmpty then
      out := out ++ s!"   (thread, ref, point of the other commit): {w.protectViolations}\n"
    return some (v, out)

/-- The programs of exactly `total` operations, two threads. -/
def programs (total : Nat) : List (List (List (List Op))) :=
  (List.range total).flatMap fun a =>
    if a == 0 then [] else
    ((seqs a).filter legal).flatMap fun t0 =>
      ((seqs (total - a)).filter legal).map fun t1 => (number [t0, t1]).map ([·])

def search (maxOps : Nat) (fix : Bool) (n : Nat) : IO Unit := do
  let mut found : List String := []
  let mut count := 0
  for total in List.range (maxOps + 1) do
    let jobs := (programs total).toArray
    count := count + jobs.size
    let mut tasks := #[]
    for k in List.range n do
      tasks := tasks.push (← IO.asTask (prio := .dedicated) do
        let mut firsts : List (Nat × String × String) := []
        for j in List.range ((jobs.size + n - 1 - k) / n) do
          let i := k + j * n
          if let some (key, text) ← runOne jobs[i]! fix then
            if !(firsts.any (·.2.1 == key)) then firsts := firsts ++ [(i, key, text)]
        return firsts)
    let mut all := []
    for t in tasks do
      match ← IO.wait t with
      | .ok r => all := all ++ r
      | .error e => throw e
    for (_, key, text) in all.mergeSort (fun a b => a.1 ≤ b.1) do
      if !found.contains key then
        found := found ++ [key]
        IO.println s!"-- {key}: {total} operation(s)"
        IO.print text
  IO.println s!"== {count} programs, {found.length} kind(s) of violation up to {maxOps} operations"

/-- Elle on the documented write skew (`Stm.write_skew`): snapshot isolation allows it,
serializability does not. -/
def documented : IO Unit := do
  IO.println "== Elle on the write skew of Stm.write_skew (documented: snapshot isolation allows it)"
  let w := (W.start 2 [[[.read 0, .alter 1 1]], [[.read 1, .alter 0 2]]]).runSched
    [0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
  IO.println s!"   history: {repr w.hist}"
  for m in ["snapshot-isolation", "serializable"] do
    match judge w.hist m with
    | none => IO.println s!"   {m}: valid"
    | some as => IO.println s!"   {m}: not valid, {as}"

/-- `stm-search [operations] [threads]`: the search, then the same with `doCommute` fixed. The
number of threads does not change the output. -/
def main (args : List String) : IO Unit := do
  let maxOps := (args.headD "4").toNat!
  let n := ((args.drop 1).headD "4").toNat!
  documented
  IO.println "== Clojure 1.12.3's STM"
  search maxOps false n
  IO.println "== with doCommute's in-transaction value from the read point (W.fixCommute)"
  search maxOps true n
