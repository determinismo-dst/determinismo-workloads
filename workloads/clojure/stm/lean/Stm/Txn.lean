/-!
# Clojure's STM: a replica of `LockingTransaction` and `Ref`

Written from Clojure 1.12.3's source: `src/jvm/clojure/lang/LockingTransaction.java` (cited by
line), `src/jvm/clojure/lang/Ref.java` and `src/clj/clojure/core.clj`.

A ref holds a vector of integers, which transactions extend with `(alter r conj x)` or
`(commute r conj x)`: Elle's list-append workload. A thread runs transactions (`dosync`) made of
four operations: `@r`, `(alter r conj x)`, `(commute r conj x)` and `(ensure r)`.

A step is one section under a ref's lock, or one action on shared state (the point counter, an
`Info`'s status). Other threads run between steps. A thread waiting for a lock either takes it
once it is free or gives up: `tryLock(100 ms)` throws a retry, and here it can do so whenever
the lock is held. Whether ten milliseconds have passed since a transaction started
(`bargeTimeElapsed`, 188-190) can be either. So the replica's schedules include the JVM's.
Interleavings are sequentially consistent. Validators, watches, agents' actions, `ref-set`, and
an exception thrown out of a transaction are not modeled.
-/

namespace Stm

/-- A ref's value: a vector of integers. -/
abbrev V := List Int

/-- An `Info`'s status (30-34). -/
inductive Status where
  | running | committing | retry | killed | committed
  deriving Repr, DecidableEq, BEq, Hashable

/-- `Info` (45-61): one per attempt; its status and the transaction's `startPoint`. -/
structure Info where
  status : Status
  startPoint : Nat
  deriving Repr, DecidableEq, BEq, Hashable

/-- `Info.running` (57-60). -/
def Info.running (i : Info) : Bool := i.status == .running || i.status == .committing

/-- A ref (Ref.java): its history, newest first (`tvals` and its `prior`s, a ring, 47-71); its
read faults; its `ReentrantReadWriteLock`, as the threads holding the read lock (one entry per
hold) and the thread holding the write lock; `tinfo`, the attempt that last took it for a write
in its body; and `minHistory`, `maxHistory` (78-79). -/
structure Ref where
  hist : List (V × Nat)
  faults : Nat := 0
  readers : List Nat := []
  writer : Option Nat := none
  tinfo : Option Nat := none
  minHistory : Nat := 0
  maxHistory : Nat := 10
  deriving Repr, DecidableEq, BEq, Hashable

/-- A fresh ref, `(ref [])`: one version, at point 0 (Ref.java 86-92). -/
def Ref.fresh : Ref := { hist := [([], 0)] }

/-- An operation in a transaction's body. -/
inductive Op where
  /-- `@r` (Ref.java 114-119: `doGet` in a transaction) -/
  | read (r : Nat)
  /-- `(alter r conj x)` (core.clj 2460-2469, Ref.java 169-172): `doGet`, then `doSet` -/
  | alter (r : Nat) (x : Int)
  /-- `(commute r conj x)` (core.clj 2439-2458, Ref.java 165-167): `doCommute` -/
  | commute (r : Nat) (x : Int)
  /-- `(ensure r)` (core.clj 2505-2513): `touch` (`doEnsure`), then `deref` -/
  | ensure (r : Nat)
  deriving Repr, DecidableEq, BEq, Hashable

/-- What an attempt observed, as Elle reads it: a read and its value, or an append. -/
inductive Obs where
  | read (r : Nat) (v : V)
  | append (r : Nat) (x : Int)
  deriving Repr, DecidableEq, BEq, Hashable

/-- Where a thread is. -/
inductive Pc where
  /-- before an attempt of its next transaction (266-272) -/
  | begin
  /-- at operation `i` of the body, `k` of its steps taken -/
  | body (i : Nat) (k : Nat)
  /-- the commit's compare-and-set (275) -/
  | cas
  /-- locking the commuted refs not set, in order (277-302); `k` as in `body` -/
  | commuteLock (rs : List Nat) (k : Nat)
  /-- locking the set refs (303-307) -/
  | setLock (rs : List Nat)
  /-- the commit (318-347) and the `finally` (354-366) -/
  | write
  | done
  /-- out of attempts: the search's bound, not an outcome -/
  | stuck
  deriving Repr, DecidableEq, BEq, Hashable

/-- A thread and its `LockingTransaction` (101-111): the transactions left (the first is
running), where it is, and the running attempt's state. -/
structure Th where
  txns : List (List Op)
  pc : Pc := .begin
  readPoint : Nat := 0
  startPoint : Nat := 0
  /-- the attempt's `Info` (an index into `W.infos`); `none` after `stop` -/
  info : Option Nat := none
  vals : List (Nat × V) := []
  sets : List Nat := []
  /-- `commutes`: per ref, the values conjoined, in order -/
  commutes : List (Nat × List Int) := []
  ensures : List Nat := []
  locked : List Nat := []
  /-- the attempt's number (the loop's `i`, 262) -/
  attempt : Nat := 0
  obs : List Obs := []
  /-- between the steps of one operation: `alter`'s value; whether a commuted ref was ensured -/
  carry : V := []
  wasEnsured : Bool := false
  /-- the attempt's own appends, per ref, in order (for the snapshot property) -/
  own : List (Nat × List Int) := []
  /-- the attempt's reads that were not its snapshot plus its own changes: ref, got, expected -/
  badReads : List (Nat × V × V) := []
  /-- the refs the attempt altered or ensured (for the protection property) -/
  protect : List Nat := []
  deriving Repr, DecidableEq, BEq, Hashable

/-- An event of the history Elle reads. -/
inductive Ev where
  /-- a thread called `dosync` -/
  | invoke (t : Nat)
  /-- a thread's transaction committed, having observed `obs` -/
  | ok (t : Nat) (obs : List Obs)
  deriving Repr, DecidableEq, BEq, Hashable

structure W where
  /-- `lastPoint` (74) -/
  lastPoint : Nat := 0
  refs : List Ref
  infos : List Info := []
  ths : List Th
  hist : List Ev := []
  /-- every version each ref ever had, newest first (none dropped): what a read point sees -/
  ghost : List (List (V × Nat)) := []
  /-- committed transactions' reads that were not their snapshot plus their own changes:
  thread, ref, got, expected -/
  snapshotViolations : List (Nat × Nat × V × V) := []
  /-- committed transactions that altered or ensured a ref another transaction committed to
  between their read point and their commit point: thread, ref, that commit's point -/
  protectViolations : List (Nat × Nat × Nat) := []
  /-- attempts per transaction before the search gives up on a schedule -/
  maxAttempts : Nat := 2
  /-- run `doCommute` with the fix (`W.stepBody`): the in-transaction value from the read point -/
  fixCommute : Bool := false
  deriving Repr, DecidableEq, BEq, Hashable

def W.ref (w : W) (r : Nat) : Ref := w.refs.getD r Ref.fresh
def W.setRef (w : W) (r : Nat) (x : Ref) : W := { w with refs := w.refs.set r x }
def W.th (w : W) (t : Nat) : Th := w.ths.getD t { txns := [] }
def W.setTh (w : W) (t : Nat) (x : Th) : W := { w with ths := w.ths.set t x }
def W.info (w : W) (i : Nat) : Info := w.infos.getD i { status := .retry, startPoint := 0 }
def W.setInfo (w : W) (i : Nat) (x : Info) : W := { w with infos := w.infos.set i x }

/-- Whether attempt `i` is running (`refinfo.running()`). -/
def W.infoRunning (w : W) (i : Nat) : Bool := (w.info i).running

/-- Thread `t` can take `r`'s read lock: no other thread holds its write lock. -/
def W.canRead (w : W) (r t : Nat) : Bool := (w.ref r).writer.all (· == t)

/-- Thread `t` can take `r`'s write lock: no thread holds either lock (a read lock cannot be
upgraded, 128, 283). -/
def W.canWrite (w : W) (r : Nat) : Bool := (w.ref r).writer.isNone && (w.ref r).readers.isEmpty

/-- The newest version at or before `p` (`doGet`'s walk, 407-412). -/
def versionAt (h : List (V × Nat)) (p : Nat) : Option V := (h.find? (·.2 ≤ p)).map (·.1)

/-- Insertion sort (structural, so the kernel evaluates it): `commutes` is a `TreeMap` by ref. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

/-- A map by ref (a `HashMap` in the source): `r` set to `v`. -/
def setv (l : List (Nat × V)) (r : Nat) (v : V) : List (Nat × V) :=
  (r, v) :: l.filter (·.1 != r)

/-- The `finally` of a retry (354-366): the refs locked are unlocked, last first, the ensures'
read locks released, and the attempt `stop`ped (84-98: status `RETRY`). -/
def W.release (w : W) (t : Nat) : W :=
  let th := w.th t
  let w := th.locked.foldl (fun w r => w.setRef r { w.ref r with writer := none }) w
  let w := th.ensures.foldl (fun w r => w.setRef r { w.ref r with readers := (w.ref r).readers.erase t }) w
  match th.info with
  | some i => w.setInfo i { w.info i with status := .retry }
  | none => w

/-- A retry (`RetryEx`, caught at 350): the `finally` (`W.release`), the attempt's sets, vals and
commutes cleared (`stop`), then the next attempt, or `stuck` past the bound. -/
def W.retry (w : W) (t : Nat) : W :=
  let th := w.th t
  let n := th.attempt + 1
  let th' : Th :=
    { th with locked := [], ensures := [], info := none, vals := [], sets := [], commutes := [],
              obs := [], own := [], badReads := [], protect := [], attempt := n,
              pc := if n < w.maxAttempts then .begin else .stuck }
  (w.release t).setTh t th'

/-- Whether thread `t`'s attempt is running (`info.running()`, checked first by `doGet` 398,
`doSet` 425, `doEnsure` 439 and `doCommute` 468). -/
def W.running (w : W) (t : Nat) : Bool :=
  match (w.th t).info with
  | some i => w.infoRunning i
  | none => false

/-- Go to operation `i + 1`, or to the commit after the last. -/
def W.nextOp (w : W) (t : Nat) (i : Nat) : W :=
  let th := w.th t
  let body := th.txns.headD []
  w.setTh t { th with pc := if i + 1 < body.length then .body (i + 1) 0 else .cas }

/-- Append `x` to an attempt's own appends to `r`. -/
def addOwn (own : List (Nat × List Int)) (r : Nat) (x : Int) : List (Nat × List Int) :=
  setv own r ((own.lookup r).getD [] ++ [x])

/-- Record what thread `t` observed. A read is also compared with what clojure.org/reference/refs
promises: "All reads of Refs will see a consistent snapshot of the 'Ref world' as of the starting
point of the transaction (its 'read point'). The transaction will see any changes it has made":
the ref's version at the read point, then the attempt's own appends. -/
def W.observe (w : W) (t : Nat) (o : Obs) : W :=
  let th := w.th t
  match o with
  | .read r v =>
    let snap := (versionAt (w.ghost.getD r []) th.readPoint).getD []
    let exp := snap ++ ((th.own.lookup r).getD [])
    w.setTh t { th with obs := th.obs ++ [o], badReads := if v == exp then th.badReads else th.badReads ++ [(r, v, exp)] }
  | .append r x => w.setTh t { th with obs := th.obs ++ [o], own := addOwn th.own r x }

/-- `doGet` (397-422) for thread `t`, then `k` with the value; `[]` while another thread holds
the write lock (it waits). -/
def W.doGet (w : W) (t r : Nat) (k : W → V → W) : List W :=
  if !w.running t then [w.retry t]
  else
    let th := w.th t
    match th.vals.lookup r with
    | some v => [k w v]
    | none =>
      if !w.canRead r t then []
      else
        match versionAt (w.ref r).hist th.readPoint with
        | some v => [k w v]
        | none =>
          -- 418-420: no version old enough; a fault, and a retry
          let w := w.setRef r { w.ref r with faults := (w.ref r).faults + 1 }
          [w.retry t]

/-- `barge` (192-203): if ten milliseconds have passed (either) and this transaction is older,
try to kill the other's attempt. Each outcome: the world and whether it barged. -/
def W.barge (w : W) (t : Nat) (other : Nat) : List (W × Bool) :=
  let th := w.th t
  let o := w.info other
  if th.startPoint < o.startPoint && o.status == .running then
    [(w.setInfo other { o with status := .killed }, true), (w, false)]
  else [(w, false)]

/-- The section of `lock` (127-159) under `r`'s write lock, which thread `t` holds: a newer
commit means a retry (137-138); another running attempt that wrote `r` in its body is barged,
or this one bails (141-150); then `r` is this attempt's (151), and the lock is released. -/
def W.lockSection (w : W) (t r : Nat) (k : W → W) : List W :=
  let th := w.th t
  let unlock := fun (w : W) => w.setRef r { w.ref r with writer := none }
  match (w.ref r).hist.head? with
  | some (_, p) =>
    if p > th.readPoint then [(unlock w).retry t]
    else
      let own := th.info
      let proceed := fun (w : W) => k (unlock (w.setRef r { w.ref r with tinfo := own }))
      match (w.ref r).tinfo with
      | some o =>
        if some o != own && w.infoRunning o then
          (w.barge t o).map fun (w', barged) =>
            -- not barged: unlock, `blockAndBail` (161-173): stop, wait, retry
            if barged then proceed w' else (unlock w').retry t
        else [proceed w]
      | none => [proceed w]
  | none => [(unlock w).retry t]

/-- The steps of thread `t` at operation `i` of its body, `k` steps in. -/
def W.stepBody (w : W) (t i k : Nat) : List W :=
  let th := w.th t
  match (th.txns.headD [])[i]? with
  | none => [w.setTh t { th with pc := .cas }]
  | some (.read r) => w.doGet t r fun w v => (w.observe t (.read r v)).nextOp t i
  | some (.alter r x) =>
    match k with
    | 0 =>
      -- `doGet`, then `(conj v x)`
      w.doGet t r fun w v =>
        let th := w.th t
        w.setTh t { th with carry := v ++ [x], pc := .body i 1 }
    | 1 =>
      -- `doSet` (424-436): a ref set already is only updated; otherwise it joins `sets` and
      -- `lock` releases this attempt's read lock if it ensured it (129, 175-181)
      if !w.running t then [w.retry t]
      else if th.sets.contains r then
        let w := w.setTh t { th with vals := setv th.vals r th.carry, protect := th.protect ++ [r] }
        [(w.observe t (.append r x)).nextOp t i]
      else
        let w := if th.ensures.contains r then
            (w.setRef r { w.ref r with readers := (w.ref r).readers.erase t }).setTh t
              { th with ensures := th.ensures.erase r }
          else w
        let th := w.th t
        [w.setTh t { th with sets := th.sets ++ [r], protect := th.protect ++ [r], pc := .body i 2 }]
    | _ =>
      -- `tryWriteLock` (114-124), then `lock`'s section
      if w.canWrite r then
        let w := w.setRef r { w.ref r with writer := some t }
        w.lockSection t r fun w =>
          let th := w.th t
          let w := w.setTh t { th with vals := setv th.vals r th.carry }
          (w.observe t (.append r x)).nextOp t i
      else [w.retry t]
  | some (.commute r x) =>
    -- `doCommute` (467-491): a ref with no in-transaction value takes the latest committed
    -- one, under the read lock (470-483); then `(conj v x)`
    if !w.running t then [w.retry t]
    else
      let go := fun (w : W) (v : V) =>
        let th := w.th t
        let cs := match th.commutes.lookup r with
          | some xs => th.commutes.map fun (r', ys) => if r' == r then (r, xs ++ [x]) else (r', ys)
          | none => th.commutes ++ [(r, [x])]
        let w := w.setTh t { th with vals := setv th.vals r (v ++ [x]), commutes := cs }
        (w.observe t (.append r x)).nextOp t i
      match th.vals.lookup r with
      | some v => [go w v]
      | none =>
        if !w.canRead r t then []
        else if w.fixCommute then
          -- the fix: the in-transaction value is the version at the read point, as `doGet`
          -- finds it (a fault and a retry if there is none)
          match versionAt (w.ref r).hist th.readPoint with
          | some v => [go w v]
          | none => [(w.setRef r { w.ref r with faults := (w.ref r).faults + 1 }).retry t]
        else [go w ((w.ref r).hist.head?.map (·.1) |>.getD [])]
  | some (.ensure r) =>
    match k with
    | 0 =>
      -- `doEnsure` (438-465)
      if !w.running t then [w.retry t]
      else if th.ensures.contains r then [w.setTh t { th with protect := th.protect ++ [r], pc := .body i 1 }]
      else if !w.canRead r t then []
      else
        let ref := w.ref r
        if (ref.hist.head?.map (·.2) |>.getD 0) > th.readPoint then [w.retry t]
        else
          match ref.tinfo with
          | some o =>
            if w.infoRunning o then
              -- a writer exists: if it is another attempt, `blockAndBail`; if this one, the
              -- read lock is released and the ref not added
              if some o != th.info then [w.retry t]
              else [w.setTh t { th with protect := th.protect ++ [r], pc := .body i 1 }]
            else
              [(w.setRef r { ref with readers := ref.readers ++ [t] }).setTh t
                { th with ensures := th.ensures ++ [r], protect := th.protect ++ [r], pc := .body i 1 }]
          | none =>
            [(w.setRef r { ref with readers := ref.readers ++ [t] }).setTh t
              { th with ensures := th.ensures ++ [r], protect := th.protect ++ [r], pc := .body i 1 }]
    | _ => w.doGet t r fun w v => (w.observe t (.read r v)).nextOp t i

/-- A value written at commit point `cp` (322-341): the history grown if a reader faulted on the
ref (and it is under `maxHistory`) or it is under `minHistory`, else its oldest version reused. -/
def W.install (cp : Nat) (w : W) (rv : Nat × V) : W :=
  let r := rv.1
  let v := rv.2
  let ref := w.ref r
  let hc := ref.hist.length - 1
  let w := { w with ghost := w.ghost.set r ((v, cp) :: w.ghost.getD r []) }
  if (ref.faults > 0 && hc < ref.maxHistory) || hc < ref.minHistory then
    w.setRef r { ref with hist := (v, cp) :: ref.hist, faults := 0 }
  else w.setRef r { ref with hist := (v, cp) :: ref.hist.dropLast }

/-- The steps of thread `t`, one list entry per outcome. -/
def W.stepT (w : W) (t : Nat) : List W :=
  let th := w.th t
  match th.pc with
  | .done | .stuck => []
  | .begin =>
    match th.txns with
    | [] => [w.setTh t { th with pc := .done }]
    | _ =>
      -- 266-272: a read point; the first attempt's is the start point; a new `Info`
      let p := w.lastPoint + 1
      let sp := if th.attempt == 0 then p else th.startPoint
      let inf : Info := { status := .running, startPoint := sp }
      let evs : List Ev := if th.attempt == 0 then w.hist ++ [Ev.invoke t] else w.hist
      let w := { w with lastPoint := p, infos := w.infos ++ [inf], hist := evs }
      [w.setTh t { th with readPoint := p, startPoint := sp, info := some (w.infos.length - 1),
                           pc := .body 0 0 }]
  | .body i k => w.stepBody t i k
  | .cas =>
    -- 275: RUNNING → COMMITTING, or (killed) a retry
    match th.info with
    | some i =>
      if (w.info i).status == .running then
        let w := w.setInfo i { w.info i with status := .committing }
        let rs := sortNat ((th.commutes.map (·.1)).filter (!th.sets.contains ·))
        [w.setTh t { th with pc := .commuteLock rs 0 }]
      else [w.retry t]
    | none => [w.retry t]
  | .commuteLock [] _ => [w.setTh t { th with pc := .setLock th.sets }]
  | .commuteLock (r :: rs) k =>
    match k with
    | 0 =>
      -- 282-284: remember and release this attempt's read lock on it
      let was := th.ensures.contains r
      let w := if was then
          (w.setRef r { w.ref r with readers := (w.ref r).readers.erase t }).setTh t
            { th with ensures := th.ensures.erase r }
        else w
      let th := w.th t
      [w.setTh t { th with wasEnsured := was, pc := .commuteLock (r :: rs) 1 }]
    | _ =>
      if !w.canWrite r then [w.retry t]
      else
        -- 285-301, holding the write lock
        let w := w.setRef r { w.ref r with writer := some t }
        let w := w.setTh t { th with locked := th.locked ++ [r] }
        let th := w.th t
        let ref := w.ref r
        if th.wasEnsured && (ref.hist.head?.map (·.2) |>.getD 0) > th.readPoint then [w.retry t]
        else
          let apply := fun (w : W) =>
            let th := w.th t
            let v := (ref.hist.head?.map (·.1) |>.getD []) ++ ((th.commutes.lookup r).getD [])
            w.setTh t { th with vals := setv th.vals r v, pc := .commuteLock rs 0 }
          match ref.tinfo with
          | some o =>
            if some o != th.info && w.infoRunning o then
              (w.barge t o).map fun (w', barged) => if barged then apply w' else w'.retry t
            else [apply w]
          | none => [apply w]
  | .setLock [] => [w.setTh t { th with pc := .write }]
  | .setLock (r :: rs) =>
    -- 303-307
    if w.canWrite r then
      let w := w.setRef r { w.ref r with writer := some t }
      [w.setTh t { th with locked := th.locked ++ [r], pc := .setLock rs }]
    else [w.retry t]
  | .write =>
    -- 318-347: a commit point; each value written (`W.install`); COMMITTED. Then the
    -- `finally` (354-366) and the next transaction
    let cp := w.lastPoint + 1
    -- clojure.org/reference/refs: "No changes will have been made by any other transactions to
    -- any Refs that have been ref-set / altered / ensured by this transaction."
    let pv : List (Nat × Nat × Nat) := th.protect.flatMap fun r =>
      ((w.ghost.getD r []).filter fun (_, p) => th.readPoint < p).map fun (_, p) => (t, r, p)
    let w := { w with lastPoint := cp, protectViolations := w.protectViolations ++ pv }
    let w := th.vals.foldl (W.install cp) w
    let bad : List (Nat × Nat × V × V) := th.badReads.map fun (r, g, e) => (t, r, g, e)
    let w := { w with snapshotViolations := w.snapshotViolations ++ bad }
    let w := match th.info with
      | some i => w.setInfo i { w.info i with status := .committed }
      | none => w
    let w := th.locked.foldl (fun w r => w.setRef r { w.ref r with writer := none }) w
    let w := th.ensures.foldl (fun w r => w.setRef r { w.ref r with readers := (w.ref r).readers.erase t }) w
    let w := { w with hist := w.hist ++ [Ev.ok t th.obs] }
    let rest := th.txns.drop 1
    [w.setTh t { txns := rest, pc := if rest.isEmpty then .done else .begin }]

/-- Every step any thread can take. -/
def W.next (w : W) : List W := (List.range w.ths.length).flatMap w.stepT

/-- A world with `nr` fresh refs and a thread per program. -/
def W.start (nr : Nat) (progs : List (List (List Op))) (maxAttempts : Nat := 2) (fixCommute : Bool := false) : W :=
  { refs := List.replicate nr Ref.fresh, ths := progs.map ({ txns := · }), maxAttempts,
    ghost := List.replicate nr [([], 0)], fixCommute }

end Stm
