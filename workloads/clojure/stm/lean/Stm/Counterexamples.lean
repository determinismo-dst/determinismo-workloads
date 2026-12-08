import Stm.Txn

/-!
# The search's counterexample and the documented behaviors, checked by the kernel

Each theorem runs a program on the replica in one schedule (a thread per step, its first
outcome) and states what the transactions observed. `decide +kernel`: Lean's kernel evaluates
the replica; no compiled code is trusted.
-/

namespace Stm

/-- Run a schedule; a step that cannot be taken stops the run. -/
def W.runSched (w : W) : List Nat → W
  | [] => w
  | t :: ts => match w.stepT t with
    | w' :: _ => w'.runSched ts
    | [] => w

/-- Two refs, `(ref [] :min-history 2)`: the history keeps the version a read point needs. -/
def startKept (progs : List (List (List Op))) (fixCommute : Bool := false) : W :=
  { W.start 2 progs (fixCommute := fixCommute) with
    refs := List.replicate 2 { Ref.fresh with minHistory := 2 } }

/-- **A read after `commute` sees a commit after the read point.** `x` is `[]`. Thread 1 starts
(its read point), thread 0 runs `(dosync (alter x conj 1))` and commits, then thread 1 runs
`(commute x conj 2)` and `@x`: it reads `[1 2]`. Its snapshot is `[]`, its own change `conj 2`:
clojure.org/reference/refs promises `[2]`. `doCommute` starts the in-transaction value from the
newest version (470-483), not the version at the read point. On the JVM: `tests/commute_read.clj`. -/
theorem commute_read_not_snapshot :
    let w := (W.start 2 [[[.alter 0 1]], [[.commute 0 2, .read 0]]]).runSched
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
    w.hist = [.invoke 0, .invoke 1, .ok 0 [.append 0 1], .ok 1 [.append 0 2, .read 0 [1, 2]]] ∧
    w.snapshotViolations = [(1, 0, [1, 2], [2])] ∧
    (w.ref 0).hist.head? = some ([1, 2], 4) := by
  decide +kernel

/-- The same with the history kept (`:min-history 2`): the same departure. -/
theorem commute_read_not_snapshot_kept :
    let w := (startKept [[[.alter 0 1]], [[.commute 0 2, .read 0]]]).runSched
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
    w.snapshotViolations = [(1, 0, [1, 2], [2])] := by
  decide +kernel

/-- With the fix (`doCommute` takes the version at the read point, as `doGet` does) and the
history kept, thread 1 reads `[2]`, and its commit still appends to the newest value: `x` ends
`[1 2]`. -/
theorem commute_read_fixed :
    let w := (startKept [[[.alter 0 1]], [[.commute 0 2, .read 0]]] (fixCommute := true)).runSched
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
    w.hist = [.invoke 0, .invoke 1, .ok 0 [.append 0 1], .ok 1 [.append 0 2, .read 0 [2]]] ∧
    w.snapshotViolations = [] ∧
    (w.ref 0).hist.head?.map (·.1) = some [1, 2] := by
  decide +kernel

/-- With the fix and no history kept (`:min-history 0`, the default), the commute finds no
version old enough, faults and retries, as a read does; the second attempt reads `[1 2]`, its
new snapshot plus its own change. -/
theorem commute_read_fixed_retry :
    let w := (W.start 2 [[[.alter 0 1]], [[.commute 0 2, .read 0]]] (fixCommute := true)).runSched
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    w.hist = [.invoke 0, .invoke 1, .ok 0 [.append 0 1], .ok 1 [.append 0 2, .read 0 [1, 2]]] ∧
    w.snapshotViolations = [] ∧ (w.th 1).pc = .done ∧ (w.ref 0).hist.length = 2 := by
  decide +kernel

/-- **Write skew without `ensure`, as documented.** Thread 0 reads `x` and appends to `y`; thread
1 reads `y` and appends to `x`; both read `[]` and both commit. Snapshot isolation allows it;
serializability does not (Elle: G2-item, printed by `stm-search`). -/
theorem write_skew :
    let w := (W.start 2 [[[.read 0, .alter 1 1]], [[.read 1, .alter 0 2]]]).runSched
      [0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
    w.hist = [.invoke 0, .invoke 1, .ok 0 [.read 0 [], .append 1 1], .ok 1 [.read 1 [], .append 0 2]] ∧
    w.snapshotViolations = [] := by
  decide +kernel

/-- **`ensure` prevents it.** The same with `(ensure x)` and `(ensure y)`: each holds the read
lock of the ref it read, so the other's `alter` cannot take the write lock; it gives up and
retries (here thread 0), and the second attempt starts after the first commit. -/
theorem ensure_no_write_skew :
    let w := (W.start 2 [[[.ensure 0, .alter 1 1]], [[.ensure 1, .alter 0 2]]]).runSched
      [0, 0, 0, 1, 1, 1, 0, 0, 0]
    w.hist = [.invoke 0, .invoke 1] ∧ (w.th 0).attempt = 1 ∧ (w.th 0).pc = .begin := by
  decide +kernel

end Stm
