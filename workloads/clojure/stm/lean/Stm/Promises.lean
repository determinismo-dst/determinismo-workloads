import Stm.Snapshot

/-!
# The STM's documented promises, on the replica

Each promise from clojure.org/reference/refs is a statement (`Prop`) about every run of every
program, for Clojure 1.12.3's code (`false`) and with S1's fix (`true`). Its status is one of:

- **proved**: a theorem `P b`;
- **refuted**: a theorem `¬ P b`, its counterexample a kernel-checked run;
- **open**: stated, checked by `stm-search` up to five operations, not yet proved or refuted.

A false claim is never written with `sorry` (CI fails on `sorryAx`): it is refuted.

| promise | 1.12.3 | with the fix |
|---|---|---|
| `SnapshotReads` (1: reads are the snapshot plus own changes) | refuted, `snapshot_reads_fails` | proved, `snapshot_reads` |
| `NoChangeToProtected` (3: no other commit to a ref altered or ensured) | open | open |
-/

namespace Stm

/-- **Promise 3** (clojure.org/reference/refs): "No changes will have been made by any other
transactions to any Refs that have been ref-set / altered / ensured by this transaction." On the
replica: in every run of every program, no committed transaction altered or ensured a ref that
another transaction committed to between its read point and its commit point. Open: `stm-search`
finds no violation up to five operations, either way. -/
def NoChangeToProtected (fixCommute : Bool) : Prop :=
  ∀ (nr : Nat) (progs : List (List (List Op))) (ma : Nat) (w : W),
    Reach (W.start nr progs ma (fixCommute := fixCommute)) w → w.protectViolations = []

end Stm
