import Diff.ValueSim

/-!
# A semantic core for the generated/hand Value refinement

`SimCore` covers the parts of the state that `construct` does not change: the slot array
length, the storage array length, and which slots are constructed.  Payload bytes, refcounts,
and events are separate layers.

The `construct` lemma below is the first refinement step.  It is deliberately conditional on
the generated operation returning the same `CSide`: the remaining work is to prove that
success/no-fault fact from `WellFormedOp` and the payload bounds.
-/

namespace Diff

/-- Core semantic relation: the generated `CSide` has the same slot/storage shape and the same
constructed/unconstructed slots as the hand model. -/
structure SimCore (m : ClangRepl.Value.M) (c : CSide) : Prop where
  slots_len : c.slots.size = m.slots.length
  storages_len : c.storages.size = m.heap.length
  live_iff : ∀ i, i < m.slots.length →
    (c.live[i]! = true ↔ (ClangRepl.Value.slot m i).isSome)

theorem step_construct_slots (m : ClangRepl.Value.M) (i : Nat) (bytes : List (Nat × UInt8)) :
    (ClangRepl.Value.step m (.construct i bytes)).slots = m.slots := by
  simp only [ClangRepl.Value.step]
  repeat' (first | split | simp)

theorem step_construct_slot (m : ClangRepl.Value.M) (i j : Nat)
    (bytes : List (Nat × UInt8)) :
    ClangRepl.Value.slot (ClangRepl.Value.step m (.construct i bytes)) j =
      ClangRepl.Value.slot m j := by
  simp [ClangRepl.Value.slot, step_construct_slots]

theorem step_construct_heap_length (m : ClangRepl.Value.M) (i : Nat)
    (bytes : List (Nat × UInt8)) :
    (ClangRepl.Value.step m (.construct i bytes)).heap.length = m.heap.length := by
  simp only [ClangRepl.Value.step]
  repeat' (first | split | simp)

/-- A successful generated `construct` preserves the core relation: `Value.step` changes only
the payload, and `op` returns the same `CSide` (the conditional success hypothesis). -/
theorem op_construct_simCore (m : ClangRepl.Value.M) (c : CSide) (w : Cpp.World)
    (i : Nat) (bytes : List (Nat × UInt8))
    (h : SimCore m c)
    (_hrun : ∃ w', (op c (.construct i bytes)).run w = (.ok c, w')) :
    SimCore (ClangRepl.Value.step m (.construct i bytes)) c := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [step_construct_slots] using h.slots_len
  · simpa [step_construct_heap_length] using h.storages_len
  · intro j hj
    simpa [step_construct_slot] using h.live_iff j (by simpa [step_construct_slots] using hj)

end Diff
