/-
  Entity ranges (proof track, part 2).

  F63: an id made alive while no range holds it is unknown to a range
  created later around it.  The range's cursor starts below the id, so
  `new_id` reaches it and asserts "already in use" (entity_index.c 277-279),
  though the range still has ids free.  EntitiesComponents.md "Manual Ids":
  make_alive may be used on an id not in use; "Ranges" and entity_ranges.h
  54-62: entity creation asserts only once the active range runs out.
-/
import FlecsLean.TheoremsEIndex

namespace Flecs.EIndex

/-- F63, for every index: with no dead slot to recycle, `new_id` asserts
    "already in use" as soon as the id past `maxId` is taken, whatever room
    the active range has left.  Nothing moves `maxId` past an id that
    `make_alive` created while no range held it (entity_ranges.c 39-53). -/
theorem newId_asserts_in_use (ix : EIndex) (hfull : ix.alive = ix.dense.size)
    (hm : ix.maxId < 0xFFFFFFFF) (hex : ix.exists_ (ix.maxId + 1) = true) :
    ∃ f, ix.newId = .error f ∧ f.code = .invalidOperation ∧
      f.site = "storage/entity_index.c 277-279" := by
  have hnm : ¬ (0xFFFFFFFF ≤ ix.maxId) := by
    intro h'; exact absurd (UInt64.lt_of_lt_of_le hm h') (UInt64.lt_irrefl _)
  simp only [exists_, tryGetAny, hasPage, recOf] at hex
  simp only [Bool.not_eq_true', beq_iff_eq] at hex
  unfold newId newIdIntern
  simp only [hfull, bne_self_eq_false, Bool.false_eq_true, ite_false]
  simp [hnm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
    exists_, tryGetAny, hasPage, recOf]
  rw [ite_eq_left (by simpa using hex)]
  exact ⟨_, rfl, rfl, rfl⟩

/-- F63's program on the index: a range [5000, 6000] active, `make_alive(9001)`,
    a range [9000, 10000] created and activated, then two `new_id`.  The
    first returns 9000; the second asserts "already in use".  (The hash map
    of records does not reduce in the kernel, so this is run, not proved:
    `#eval f63Asserts` prints `true`; `newId_asserts_in_use` is the proof.) -/
def f63 : Except Fail (UInt64 × EIndex) := do
  let ix : EIndex := {}
  let (ix, _) ← ix.rangeNew 5000 6000
  let ix ← ix.setRange 1
  let ix ← (ix.makeAlive 9001).ensure 9001
  let (ix, h) ← ix.rangeNew 9000 10000
  let ix ← ix.setRange h
  let (ix, _) ← ix.newId
  let (ix', b) ← ix.newId
  return (b, ix')

def f63Asserts : Bool :=
  match f63 with
  | .error f => f.code == .invalidOperation && f.site == "storage/entity_index.c 277-279"
  | .ok _ => false

end Flecs.EIndex
