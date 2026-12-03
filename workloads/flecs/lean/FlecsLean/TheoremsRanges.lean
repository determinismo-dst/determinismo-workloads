/-
  Entity ranges (proof track, part 2): storage/entity_index.c with
  addons/entity_ranges.c, for every program of `ensure`, `make_alive`,
  delete, `new_id`, `ecs_entity_range_new` and `ecs_entity_range_set` from an
  empty world.  No `sorry`; the axioms used are printed by Axioms.lean.

  - `RInv`: the dense/sparse core of part 1, plus what ranges promise: dead
    slots hold ids of the active range, a range's recycled ids lie in it,
    have no slot and appear once, ranges are disjoint, and the active range's
    cursor is not below its min.
  - `rstep_rinv`, `rreachable`: every operation keeps `RInv`, so every
    reachable state has it.  Each operation's proof is a theorem of its own:
    `remove_rinv` (with `removeOut_rinv`, entity_ranges.c 55-83),
    `ensure_rinv`, `makeAlive_rinv`, `newId_rinv`, `setRange_rinv` (both of
    its loops), `rangeAdd_rinv` (the overlap check gives disjointness),
    `rangeNew_rinv` (with the first range's default `[1, min - 1]`).
  - `ecs_new_in_active_range`: while a range is active, `ecs_new` issues
    ids in it, recycled ones included (EntitiesComponents.md "Ranges").
  - The guard of `ensure` and `make_alive` excludes F8 (an id in a recycled
    list made alive): flecs breaks the invariant there (REPORT.md, F8).
    F28 (instantiation) is outside these operations.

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

namespace Flecs.EIndex

/-- The dense/sparse part of `Inv`, which holds with a range active too. -/
structure Core (ix : EIndex) : Prop where
  alive_pos : 1 ≤ ix.alive
  alive_le : ix.alive ≤ ix.dense.size
  dense_rec : ∀ i, 1 ≤ i → i < ix.dense.size → (ix.recOf (ix.denseAt i)).dense = i
  dense_page : ∀ i, 1 ≤ i → i < ix.dense.size → ix.hasPage (ix.denseAt i) = true
  rec_dense : ∀ id, (ix.recOf id).dense ≠ 0 →
    (ix.recOf id).dense < ix.dense.size ∧ lo32 (ix.denseAt (ix.recOf id).dense) = lo32 id

theorem Core.inj {ix : EIndex} (hinv : Core ix) {j k : Nat} (hj1 : 1 ≤ j) (hj : j < ix.dense.size)
    (hk1 : 1 ≤ k) (hk : k < ix.dense.size) (h : lo32 (ix.denseAt j) = lo32 (ix.denseAt k)) : j = k := by
  have a := hinv.dense_rec j hj1 hj
  have b := hinv.dense_rec k hk1 hk
  rw [recOf_congr ix h] at a
  omega

theorem Core.page_of_rec {ix : EIndex} (hinv : Core ix) {a : UInt64} (h : (ix.recOf a).dense ≠ 0) :
    ix.hasPage a = true := by
  obtain ⟨hk, hkl⟩ := hinv.rec_dense a h
  rw [← hasPage_congr ix hkl]; exact hinv.dense_page _ (by omega) hk

theorem Core.alive_of_slot {ix : EIndex} (hinv : Core ix) {j : Nat} (h1 : 1 ≤ j) (h2 : j < ix.alive) :
    ix.isAlive (ix.denseAt j) = true := by
  have hs : j < ix.dense.size := by have := hinv.alive_le; omega
  have hr := hinv.dense_rec j h1 hs
  have hp := hinv.dense_page j h1 hs
  unfold isAlive tryGet tryGetAny
  simp [hp, hr, show j ≠ 0 by omega, show ¬ ix.alive ≤ j by omega]

theorem Core.ensurePage {ix : EIndex} (hinv : Core ix) (a : UInt64) : Core (ix.ensurePage a) where
  alive_pos := hinv.alive_pos
  alive_le := hinv.alive_le
  dense_rec := hinv.dense_rec
  dense_page := fun i h1 h2 => ensurePage_hasPage ix a _ (hinv.dense_page i h1 h2)
  rec_dense := hinv.rec_dense

theorem Inv.core {ix : EIndex} (h : Inv ix) : Core ix :=
  ⟨h.alive_pos, h.alive_le, h.dense_rec, h.dense_page, h.rec_dense⟩

theorem removeR_core (ix : EIndex) (hinv : Core ix) (x : UInt64) (r : Rec) (ht : ix.tryGet x = some r) :
    Core (removeR ix x r.dense) := by
  obtain ⟨hr, hpx, hd0, hdl, hdx⟩ := tryGet_some ht
  have hal := hinv.alive_le
  have hd1 : 1 ≤ r.dense := by omega
  have hds : r.dense < ix.dense.size := by omega
  have hi1 : 1 ≤ ix.alive - 1 := by omega
  have his : ix.alive - 1 < ix.dense.size := by omega
  have hrS := hinv.dense_rec _ hi1 his
  -- x and the swapped entity share a 32-bit id only when they are the same slot
  have hxS : lo32 x = lo32 (ix.denseAt (ix.alive - 1)) → r.dense = ix.alive - 1 := by
    intro h; rw [← hdx] at h; exact hinv.inj hd1 hds hi1 his h
  have hxl : lo32 (genInc x) = lo32 x := genInc_lo32 x
  constructor
  · simp [removeR]; omega
  · simp [removeR] at *; omega
  · intro j hj1 hj
    rw [removeR_size] at hj
    rw [removeR_denseAt _ _ _ _ hj hds]
    by_cases h1 : j = ix.alive - 1
    · simp [h1, removeR_recOf, hxl]
    · by_cases h2 : j = r.dense
      · subst h2
        have : ¬ lo32 x = lo32 (ix.denseAt (ix.alive - 1)) := fun h => h1 (hxS h)
        simp [h1, removeR_recOf, this]
      · have hjx : ¬ lo32 x = lo32 (ix.denseAt j) := by
          intro h; rw [← hdx] at h; exact h2 (hinv.inj hj1 hj hd1 hds h.symm)
        have hjS : ¬ lo32 (ix.denseAt (ix.alive - 1)) = lo32 (ix.denseAt j) := by
          intro h; exact h1 (hinv.inj hj1 hj hi1 his h.symm)
        simp [h1, h2, removeR_recOf, hjx, hjS, hinv.dense_rec j hj1 hj]
  · intro j hj1 hj
    rw [removeR_size] at hj
    rw [removeR_denseAt _ _ _ _ hj hds]
    have hp : (removeR ix x r.dense).hasPage = ix.hasPage := rfl
    rw [hp]
    split
    · rw [hasPage_congr ix hxl]; exact hpx
    · split
      · exact hinv.dense_page _ hi1 his
      · exact hinv.dense_page _ hj1 hj
  · intro a ha
    rw [removeR_size]
    rw [removeR_recOf] at ha ⊢
    by_cases h1 : lo32 x = lo32 a
    · simp only [h1, ite_true] at ha ⊢
      refine ⟨his, ?_⟩
      rw [removeR_denseAt _ _ _ _ his hds]; simp [hxl, h1]
    · by_cases h2 : lo32 (ix.denseAt (ix.alive - 1)) = lo32 a
      · simp only [h1, h2, ite_true, ite_false] at ha ⊢
        have hne : r.dense ≠ ix.alive - 1 := by
          intro h; apply h1; rw [← h2, ← hdx, h]
        refine ⟨hds, ?_⟩
        rw [removeR_denseAt _ _ _ _ hds hds]; simp [hne, h2]
      · simp only [h1, h2, ite_false] at ha ⊢
        obtain ⟨hk, hkl⟩ := hinv.rec_dense a ha
        refine ⟨hk, ?_⟩
        have hk1 : 1 ≤ (ix.recOf a).dense := by omega
        rw [removeR_denseAt _ _ _ _ hk hds]
        have n1 : (ix.recOf a).dense ≠ ix.alive - 1 := by
          intro h; apply h2; rw [← hkl, h]
        have n2 : (ix.recOf a).dense ≠ r.dense := by
          intro h; apply h1; rw [← hkl, h, hdx]
        simp [n1, n2, hkl]

theorem swapR_core (P : EIndex) (hinv : Core P) (e : UInt64) (hd0 : (P.recOf e).dense ≠ 0)
    (hda : P.alive ≤ (P.recOf e).dense) : Core (swapR P e (P.recOf e).dense) := by
  obtain ⟨hds, hdl⟩ := hinv.rec_dense e hd0
  have hd1 : 1 ≤ (P.recOf e).dense := by omega
  have ha1 := hinv.alive_pos
  have has : P.alive < P.dense.size := by omega
  have hrS := hinv.dense_rec _ ha1 has
  -- e's id sits in slot d; the swapped entity's in slot a
  have hS : lo32 e = lo32 (P.denseAt P.alive) → P.alive = (P.recOf e).dense := by
    intro h; rw [← hdl] at h; exact hinv.inj ha1 has hd1 hds h.symm
  have hpe : P.hasPage e = true := by
    rw [← hasPage_congr P hdl]; exact hinv.dense_page _ hd1 hds
  constructor
  · rw [swapR_alive]; omega
  · rw [swapR_alive, swapR_size]; omega
  · intro j hj1 hj
    rw [swapR_size] at hj
    rw [swapR_denseAt _ _ _ _ hj hds, swapR_recOf_dense]
    by_cases h1 : j = P.alive
    · simp [h1]
    · by_cases h2 : j = (P.recOf e).dense
      · have hda' : (P.recOf e).dense ≠ P.alive := fun h => h1 (h2 ▸ h)
        have : ¬ lo32 e = lo32 (P.denseAt P.alive) := fun h => hda' (hS h).symm
        subst h2
        simp [hda', this]
      · have hje : ¬ lo32 e = lo32 (P.denseAt j) := by
          intro h; rw [← hdl] at h; exact h2 (hinv.inj hj1 hj hd1 hds h.symm)
        have hjS : ¬ lo32 (P.denseAt P.alive) = lo32 (P.denseAt j) := by
          intro h; exact h1 (hinv.inj hj1 hj ha1 has h.symm)
        simp [h1, h2, hje, hjS, hinv.dense_rec j hj1 hj]
  · intro j hj1 hj
    rw [swapR_size] at hj
    rw [swapR_denseAt _ _ _ _ hj hds, swapR_hasPage]
    split
    · exact hpe
    · split
      · exact hinv.dense_page _ ha1 has
      · exact hinv.dense_page _ hj1 hj
  · intro a ha
    rw [swapR_size]
    rw [swapR_recOf_dense] at ha ⊢
    by_cases h1 : lo32 e = lo32 a
    · simp only [h1, ite_true] at ha ⊢
      refine ⟨has, ?_⟩
      rw [swapR_denseAt _ _ _ _ has hds]; simp [h1]
    · by_cases h2 : lo32 (P.denseAt P.alive) = lo32 a
      · simp only [h1, h2, ite_true, ite_false] at ha ⊢
        have hne : (P.recOf e).dense ≠ P.alive := by
          intro h; apply h1; rw [← h2, ← hdl, h]
        refine ⟨hds, ?_⟩
        rw [swapR_denseAt _ _ _ _ hds hds]; simp [hne, h2]
      · simp only [h1, h2, ite_false] at ha ⊢
        obtain ⟨hk, hkl⟩ := hinv.rec_dense a ha
        refine ⟨hk, ?_⟩
        rw [swapR_denseAt _ _ _ _ hk hds]
        have n1 : (P.recOf a).dense ≠ P.alive := by
          intro h; apply h2; rw [← hkl, h]
        have n2 : (P.recOf a).dense ≠ (P.recOf e).dense := by
          intro h; apply h1; rw [← hkl, h, hdl]
        simp [n1, n2, hkl]

theorem Core.setDense_same {ix : EIndex} (hinv : Core ix) (e : UInt64) (h : (ix.recOf e).dense ≠ 0) :
    Core (ix.setDense (ix.recOf e).dense e) := by
  obtain ⟨hk, hkl⟩ := hinv.rec_dense e h
  have hk1 : 1 ≤ (ix.recOf e).dense := by omega
  constructor
  · exact hinv.alive_pos
  · rw [setDense_alive, setDense_size]; exact hinv.alive_le
  · intro j h1 h2
    rw [setDense_size] at h2
    rw [setDense_denseAt _ _ _ _ hk, setDense_recOf]
    split
    · next hj => rw [hj]
    · exact hinv.dense_rec j h1 h2
  · intro j h1 h2
    rw [setDense_size] at h2
    rw [setDense_denseAt _ _ _ _ hk, setDense_hasPage]
    split
    · exact hinv.page_of_rec h
    · exact hinv.dense_page j h1 h2
  · intro a ha
    rw [setDense_recOf] at ha ⊢
    rw [setDense_size, setDense_denseAt _ _ _ _ hk]
    obtain ⟨ha1, ha2⟩ := hinv.rec_dense a ha
    refine ⟨ha1, ?_⟩
    split
    · next hj => rw [← ha2, hj, hkl]
    · exact ha2

/-! ### The index operations with a range active -/

@[simp] theorem rangesOnEnsure_recs (ix : EIndex) (id : UInt64) : (ix.rangesOnEnsure id).recs = ix.recs := by
  unfold rangesOnEnsure modRange; split <;> (try split) <;> (try split) <;> rfl
@[simp] theorem rangesOnEnsure_dense (ix : EIndex) (id : UInt64) : (ix.rangesOnEnsure id).dense = ix.dense := by
  unfold rangesOnEnsure modRange; split <;> (try split) <;> (try split) <;> rfl
@[simp] theorem rangesOnEnsure_pages (ix : EIndex) (id : UInt64) : (ix.rangesOnEnsure id).pages = ix.pages := by
  unfold rangesOnEnsure modRange; split <;> (try split) <;> (try split) <;> rfl
@[simp] theorem rangesOnEnsure_alive (ix : EIndex) (id : UInt64) : (ix.rangesOnEnsure id).alive = ix.alive := by
  unfold rangesOnEnsure modRange; split <;> (try split) <;> (try split) <;> rfl
@[simp] theorem rangesOnEnsure_active (ix : EIndex) (id : UInt64) : (ix.rangesOnEnsure id).active = ix.active := by
  unfold rangesOnEnsure modRange; split <;> (try split) <;> (try split) <;> rfl
@[simp] theorem rangesOnEnsure_sorted (ix : EIndex) (id : UInt64) : (ix.rangesOnEnsure id).sorted = ix.sorted := by
  unfold rangesOnEnsure modRange; split <;> (try split) <;> (try split) <;> rfl

/-- `ensure`'s push branch (entity_index.c 157-163), with `flecs_entity_ranges_on_ensure`. -/
def pushG (ix : EIndex) (e : UInt64) : EIndex :=
  let ix := ix.ensurePage (lo32 e)
  let ix := { ix with dense := ix.dense.push e }
  let ix := ix.modRec (lo32 e) (fun r => { r with dense := ix.dense.size - 1 })
  ix.rangesOnEnsure (lo32 e)

theorem remove_eq_c (ix : EIndex) (hinv : Core ix) (x : UInt64) (r : Rec) (ht : ix.tryGet x = some r) :
    ix.remove x = (removeR ix x r.dense).rangesOnDelete x := by
  obtain ⟨hr, hpx, hd0, hdl, hdx⟩ := tryGet_some ht
  have hi1 : 1 ≤ ix.alive - 1 := by omega
  have hil : ix.alive - 1 < ix.dense.size := by have := hinv.alive_le; omega
  have hpg := hinv.dense_page _ hi1 hil
  have hrc := hinv.dense_rec _ hi1 hil
  simp only [denseAt, recOf, hasPage, Array.getD_eq_getD_getElem?] at hpg hrc
  rw [← Std.HashSet.mem_iff_contains] at hpg
  have hne : ¬ (ix.alive - 1 = 0) := by omega
  unfold remove
  simp only [ht]
  simp [hpg, hrc, hne, bind, Except.bind, getAny,
    denseAt, recOf, hasPage, setRec, setDense, modRec, isAlive, tryGet, tryGetAny, removeR]
  by_cases hp : lo32 x >>> PAGE_BITS ∈ ix.pages <;> simp [hp] <;> omega

theorem ensure_dead_eq_c (ix : EIndex) (hinv : Core ix) (e : UInt64)
    (hd0 : (ix.recOf e).dense ≠ 0) (hda : ix.alive ≤ (ix.recOf e).dense) :
    ix.ensure e = .ok (swapR (ix.ensurePage (lo32 e)) e (ix.recOf e).dense) := by
  obtain ⟨hds, hdl⟩ := hinv.rec_dense e hd0
  have hal := hinv.alive_le
  have ha1 := hinv.alive_pos
  have has : ix.alive < ix.dense.size := by omega
  have hpg := hinv.dense_page _ ha1 has
  have hrc := hinv.dense_rec _ ha1 has
  simp only [denseAt, recOf, hasPage, Array.getD_eq_getD_getElem?] at hpg hrc hd0 hda hds hdl
  rw [← Std.HashSet.mem_iff_contains] at hpg
  have hnlt : ¬ (ix.recs[lo32 e]?.getD { }).dense < ix.alive := by omega
  have hns : ¬ ix.dense.size ≤ ix.alive := by omega
  have ha0 : ix.alive ≠ 0 := by omega
  simp only [Array.getElem?_eq_getElem has, Option.getD_some] at hpg hrc
  unfold ensure
  simp [hpg, hrc, hd0, hnlt, hns, ha0, has, Array.set!, lo32_lo32, bind, Except.bind, pure, Except.pure, getAny,
    denseAt, recOf, hasPage, setRec, setDense, modRec, isAlive, tryGet, tryGetAny, swapR, ensurePage]

theorem ensure_new_eq_c (ix : EIndex) (hinv : Core ix) (e : UInt64)
    (hd0 : (ix.recOf e).dense = 0) :
    ix.ensure e = .ok (swapR (pushG ix e) e ix.dense.size) := by
  have hal := hinv.alive_le
  have ha1 := hinv.alive_pos
  have hne : ix.dense ≠ #[] := by intro h; simp [h] at hal; omega
  have hns : ¬ ix.dense.size + 1 ≤ ix.alive := by omega
  have ha0 : ix.alive ≠ 0 := by omega
  by_cases hA : ix.alive = ix.dense.size
  · simp only [recOf] at hd0
    unfold ensure
    simp [hd0, hne, hA, lo32_lo32, bind, Except.bind, pure, Except.pure, getAny, Array.set!,
      denseAt, recOf, hasPage, setRec, setDense, modRec, isAlive, tryGet, tryGetAny, swapR, pushG, ensurePage]
  · have has : ix.alive < ix.dense.size := by omega
    have hpg := hinv.dense_page _ ha1 has
    have hrc := hinv.dense_rec _ ha1 has
    have hx : lo32 e ≠ lo32 (ix.denseAt ix.alive) := by
      intro h; rw [recOf_congr ix h, hrc] at hd0; omega
    simp only [denseAt, recOf, hasPage, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem has,
      Option.getD_some] at hpg hrc hx hd0
    rw [← Std.HashSet.mem_iff_contains] at hpg
    unfold ensure
    simp [hd0, hne, hns, hA, hpg, hrc, hx, Ne.symm hx, has, ha0, Std.HashMap.getElem_insert, lo32_lo32, bind,
      Except.bind, pure, Except.pure, getAny, Array.set!, Array.getElem?_setIfInBounds,
      Array.getElem?_push, denseAt, recOf, hasPage, setRec, setDense, modRec, isAlive, tryGet, tryGetAny,
      swapR, pushG, ensurePage, Std.HashMap.getElem?_insert, beq_iff_eq]
    split
    · rfl
    · omega

/-! ### `findRange` is sound -/

/-- An invariant of a pure `for` loop over a list. -/
theorem forIn_id_inv {α β : Type} (l : List α) (b : β) (f : α → β → _root_.Id (ForInStep β)) (P : β → Prop)
    (h0 : P b) (hf : ∀ a b, P b → (∀ b', f a b = .done b' → P b') ∧ (∀ b', f a b = .yield b' → P b')) :
    P (_root_.Id.run (forIn l b f)) := by
  induction l generalizing b with
  | nil => exact h0
  | cons a as ih =>
    rw [List.forIn_cons]
    obtain ⟨hd, hy⟩ := hf a b h0
    cases hfa : f a b with
    | done b' => exact hd b' hfa
    | yield b' => exact ih b' (hy b' hfa)

/-- What `findRange` returns contains the id (entity_ranges.c 17-37). -/
theorem findRange_sound (ix : EIndex) (id : UInt64) (h : Nat) (hf : ix.findRange id = some h) :
    rangeContains (ix.ranges.getD h default) id = true := by
  unfold findRange at hf
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at hf
  let P : Option (Option Nat) × Int × Int → Prop := fun s =>
    ∀ k, s.1 = some (some k) → rangeContains (ix.ranges.getD k default) id = true
  generalize hres : (forIn (m := _root_.Id) (List.range' _ _ _) _ _ : _root_.Id (Option (Option Nat) × Int × Int)) = res at hf
  have key : P (_root_.Id.run res) := by
    rw [← hres]
    apply forIn_id_inv _ _ _ P
    · intro k hk; simp at hk
    · intro a s _
      constructor
      · intro b' hb' k hk
        split at hb'
        · cases hb'; simp at hk
        · split at hb'
          · cases hb'
          · split at hb'
            · cases hb'
            · cases hb'
              have hk' := Option.some.inj (Option.some.inj hk)
              subst hk'
              rename_i h1 h2
              generalize ix.ranges.getD _ default = R at h1 h2 ⊢
              simp only [rangeContains, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
              simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq, not_and] at h2
              refine ⟨UInt64.not_lt.mp h1, ?_⟩
              by_cases hm : R.max = 0
              · exact Or.inl hm
              · exact Or.inr (UInt64.not_lt.mp (h2 hm))
      · intro b' hb' k hk
        split at hb'
        · cases hb'
        · split at hb'
          · cases hb'; simp at hk
          · split at hb'
            · cases hb'; simp at hk
            · cases hb'
  have hf' : (match (_root_.Id.run res).1 with | some r => r | none => none) = some h := by
    revert hf; cases res with | mk a b => rcases a with _ | _ | k <;> exact fun x => x
  rcases hr : (_root_.Id.run res).1 with _ | _ | k <;> rw [hr] at hf'
  · cases hf'
  · cases hf'
  · cases hf'; exact key _ hr

/-! ### Deleting an entity outside the active range (entity_ranges.c 55-83) -/

/-- The dense array and records after `rangesOnDelete` takes `x`'s id out:
    the last slot moves into `x`'s, the array shrinks, `x`'s record is cleared. -/
def dropR (ix : EIndex) (x : UInt64) : EIndex :=
  let last := ix.dense.size - 1
  let rDense := (ix.recOf x).dense
  let idsLast := ix.denseAt last
  let rl := ix.recOf idsLast
  let ix := ix.setRec idsLast { rl with dense := rDense }
  let ix := ix.setDense rDense idsLast
  let ix := { ix with dense := ix.dense.extract 0 last }
  ix.modRec x (fun r => { r with dense := 0 })

theorem rangesOnDelete_none (ix : EIndex) (x : UInt64)
    (h : ix.activeRange = none ∨ ∃ a, ix.activeRange = some a ∧ rangeContains a (lo32 x) = true) :
    ix.rangesOnDelete x = .ok ix := by
  unfold rangesOnDelete
  rcases h with h | ⟨a, ha, hc⟩
  · simp [h, pure, Except.pure]
  · simp [ha, hc, pure, Except.pure]

theorem rangesOnDelete_drop (ix : EIndex) (x : UInt64) (a : ERange) (ha : ix.activeRange = some a)
    (hc : rangeContains a (lo32 x) = false)
    (hp : ix.hasPage (ix.denseAt (ix.dense.size - 1)) = true)
    (hd : (ix.recOf (ix.denseAt (ix.dense.size - 1))).dense ≠ 0) :
    ix.rangesOnDelete x = (match (dropR ix x).findRange (lo32 x) with
      | some h => .ok ((dropR ix x).modRange h (fun r => { r with recycled := r.recycled.push (genInc x) }))
      | none => .ok (dropR ix x)) := by
  unfold rangesOnDelete
  simp only [ha, hc, Bool.false_eq_true, ite_false]
  simp only [getAny, hp, hd, beq_iff_eq, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind]
  rfl

theorem dropR_size (ix : EIndex) (x : UInt64) : (dropR ix x).dense.size = ix.dense.size - 1 := by
  simp [dropR, setDense, setRec, modRec, Array.set!]

theorem dropR_alive (ix : EIndex) (x : UInt64) : (dropR ix x).alive = ix.alive := rfl
theorem dropR_maxId (ix : EIndex) (x : UInt64) : (dropR ix x).maxId = ix.maxId := rfl
theorem dropR_ranges (ix : EIndex) (x : UInt64) : (dropR ix x).ranges = ix.ranges := rfl
theorem dropR_active (ix : EIndex) (x : UInt64) : (dropR ix x).active = ix.active := rfl
theorem dropR_sorted (ix : EIndex) (x : UInt64) : (dropR ix x).sorted = ix.sorted := rfl
theorem dropR_hasPage (ix : EIndex) (x : UInt64) : (dropR ix x).hasPage = ix.hasPage := rfl

theorem dropR_denseAt (ix : EIndex) (x : UInt64) (j : Nat) (hj : j < ix.dense.size - 1)
    (hD : (ix.recOf x).dense < ix.dense.size) :
    (dropR ix x).denseAt j =
      if j = (ix.recOf x).dense then ix.denseAt (ix.dense.size - 1) else ix.denseAt j := by
  generalize hd : (ix.recOf x).dense = d at hD ⊢
  simp only [dropR, denseAt, setDense, setRec, modRec, Array.getD_eq_getD_getElem?, Array.set!,
    Array.getElem?_setIfInBounds, Array.getElem?_extract, Array.size_setIfInBounds, hd]
  have : j < min (ix.dense.size - 1) ix.dense.size - 0 := by omega
  simp only [this, ite_true, Nat.zero_add]
  by_cases h : d = j
  · subst h; simp [hD]
  · simp [h, Ne.symm h]

theorem dropR_recOf (ix : EIndex) (x a : UInt64) :
    (dropR ix x).recOf a =
      if lo32 x = lo32 a then { (if lo32 (ix.denseAt (ix.dense.size - 1)) = lo32 a
          then { ix.recOf (ix.denseAt (ix.dense.size - 1)) with dense := (ix.recOf x).dense }
          else ix.recOf a) with dense := 0 }
      else if lo32 (ix.denseAt (ix.dense.size - 1)) = lo32 a then
        { ix.recOf (ix.denseAt (ix.dense.size - 1)) with dense := (ix.recOf x).dense }
      else ix.recOf a := by
  simp only [dropR, recOf, setDense, setRec, modRec, Std.HashMap.getElem?_insert, beq_iff_eq, denseAt]
  by_cases h1 : lo32 x = lo32 a <;> by_cases h2 : lo32 (ix.dense.getD (ix.dense.size - 1) 0) = lo32 a <;>
    simp_all

theorem modRange_ranges (ix : EIndex) (h : Nat) (f : ERange → ERange) :
    (ix.modRange h f).ranges = ix.ranges.modify h f := rfl

/-! ### Views of `pushG` and its core -/

theorem pushG_size (ix : EIndex) (e : UInt64) : (pushG ix e).dense.size = ix.dense.size + 1 := by
  simp [pushG, ensurePage, modRec, setRec]
theorem pushG_alive (ix : EIndex) (e : UInt64) : (pushG ix e).alive = ix.alive := by
  simp [pushG, ensurePage, modRec, setRec]
theorem pushG_denseAt (ix : EIndex) (e : UInt64) (j : Nat) :
    (pushG ix e).denseAt j = if j = ix.dense.size then e else ix.denseAt j := by
  simp only [pushG, denseAt, rangesOnEnsure_dense, ensurePage, modRec, setRec, Array.getD_eq_getD_getElem?,
    Array.getElem?_push]
  split <;> simp_all
theorem pushG_recOf (ix : EIndex) (e a : UInt64) :
    (pushG ix e).recOf a = if lo32 e = lo32 a then { ix.recOf e with dense := ix.dense.size } else ix.recOf a := by
  simp only [pushG, recOf, rangesOnEnsure_recs, ensurePage, modRec, setRec, Std.HashMap.getElem?_insert,
    beq_iff_eq, lo32_lo32, Array.size_push]
  split <;> simp_all
theorem pushG_hasPage (ix : EIndex) (e a : UInt64) (h : ix.hasPage a = true ∨ lo32 a = lo32 e) :
    (pushG ix e).hasPage a = true := by
  have : (pushG ix e).hasPage = (ix.ensurePage (lo32 e)).hasPage := by
    funext b; simp [pushG, hasPage, ensurePage, modRec, setRec]
  rw [this]
  rcases h with h | h
  · exact ensurePage_hasPage ix _ a h
  · rw [hasPage_congr _ h, ← hasPage_lo32]; exact ensurePage_hasPage_self ix _

theorem pushG_core (ix : EIndex) (hinv : Core ix) (e : UInt64) (hd0 : (ix.recOf e).dense = 0) :
    Core (pushG ix e) := by
  have hal := hinv.alive_le
  have hno : ∀ j, 1 ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ lo32 e := by
    intro j h1 h2 h
    have := hinv.dense_rec j h1 h2
    rw [recOf_congr ix h, hd0] at this; omega
  constructor
  · rw [pushG_alive]; exact hinv.alive_pos
  · rw [pushG_alive, pushG_size]; omega
  · intro j h1 h2
    rw [pushG_size] at h2
    rw [pushG_denseAt, pushG_recOf]
    by_cases hj : j = ix.dense.size
    · simp [hj]
    · have hj' : j < ix.dense.size := by omega
      have := hno j h1 hj'
      simp [hj, Ne.symm this, hinv.dense_rec j h1 hj']
  · intro j h1 h2
    rw [pushG_size] at h2
    rw [pushG_denseAt]
    by_cases hj : j = ix.dense.size
    · simp only [hj, ite_true]; exact pushG_hasPage ix e e (Or.inr rfl)
    · simp only [hj, ite_false]
      exact pushG_hasPage ix e _ (Or.inl (hinv.dense_page j h1 (by omega)))
  · intro a ha
    rw [pushG_recOf] at ha ⊢
    rw [pushG_size]
    by_cases h : lo32 e = lo32 a
    · simp only [h, ite_true] at ha ⊢
      refine ⟨by omega, ?_⟩
      rw [pushG_denseAt]; simp [h]
    · simp only [h, ite_false] at ha ⊢
      obtain ⟨hk, hkl⟩ := hinv.rec_dense a ha
      refine ⟨by omega, ?_⟩
      rw [pushG_denseAt]; simp [show (ix.recOf a).dense ≠ ix.dense.size by omega, hkl]

/-! ### The invariant with ranges -/

theorem getD_modify (a : Array ERange) (h k : Nat) (f : ERange → ERange) :
    (a.modify h f).getD k default = if h = k ∧ k < a.size then f (a.getD k default) else a.getD k default := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hk : h = k
  · subst hk
    by_cases hs : h < a.size
    · simp [hs]
    · simp [hs]
  · simp [hk]

/-- The entity index with entity ranges: the dense/sparse core, plus what the
    ranges promise. Dead slots hold ids of the active range; a range's
    recycled ids lie in it, have no slot, and appear once; ranges are disjoint. -/
structure RInv (ix : EIndex) : Prop where
  core : Core ix
  tab : ∀ a, (ix.recOf a).table = none
  no_act : ix.active = none → ∀ k, k < ix.ranges.size → (ix.ranges.getD k default).recycled = #[]
  act_lt : ∀ h, ix.active = some h → h < ix.ranges.size
  act_dead : ∀ h, ix.active = some h → ∀ i, ix.alive ≤ i → i < ix.dense.size →
    rangeContains (ix.ranges.getD h default) (lo32 (ix.denseAt i)) = true
  act_min : ∀ h, ix.active = some h → (ix.ranges.getD h default).min.toNat ≤ ix.maxId.toNat + 1
  act_empty : ∀ h, ix.active = some h → (ix.ranges.getD h default).recycled = #[]
  rec_in : ∀ k, k < ix.ranges.size → ∀ y ∈ (ix.ranges.getD k default).recycled.toList,
    rangeContains (ix.ranges.getD k default) (lo32 y) = true ∧ (ix.recOf y).dense = 0
  rec_nodup : ∀ k, k < ix.ranges.size → ((ix.ranges.getD k default).recycled.toList.map lo32).Nodup
  rng_min : ∀ k, k < ix.ranges.size →
    (ix.ranges.getD k default).min.toNat ≤ (ix.ranges.getD k default).cur.toNat + 1
  disjoint : ∀ k l, k < ix.ranges.size → l < ix.ranges.size → k ≠ l → ∀ id,
    rangeContains (ix.ranges.getD k default) id = true →
    rangeContains (ix.ranges.getD l default) id = true → False
  sorted_all : ∀ k, k < ix.ranges.size → k ∈ ix.sorted.toList
  sorted_lt : ∀ k ∈ ix.sorted.toList, k < ix.ranges.size

/-- An id with a slot is in no recycled list. -/
theorem RInv.not_recycled {ix : EIndex} (hr : RInv ix) {a : UInt64} (ha : (ix.recOf a).dense ≠ 0)
    (k : Nat) (hk : k < ix.ranges.size) (y : UInt64) (hy : y ∈ (ix.ranges.getD k default).recycled.toList)
    (hl : lo32 y = lo32 a) : False := by
  have := (hr.rec_in k hk y hy).2
  rw [recOf_congr ix hl] at this
  exact ha this

theorem removeR_ranges (ix : EIndex) (x : UInt64) (d : Nat) : (removeR ix x d).ranges = ix.ranges := rfl
theorem removeR_active (ix : EIndex) (x : UInt64) (d : Nat) : (removeR ix x d).active = ix.active := rfl
theorem removeR_maxId' (ix : EIndex) (x : UInt64) (d : Nat) : (removeR ix x d).maxId = ix.maxId := rfl
theorem removeR_sorted (ix : EIndex) (x : UInt64) (d : Nat) : (removeR ix x d).sorted = ix.sorted := rfl
theorem removeR_hasPage (ix : EIndex) (x : UInt64) (d : Nat) : (removeR ix x d).hasPage = ix.hasPage := rfl

/-- Deleting an alive entity whose id the active range holds, or with no
    range active: the slot stays, as the next generation. -/
theorem removeR_rinv (ix : EIndex) (hr : RInv ix) (x : UInt64) (r : Rec) (ht : ix.tryGet x = some r)
    (hin : ∀ h, ix.active = some h → rangeContains (ix.ranges.getD h default) (lo32 x) = true) :
    RInv (removeR ix x r.dense) := by
  obtain ⟨hrr, hpx, hd0, hdl, hdx⟩ := tryGet_some ht
  have hc := hr.core
  have hal := hc.alive_le
  have hds : r.dense < ix.dense.size := by omega
  have his : ix.alive - 1 < ix.dense.size := by omega
  have hi1 : 1 ≤ ix.alive - 1 := by omega
  have hxd : (ix.recOf x).dense ≠ 0 := by rw [← hrr]; exact hd0
  have hSd : (ix.recOf (ix.denseAt (ix.alive - 1))).dense ≠ 0 := by
    rw [hc.dense_rec _ hi1 his]; omega
  -- records of ids in recycled lists are untouched
  have hrec : ∀ y, (∃ k, k < ix.ranges.size ∧ y ∈ (ix.ranges.getD k default).recycled.toList) →
      (removeR ix x r.dense).recOf y = ix.recOf y := by
    rintro y ⟨k, hk, hy⟩
    rw [removeR_recOf]
    have n1 : ¬ lo32 x = lo32 y := fun h => hr.not_recycled hxd k hk y hy h.symm
    have n2 : ¬ lo32 (ix.denseAt (ix.alive - 1)) = lo32 y := fun h => hr.not_recycled hSd k hk y hy h.symm
    simp [n1, n2]
  refine ⟨removeR_core ix hc x r ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; rw [removeR_recOf]; split
    · rfl
    · split
      · exact hr.tab _
      · exact hr.tab _
  · exact hr.no_act
  · exact hr.act_lt
  · intro h hh i hi1' hi2
    rw [removeR_size] at hi2
    rw [removeR_alive] at hi1'
    rw [removeR_ranges, removeR_denseAt _ _ _ _ hi2 hds]
    by_cases hia : i = ix.alive - 1
    · simp only [hia, ite_true]; rw [genInc_lo32]; exact hin h hh
    · have : ¬ i = r.dense := by omega
      simp only [hia, this, ite_false]
      exact hr.act_dead h hh i (by omega) hi2
  · intro h hh; rw [removeR_ranges, removeR_maxId']; exact hr.act_min h hh
  · exact hr.act_empty
  · intro k hk y hy
    rw [removeR_ranges] at hk hy ⊢
    rw [hrec y ⟨k, hk, hy⟩]
    exact hr.rec_in k hk y hy
  · exact hr.rec_nodup
  · exact hr.rng_min
  · exact hr.disjoint
  · exact hr.sorted_all
  · exact hr.sorted_lt

theorem dropR_core (R : EIndex) (hc : Core R) (x : UInt64) (hd0 : (R.recOf x).dense ≠ 0)
    (hda : R.alive ≤ (R.recOf x).dense) : Core (dropR R x) := by
  obtain ⟨hds, hdl⟩ := hc.rec_dense x hd0
  have ha1 := hc.alive_pos
  have hD1 : 1 ≤ (R.recOf x).dense := by omega
  have hl1 : 1 ≤ R.dense.size - 1 := by omega
  have hls : R.dense.size - 1 < R.dense.size := by omega
  -- x's id is in slot D; the last slot holds x's id only when D is last
  have hxL : lo32 x = lo32 (R.denseAt (R.dense.size - 1)) → (R.recOf x).dense = R.dense.size - 1 := by
    intro h; rw [← hdl] at h; exact hc.inj hD1 hds hl1 hls h
  constructor
  · rw [dropR_alive]; exact ha1
  · rw [dropR_alive, dropR_size]; omega
  · intro j hj1 hj
    rw [dropR_size] at hj
    rw [dropR_denseAt _ _ _ hj hds, dropR_recOf]
    by_cases hjD : j = (R.recOf x).dense
    · have hn : ¬ lo32 x = lo32 (R.denseAt (R.dense.size - 1)) := fun h => by have := hxL h; omega
      simp only [hjD, ite_true, hn, ite_false]
    · have n1 : ¬ lo32 x = lo32 (R.denseAt j) := by
        intro h; rw [← hdl] at h; exact hjD (hc.inj hj1 (by omega) hD1 hds h.symm)
      have n2 : ¬ lo32 (R.denseAt (R.dense.size - 1)) = lo32 (R.denseAt j) := by
        intro h; have := hc.inj hj1 (by omega) hl1 hls h.symm; omega
      simp only [hjD, ite_false, n1, n2]
      exact hc.dense_rec j hj1 (by omega)
  · intro j hj1 hj
    rw [dropR_size] at hj
    rw [dropR_denseAt _ _ _ hj hds, dropR_hasPage]
    split
    · exact hc.dense_page _ hl1 hls
    · exact hc.dense_page j hj1 (by omega)
  · intro a ha
    rw [dropR_size]
    rw [dropR_recOf] at ha ⊢
    by_cases h1 : lo32 x = lo32 a
    · simp only [h1, ite_true] at ha; exact absurd rfl ha
    · by_cases h2 : lo32 (R.denseAt (R.dense.size - 1)) = lo32 a
      · simp only [h1, h2, ite_true, ite_false] at ha ⊢
        have hne : (R.recOf x).dense ≠ R.dense.size - 1 := by
          intro h; apply h1; rw [← h2, ← hdl, h]
        refine ⟨by omega, ?_⟩
        rw [dropR_denseAt _ _ _ (by omega) hds]; simp [h2]
      · simp only [h1, h2, ite_false] at ha ⊢
        obtain ⟨hk, hkl⟩ := hc.rec_dense a ha
        have n1 : (R.recOf a).dense ≠ (R.recOf x).dense := by
          intro h; apply h1; rw [← hkl, h, hdl]
        have n2 : (R.recOf a).dense ≠ R.dense.size - 1 := by
          intro h; apply h2; rw [← hkl, h]
        refine ⟨by omega, ?_⟩
        rw [dropR_denseAt _ _ _ (by omega) hds]; simp [n1, hkl]

theorem Core.modRange {ix : EIndex} (hc : Core ix) (h : Nat) (f : ERange → ERange) : Core (ix.modRange h f) :=
  ⟨hc.alive_pos, hc.alive_le, hc.dense_rec, hc.dense_page, hc.rec_dense⟩

/-- Deleting an alive entity whose id the active range does not hold: its id
    leaves the dense array and joins the recycled list of the range holding it. -/
theorem removeOut_rinv (ix : EIndex) (hr : RInv ix) (x : UInt64) (r : Rec) (ht : ix.tryGet x = some r)
    (h0 : Nat) (hact : ix.active = some h0)
    (hout : rangeContains (ix.ranges.getD h0 default) (lo32 x) = false) {F : EIndex}
    (hF : (removeR ix x r.dense).rangesOnDelete x = .ok F) : RInv F := by
  obtain ⟨hrr, hpx, hd0, hdl, hdx⟩ := tryGet_some ht
  have hc := hr.core
  have hal := hc.alive_le
  have hds : r.dense < ix.dense.size := by omega
  have his : ix.alive - 1 < ix.dense.size := by omega
  have hi1 : 1 ≤ ix.alive - 1 := by omega
  have hxd : (ix.recOf x).dense ≠ 0 := by rw [← hrr]; exact hd0
  have hSd : (ix.recOf (ix.denseAt (ix.alive - 1))).dense ≠ 0 := by
    rw [hc.dense_rec _ hi1 his]; omega
  let R := removeR ix x r.dense
  have hcR : Core R := removeR_core ix hc x r ht
  have hRx : (R.recOf x).dense = ix.alive - 1 := by
    show ((removeR ix x r.dense).recOf x).dense = _; rw [removeR_recOf]; simp
  have hRa : R.alive = ix.alive - 1 := rfl
  have hRs : R.dense.size = ix.dense.size := removeR_size ix x r.dense
  have hl1 : 1 ≤ R.dense.size - 1 := by omega
  have hls : R.dense.size - 1 < R.dense.size := by omega
  have hRp := hcR.dense_page _ hl1 hls
  have hRd : (R.recOf (R.denseAt (R.dense.size - 1))).dense ≠ 0 := by
    rw [hcR.dense_rec _ hl1 hls]; omega
  have hAR : R.activeRange = some (ix.ranges.getD h0 default) := by
    simp [activeRange, R, removeR_active, hact, removeR_ranges]
  rw [rangesOnDelete_drop R x _ hAR hout hRp hRd] at hF
  -- the state before the recycled list grows
  have hcG : Core (dropR R x) := dropR_core R hcR x (by rw [hRx]; omega) (by rw [hRx, hRa]; exact Nat.le_refl _)
  have hGr : (dropR R x).ranges = ix.ranges := rfl
  -- records of ids in recycled lists are untouched
  have hRrec : ∀ y, (∃ k, k < ix.ranges.size ∧ y ∈ (ix.ranges.getD k default).recycled.toList) →
      (dropR R x).recOf y = ix.recOf y := by
    rintro y ⟨k, hk, hy⟩
    have hRy : R.recOf y = ix.recOf y := by
      show (removeR ix x r.dense).recOf y = _
      rw [removeR_recOf]
      have n1 : ¬ lo32 x = lo32 y := fun h => hr.not_recycled hxd k hk y hy h.symm
      have n2 : ¬ lo32 (ix.denseAt (ix.alive - 1)) = lo32 y := fun h => hr.not_recycled hSd k hk y hy h.symm
      simp [n1, n2]
    rw [dropR_recOf]
    have n1 : ¬ lo32 x = lo32 y := fun h => hr.not_recycled hxd k hk y hy h.symm
    have n2 : ¬ lo32 (R.denseAt (R.dense.size - 1)) = lo32 y := by
      intro h
      have := hRd; rw [recOf_congr R h, hRy] at this
      exact this (hr.rec_in k hk y hy).2
    simp [n1, n2, hRy]
  have hGx : ((dropR R x).recOf x).dense = 0 := by rw [dropR_recOf]; simp
  have hGtab : ∀ a, ((dropR R x).recOf a).table = none := by
    intro a; rw [dropR_recOf]
    have hRt : ∀ b, (R.recOf b).table = none := by
      intro b; show ((removeR ix x r.dense).recOf b).table = none
      rw [removeR_recOf]; split
      · rfl
      · split <;> exact hr.tab _
    split
    · split <;> simp [hRt]
    · split <;> simp [hRt]
  -- dead slots of the result: those of ix, the last moved into x's slot
  have hGdead : ∀ i, (dropR R x).alive ≤ i → i < (dropR R x).dense.size →
      rangeContains (ix.ranges.getD h0 default) (lo32 ((dropR R x).denseAt i)) = true := by
    intro i hi1' hi2
    rw [dropR_size] at hi2; rw [dropR_alive] at hi1'
    have hD : (R.recOf x).dense < R.dense.size := by rw [hRx, hRs]; omega
    rw [dropR_denseAt _ _ _ hi2 hD]
    have hRdead : ∀ j, ix.alive ≤ j → j < ix.dense.size → R.denseAt j = ix.denseAt j := by
      intro j hj1 hj2
      show (removeR ix x r.dense).denseAt j = _
      rw [removeR_denseAt _ _ _ _ hj2 hds]
      simp [show ¬ j = ix.alive - 1 by omega, show ¬ j = r.dense by omega]
    split
    · next hiD =>
      rw [hRs, hRdead _ (by rw [hRs] at hi2; rw [hRx] at hiD; omega) (by omega)]
      exact hr.act_dead h0 hact _ (by rw [hRs] at hi2; rw [hRx] at hiD; omega) (by omega)
    · next hiD =>
      rw [hRx] at hiD
      rw [hRdead i (by rw [hRa] at hi1'; omega) (by omega)]
      exact hr.act_dead h0 hact i (by rw [hRa] at hi1'; omega) (by omega)
  -- both outcomes of the final match
  have common : ∀ (rs : Array ERange), rs.size = ix.ranges.size →
      (∀ k, (rs.getD k default).min = (ix.ranges.getD k default).min ∧
        (rs.getD k default).max = (ix.ranges.getD k default).max ∧
        (rs.getD k default).cur = (ix.ranges.getD k default).cur) →
      (rs.getD h0 default).recycled = #[] →
      (∀ k, k < rs.size → ∀ y ∈ (rs.getD k default).recycled.toList,
        rangeContains (rs.getD k default) (lo32 y) = true ∧ ((dropR R x).recOf y).dense = 0) →
      (∀ k, k < rs.size → ((rs.getD k default).recycled.toList.map lo32).Nodup) →
      RInv { dropR R x with ranges := rs } := by
    intro rs hsz hmm hempty hrin hnd
    have hcont : ∀ k id, rangeContains (rs.getD k default) id = rangeContains (ix.ranges.getD k default) id := by
      intro k id; obtain ⟨a, b, _⟩ := hmm k; simp only [rangeContains, a, b]
    refine ⟨⟨hcG.alive_pos, hcG.alive_le, hcG.dense_rec, hcG.dense_page, hcG.rec_dense⟩,
      hGtab, ?_, ?_, ?_, ?_, ?_, hrin, hnd, ?_, ?_, ?_, ?_⟩
    · intro h; have : ix.active = none := h; rw [hact] at this; cases this
    · intro h hh; show h < rs.size; rw [hsz]; exact hr.act_lt h hh
    · intro h hh i hi1' hi2
      have : h = h0 := by
        have : ix.active = some h := hh
        rw [hact] at this; exact (Option.some.inj this).symm
      subst this
      show rangeContains (rs.getD h default) _ = true
      rw [hcont]; exact hGdead i hi1' hi2
    · intro h hh
      have : h = h0 := by
        have : ix.active = some h := hh
        rw [hact] at this; exact (Option.some.inj this).symm
      subst this
      show (rs.getD h default).min.toNat ≤ ix.maxId.toNat + 1
      rw [(hmm h).1]; exact hr.act_min h hact
    · intro h hh
      have : h = h0 := by
        have : ix.active = some h := hh
        rw [hact] at this; exact (Option.some.inj this).symm
      subst this; exact hempty
    · intro k hk
      show (rs.getD k default).min.toNat ≤ (rs.getD k default).cur.toNat + 1
      rw [(hmm k).1, (hmm k).2.2]; exact hr.rng_min k (by rw [← hsz]; exact hk)
    · intro k l hk hl hkl id h1 h2
      show False
      rw [hcont] at h1 h2
      exact hr.disjoint k l (by rw [← hsz]; exact hk) (by rw [← hsz]; exact hl) hkl id h1 h2
    · intro k hk; exact hr.sorted_all k (by rw [← hsz]; exact hk)
    · intro k hk; show k < rs.size; rw [hsz]; exact hr.sorted_lt k hk
  split at hF
  · next h hfr =>
    cases hF
    have hcon := findRange_sound _ _ _ hfr
    rw [hGr] at hcon
    have hhne : h ≠ h0 := by intro e; subst e; rw [hcon] at hout; cases hout
    have := common (ix.ranges.modify h (fun r => { r with recycled := r.recycled.push (genInc x) }))
      (by simp) (by intro k; rw [getD_modify]; split <;> simp)
      (by rw [getD_modify, ite_eq_right (fun h' => hhne h'.1)]; exact hr.act_empty h0 hact)
      (by
        intro k hk y hy
        rw [Array.size_modify] at hk
        rw [getD_modify] at hy ⊢
        by_cases hkh : h = k ∧ k < ix.ranges.size
        · simp only [hkh, and_self, ite_true] at hy ⊢
          rw [Array.toList_push, List.mem_append] at hy
          rcases hy with hy | hy
          · refine ⟨?_, by rw [hRrec y ⟨k, hk, hy⟩]; exact (hr.rec_in k hk y hy).2⟩
            have := (hr.rec_in k hk y hy).1; simpa [rangeContains] using this
          · simp at hy; subst hy
            refine ⟨?_, ?_⟩
            · obtain ⟨rfl, _⟩ := hkh; simpa [rangeContains, genInc_lo32] using hcon
            · rw [recOf_congr _ (genInc_lo32 x)]; exact hGx
        · simp only [hkh, ite_false] at hy ⊢
          exact ⟨(hr.rec_in k hk y hy).1, by rw [hRrec y ⟨k, hk, hy⟩]; exact (hr.rec_in k hk y hy).2⟩)
      (by
        intro k hk
        rw [Array.size_modify] at hk
        rw [getD_modify]
        by_cases hkh : h = k ∧ k < ix.ranges.size
        · simp only [hkh, and_self, ite_true]
          rw [Array.toList_push, List.map_append, List.nodup_append]
          refine ⟨hr.rec_nodup k hk, by simp, ?_⟩
          intro a ha b hb hab
          simp at hb; subst hb
          rw [genInc_lo32] at hab
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
          exact hr.not_recycled hxd k hk y hy hab
        · simp only [hkh, ite_false]; exact hr.rec_nodup k hk)
    exact this
  · next hfr =>
    cases hF
    have := common ix.ranges rfl (fun k => ⟨rfl, rfl, rfl⟩) (hr.act_empty h0 hact)
      (fun k hk y hy => ⟨(hr.rec_in k hk y hy).1, by rw [hRrec y ⟨k, hk, hy⟩]; exact (hr.rec_in k hk y hy).2⟩)
      hr.rec_nodup
    exact this

/-- The range facts carry over to a state whose ranges only moved their
    cursors up, and whose dead slots and recycled ids still fit. -/
theorem RInv.transfer {ix ix' : EIndex} (hr : RInv ix) (hc : Core ix')
    (htab : ∀ a, (ix'.recOf a).table = none) (hact : ix'.active = ix.active)
    (hsorted : ix'.sorted = ix.sorted) (hsz : ix'.ranges.size = ix.ranges.size)
    (hrng : ∀ k, (ix'.ranges.getD k default).min = (ix.ranges.getD k default).min ∧
      (ix'.ranges.getD k default).max = (ix.ranges.getD k default).max ∧
      (ix'.ranges.getD k default).recycled = (ix.ranges.getD k default).recycled ∧
      (ix.ranges.getD k default).cur.toNat ≤ (ix'.ranges.getD k default).cur.toNat)
    (hmax : ix.maxId.toNat ≤ ix'.maxId.toNat)
    (hdead : ∀ h, ix.active = some h → ∀ i, ix'.alive ≤ i → i < ix'.dense.size →
      rangeContains (ix.ranges.getD h default) (lo32 (ix'.denseAt i)) = true)
    (hrec : ∀ k, k < ix.ranges.size → ∀ y ∈ (ix.ranges.getD k default).recycled.toList,
      (ix'.recOf y).dense = 0) : RInv ix' := by
  have hcont : ∀ k id, rangeContains (ix'.ranges.getD k default) id = rangeContains (ix.ranges.getD k default) id := by
    intro k id; obtain ⟨a, b, _⟩ := hrng k; simp only [rangeContains, a, b]
  refine ⟨hc, htab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h k hk; rw [hsz] at hk; rw [(hrng k).2.2.1]; exact hr.no_act (hact ▸ h) k hk
  · intro h hh; rw [hsz]; exact hr.act_lt h (hact ▸ hh)
  · intro h hh i hi1 hi2; rw [hcont]; exact hdead h (hact ▸ hh) i hi1 hi2
  · intro h hh; rw [(hrng h).1]; have := hr.act_min h (hact ▸ hh); omega
  · intro h hh; rw [(hrng h).2.2.1]; exact hr.act_empty h (hact ▸ hh)
  · intro k hk y hy
    rw [hsz] at hk; rw [(hrng k).2.2.1] at hy; rw [hcont]
    exact ⟨(hr.rec_in k hk y hy).1, hrec k hk y hy⟩
  · intro k hk; rw [hsz] at hk; rw [(hrng k).2.2.1]; exact hr.rec_nodup k hk
  · intro k hk; rw [hsz] at hk
    have := hr.rng_min k hk; have := (hrng k).2.2.2; rw [(hrng k).1]; omega
  · intro k l hk hl hkl id h1 h2
    rw [hsz] at hk hl; rw [hcont] at h1 h2
    exact hr.disjoint k l hk hl hkl id h1 h2
  · intro k hk; rw [hsorted]; rw [hsz] at hk; exact hr.sorted_all k hk
  · intro k hk; rw [hsorted] at hk; rw [hsz]; exact hr.sorted_lt k hk

theorem rangesOnEnsure_ranges (ix : EIndex) (id : UInt64) :
    (ix.rangesOnEnsure id).ranges.size = ix.ranges.size ∧
    (∀ k, ((ix.rangesOnEnsure id).ranges.getD k default).min = (ix.ranges.getD k default).min ∧
      ((ix.rangesOnEnsure id).ranges.getD k default).max = (ix.ranges.getD k default).max ∧
      ((ix.rangesOnEnsure id).ranges.getD k default).recycled = (ix.ranges.getD k default).recycled ∧
      (ix.ranges.getD k default).cur.toNat ≤ ((ix.rangesOnEnsure id).ranges.getD k default).cur.toNat) ∧
    ix.maxId.toNat ≤ (ix.rangesOnEnsure id).maxId.toNat := by
  have same : ∀ k, (ix.ranges.getD k default).min = (ix.ranges.getD k default).min ∧
      (ix.ranges.getD k default).max = (ix.ranges.getD k default).max ∧
      (ix.ranges.getD k default).recycled = (ix.ranges.getD k default).recycled ∧
      (ix.ranges.getD k default).cur.toNat ≤ (ix.ranges.getD k default).cur.toNat :=
    fun k => ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  have mx : ix.maxId.toNat ≤ (if id > ix.maxId then id else ix.maxId).toNat := by
    split
    · next h => exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · exact Nat.le_refl _
  unfold rangesOnEnsure
  split
  · exact ⟨rfl, same, mx⟩
  · split
    · exact ⟨rfl, same, mx⟩
    · split
      · refine ⟨by simp [modRange], ?_, Nat.le_refl _⟩
        intro k
        simp only [modRange, getD_modify]
        split
        · refine ⟨rfl, rfl, rfl, ?_⟩
          split
          · next h => exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
          · exact Nat.le_refl _
        · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
      · exact ⟨rfl, same, Nat.le_refl _⟩

theorem swapR_recOf_table (ix : EIndex) (e : UInt64) (d : Nat) (a : UInt64) :
    ((swapR ix e d).recOf a).table = (ix.recOf a).table := by
  simp only [swapR, recOf, setDense, modRec, setRec, Std.HashMap.getElem?_insert, beq_iff_eq, lo32_lo32]
  by_cases h1 : lo32 e = lo32 a <;> by_cases h2 : lo32 (ix.denseAt ix.alive) = lo32 a <;>
    simp_all [denseAt]

theorem pushG_rng (ix : EIndex) (e : UInt64) :
    (pushG ix e).ranges.size = ix.ranges.size ∧
    (∀ k, ((pushG ix e).ranges.getD k default).min = (ix.ranges.getD k default).min ∧
      ((pushG ix e).ranges.getD k default).max = (ix.ranges.getD k default).max ∧
      ((pushG ix e).ranges.getD k default).recycled = (ix.ranges.getD k default).recycled ∧
      (ix.ranges.getD k default).cur.toNat ≤ ((pushG ix e).ranges.getD k default).cur.toNat) ∧
    ix.maxId.toNat ≤ (pushG ix e).maxId.toNat := by
  unfold pushG; exact rangesOnEnsure_ranges _ _

theorem pushG_active (ix : EIndex) (e : UInt64) : (pushG ix e).active = ix.active := by
  simp [pushG, ensurePage, modRec, setRec]
theorem pushG_sorted (ix : EIndex) (e : UInt64) : (pushG ix e).sorted = ix.sorted := by
  simp [pushG, ensurePage, modRec, setRec]

theorem swapR_ranges (ix : EIndex) (e : UInt64) (d : Nat) : (swapR ix e d).ranges = ix.ranges := rfl
theorem swapR_sorted (ix : EIndex) (e : UInt64) (d : Nat) : (swapR ix e d).sorted = ix.sorted := rfl

/-- Deleting an entity keeps the range invariant. -/
theorem remove_rinv (ix : EIndex) (hr : RInv ix) (x : UInt64) {ix' : EIndex} (h : ix.remove x = .ok ix') :
    RInv ix' := by
  cases ht : ix.tryGet x with
  | none => rw [remove_none ix x ht] at h; cases h; exact hr
  | some r =>
    rw [remove_eq_c ix hr.core x r ht] at h
    cases hact : ix.active with
    | none =>
      rw [rangesOnDelete_none _ _ (Or.inl (by simp [activeRange, removeR_active, hact]))] at h
      cases h
      exact removeR_rinv ix hr x r ht (fun h hh => by rw [hact] at hh; cases hh)
    | some h0 =>
      by_cases hin : rangeContains (ix.ranges.getD h0 default) (lo32 x) = true
      · rw [rangesOnDelete_none _ _ (Or.inr ⟨_, by simp [activeRange, removeR_active, removeR_ranges, hact], hin⟩)] at h
        cases h
        exact removeR_rinv ix hr x r ht (fun h hh => by rw [hact] at hh; cases hh; exact hin)
      · exact removeOut_rinv ix hr x r ht h0 hact (by simpa using hin) h

/-- The guard on `ensure` and `make_alive` with ranges: no other incarnation
    alive, and the id in no recycled list. The second part is F8: flecs
    breaks it (REPORT.md), and fixes/F8.diff removes the id from the list. -/
def RAdmitsEnsure (ix : EIndex) (e : UInt64) : Prop :=
  (∀ h, ix.isAlive h = true → lo32 h = lo32 e → h = e) ∧
  (∀ k, k < ix.ranges.size → ∀ y ∈ (ix.ranges.getD k default).recycled.toList, lo32 y ≠ lo32 e)

theorem ensure_rinv (ix : EIndex) (hr : RInv ix) (e : UInt64) (hg : RAdmitsEnsure ix e) {ix' : EIndex}
    (h : ix.ensure e = .ok ix') : RInv ix' := by
  have hc := hr.core
  have hal := hc.alive_le
  have ha1 := hc.alive_pos
  obtain ⟨hg1, hg2⟩ := hg
  by_cases h0 : (ix.recOf e).dense = 0
  · -- a new slot, pushed and swapped in
    rw [ensure_new_eq_c ix hc e h0] at h; cases h
    have hP := pushG_core ix hc e h0
    have hd : ((pushG ix e).recOf e).dense = ix.dense.size := by rw [pushG_recOf]; simp
    obtain ⟨hsz, hrng, hmx⟩ := pushG_rng ix e
    have hsw := swapR_core (pushG ix e) hP e (by rw [hd]; omega) (by rw [hd, pushG_alive]; exact hal)
    rw [hd] at hsw
    apply hr.transfer hsw
    · intro a; rw [swapR_recOf_table, pushG_recOf]; split <;> simp [hr.tab]
    · exact pushG_active ix e
    · exact pushG_sorted ix e
    · exact hsz
    · exact hrng
    · exact hmx
    · intro h hh i hi1 hi2
      rw [swapR_size, pushG_size] at hi2; rw [swapR_alive, pushG_alive] at hi1
      rw [swapR_denseAt _ _ _ _ (by rw [pushG_size]; omega) (by rw [pushG_size]; omega)]
      rw [pushG_alive]
      have hia : ¬ i = ix.alive := by omega
      by_cases his : i = ix.dense.size
      · simp only [his, ite_true]
        rw [pushG_denseAt]
        simp only [show ¬ ix.alive = ix.dense.size by omega, show ¬ ix.dense.size = ix.alive by omega, ite_false]
        exact hr.act_dead h hh ix.alive (Nat.le_refl _) (by omega)
      · simp only [hia, his, ite_false]
        rw [pushG_denseAt]
        simp only [his, ite_false]
        exact hr.act_dead h hh i (by omega) (by omega)
    · intro k hk y hy
      have hne : lo32 e ≠ lo32 y := fun h => hg2 k hk y hy h.symm
      have hy0 := (hr.rec_in k hk y hy).2
      rw [swapR_recOf_dense, pushG_alive]
      simp only [hne, ite_false]
      have hPy : ((pushG ix e).recOf y).dense = (ix.recOf y).dense := by rw [pushG_recOf]; simp [hne]
      have hPS : lo32 ((pushG ix e).denseAt ix.alive) ≠ lo32 y := by
        rw [pushG_denseAt]; split
        · exact hne
        · intro h; exact hr.not_recycled (by rw [hc.dense_rec _ ha1 (by omega)]; omega) k hk y hy h.symm
      simp only [hPS, ite_false, hPy, hy0]
  · obtain ⟨hds, hdl⟩ := hc.rec_dense e h0
    by_cases hlt : (ix.recOf e).dense < ix.alive
    · -- already alive
      have he := hg1 _ (hc.alive_of_slot (j := (ix.recOf e).dense) (by omega) hlt) hdl
      rw [ensure_alive_eq ix e h0 hlt he] at h; cases h
      apply hr.transfer (hc.ensurePage _) (fun a => hr.tab a) rfl rfl rfl (fun k => ⟨rfl, rfl, rfl, Nat.le_refl _⟩)
        (Nat.le_refl _) (fun h hh i hi1 hi2 => hr.act_dead h hh i hi1 hi2)
        (fun k hk y hy => (hr.rec_in k hk y hy).2)
    · -- a dead slot of the active range
      rw [ensure_dead_eq_c ix hc e h0 (by omega)] at h; cases h
      have hsw : Core (swapR (ix.ensurePage (lo32 e)) e (ix.recOf e).dense) :=
        swapR_core (ix.ensurePage (lo32 e)) (hc.ensurePage _) e h0 (by rw [ensurePage_alive, ensurePage_recOf]; omega)
      apply hr.transfer hsw
      · intro a; rw [swapR_recOf_table]; exact hr.tab a
      · rfl
      · rfl
      · rfl
      · exact fun k => ⟨rfl, rfl, rfl, Nat.le_refl _⟩
      · exact Nat.le_refl _
      · intro h hh i hi1 hi2
        rw [swapR_size, ensurePage_size] at hi2; rw [swapR_alive, ensurePage_alive] at hi1
        have has : ix.alive < ix.dense.size := by omega
        rw [swapR_denseAt (ix.ensurePage (lo32 e)) e _ i hi2 hds, ensurePage_alive, ensurePage_denseAt]
        simp only [show ¬ i = ix.alive by omega, ite_false]
        split
        · exact hr.act_dead h hh ix.alive (Nat.le_refl _) has
        · exact hr.act_dead h hh i (by omega) hi2
      · intro k hk y hy
        have hne : lo32 e ≠ lo32 y := fun h => hg2 k hk y hy h.symm
        rw [swapR_recOf_dense, ensurePage_alive, ensurePage_denseAt, ensurePage_recOf]
        simp only [hne, ite_false]
        have has : ix.alive < ix.dense.size := by omega
        have hS : lo32 (ix.denseAt ix.alive) ≠ lo32 y := fun h =>
          hr.not_recycled (by rw [hc.dense_rec _ ha1 has]; omega) k hk y hy h.symm
        simp only [hS, ite_false]
        exact (hr.rec_in k hk y hy).2

/-! ### `new_id` with a range active -/

/-- What a successful `new_id` did: recycled the first dead slot, or issued
    `maxId + 1`, unused and within the active range's max. -/
theorem newId_ok_cases (ix ix' : EIndex) (e : UInt64) (hn : ix.newId = .ok (ix', e)) :
    (ix.alive ≠ ix.dense.size ∧ e = ix.denseAt ix.alive ∧ ix' = recycleR ix) ∨
    (ix.alive = ix.dense.size ∧ ix.maxId < 0xFFFFFFFF ∧ e = ix.maxId + 1 ∧ ix' = freshR ix ∧
      ix.exists_ (ix.maxId + 1) = false ∧
      (∀ a, ix.activeRange = some a → a.max = 0 ∨ ix.maxId + 1 ≤ a.max)) := by
  by_cases ha : ix.alive = ix.dense.size
  · right
    unfold newId newIdIntern at hn
    simp only [show (ix.alive != ix.dense.size) = false by simp [ha], Bool.false_eq_true, ite_false,
      bind, Except.bind] at hn
    split at hn
    · cases hn
    · next hm =>
      have hm' : ix.maxId < 0xFFFFFFFF := UInt64.not_le.mp (by simpa using hm)
      split at hn
      · cases hn
      · next hx =>
        have hx' : ix.exists_ (ix.maxId + 1) = false := Bool.eq_false_iff.mpr hx
        split at hn
        · next a hact =>
          split at hn
          · cases hn
          · next hmax =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hn
            obtain ⟨h1, h2⟩ := hn
            refine ⟨ha, hm', h2.symm, ?_, hx', ?_⟩
            · rw [← h1]; rfl
            · intro a' ha'
              have : ix.activeRange = some a := hact
              rw [this] at ha'; cases ha'
              by_cases h0 : a.max = 0
              · exact Or.inl h0
              · exact Or.inr (UInt64.not_lt.mp (fun h => hmax (by simp [h0, h])))
        · next hact =>
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hn
          obtain ⟨h1, h2⟩ := hn
          refine ⟨ha, hm', h2.symm, ?_, hx', ?_⟩
          · rw [← h1]; rfl
          · intro a' ha'
            have : ix.activeRange = none := hact
            rw [this] at ha'; cases ha'
  · left
    rw [newId_recycle_eq ix ha] at hn
    simp only [Except.ok.injEq, Prod.mk.injEq] at hn
    exact ⟨ha, hn.2.symm, hn.1.symm⟩

theorem succ_toNat {x : UInt64} (hm : x < 0xFFFFFFFF) : (x + 1).toNat = x.toNat + 1 := by
  have h1 := UInt64.lt_iff_toNat_lt.mp hm
  rw [UInt64.toNat_add]
  have : (1 : UInt64).toNat = 1 := rfl
  rw [this]; apply Nat.mod_eq_of_lt
  have : (0xFFFFFFFF : UInt64).toNat = 4294967295 := rfl
  omega

theorem Core.fresh {ix : EIndex} (hc : Core ix) (h : ix.alive = ix.dense.size)
    (hm : ix.maxId < 0xFFFFFFFF) (hx : ix.exists_ (ix.maxId + 1) = false) : Core (freshR ix) := by
  have hl := freshId_lo32 ix hm
  have h0 : (ix.recOf (ix.maxId + 1)).dense = 0 := by
    apply Classical.byContradiction; intro hne
    have hp := hc.page_of_rec hne
    simp [exists_, tryGetAny, hp, hne] at hx
  have hno : ∀ j, 1 ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ ix.maxId + 1 := by
    intro j h1 h2 he
    have := hc.dense_rec j h1 h2
    rw [← hl] at he
    rw [recOf_congr ix he, h0] at this; omega
  constructor
  · rw [freshR_alive]; omega
  · rw [freshR_alive, freshR_size]; have := hc.alive_le; omega
  · intro j h1 h2
    rw [freshR_size] at h2
    rw [freshR_denseAt ix h, freshR_recOf_dense ix hm]
    by_cases hj : j = ix.dense.size
    · simp [hj, hl, h]
    · have hj' : j < ix.dense.size := by omega
      have := hno j h1 hj'
      simp [hj, Ne.symm this, hc.dense_rec j h1 hj']
  · intro j h1 h2
    rw [freshR_size] at h2
    rw [freshR_denseAt ix h]
    by_cases hj : j = ix.dense.size
    · simp only [hj, ite_true]; exact freshR_hasPage ix hm _ (Or.inr hl)
    · simp only [hj, ite_false]
      exact freshR_hasPage ix hm _ (Or.inl (hc.dense_page j h1 (by omega)))
  · intro a ha
    rw [freshR_recOf_dense ix hm] at ha ⊢
    rw [freshR_size]
    by_cases hx : ix.maxId + 1 = lo32 a
    · simp only [hx, ite_true] at ha ⊢
      refine ⟨by omega, ?_⟩
      rw [freshR_denseAt ix h]; simp [h, hx, lo32_lo32]
    · simp only [hx, ite_false] at ha ⊢
      obtain ⟨hk, hkl⟩ := hc.rec_dense a ha
      refine ⟨by omega, ?_⟩
      rw [freshR_denseAt ix h]; simp [show (ix.recOf a).dense ≠ ix.dense.size by omega, hkl]

theorem freshR_recOf_table (ix : EIndex) (a : UInt64) : ((freshR ix).recOf a).table = (ix.recOf a).table := by
  simp only [freshR, recOf, setDense, ensurePage, modRec, setRec, Std.HashMap.getElem?_insert, beq_iff_eq]
  split <;> simp_all

/-- **While a range is active, `ecs_new` issues ids in it.** Recycled ids
    come from the dead slots, which hold only the active range's ids; new
    ids start past its cursor and stop at its max (EntitiesComponents.md
    "Ranges": "both newly issued and recycled ids fall within the range"). -/
theorem newId_in_range (ix : EIndex) (hr : RInv ix) (h : Nat) (hact : ix.active = some h)
    {ix' : EIndex} {e : UInt64} (hn : ix.newId = .ok (ix', e)) :
    rangeContains (ix.ranges.getD h default) (lo32 e) = true := by
  have hc := hr.core
  rcases newId_ok_cases ix ix' e hn with ⟨ha, he, _⟩ | ⟨ha, hm, he, _, _, hmax⟩
  · subst he
    exact hr.act_dead h hact ix.alive (Nat.le_refl _) (by have := hc.alive_le; omega)
  · subst he
    rw [freshId_lo32 ix hm]
    have hmin := hr.act_min h hact
    have hmx := hmax (ix.ranges.getD h default) (by simp [activeRange, hact])
    have h1 := UInt64.lt_iff_toNat_lt.mp hm
    simp only [rangeContains, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    refine ⟨?_, hmx⟩
    apply UInt64.le_iff_toNat_le.mpr
    rw [succ_toNat hm]; exact hmin

theorem newId_rinv (ix : EIndex) (hr : RInv ix) {ix' : EIndex} {e : UInt64} (hn : ix.newId = .ok (ix', e)) :
    RInv ix' := by
  have hc := hr.core
  rcases newId_ok_cases ix ix' e hn with ⟨ha, _, rfl⟩ | ⟨ha, hm, he, rfl, hx, hmax⟩
  · have hcr : Core (recycleR ix) := ⟨by show 1 ≤ ix.alive + 1; omega,
      by show ix.alive + 1 ≤ ix.dense.size; have := hc.alive_le; omega, hc.dense_rec, hc.dense_page, hc.rec_dense⟩
    exact hr.transfer hcr hr.tab rfl rfl rfl (fun k => ⟨rfl, rfl, rfl, Nat.le_refl _⟩) (Nat.le_refl _)
      (fun h hh i hi1 hi2 => hr.act_dead h hh i (by have : ix.alive + 1 ≤ i := hi1; omega) hi2)
      (fun k hk y hy => (hr.rec_in k hk y hy).2)
  · have h1 := UInt64.lt_iff_toNat_lt.mp hm
    apply hr.transfer (hc.fresh ha hm hx)
    · intro a; rw [freshR_recOf_table]; exact hr.tab a
    · rfl
    · rfl
    · rfl
    · exact fun k => ⟨rfl, rfl, rfl, Nat.le_refl _⟩
    · show ix.maxId.toNat ≤ (ix.maxId + 1).toNat
      rw [succ_toNat hm]; omega
    · intro h hh i hi1 hi2
      rw [freshR_alive] at hi1; rw [freshR_size] at hi2; omega
    · intro k hk y hy
      rw [freshR_recOf_dense ix hm]
      split
      · next hy1 =>
        exfalso
        -- the new id lies in the active range, a recycled id in its own range
        cases hact : ix.active with
        | none => rw [hr.no_act hact k hk] at hy; simp at hy
        | some h =>
          have hin : rangeContains (ix.ranges.getD h default) (ix.maxId + 1) = true := by
            have := newId_in_range ix hr h hact hn
            rwa [he, freshId_lo32 ix hm] at this
          have hyin := (hr.rec_in k hk y hy).1
          rw [← hy1] at hyin
          by_cases hkh : k = h
          · subst hkh; rw [hr.act_empty k hact] at hy; simp at hy
          · exact hr.disjoint k h hk (hr.act_lt h hact) hkh _ hyin hin
      · exact (hr.rec_in k hk y hy).2

theorem makeAlive_set_c (ix : EIndex) (hc : Core ix) (e : UInt64) (h : (ix.recOf e).dense ≠ 0) :
    ix.makeAlive e = ix.setDense (ix.recOf e).dense e := by
  unfold makeAlive tryGetAny; simp [h, hc.page_of_rec h]

/-- `make_alive` then `ensure` (entity.c 2785-2786). -/
theorem makeAlive_rinv (ix : EIndex) (hr : RInv ix) (e : UInt64) (hg : RAdmitsEnsure ix e) {ix' : EIndex}
    (h : (ix.makeAlive e).ensure e = .ok ix') : RInv ix' := by
  have hc := hr.core
  by_cases h0 : (ix.recOf e).dense = 0
  · rw [makeAlive_zero ix e h0] at h; exact ensure_rinv ix hr e hg h
  · rw [makeAlive_set_c ix hc e h0] at h
    obtain ⟨hk, hkl⟩ := hc.rec_dense e h0
    have hM : RInv (ix.setDense (ix.recOf e).dense e) := by
      apply hr.transfer (hc.setDense_same e h0) (fun a => hr.tab a) rfl rfl rfl
        (fun k => ⟨rfl, rfl, rfl, Nat.le_refl _⟩) (Nat.le_refl _)
      · intro h hh i hi1 hi2
        rw [setDense_size] at hi2; rw [setDense_alive] at hi1
        rw [setDense_denseAt _ _ _ _ hk]
        split
        · next hi => rw [← hkl, ← hi]; exact hr.act_dead h hh i hi1 hi2
        · exact hr.act_dead h hh i hi1 hi2
      · exact fun k hk y hy => (hr.rec_in k hk y hy).2
    have hg' : RAdmitsEnsure (ix.setDense (ix.recOf e).dense e) e := by
      refine ⟨?_, hg.2⟩
      intro x hx hl
      cases ht : (ix.setDense (ix.recOf e).dense e).tryGet x with
      | none => simp [isAlive, ht] at hx
      | some r =>
        obtain ⟨hr', _, _, _, hdx⟩ := tryGet_some ht
        rw [setDense_recOf] at hr'
        subst hr'
        rw [setDense_denseAt _ _ _ _ hk, recOf_congr ix hl] at hdx
        simp at hdx; exact hdx.symm
    exact ensure_rinv _ hM e hg' h

/-! ### Switching ranges (entity_ranges.c 89-137) -/

/-- Partial correctness of a `for` loop over `[i, i+n)` in `Except` whose body
    only yields: an invariant kept by every step holds at the end. -/
theorem forIn_range'_except_inv {β ε : Type} (F : Nat → β → Except ε (ForInStep β)) (P : Nat → β → Prop)
    (N : Nat) (hnd : ∀ k b b', F k b ≠ .ok (.done b'))
    (hf : ∀ k b b', k < N → P k b → F k b = .ok (.yield b') → P (k + 1) b') :
    ∀ (n i : Nat) (b s : β), i + n ≤ N → P i b → forIn (List.range' i n) b F = .ok s → P (i + n) s := by
  intro n
  induction n with
  | zero =>
    intro i b s _ hb hs
    simp only [List.range'_zero, List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hs
    subst hs; simpa using hb
  | succ n ih =>
    intro i b s hN hb hs
    rw [List.range'_succ, List.forIn_cons] at hs
    cases hF : F i b with
    | error e => rw [hF] at hs; cases hs
    | ok st =>
      cases st with
      | done b' => exact absurd hF (hnd i b b')
      | yield b' =>
        rw [hF] at hs
        have := ih (i + 1) b' s (by omega) (hf i b b' (by omega) hb hF) hs
        rwa [show i + 1 + n = i + (n + 1) by omega] at this

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem nodup_idx {Rc : Array UInt64} (hnd : (Rc.toList.map lo32).Nodup) {i j : Nat} (hi : i < Rc.size)
    (hj : j < Rc.size) (h : lo32 (Rc.getD i 0) = lo32 (Rc.getD j 0)) : i = j := by
  have hi' : i < (Rc.toList.map lo32).length := by simpa using hi
  have hj' : j < (Rc.toList.map lo32).length := by simpa using hj
  apply (hnd.getElem_inj (hi := hi') (hj := hj')).mp
  simp only [List.getElem_map, Array.getElem_toList]
  simpa [Array.getD_eq_getD_getElem?, hi, hj] using h

theorem mem_toList_getD {Rc : Array UInt64} {y : UInt64} : y ∈ Rc.toList ↔ ∃ j, j < Rc.size ∧ Rc.getD j 0 = y := by
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by simp [Array.getD_eq_getD_getElem?, hj]⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, by simp [Array.getD_eq_getD_getElem?, hj]⟩

theorem recOf_modRec (ix : EIndex) (b a : UInt64) (f : Rec → Rec) :
    (ix.modRec b f).recOf a = if lo32 b = lo32 a then f (ix.recOf b) else ix.recOf a := by
  simp only [modRec, setRec, recOf, Std.HashMap.getElem?_insert, beq_iff_eq]
  split <;> simp

theorem recOf_setRec (ix : EIndex) (b a : UInt64) (r : Rec) :
    (ix.setRec b r).recOf a = if lo32 b = lo32 a then r else ix.recOf a := by
  simp only [setRec, recOf, Std.HashMap.getElem?_insert, beq_iff_eq]
  split <;> simp

/-- `setRange`'s first loop (entity_ranges.c 117-121) clears the records of
    the dead slots' ids and changes nothing else. -/
theorem setRange_loop1 (ix ix1 : EIndex) (hc : Core ix) (hd1 : ix1.dense = ix.dense)
    (ha1 : ix1.alive = ix.alive) (hp1 : ix1.pages = ix.pages) (hr1 : ix1.recs = ix.recs) {s : EIndex}
    (hs : forIn (List.range' ix.alive [ix.alive:ix.dense.size].size) ix1 (fun i (__s : EIndex) => do
      discard (__s.getAny (__s.denseAt i))
      pure (ForInStep.yield (__s.modRec (__s.denseAt i) fun r => { table := r.table, row := r.row, flags := r.flags })))
      = .ok s) :
    s.dense = ix.dense ∧ s.alive = ix.alive ∧ s.pages = ix.pages ∧ s.ranges = ix1.ranges ∧
      s.maxId = ix1.maxId ∧ s.active = ix1.active ∧ s.sorted = ix1.sorted ∧
      ∀ a, (s.recOf a).table = (ix.recOf a).table ∧
        ((∃ j, ix.alive ≤ j ∧ j < ix.dense.size ∧ lo32 (ix.denseAt j) = lo32 a) → (s.recOf a).dense = 0) ∧
        ((∀ j, ix.alive ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ lo32 a) →
          (s.recOf a).dense = (ix.recOf a).dense) := by
  let P : Nat → EIndex → Prop := fun k s =>
    ix.alive ≤ k ∧ s.dense = ix.dense ∧ s.alive = ix.alive ∧ s.pages = ix.pages ∧ s.ranges = ix1.ranges ∧
      s.maxId = ix1.maxId ∧ s.active = ix1.active ∧ s.sorted = ix1.sorted ∧
      ∀ a, (s.recOf a).table = (ix.recOf a).table ∧
        ((∃ j, ix.alive ≤ j ∧ j < k ∧ lo32 (ix.denseAt j) = lo32 a) → (s.recOf a).dense = 0) ∧
        ((∀ j, ix.alive ≤ j → j < k → lo32 (ix.denseAt j) ≠ lo32 a) → (s.recOf a).dense = (ix.recOf a).dense)
  have key := forIn_range'_except_inv _ P ix.dense.size
    (by
      intro k b b' hF
      cases hg : b.getAny (b.denseAt k) with
      | error e => simp [hg, discard, Functor.mapConst, Except.map, bind, Except.bind] at hF
      | ok v => simp [hg, discard, Functor.mapConst, Except.map, bind, Except.bind, pure, Except.pure] at hF)
    (by
      intro k b b' _ hP hF
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hP
      have hb' : b' = b.modRec (b.denseAt k) (fun r => { r with dense := 0 }) := by
        cases hg : b.getAny (b.denseAt k) with
        | error e => simp [hg, discard, Functor.mapConst, Except.map, bind, Except.bind] at hF
        | ok v =>
          simp [hg, discard, Functor.mapConst, Except.map, bind, Except.bind, pure, Except.pure] at hF
          exact hF.symm
      subst hb'
      refine ⟨by omega, h1, h2, h3, h4, h5, h6, h7, ?_⟩
      intro a
      have hbk : b.denseAt k = ix.denseAt k := by simp [denseAt, h1]
      rw [recOf_modRec, hbk]
      by_cases ha : lo32 (ix.denseAt k) = lo32 a
      · simp only [ha, ite_true]
        refine ⟨by rw [recOf_congr b ha]; exact (h8 a).1, by simp, fun hall => ?_⟩
        exact absurd ha (hall k h0 (by omega))
      · simp only [ha, ite_false]
        refine ⟨(h8 a).1, fun ⟨j, hj1, hj2, hj3⟩ => ?_, fun hall => (h8 a).2.2 (fun j hj1 hj2 => hall j hj1 (by omega))⟩
        have : j ≠ k := by intro e; subst e; exact ha hj3
        exact (h8 a).2.1 ⟨j, hj1, by omega, hj3⟩)
    _ ix.alive ix1 s (by simp [Std.Legacy.Range.size]; have := hc.alive_le; omega)
    ⟨Nat.le_refl _, hd1, ha1, hp1, rfl, rfl, rfl, rfl, fun a => ⟨by simp [recOf, hr1],
      fun ⟨j, hj1, hj2, _⟩ => absurd hj2 (by omega), fun _ => by simp [recOf, hr1]⟩⟩ hs
  have hsz : ix.alive + [ix.alive:ix.dense.size].size = ix.dense.size := by
    simp [Std.Legacy.Range.size]; have := hc.alive_le; omega
  rw [hsz] at key
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8⟩ := key
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `setRange`'s second loop (entity_ranges.c 123-131) gives the `i`-th
    recycled id the slot `alive + i`. -/
theorem setRange_loop2 (ix2 : EIndex) (alive : Nat) (Rc : Array UInt64) (hnd : (Rc.toList.map lo32).Nodup)
    (htab : ∀ a, (ix2.recOf a).table = none) (F : Nat → EIndex → Except Fail (ForInStep EIndex))
    (hF1 : ∀ k b b', F k b ≠ .ok (.done b'))
    (hF2 : ∀ k b b', F k b = .ok (.yield b') →
      b' = (b.ensurePage (lo32 (Rc.getD k 0))).setRec (lo32 (Rc.getD k 0))
        { b.recOf (lo32 (Rc.getD k 0)) with dense := alive + k })
    {t : EIndex} (ht : forIn (List.range' 0 [:Rc.size].size) ix2 F = .ok t) :
    t.dense = ix2.dense ∧ t.alive = ix2.alive ∧ t.ranges = ix2.ranges ∧ t.maxId = ix2.maxId ∧
      t.active = ix2.active ∧ t.sorted = ix2.sorted ∧ (∀ a, ix2.hasPage a = true → t.hasPage a = true) ∧
      (∀ j, j < Rc.size → t.hasPage (Rc.getD j 0) = true) ∧
      ∀ a, (t.recOf a).table = none ∧
        (∀ j, j < Rc.size → lo32 (Rc.getD j 0) = lo32 a → (t.recOf a).dense = alive + j) ∧
        ((∀ j, j < Rc.size → lo32 (Rc.getD j 0) ≠ lo32 a) → (t.recOf a).dense = (ix2.recOf a).dense) := by
  let P : Nat → EIndex → Prop := fun k t =>
    t.dense = ix2.dense ∧ t.alive = ix2.alive ∧ t.ranges = ix2.ranges ∧ t.maxId = ix2.maxId ∧
      t.active = ix2.active ∧ t.sorted = ix2.sorted ∧ (∀ a, ix2.hasPage a = true → t.hasPage a = true) ∧
      (∀ j, j < k → t.hasPage (Rc.getD j 0) = true) ∧
      ∀ a, (t.recOf a).table = none ∧
        (∀ j, j < k → lo32 (Rc.getD j 0) = lo32 a → (t.recOf a).dense = alive + j) ∧
        ((∀ j, j < k → lo32 (Rc.getD j 0) ≠ lo32 a) → (t.recOf a).dense = (ix2.recOf a).dense)
  have key := forIn_range'_except_inv F P Rc.size hF1
    (by
      intro k b b' hk hP hF
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
      have hF := hF2 k b b' hF
      · subst hF
        refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
        · intro a ha
          show (b.ensurePage (lo32 (Rc.getD k 0))).hasPage a = true
          exact ensurePage_hasPage _ _ _ (h7 a ha)
        · intro j hj
          show (b.ensurePage (lo32 (Rc.getD k 0))).hasPage (Rc.getD j 0) = true
          by_cases hjk : j = k
          · subst hjk; rw [← hasPage_lo32]; exact ensurePage_hasPage_self _ _
          · exact ensurePage_hasPage _ _ _ (h8 j (by omega))
        · intro a
          rw [recOf_setRec, lo32_lo32]
          by_cases ha : lo32 (Rc.getD k 0) = lo32 a
          · simp only [ha, ite_true]
            refine ⟨?_, fun j hj hja => ?_, fun hall => absurd ha (hall k (by omega))⟩
            · simp only [recOf_lo32]
              first
                | exact (h9 a).1
                | (rw [recOf_congr b ha]; exact (h9 a).1)
            · have : j = k := by
                by_cases hjk : j = k
                · exact hjk
                · exact absurd (nodup_idx hnd (by omega) hk (hja.trans ha.symm)) hjk
              subst this; rfl
          · simp only [ha, ite_false]
            refine ⟨(h9 a).1, fun j hj hja => ?_, fun hall => (h9 a).2.2 (fun j hj => hall j (by omega))⟩
            have : j ≠ k := by intro e; subst e; exact ha hja
            exact (h9 a).2.1 j (by omega) hja)
    _ 0 ix2 t (by simp [Std.Legacy.Range.size])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun j hj => absurd hj (by omega),
      fun a => ⟨htab a, fun j hj => absurd hj (by omega), fun _ => rfl⟩⟩ ht
  have hsz : 0 + [:Rc.size].size = Rc.size := by simp [Std.Legacy.Range.size]
  rw [hsz] at key
  exact key

theorem extract_size' (xs : Array UInt64) (a : Nat) : (xs.extract a).size = xs.size - a := by
  simp [Array.size_extract]

theorem extract_getD' (xs : Array UInt64) (a j : Nat) (hj : j < xs.size - a) :
    (xs.extract a).getD j 0 = xs.getD (a + j) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  simp [hj]

theorem nodup_of_idx (Rc : Array UInt64) (h : ∀ i j, i < Rc.size → j < Rc.size → i < j →
    lo32 (Rc.getD i 0) ≠ lo32 (Rc.getD j 0)) : (Rc.toList.map lo32).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map, Array.length_toList] at hi hj
  simp only [List.getElem_map, Array.getElem_toList]
  have := h i j hi hj hij
  simpa [Array.getD_eq_getD_getElem?, hi, hj] using this

/-- The dead slots, as `setRange` saves them, have distinct ids. -/
theorem saved_nodup (ix : EIndex) (hc : Core ix) : ((ix.dense.extract ix.alive).toList.map lo32).Nodup := by
  apply nodup_of_idx
  intro i j hi hj hij heq
  rw [extract_size'] at hi hj
  rw [extract_getD' _ _ _ hi, extract_getD' _ _ _ hj] at heq
  have := hc.inj (j := ix.alive + i) (k := ix.alive + j) (by have := hc.alive_pos; omega) (by omega)
    (by have := hc.alive_pos; omega) (by omega) heq
  omega

/-- **Switching ranges keeps the invariant**: the old range keeps its dead
    slots as its recycled ids, the new range's recycled ids become the dead
    slots (entity_ranges.c 89-137). -/
theorem setRange_rinv (ix : EIndex) (hr : RInv ix) (h : Nat) (hh : h < ix.ranges.size) {ix' : EIndex}
    (hs : ix.setRange h = .ok ix') : RInv ix' := by
  have hc := hr.core
  have hal := hc.alive_le
  have ha1 := hc.alive_pos
  unfold setRange at hs
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at hs
  by_cases hv : (ix.findRange (ix.ranges.getD h default).min != some h) = true
  · rw [ite_eq_left hv] at hs
    exact absurd hs (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw])
  rw [ite_eq_right hv] at hs
  cases hact : ix.active with
  | none =>
    simp only [hact] at hs
    obtain ⟨s, hs1, hs⟩ := except_bind_ok hs
    let ix1 := ix
    obtain ⟨Ld, La, Lp, Lr, Lm, Lact, Lso, Lrec⟩ := setRange_loop1 ix ix1 hc rfl rfl rfl rfl hs1
    obtain ⟨t, ht2, hs⟩ := except_bind_ok hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    subst hs
    have hR1 : ∀ k, (ix1.ranges.getD k default) = ix.ranges.getD k default := fun k => rfl
    let Rc := (s.ranges.getD h default).recycled
    have hRc : Rc = (ix.ranges.getD h default).recycled := by
      show (s.ranges.getD h default).recycled = _
      rw [Lr, hR1]
    -- what the new range's recycled ids are
    have hRcin : ∀ j, j < Rc.size → rangeContains (ix.ranges.getD h default) (lo32 (Rc.getD j 0)) = true ∧
        (s.recOf (Rc.getD j 0)).dense = 0 ∧
        (∀ i, 1 ≤ i → i < ix.alive → lo32 (ix.denseAt i) ≠ lo32 (Rc.getD j 0)) := by
      intro j hj
      rw [hRc] at hj ⊢
      have hy : Rc.getD j 0 ∈ (ix.ranges.getD h default).recycled.toList := by
        rw [hRc]; exact mem_toList_getD.mpr ⟨j, hj, rfl⟩
      rw [hRc] at hy
      obtain ⟨hin, h0⟩ := hr.rec_in h hh _ hy
      refine ⟨hin, ?_, ?_⟩
      · by_cases hz : ∃ j', ix.alive ≤ j' ∧ j' < ix.dense.size ∧ lo32 (ix.denseAt j') = lo32 ((ix.ranges.getD h default).recycled.getD j 0)
        · exact (Lrec _).2.1 hz
        · rw [(Lrec _).2.2 (fun j' a b c => hz ⟨j', a, b, c⟩)]; exact h0
      · intro i hi1 hi2 heq
        exact hr.not_recycled (a := ix.denseAt i) (by rw [hc.dense_rec i hi1 (by omega)]; omega) h hh _ hy heq.symm
    have hnd : (Rc.toList.map lo32).Nodup := by
      rw [hRc]; exact hr.rec_nodup h hh
    have hstab : ∀ a, (s.recOf a).table = none := fun a => by rw [(Lrec a).1]; exact hr.tab a
    have L2 := setRange_loop2 { s with dense := s.dense.extract 0 ix.alive ++ Rc } ix.alive Rc hnd
      (fun a => hstab a) _ ?hF1 ?hF2 ht2
    case hF1 =>
      intro k b b' hF
      split at hF
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
      · simp [pure, Except.pure] at hF
    case hF2 =>
      intro k b b' hF
      split at hF
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
      · simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hF; exact hF.symm
    obtain ⟨Td, Ta, Tr, Tm, Tact, Tso, Tpg1, Tpg2, Trec⟩ := L2
    -- the final state's views
    have hA : ix.alive ≤ ix.dense.size := hal
    have hex0 : (ix.dense.extract 0 ix.alive).size = ix.alive := by simp [Array.size_extract]; omega
    have hTd : t.dense = ix.dense.extract 0 ix.alive ++ Rc := by rw [Td]; show s.dense.extract 0 ix.alive ++ Rc = _; rw [Ld]
    have hTa : t.alive = ix.alive := by rw [Ta]; exact La
    have hFsz : t.dense.size = ix.alive + Rc.size := by rw [hTd, Array.size_append, hex0]
    have hFd : ∀ i, i < ix.alive + Rc.size →
        t.denseAt i = if i < ix.alive then ix.denseAt i else Rc.getD (i - ix.alive) 0 := by
      intro i hi
      simp only [denseAt, hTd, Array.getD_eq_getD_getElem?, Array.getElem?_append, hex0, Array.getElem?_extract]
      split
      · next hi' =>
        rw [ite_eq_left (show i < min ix.alive ix.dense.size - 0 by omega)]
        simp [show i < ix.dense.size by omega]
      · rfl
    have hsrec : ∀ a, ((∃ j, ix.alive ≤ j ∧ j < ix.dense.size ∧ lo32 (ix.denseAt j) = lo32 a) →
        (s.recOf a).dense = 0) ∧ ((∀ j, ix.alive ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ lo32 a) →
        (s.recOf a).dense = (ix.recOf a).dense) := fun a => (Lrec a).2
    have htrec : ∀ a, (∀ j, j < Rc.size → lo32 (Rc.getD j 0) = lo32 a → (t.recOf a).dense = ix.alive + j) ∧
        ((∀ j, j < Rc.size → lo32 (Rc.getD j 0) ≠ lo32 a) → (t.recOf a).dense = (s.recOf a).dense) :=
      fun a => (Trec a).2
    have hR2 : ∀ k, (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default =
        if h = k then { ix1.ranges.getD k default with recycled := #[] } else ix1.ranges.getD k default := by
      intro k
      rw [getD_modify, Tr]
      dsimp only
      rw [Lr]
      by_cases hk : h = k
      · subst hk; simp [show h < ix1.ranges.size from hh]
      · simp [hk]
    -- the ranges' min and max never change
    have hmm : ∀ k, ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).min =
        (ix.ranges.getD k default).min ∧
        ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).max =
        (ix.ranges.getD k default).max := by
      intro k; rw [hR2, hR1]; split <;> simp
    have hcont : ∀ k id, rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default) id =
        rangeContains (ix.ranges.getD k default) id := by
      intro k id; simp only [rangeContains, (hmm k).1, (hmm k).2]
    have hsize : (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size = ix.ranges.size := by
      rw [Array.size_modify, Tr]; dsimp only; rw [Lr]
    -- an id of Rc and an id of another range differ
    have hRcne : ∀ k, k < ix.ranges.size → k ≠ h → ∀ y, rangeContains (ix.ranges.getD k default) (lo32 y) = true →
        ∀ j, j < Rc.size → lo32 (Rc.getD j 0) ≠ lo32 y := by
      intro k hk hkh y hy j hj heq
      have := (hRcin j hj).1
      rw [heq] at this
      exact hr.disjoint k h hk hh hkh _ hy this
    -- the final ranges, field by field
    have hGk : ∀ k, ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).cur =
          (ix.ranges.getD k default).cur ∧
        ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).recycled =
          (if h = k then #[] else (ix.ranges.getD k default).recycled) := by
      intro k; rw [hR2, hR1]
      by_cases hk : h = k <;> simp [hk]
    -- records of the final state
    have hrecA : ∀ i, 1 ≤ i → i < ix.alive → (t.recOf (ix.denseAt i)).dense = i := by
      intro i hi1 hi2
      rw [(htrec _).2 (fun j hj heq => (hRcin j hj).2.2 i hi1 hi2 heq.symm)]
      rw [(hsrec _).2 (fun j hj1 hj2 heq => by have := hc.inj (Nat.le_trans ha1 hj1) hj2 hi1 (by omega) heq; omega)]
      exact hc.dense_rec i hi1 (by omega)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 1 ≤ t.alive; rw [hTa]; exact ha1
    · show t.alive ≤ t.dense.size; rw [hTa, hFsz]; omega
    · intro i hi1 hi2
      change (t.recOf (t.denseAt i)).dense = i
      change i < t.dense.size at hi2; rw [hFsz] at hi2
      rw [hFd i hi2]
      split
      · next hiA => exact hrecA i hi1 hiA
      · next hiA =>
        rw [(htrec _).1 (i - ix.alive) (by omega) rfl]; omega
    · intro i hi1 hi2
      change t.hasPage (t.denseAt i) = true
      change i < t.dense.size at hi2; rw [hFsz] at hi2
      rw [hFd i hi2]
      split
      · next hiA =>
        apply Tpg1
        show s.hasPage (ix.denseAt i) = true
        have : s.hasPage = ix.hasPage := by funext b; simp [hasPage, Lp]
        rw [this]; exact hc.dense_page i hi1 (by omega)
      · exact Tpg2 _ (by omega)
    · intro a ha
      change (t.recOf a).dense < t.dense.size ∧ lo32 (t.denseAt (t.recOf a).dense) = lo32 a
      change (t.recOf a).dense ≠ 0 at ha
      rw [hFsz]
      by_cases hm : ∃ j, j < Rc.size ∧ lo32 (Rc.getD j 0) = lo32 a
      · obtain ⟨j, hj, hja⟩ := hm
        rw [(htrec a).1 j hj hja]
        refine ⟨by omega, ?_⟩
        rw [hFd _ (by omega), ite_eq_right (by omega)]; simpa using hja
      · have hne : ∀ j, j < Rc.size → lo32 (Rc.getD j 0) ≠ lo32 a := fun j hj e => hm ⟨j, hj, e⟩
        rw [(htrec a).2 hne] at ha ⊢
        by_cases hd : ∃ j, ix.alive ≤ j ∧ j < ix.dense.size ∧ lo32 (ix.denseAt j) = lo32 a
        · exact absurd ((hsrec a).1 hd) ha
        · have hnd' : ∀ j, ix.alive ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ lo32 a :=
            fun j a' b' c' => hd ⟨j, a', b', c'⟩
          rw [(hsrec a).2 hnd'] at ha ⊢
          obtain ⟨hk, hkl⟩ := hc.rec_dense a ha
          have hkA : (ix.recOf a).dense < ix.alive := by
            apply Nat.lt_of_not_le; intro hle; exact hnd' _ hle hk hkl
          refine ⟨by omega, ?_⟩
          rw [hFd _ (by omega), ite_eq_left hkA]; exact hkl
    · intro a; exact (Trec a).1
    · intro h'; cases h'
    · intro h' hh'; cases hh'; change h < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size; rw [hsize]; exact hh
    · intro h' hh' i hi1 hi2
      cases hh'
      change rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD h default) (lo32 (t.denseAt i)) = true
      change t.alive ≤ i at hi1; change i < t.dense.size at hi2
      rw [hTa] at hi1; rw [hFsz] at hi2
      rw [hcont, hFd i hi2, ite_eq_right (by omega)]
      exact (hRcin _ (by omega)).1
    · intro h' hh'
      cases hh'
      change ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD h default).min.toNat ≤ ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD h default).cur.toNat + 1
      rw [(hmm h).1, (hGk h).1]; exact hr.rng_min h hh
    · intro h' hh'; cases hh'
      change ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD h default).recycled = #[]
      rw [(hGk h).2]; simp
    · intro k hk y hy
      change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
      rw [hsize] at hk
      change y ∈ ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).recycled.toList at hy
      rw [(hGk k).2] at hy
      change rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default) (lo32 y) = true ∧ (t.recOf y).dense = 0
      rw [hcont]
      by_cases hkh : h = k
      · simp [hkh] at hy
      · rw [ite_eq_right hkh] at hy
        have hkh' : k ≠ h := fun e => hkh e.symm
        have hin := (hr.rec_in k hk y hy).1
        refine ⟨hin, ?_⟩
        rw [(htrec _).2 (hRcne k hk hkh' y hin)]
        by_cases hd : ∃ j, ix.alive ≤ j ∧ j < ix.dense.size ∧ lo32 (ix.denseAt j) = lo32 y
        · exact (hsrec y).1 hd
        · rw [(hsrec y).2 (fun j a' b' c' => hd ⟨j, a', b', c'⟩)]; exact (hr.rec_in k hk y hy).2
    · intro k hk
      change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
      rw [hsize] at hk
      change (((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).recycled.toList.map lo32).Nodup
      rw [(hGk k).2]
      by_cases hkh : h = k
      · rw [ite_eq_left hkh]; simp
      · rw [ite_eq_right hkh]; exact hr.rec_nodup k hk
    · intro k hk
      change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
      rw [hsize] at hk
      change ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).min.toNat ≤
        ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).cur.toNat + 1
      rw [(hmm k).1, (hGk k).1]; exact hr.rng_min k hk
    · intro k l hk hl hkl id h1 h2
      change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
      change l < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hl
      rw [hsize] at hk hl
      change rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default) id = true at h1
      change rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD l default) id = true at h2
      rw [hcont] at h1 h2
      exact hr.disjoint k l hk hl hkl id h1 h2
    · intro k hk
      change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
      rw [hsize] at hk
      change k ∈ t.sorted.toList
      rw [Tso]; show k ∈ s.sorted.toList; rw [Lso]; exact hr.sorted_all k hk
    · intro k hk
      change k ∈ t.sorted.toList at hk
      rw [Tso] at hk; change k ∈ s.sorted.toList at hk; rw [Lso] at hk
      change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size
      rw [hsize]; exact hr.sorted_lt k hk
  | some p =>
  simp only [hact] at hs
  obtain ⟨s, hs1, hs⟩ := except_bind_ok hs
  let saved := ix.dense.extract ix.alive
  let ix1 := ix.modRange p (fun r => { r with cur := ix.maxId, recycled := saved })
  obtain ⟨Ld, La, Lp, Lr, Lm, Lact, Lso, Lrec⟩ := setRange_loop1 ix ix1 hc rfl rfl rfl rfl hs1
  obtain ⟨t, ht2, hs⟩ := except_bind_ok hs
  simp only [pure, Except.pure, Except.ok.injEq] at hs
  subst hs
  have hp : p < ix.ranges.size := hr.act_lt p hact
  -- the ranges after the first step
  have hR1 : ∀ k, (ix1.ranges.getD k default) =
      if p = k then { ix.ranges.getD k default with cur := ix.maxId, recycled := saved }
      else ix.ranges.getD k default := by
    intro k; show (ix.ranges.modify p _).getD k default = _
    rw [getD_modify]
    by_cases hpk : p = k
    · subst hpk; simp [hp]
    · simp [hpk]
  let Rc := (s.ranges.getD h default).recycled
  have hRc : Rc = if p = h then saved else (ix.ranges.getD h default).recycled := by
    show (s.ranges.getD h default).recycled = _
    rw [Lr, hR1]; split <;> rfl
  have hsz : saved.size = ix.dense.size - ix.alive := extract_size' _ _
  -- what the new range's recycled ids are
  have hRcin : ∀ j, j < Rc.size → rangeContains (ix.ranges.getD h default) (lo32 (Rc.getD j 0)) = true ∧
      (s.recOf (Rc.getD j 0)).dense = 0 ∧
      (∀ i, 1 ≤ i → i < ix.alive → lo32 (ix.denseAt i) ≠ lo32 (Rc.getD j 0)) := by
    intro j hj
    rw [hRc] at hj ⊢
    by_cases hph : p = h
    · subst hph
      simp only [ite_true] at hj ⊢
      rw [hsz] at hj
      rw [extract_getD' _ _ _ hj]
      refine ⟨hr.act_dead p hact _ (by omega) (by omega), (Lrec _).2.1 ⟨ix.alive + j, by omega, by omega, rfl⟩, ?_⟩
      intro i hi1 hi2 heq
      have := hc.inj (j := i) (k := ix.alive + j) hi1 (by omega) (by omega) (by omega) heq
      omega
    · simp only [hph, ite_false] at hj ⊢
      have hy : Rc.getD j 0 ∈ (ix.ranges.getD h default).recycled.toList := by
        rw [hRc, ite_eq_right hph]; exact mem_toList_getD.mpr ⟨j, hj, rfl⟩
      rw [hRc, ite_eq_right hph] at hy
      obtain ⟨hin, h0⟩ := hr.rec_in h hh _ hy
      refine ⟨hin, ?_, ?_⟩
      · by_cases hz : ∃ j', ix.alive ≤ j' ∧ j' < ix.dense.size ∧ lo32 (ix.denseAt j') = lo32 ((ix.ranges.getD h default).recycled.getD j 0)
        · exact (Lrec _).2.1 hz
        · rw [(Lrec _).2.2 (fun j' a b c => hz ⟨j', a, b, c⟩)]; exact h0
      · intro i hi1 hi2 heq
        exact hr.not_recycled (a := ix.denseAt i) (by rw [hc.dense_rec i hi1 (by omega)]; omega) h hh _ hy heq.symm
  have hnd : (Rc.toList.map lo32).Nodup := by
    rw [hRc]; by_cases hph : p = h
    · rw [ite_eq_left hph]; exact saved_nodup ix hc
    · rw [ite_eq_right hph]; exact hr.rec_nodup h hh
  have hstab : ∀ a, (s.recOf a).table = none := fun a => by rw [(Lrec a).1]; exact hr.tab a
  have L2 := setRange_loop2 { s with dense := s.dense.extract 0 ix.alive ++ Rc } ix.alive Rc hnd
    (fun a => hstab a) _ ?hF1 ?hF2 ht2
  case hF1 =>
    intro k b b' hF
    split at hF
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
    · simp [pure, Except.pure] at hF
  case hF2 =>
    intro k b b' hF
    split at hF
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
    · simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hF; exact hF.symm
  obtain ⟨Td, Ta, Tr, Tm, Tact, Tso, Tpg1, Tpg2, Trec⟩ := L2
  -- the final state's views
  have hA : ix.alive ≤ ix.dense.size := hal
  have hex0 : (ix.dense.extract 0 ix.alive).size = ix.alive := by simp [Array.size_extract]; omega
  have hTd : t.dense = ix.dense.extract 0 ix.alive ++ Rc := by rw [Td]; show s.dense.extract 0 ix.alive ++ Rc = _; rw [Ld]
  have hTa : t.alive = ix.alive := by rw [Ta]; exact La
  have hFsz : t.dense.size = ix.alive + Rc.size := by rw [hTd, Array.size_append, hex0]
  have hFd : ∀ i, i < ix.alive + Rc.size →
      t.denseAt i = if i < ix.alive then ix.denseAt i else Rc.getD (i - ix.alive) 0 := by
    intro i hi
    simp only [denseAt, hTd, Array.getD_eq_getD_getElem?, Array.getElem?_append, hex0, Array.getElem?_extract]
    split
    · next hi' =>
      rw [ite_eq_left (show i < min ix.alive ix.dense.size - 0 by omega)]
      simp [show i < ix.dense.size by omega]
    · rfl
  have hsrec : ∀ a, ((∃ j, ix.alive ≤ j ∧ j < ix.dense.size ∧ lo32 (ix.denseAt j) = lo32 a) →
      (s.recOf a).dense = 0) ∧ ((∀ j, ix.alive ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ lo32 a) →
      (s.recOf a).dense = (ix.recOf a).dense) := fun a => (Lrec a).2
  have htrec : ∀ a, (∀ j, j < Rc.size → lo32 (Rc.getD j 0) = lo32 a → (t.recOf a).dense = ix.alive + j) ∧
      ((∀ j, j < Rc.size → lo32 (Rc.getD j 0) ≠ lo32 a) → (t.recOf a).dense = (s.recOf a).dense) :=
    fun a => (Trec a).2
  have hR2 : ∀ k, (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default =
      if h = k then { ix1.ranges.getD k default with recycled := #[] } else ix1.ranges.getD k default := by
    intro k
    rw [getD_modify, Tr]
    dsimp only
    rw [Lr, modRange_ranges, Array.size_modify]
    by_cases hk : h = k
    · subst hk; simp [hh]
    · simp [hk]
  -- the ranges' min and max never change
  have hmm : ∀ k, ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).min =
      (ix.ranges.getD k default).min ∧
      ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).max =
      (ix.ranges.getD k default).max := by
    intro k; rw [hR2, hR1]; split <;> split <;> simp
  have hcont : ∀ k id, rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default) id =
      rangeContains (ix.ranges.getD k default) id := by
    intro k id; simp only [rangeContains, (hmm k).1, (hmm k).2]
  have hsize : (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size = ix.ranges.size := by
    rw [Array.size_modify, Tr]; dsimp only; rw [Lr, modRange_ranges, Array.size_modify]
  -- an id of Rc and an id of another range differ
  have hRcne : ∀ k, k < ix.ranges.size → k ≠ h → ∀ y, rangeContains (ix.ranges.getD k default) (lo32 y) = true →
      ∀ j, j < Rc.size → lo32 (Rc.getD j 0) ≠ lo32 y := by
    intro k hk hkh y hy j hj heq
    have := (hRcin j hj).1
    rw [heq] at this
    exact hr.disjoint k h hk hh hkh _ hy this
  -- the final ranges, field by field
  have hGk : ∀ k, ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).cur =
        (if p = k then ix.maxId else (ix.ranges.getD k default).cur) ∧
      ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).recycled =
        (if h = k then #[] else if p = k then saved else (ix.ranges.getD k default).recycled) := by
    intro k; rw [hR2, hR1]
    by_cases hk : h = k <;> by_cases hpk : p = k <;> simp [hk, hpk]
  -- records of the final state
  have hrecA : ∀ i, 1 ≤ i → i < ix.alive → (t.recOf (ix.denseAt i)).dense = i := by
    intro i hi1 hi2
    rw [(htrec _).2 (fun j hj heq => (hRcin j hj).2.2 i hi1 hi2 heq.symm)]
    rw [(hsrec _).2 (fun j hj1 hj2 heq => by have := hc.inj (Nat.le_trans ha1 hj1) hj2 hi1 (by omega) heq; omega)]
    exact hc.dense_rec i hi1 (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 1 ≤ t.alive; rw [hTa]; exact ha1
  · show t.alive ≤ t.dense.size; rw [hTa, hFsz]; omega
  · intro i hi1 hi2
    change (t.recOf (t.denseAt i)).dense = i
    change i < t.dense.size at hi2; rw [hFsz] at hi2
    rw [hFd i hi2]
    split
    · next hiA => exact hrecA i hi1 hiA
    · next hiA =>
      rw [(htrec _).1 (i - ix.alive) (by omega) rfl]; omega
  · intro i hi1 hi2
    change t.hasPage (t.denseAt i) = true
    change i < t.dense.size at hi2; rw [hFsz] at hi2
    rw [hFd i hi2]
    split
    · next hiA =>
      apply Tpg1
      show s.hasPage (ix.denseAt i) = true
      have : s.hasPage = ix.hasPage := by funext b; simp [hasPage, Lp]
      rw [this]; exact hc.dense_page i hi1 (by omega)
    · exact Tpg2 _ (by omega)
  · intro a ha
    change (t.recOf a).dense < t.dense.size ∧ lo32 (t.denseAt (t.recOf a).dense) = lo32 a
    change (t.recOf a).dense ≠ 0 at ha
    rw [hFsz]
    by_cases hm : ∃ j, j < Rc.size ∧ lo32 (Rc.getD j 0) = lo32 a
    · obtain ⟨j, hj, hja⟩ := hm
      rw [(htrec a).1 j hj hja]
      refine ⟨by omega, ?_⟩
      rw [hFd _ (by omega), ite_eq_right (by omega)]; simpa using hja
    · have hne : ∀ j, j < Rc.size → lo32 (Rc.getD j 0) ≠ lo32 a := fun j hj e => hm ⟨j, hj, e⟩
      rw [(htrec a).2 hne] at ha ⊢
      by_cases hd : ∃ j, ix.alive ≤ j ∧ j < ix.dense.size ∧ lo32 (ix.denseAt j) = lo32 a
      · exact absurd ((hsrec a).1 hd) ha
      · have hnd' : ∀ j, ix.alive ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ lo32 a :=
          fun j a' b' c' => hd ⟨j, a', b', c'⟩
        rw [(hsrec a).2 hnd'] at ha ⊢
        obtain ⟨hk, hkl⟩ := hc.rec_dense a ha
        have hkA : (ix.recOf a).dense < ix.alive := by
          apply Nat.lt_of_not_le; intro hle; exact hnd' _ hle hk hkl
        refine ⟨by omega, ?_⟩
        rw [hFd _ (by omega), ite_eq_left hkA]; exact hkl
  · intro a; exact (Trec a).1
  · intro h'; cases h'
  · intro h' hh'; cases hh'; change h < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size; rw [hsize]; exact hh
  · intro h' hh' i hi1 hi2
    cases hh'
    change rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD h default) (lo32 (t.denseAt i)) = true
    change t.alive ≤ i at hi1; change i < t.dense.size at hi2
    rw [hTa] at hi1; rw [hFsz] at hi2
    rw [hcont, hFd i hi2, ite_eq_right (by omega)]
    exact (hRcin _ (by omega)).1
  · intro h' hh'
    cases hh'
    change ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD h default).min.toNat ≤ ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD h default).cur.toNat + 1
    rw [(hmm h).1, (hGk h).1]
    by_cases hph : p = h
    · rw [ite_eq_left hph]; subst hph; exact hr.act_min p hact
    · rw [ite_eq_right hph]; exact hr.rng_min h hh
  · intro h' hh'; cases hh'
    change ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD h default).recycled = #[]
    rw [(hGk h).2]; simp
  · intro k hk y hy
    change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
    rw [hsize] at hk
    change y ∈ ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).recycled.toList at hy
    rw [(hGk k).2] at hy
    change rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default) (lo32 y) = true ∧ (t.recOf y).dense = 0
    rw [hcont]
    by_cases hkh : h = k
    · simp [hkh] at hy
    · rw [ite_eq_right hkh] at hy
      have hkh' : k ≠ h := fun e => hkh e.symm
      by_cases hpk : p = k
      · rw [ite_eq_left hpk] at hy
        subst hpk
        obtain ⟨j, hj, rfl⟩ := mem_toList_getD.mp hy
        rw [hsz] at hj
        rw [extract_getD' _ _ _ hj]
        change rangeContains (ix.ranges.getD p default) (lo32 (ix.denseAt (ix.alive + j))) = true ∧
          (t.recOf (ix.denseAt (ix.alive + j))).dense = 0
        have hin := hr.act_dead p hact (ix.alive + j) (by omega) (by omega)
        refine ⟨hin, ?_⟩
        rw [(htrec _).2 (hRcne p hk hkh' _ hin), (hsrec _).1 ⟨ix.alive + j, by omega, by omega, rfl⟩]
      · rw [ite_eq_right hpk] at hy
        have hin := (hr.rec_in k hk y hy).1
        refine ⟨hin, ?_⟩
        rw [(htrec _).2 (hRcne k hk hkh' y hin)]
        by_cases hd : ∃ j, ix.alive ≤ j ∧ j < ix.dense.size ∧ lo32 (ix.denseAt j) = lo32 y
        · exact (hsrec y).1 hd
        · rw [(hsrec y).2 (fun j a' b' c' => hd ⟨j, a', b', c'⟩)]; exact (hr.rec_in k hk y hy).2
  · intro k hk
    change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
    rw [hsize] at hk
    change (((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).recycled.toList.map lo32).Nodup
    rw [(hGk k).2]
    by_cases hkh : h = k
    · rw [ite_eq_left hkh]; simp
    · rw [ite_eq_right hkh]
      by_cases hpk : p = k
      · rw [ite_eq_left hpk]; exact saved_nodup ix hc
      · rw [ite_eq_right hpk]; exact hr.rec_nodup k hk
  · intro k hk
    change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
    rw [hsize] at hk
    change ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).min.toNat ≤
      ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default).cur.toNat + 1
    rw [(hmm k).1, (hGk k).1]
    by_cases hpk : p = k
    · rw [ite_eq_left hpk]; subst hpk; exact hr.act_min p hact
    · rw [ite_eq_right hpk]; exact hr.rng_min k hk
  · intro k l hk hl hkl id h1 h2
    change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
    change l < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hl
    rw [hsize] at hk hl
    change rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD k default) id = true at h1
    change rangeContains ((t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).getD l default) id = true at h2
    rw [hcont] at h1 h2
    exact hr.disjoint k l hk hl hkl id h1 h2
  · intro k hk
    change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size at hk
    rw [hsize] at hk
    change k ∈ t.sorted.toList
    rw [Tso]; show k ∈ s.sorted.toList; rw [Lso]; exact hr.sorted_all k hk
  · intro k hk
    change k ∈ t.sorted.toList at hk
    rw [Tso] at hk; change k ∈ s.sorted.toList at hk; rw [Lso] at hk
    change k < (t.ranges.modify h (fun r => { min := r.min, max := r.max, cur := r.cur })).size
    rw [hsize]; exact hr.sorted_lt k hk

/-! ### Adding a range (entity_ranges.c 175-200) -/

theorem getD_push (a : Array ERange) (x : ERange) (k : Nat) :
    (a.push x).getD k default = if k < a.size then a.getD k default else if k = a.size then x else default := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h1 : k < a.size
  · simp [h1, show k ≠ a.size by omega]
  · by_cases h2 : k = a.size
    · simp [h2]
    · simp [h1, h2]

/-- A `for` loop over a list in `Except` with no state that never stops early:
    when it succeeds, every element passed its body. -/
theorem forIn_unit_ok {α ε : Type} (l : List α) (F : α → PUnit → Except ε (ForInStep PUnit))
    (hnd : ∀ a b, F a PUnit.unit ≠ .ok (.done b)) {v : PUnit} (h : forIn l PUnit.unit F = .ok v) :
    ∀ a ∈ l, ∃ b, F a PUnit.unit = .ok (.yield b) := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    intro a ha
    rw [List.forIn_cons] at h
    cases hF : F x PUnit.unit with
    | error e => rw [hF] at h; cases h
    | ok st =>
      cases st with
      | done b => exact absurd hF (hnd x b)
      | yield b =>
        rw [hF] at h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨b, hF⟩
        · cases b; exact ih h a ha

/-- The overlap check of `rangeAdd` makes the new range disjoint from `r`. -/
theorem disjoint_of_check (r : ERange) (min max : UInt64)
    (hchk : (!rangeContains r min && (decide (r.min < min) || (max != 0 && decide (r.min > max)))) = true)
    (id : UInt64) (h1 : rangeContains r id = true) (h2 : rangeContains { min, max, cur := min - 1 } id = true) :
    False := by
  simp only [rangeContains, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.and_eq_false_imp, decide_eq_false_iff_not, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at hchk h1 h2
  have toN : ∀ a b : UInt64, a ≤ b ↔ a.toNat ≤ b.toNat := fun a b => UInt64.le_iff_toNat_le
  have toL : ∀ a b : UInt64, a < b ↔ a.toNat < b.toNat := fun a b => UInt64.lt_iff_toNat_lt
  have toZ : ∀ a : UInt64, a = 0 ↔ a.toNat = 0 := fun a => ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.mp (by simpa using h)⟩
  simp only [toN, toL, toZ, GE.ge, GT.gt] at hchk h1 h2
  omega

/-- Adding a range keeps the invariant: the new range is disjoint from every
    range (the overlap check runs over `sorted`, which holds every range). -/
theorem rangeAdd_rinv (ix : EIndex) (hr : RInv ix) (min max : UInt64) (hmin : 1 ≤ min.toNat)
    {ix' : EIndex} {k : Nat} (h : ix.rangeAdd min max = .ok (ix', k)) :
    RInv ix' ∧ k = ix.ranges.size ∧ ix'.ranges.size = ix.ranges.size + 1 ∧
      (∀ j, j < ix.ranges.size → ix'.ranges.getD j default = ix.ranges.getD j default) ∧
      ix'.ranges.getD k default = { min, max, cur := min - 1 } ∧
      ix'.maxId = ix.maxId ∧ ix'.active = ix.active := by
  unfold rangeAdd at h
  obtain ⟨u, hu, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [← Array.forIn_toList] at hu
  have hchk := forIn_unit_ok _ _ (by
      intro a b hF
      dsimp only at hF
      split at hF
      · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
      · simp [pure, Except.pure] at hF) hu
  -- every existing range passed the check
  have hdis : ∀ j, j < ix.ranges.size → ∀ id, rangeContains (ix.ranges.getD j default) id = true →
      rangeContains { min, max, cur := min - 1 } id = true → False := by
    intro j hj id h1 h2
    obtain ⟨b, hb⟩ := hchk j (hr.sorted_all j hj)
    dsimp only at hb
    apply disjoint_of_check _ min max _ id h1 h2
    generalize hX : (!rangeContains (ix.ranges.getD j default) min &&
      (decide ((ix.ranges.getD j default).min < min) || max != 0 && decide ((ix.ranges.getD j default).min > max))) = X at hb ⊢
    cases X
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hb
    · rfl
  have hc := hr.core
  have hgd : ∀ j, (ix.ranges.push { min, max, cur := min - 1 }).getD j default =
      if j < ix.ranges.size then ix.ranges.getD j default else if j = ix.ranges.size then { min, max, cur := min - 1 }
      else default := fun j => getD_push _ _ _
  refine ⟨?_, rfl, by simp, fun j hj => by rw [hgd, ite_eq_left hj], by rw [hgd]; simp, rfl, rfl⟩
  refine ⟨⟨hc.alive_pos, hc.alive_le, hc.dense_rec, hc.dense_page, hc.rec_dense⟩, hr.tab,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn j hj
    change j < (ix.ranges.push _).size at hj; rw [Array.size_push] at hj
    change ((ix.ranges.push _).getD j default).recycled = #[]
    rw [hgd]
    by_cases hj' : j < ix.ranges.size
    · rw [ite_eq_left hj']; exact hr.no_act hn j hj'
    · rw [ite_eq_right hj', ite_eq_left (by omega)]
  · intro a ha; change a < (ix.ranges.push _).size; rw [Array.size_push]; have := hr.act_lt a ha; omega
  · intro a ha i h1 h2
    change rangeContains ((ix.ranges.push _).getD a default) _ = true
    rw [hgd, ite_eq_left (hr.act_lt a ha)]; exact hr.act_dead a ha i h1 h2
  · intro a ha
    change ((ix.ranges.push _).getD a default).min.toNat ≤ _
    rw [hgd, ite_eq_left (hr.act_lt a ha)]; exact hr.act_min a ha
  · intro a ha
    change ((ix.ranges.push _).getD a default).recycled = #[]
    rw [hgd, ite_eq_left (hr.act_lt a ha)]; exact hr.act_empty a ha
  · intro j hj y hy
    change j < (ix.ranges.push _).size at hj; rw [Array.size_push] at hj
    change y ∈ ((ix.ranges.push _).getD j default).recycled.toList at hy
    change rangeContains ((ix.ranges.push _).getD j default) (lo32 y) = true ∧ (ix.recOf y).dense = 0
    rw [hgd] at hy ⊢
    by_cases hj' : j < ix.ranges.size
    · rw [ite_eq_left hj'] at hy ⊢; exact hr.rec_in j hj' y hy
    · rw [ite_eq_right hj', ite_eq_left (by omega)] at hy; simp at hy
  · intro j hj
    change j < (ix.ranges.push _).size at hj; rw [Array.size_push] at hj
    change (((ix.ranges.push _).getD j default).recycled.toList.map lo32).Nodup
    rw [hgd]
    by_cases hj' : j < ix.ranges.size
    · rw [ite_eq_left hj']; exact hr.rec_nodup j hj'
    · rw [ite_eq_right hj', ite_eq_left (by omega)]; simp
  · intro j hj
    change j < (ix.ranges.push _).size at hj; rw [Array.size_push] at hj
    change ((ix.ranges.push _).getD j default).min.toNat ≤ ((ix.ranges.push _).getD j default).cur.toNat + 1
    rw [hgd]
    by_cases hj' : j < ix.ranges.size
    · rw [ite_eq_left hj']; exact hr.rng_min j hj'
    · rw [ite_eq_right hj', ite_eq_left (by omega)]
      show min.toNat ≤ (min - 1).toNat + 1
      rw [UInt64.toNat_sub_of_le min 1 (UInt64.le_iff_toNat_le.mpr (by simpa using hmin))]
      simp; omega
  · intro a b ha hb hab id h1 h2
    change a < (ix.ranges.push _).size at ha; change b < (ix.ranges.push _).size at hb
    rw [Array.size_push] at ha hb
    change rangeContains ((ix.ranges.push _).getD a default) id = true at h1
    change rangeContains ((ix.ranges.push _).getD b default) id = true at h2
    rw [hgd] at h1 h2
    by_cases ha' : a < ix.ranges.size <;> by_cases hb' : b < ix.ranges.size
    · rw [ite_eq_left ha'] at h1; rw [ite_eq_left hb'] at h2; exact hr.disjoint a b ha' hb' hab id h1 h2
    · rw [ite_eq_left ha'] at h1; rw [ite_eq_right hb', ite_eq_left (by omega)] at h2; exact hdis a ha' id h1 h2
    · rw [ite_eq_right ha', ite_eq_left (by omega)] at h1; rw [ite_eq_left hb'] at h2; exact hdis b hb' id h2 h1
    · exact hab (by omega)
  · intro j hj
    change j < (ix.ranges.push _).size at hj; rw [Array.size_push] at hj
    change j ∈ (Array.filter _ ix.sorted ++ #[ix.ranges.size] ++ Array.filter _ ix.sorted).toList
    simp only [Array.toList_append, List.mem_append, Array.mem_toList_iff, Array.mem_filter]
    by_cases hj' : j < ix.ranges.size
    · have hm := Array.mem_toList_iff.mp (hr.sorted_all j hj')
      by_cases hle : ((ix.ranges.push { min, max, cur := min - 1 }).getD j default).min ≤ min
      · exact Or.inl (Or.inl ⟨hm, by simpa using hle⟩)
      · exact Or.inr ⟨hm, by simpa using UInt64.not_le.mp hle⟩
    · exact Or.inl (Or.inr (by simp; omega))
  · intro j hj
    change j ∈ (Array.filter _ ix.sorted ++ #[ix.ranges.size] ++ Array.filter _ ix.sorted).toList at hj
    change j < (ix.ranges.push _).size; rw [Array.size_push]
    simp only [Array.toList_append, List.mem_append, Array.mem_toList_iff, Array.mem_filter] at hj
    rcases hj with (⟨hm, _⟩ | hm) | ⟨hm, _⟩
    · have := hr.sorted_lt j (Array.mem_toList_iff.mpr hm); omega
    · simp at hm; omega
    · have := hr.sorted_lt j (Array.mem_toList_iff.mpr hm); omega

/-- Moving a range's cursor to `x` keeps the invariant when `min ≤ x + 1`. -/
theorem modRange_cur_rinv (ix : EIndex) (hr : RInv ix) (k : Nat) (x : UInt64)
    (hx : (ix.ranges.getD k default).min.toNat ≤ x.toNat + 1) :
    RInv (ix.modRange k (fun r => { min := r.min, max := r.max, cur := x, recycled := r.recycled })) := by
  have hg : ∀ j, ((ix.modRange k (fun r => { min := r.min, max := r.max, cur := x, recycled := r.recycled })).ranges.getD j default) =
      if k = j ∧ j < ix.ranges.size then { ix.ranges.getD j default with cur := x } else ix.ranges.getD j default := by
    intro j; rw [modRange_ranges, getD_modify]
  have hmm : ∀ j, ((ix.modRange k (fun r => { min := r.min, max := r.max, cur := x, recycled := r.recycled })).ranges.getD j default).min =
      (ix.ranges.getD j default).min ∧
      ((ix.modRange k (fun r => { min := r.min, max := r.max, cur := x, recycled := r.recycled })).ranges.getD j default).max =
      (ix.ranges.getD j default).max ∧
      ((ix.modRange k (fun r => { min := r.min, max := r.max, cur := x, recycled := r.recycled })).ranges.getD j default).recycled =
      (ix.ranges.getD j default).recycled := by
    intro j; rw [hg]; split <;> simp
  have hcont : ∀ j id, rangeContains ((ix.modRange k (fun r => { min := r.min, max := r.max, cur := x, recycled := r.recycled })).ranges.getD j default) id =
      rangeContains (ix.ranges.getD j default) id := by
    intro j id; simp only [rangeContains, (hmm j).1, (hmm j).2.1]
  have hsz : (ix.modRange k (fun r => { min := r.min, max := r.max, cur := x, recycled := r.recycled })).ranges.size = ix.ranges.size := by
    rw [modRange_ranges, Array.size_modify]
  refine ⟨hr.core.modRange _ _, hr.tab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn j hj; rw [hsz] at hj; rw [(hmm j).2.2]; exact hr.no_act hn j hj
  · intro a ha; rw [hsz]; exact hr.act_lt a ha
  · intro a ha i h1 h2; rw [hcont]; exact hr.act_dead a ha i h1 h2
  · intro a ha; rw [(hmm a).1]; exact hr.act_min a ha
  · intro a ha; rw [(hmm a).2.2]; exact hr.act_empty a ha
  · intro j hj y hy; rw [hsz] at hj; rw [(hmm j).2.2] at hy; rw [hcont]; exact hr.rec_in j hj y hy
  · intro j hj; rw [hsz] at hj; rw [(hmm j).2.2]; exact hr.rec_nodup j hj
  · intro j hj; rw [hsz] at hj; rw [hg]
    by_cases hkj : k = j ∧ j < ix.ranges.size
    · rw [ite_eq_left hkj]; obtain ⟨rfl, _⟩ := hkj; exact hx
    · rw [ite_eq_right hkj]; exact hr.rng_min j hj
  · intro a b ha hb hab id h1 h2; rw [hsz] at ha hb; rw [hcont] at h1 h2; exact hr.disjoint a b ha hb hab id h1 h2
  · intro j hj; rw [hsz] at hj; exact hr.sorted_all j hj
  · intro j hj; rw [hsz]; exact hr.sorted_lt j hj

/-- `setRange` changes no range's bounds and adds none. -/
theorem setRange_ranges (ix : EIndex) (h : Nat) {ix' : EIndex} (hs : ix.setRange h = .ok ix') :
    ix'.ranges.size = ix.ranges.size ∧ ∀ k, (ix'.ranges.getD k default).min = (ix.ranges.getD k default).min := by
  unfold setRange at hs
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at hs
  by_cases hv : (ix.findRange (ix.ranges.getD h default).min != some h) = true
  · rw [ite_eq_left hv] at hs
    exact absurd hs (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw])
  rw [ite_eq_right hv] at hs
  -- both branches: the loops keep the ranges, then two modifies of cur and recycled
  have loop1 : ∀ (ix1 : EIndex) (s : EIndex), forIn (List.range' ix.alive [ix.alive:ix.dense.size].size) ix1
      (fun i (__s : EIndex) => do
        discard (__s.getAny (__s.denseAt i))
        pure (ForInStep.yield (__s.modRec (__s.denseAt i) fun r => { table := r.table, row := r.row, flags := r.flags })))
      = .ok s → s.ranges = ix1.ranges := by
    intro ix1 s hs1
    have := forIn_range'_except_inv _ (fun _ b => b.ranges = ix1.ranges) (ix.alive + [ix.alive:ix.dense.size].size)
      (by
        intro k b b' hF
        cases hg : b.getAny (b.denseAt k) with
        | error e => simp [hg, discard, Functor.mapConst, Except.map, bind, Except.bind] at hF
        | ok v => simp [hg, discard, Functor.mapConst, Except.map, bind, Except.bind, pure, Except.pure] at hF)
      (by
        intro k b b' _ hP hF
        cases hg : b.getAny (b.denseAt k) with
        | error e => simp [hg, discard, Functor.mapConst, Except.map, bind, Except.bind] at hF
        | ok v =>
          simp [hg, discard, Functor.mapConst, Except.map, bind, Except.bind, pure, Except.pure] at hF
          rw [← hF]; exact hP) _ _ ix1 s (Nat.le_refl _) rfl hs1
    exact this
  cases hact : ix.active with
  | none =>
    simp only [hact] at hs
    obtain ⟨s, hs1, hs⟩ := except_bind_ok hs
    obtain ⟨t, ht2, hs⟩ := except_bind_ok hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    subst hs
    have Ls := loop1 ix s hs1
    have Lt : t.ranges = s.ranges := by
      have := forIn_range'_except_inv _ (fun _ b => b.ranges = s.ranges) (0 + [:(s.ranges.getD h default).recycled.size].size)
        ?_ ?_ _ _ _ t (Nat.le_refl _) rfl ht2
      · exact this
      · intro k b b' hF; split at hF
        · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
        · simp [pure, Except.pure] at hF
      · intro k b b' _ hP hF; split at hF
        · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
        · simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hF; rw [← hF]; exact hP
    refine ⟨?_, fun k => ?_⟩
    · show (t.ranges.modify h _).size = _; rw [Array.size_modify, Lt, Ls]
    · show ((t.ranges.modify h _).getD k default).min = _; rw [getD_modify, Lt, Ls]; split <;> rfl
  | some p =>
    simp only [hact] at hs
    obtain ⟨s, hs1, hs⟩ := except_bind_ok hs
    obtain ⟨t, ht2, hs⟩ := except_bind_ok hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    subst hs
    have Ls := loop1 _ s hs1
    have Lt : t.ranges = s.ranges := by
      have := forIn_range'_except_inv _ (fun _ b => b.ranges = s.ranges) (0 + [:(s.ranges.getD h default).recycled.size].size)
        ?_ ?_ _ _ _ t (Nat.le_refl _) rfl ht2
      · exact this
      · intro k b b' hF; split at hF
        · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
        · simp [pure, Except.pure] at hF
      · intro k b b' _ hP hF; split at hF
        · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hF
        · simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hF; rw [← hF]; exact hP
    refine ⟨?_, fun k => ?_⟩
    · show (t.ranges.modify h _).size = _; rw [Array.size_modify, Lt, Ls, modRange_ranges, Array.size_modify]
    · show ((t.ranges.modify h _).getD k default).min = _
      rw [getD_modify, Lt, Ls, modRange_ranges, getD_modify]; split <;> split <;> rfl

end Flecs.EIndex


namespace Flecs.EIndex

/-! ### Creating a range (entity_ranges.c 139-212) -/

theorem add_ok (S : EIndex) (hS : RInv S) (min max : UInt64) (hmin : 1 ≤ min.toNat) {v : EIndex × Nat}
    (hv : S.rangeAdd min max = .ok v) :
    RInv v.1 ∧ v.2 < v.1.ranges.size ∧ (v.1.ranges.getD v.2 default).min = min := by
  obtain ⟨h1, h2, h3, _, h5, _, _⟩ := rangeAdd_rinv S hS min max hmin (ix' := v.1) (k := v.2) hv
  refine ⟨h1, by omega, by rw [h5]⟩

theorem cur_set_ok (S : EIndex) (hS : RInv S) (k : Nat) (hk : k < S.ranges.size)
    (hmin1 : (S.ranges.getD k default).min.toNat ≤ 1) (X : UInt64) {y : EIndex}
    (hy : (S.modRange k (fun r => { min := r.min, max := r.max, cur := X, recycled := r.recycled })).setRange k = .ok y) :
    RInv y ∧ k < y.ranges.size ∧ (y.ranges.getD k default).min = (S.ranges.getD k default).min := by
  have hM := modRange_cur_rinv S hS k X (by omega)
  have hMs : (S.modRange k (fun r => { min := r.min, max := r.max, cur := X, recycled := r.recycled })).ranges.size =
      S.ranges.size := by rw [modRange_ranges, Array.size_modify]
  have hMm : ((S.modRange k (fun r => { min := r.min, max := r.max, cur := X, recycled := r.recycled })).ranges.getD
      k default).min = (S.ranges.getD k default).min := by
    rw [modRange_ranges, getD_modify]; split <;> rfl
  obtain ⟨hsz, hmn⟩ := setRange_ranges _ k hy
  exact ⟨setRange_rinv _ hM k (by rw [hMs]; exact hk) hy, by rw [hsz, hMs]; exact hk, by rw [hmn, hMm]⟩

/-- **Creating a range keeps the invariant**, including the first range's
    default `[1, min - 1]` range (entity_ranges.c 164-173). -/
theorem rangeNew_rinv (ix : EIndex) (hr : RInv ix) (min max : UInt64) {ix' : EIndex} {k : Nat}
    (h : ix.rangeNew min max = .ok (ix', k)) : RInv ix' := by
  unfold rangeNew at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  next hm0 =>
  have hmin : 1 ≤ min.toNat := by
    have : min ≠ 0 := by simpa using hm0
    have : min.toNat ≠ 0 := fun e => this (UInt64.toNat_inj.mp (by simpa using e))
    omega
  have h1 : 1 ≤ (1 : UInt64).toNat := by decide
  -- every leaf: rangeAdd min max from a good state, maybe followed by activating it
  have leaf : ∀ (S : EIndex), RInv S → ∀ (v : EIndex × Nat), S.rangeAdd min max = .ok v →
      (min = 1 → ∀ y, (v.1.modRange v.2 (fun r => { min := r.min, max := r.max, cur := v.1.maxId, recycled := r.recycled })).setRange v.2 = .ok y → RInv y) ∧
      RInv v.1 := by
    intro S hS v hv
    obtain ⟨hv1, hv2, hv3⟩ := add_ok S hS min max hmin hv
    refine ⟨fun hm1 y hy => (cur_set_ok v.1 hv1 v.2 hv2 (by rw [hv3, hm1]; decide) _ hy).1, hv1⟩
  -- the default range chain
  have chain : ∀ (v : EIndex × Nat), ix.rangeAdd 1 (min - 1) = .ok v → ∀ y,
      (v.1.modRange v.2 (fun r => { min := r.min, max := r.max, cur := v.1.maxId, recycled := r.recycled })).setRange v.2 = .ok y →
      ∀ z, (y.modRange v.2 (fun r => { min := r.min, max := r.max, cur := ix.maxId, recycled := r.recycled })).setRange v.2 = .ok z →
      RInv z := by
    intro v hv y hy z hz
    obtain ⟨hv1, hv2, hv3⟩ := add_ok ix hr 1 (min - 1) h1 hv
    obtain ⟨hy1, hy2, hy3⟩ := cur_set_ok v.1 hv1 v.2 hv2 (by rw [hv3]; decide) _ hy
    exact (cur_set_ok y hy1 v.2 hy2 (by rw [hy3, hv3]; decide) _ hz).1
  repeat' (split at h <;> try (cases h; done))
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
  all_goals first
    | exact (leaf ix hr _ (by assumption)).2
    | exact (leaf _ (chain _ (by assumption) _ (by assumption) _ (by assumption)) _ (by assumption)).2
    | exact (leaf ix hr _ (by assumption)).1
        (by have h' : (ix.sorted.size == 0 && min == 1) = true := by assumption
            simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact h'.2) _ (by assumption)
    | exact (leaf _ (chain _ (by assumption) _ (by assumption) _ (by assumption)) _ (by assumption)).1
        (by have h' : (ix.sorted.size == 0 && min == 1) = true := by assumption
            simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact h'.2) _ (by assumption)

end Flecs.EIndex

namespace Flecs.EIndex

/-! ### Programs with ranges -/

/-- The entity index operations with entity ranges. -/
inductive ROp where
  /-- `flecs_entities_ensure` -/
  | ensure (e : UInt64)
  /-- `ecs_make_alive`: `flecs_entities_make_alive`, then `flecs_entities_ensure` -/
  | makeAlive (e : UInt64)
  /-- `ecs_delete`: `flecs_entities_remove` -/
  | remove (e : UInt64)
  /-- `ecs_new`: `flecs_entities_new_id` -/
  | newId
  /-- `ecs_entity_range_new` (entity_ranges.c 139-212) -/
  | rangeNew (min max : UInt64)
  /-- `ecs_entity_range_set` (entity_ranges.c 89-137) -/
  | rangeSet (h : Nat)

/-- The guards: `make_alive` and `ensure` as in `RAdmitsEnsure` (with F8's
    case excluded), and `ecs_entity_range_set` only with a range that
    `ecs_entity_range_new` returned. -/
def RAdmits (ix : EIndex) : ROp → Prop
  | .ensure e | .makeAlive e => RAdmitsEnsure ix e
  | .rangeSet h => h < ix.ranges.size
  | _ => True

def rrun (ix : EIndex) : ROp → Except Fail EIndex
  | .ensure e => ix.ensure e
  | .makeAlive e => (ix.makeAlive e).ensure e
  | .remove e => ix.remove e
  | .newId => (·.1) <$> ix.newId
  | .rangeNew mn mx => (·.1) <$> ix.rangeNew mn mx
  | .rangeSet h => ix.setRange h

open Classical in
noncomputable def rstep (ix : EIndex) (op : ROp) : EIndex :=
  if RAdmits ix op then
    match rrun ix op with
    | .ok ix' => ix'
    | .error _ => ix
  else ix

noncomputable def rrunAll (ix : EIndex) (prog : List ROp) : EIndex := prog.foldl rstep ix

theorem map_fst_ok {α : Type} {x : Except Fail (EIndex × α)} {y : EIndex} (h : (·.1) <$> x = .ok y) :
    ∃ a, x = .ok (y, a) := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok v => rw [hx] at h; cases h; exact ⟨v.2, rfl⟩

theorem rstep_rinv (ix : EIndex) (hr : RInv ix) (op : ROp) : RInv (rstep ix op) := by
  unfold rstep
  split
  · next hg =>
    split
    · next ix' h =>
      cases op with
      | ensure e => exact ensure_rinv ix hr e hg h
      | makeAlive e => exact makeAlive_rinv ix hr e hg h
      | remove x => exact remove_rinv ix hr x h
      | newId =>
        obtain ⟨e, he⟩ := map_fst_ok h
        exact newId_rinv ix hr he
      | rangeNew mn mx =>
        obtain ⟨k, hk⟩ := map_fst_ok h
        exact rangeNew_rinv ix hr mn mx hk
      | rangeSet h' => exact setRange_rinv ix hr h' hg h
    · exact hr
  · exact hr

theorem RInv.empty : RInv ({} : EIndex) where
  core := Inv.empty.core
  tab := fun a => by simp [recOf]
  no_act := fun _ k hk => by simp at hk
  act_lt := fun h hh => by cases hh
  act_dead := fun h hh => by cases hh
  act_min := fun h hh => by cases hh
  act_empty := fun h hh => by cases hh
  rec_in := fun k hk => by simp at hk
  rec_nodup := fun k hk => by simp at hk
  rng_min := fun k hk => by simp at hk
  disjoint := fun k l hk => by simp at hk
  sorted_all := fun k hk => by simp at hk
  sorted_lt := fun k hk => by simp at hk

/-- The range invariant holds in every state a program reaches from the empty index. -/
theorem rreachable (prog : List ROp) : RInv (rrunAll {} prog) := by
  suffices ∀ ix, RInv ix → RInv (rrunAll ix prog) from this _ RInv.empty
  induction prog with
  | nil => intro ix h; exact h
  | cons op rest ih => intro ix h; exact ih _ (rstep_rinv ix h op)

/-- **While a range is active, `ecs_new` issues ids in it**, after every
    program of entity and range operations from an empty world: recycled ids
    as well as new ones, so a range's recycled ids never leak into another
    (EntitiesComponents.md "Ranges"). -/
theorem ecs_new_in_active_range (prog : List ROp) (h : Nat) (hact : (rrunAll {} prog).active = some h)
    {ix' : EIndex} {e : UInt64} (hn : (rrunAll {} prog).newId = .ok (ix', e)) :
    rangeContains ((rrunAll {} prog).ranges.getD h default) (lo32 e) = true :=
  newId_in_range _ (rreachable prog) h hact hn

end Flecs.EIndex

