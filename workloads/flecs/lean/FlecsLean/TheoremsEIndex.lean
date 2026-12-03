/-
  The entity index, proved for every program (proof track, after round 9).

  No search and no bound: each theorem covers every input.  The model is
  EntityIndex.lean as written (storage/entity_index.c at v4.2.0), with no
  entity range active; entity_ranges.c (`setRange`, `rangeNew`,
  `newFromRange`) is not covered.  No `sorry`; the axioms used are printed by
  Axioms.lean.

  - `Inv`: the dense array and the records agree (every slot's id points
    back at its slot, every id with a slot is found there), every slot's page
    is allocated, and no slot's id is past `maxId`.
  - `step_inv`, `reachable_inv`: `ensure`, `make_alive`, `remove` and
    `new_id` keep `Inv`, so every state a program reaches from the empty
    index has it.
  - `run_no_internal_error`: under `Inv` and the world's guard, no operation
    reaches an assert (entity_index.c 73-77, 152-154, 168, 172, 174-175,
    182-183, 203, 212-213, 277-279): each succeeds, except `new_id` once ids
    run out at 2^32 (269-271).
  - `deleted_handle_stays_dead`: a deleted handle is not alive again unless
    its id is named by `ensure` or `make_alive`, or deleted 65,535 more times.
  - `generation_wraps`: that bound is exact (F13): 65,536 rounds of delete
    and `ecs_new` bring the first handle back.
-/
import FlecsLean.Theorems

namespace Flecs.EIndex

theorem lo32_lo32 (x : UInt64) : lo32 (lo32 x) = lo32 x := by
  unfold lo32; rw [UInt64.and_assoc, UInt64.and_self]

@[simp] theorem recOf_lo32 (ix : EIndex) (x : UInt64) : ix.recOf (lo32 x) = ix.recOf x := by
  simp [recOf, lo32_lo32]
@[simp] theorem hasPage_lo32 (ix : EIndex) (x : UInt64) : ix.hasPage (lo32 x) = ix.hasPage x := by
  simp [hasPage, lo32_lo32]

/-- The entity index invariant, with no entity range active. -/
structure Inv (ix : EIndex) : Prop where
  alive_pos : 1 ≤ ix.alive
  alive_le : ix.alive ≤ ix.dense.size
  dense_rec : ∀ i, 1 ≤ i → i < ix.dense.size → (ix.recOf (ix.denseAt i)).dense = i
  dense_page : ∀ i, 1 ≤ i → i < ix.dense.size → ix.hasPage (ix.denseAt i) = true
  rec_dense : ∀ id, (ix.recOf id).dense ≠ 0 →
    (ix.recOf id).dense < ix.dense.size ∧ lo32 (ix.denseAt (ix.recOf id).dense) = lo32 id
  dense_max : ∀ i, 1 ≤ i → i < ix.dense.size → lo32 (ix.denseAt i) ≤ ix.maxId
  max_le : ix.maxId ≤ 0xFFFFFFFF
  no_range : ix.active = none

/-- What `remove` leaves, written out. -/
def removeR (ix : EIndex) (x : UInt64) (d : Nat) : EIndex :=
  let eSwap := ix.denseAt (ix.alive - 1)
  { ix with
    dense := (ix.dense.set! d eSwap).set! (ix.alive - 1) (genInc x)
    recs := (ix.recs.insert (lo32 eSwap) { ix.recOf eSwap with dense := d }).insert (lo32 x)
      { dense := ix.alive - 1 }
    alive := ix.alive - 1 }

theorem tryGet_some {ix : EIndex} {x : UInt64} {r : Rec} (h : ix.tryGet x = some r) :
    r = ix.recOf x ∧ ix.hasPage x = true ∧ r.dense ≠ 0 ∧ r.dense < ix.alive ∧ ix.denseAt r.dense = x := by
  unfold tryGet tryGetAny at h
  by_cases hp : ix.hasPage x <;> simp [hp] at h
  by_cases hd : (ix.recOf x).dense = 0 <;> simp [hd] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  subst h3
  exact ⟨rfl, hp, hd, by omega, h2⟩

theorem remove_eq (ix : EIndex) (hinv : Inv ix) (x : UInt64) (r : Rec) (ht : ix.tryGet x = some r) :
    ix.remove x = .ok (removeR ix x r.dense) := by
  obtain ⟨hr, hpx, hd0, hdl, hdx⟩ := tryGet_some ht
  have hi1 : 1 ≤ ix.alive - 1 := by omega
  have hil : ix.alive - 1 < ix.dense.size := by have := hinv.alive_le; omega
  have hpg := hinv.dense_page _ hi1 hil
  have hrc := hinv.dense_rec _ hi1 hil
  simp only [denseAt, recOf, hasPage, Array.getD_eq_getD_getElem?] at hpg hrc
  rw [← Std.HashSet.mem_iff_contains] at hpg
  have hne : ¬ (ix.alive - 1 = 0) := by omega
  have hsub : ix.alive - 1 + 1 = ix.alive := by omega
  unfold remove
  simp only [ht]
  simp [hpg, hrc, hne, bind, Except.bind, pure, Except.pure, getAny, rangesOnDelete, activeRange, hinv.no_range,
    denseAt, recOf, hasPage, setRec, setDense, modRec, isAlive, tryGet, tryGetAny, removeR]
  by_cases hp : lo32 x >>> PAGE_BITS ∈ ix.pages <;> simp [hp] <;> omega

theorem recOf_congr (ix : EIndex) {a b : UInt64} (h : lo32 a = lo32 b) : ix.recOf a = ix.recOf b := by
  simp [recOf, h]

theorem hasPage_congr (ix : EIndex) {a b : UInt64} (h : lo32 a = lo32 b) : ix.hasPage a = ix.hasPage b := by
  simp [hasPage, h]

/-- Two dense slots holding the same 32-bit id are the same slot. -/
theorem Inv.inj {ix : EIndex} (hinv : Inv ix) {j k : Nat} (hj1 : 1 ≤ j) (hj : j < ix.dense.size)
    (hk1 : 1 ≤ k) (hk : k < ix.dense.size) (h : lo32 (ix.denseAt j) = lo32 (ix.denseAt k)) : j = k := by
  have a := hinv.dense_rec j hj1 hj
  have b := hinv.dense_rec k hk1 hk
  rw [recOf_congr ix h] at a
  omega

theorem removeR_size (ix : EIndex) (x : UInt64) (d : Nat) :
    (removeR ix x d).dense.size = ix.dense.size := by
  simp [removeR, Array.set!]

theorem removeR_denseAt (ix : EIndex) (x : UInt64) (d j : Nat) (hj : j < ix.dense.size)
    (hd : d < ix.dense.size) :
    (removeR ix x d).denseAt j =
      if j = ix.alive - 1 then genInc x else if j = d then ix.denseAt (ix.alive - 1) else ix.denseAt j := by
  simp only [removeR, denseAt, Array.getD_eq_getD_getElem?, Array.set!, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds]
  by_cases h1 : ix.alive - 1 = j <;> by_cases h2 : d = j
  · subst h1; simp_all
  · subst h1; simp_all
  · subst h2; have : ¬ (d = ix.alive - 1) := by omega
    simp [h1, this, hd]
  · have : ¬ (j = ix.alive - 1) := by omega
    have : ¬ (j = d) := by omega
    simp_all

theorem removeR_recOf (ix : EIndex) (x : UInt64) (d : Nat) (a : UInt64) :
    (removeR ix x d).recOf a =
      if lo32 x = lo32 a then { dense := ix.alive - 1 }
      else if lo32 (ix.denseAt (ix.alive - 1)) = lo32 a then { ix.recOf (ix.denseAt (ix.alive - 1)) with dense := d }
      else ix.recOf a := by
  simp only [removeR, recOf, Std.HashMap.getElem?_insert, beq_iff_eq]
  by_cases h1 : lo32 x = lo32 a <;> by_cases h2 : lo32 (ix.denseAt (ix.alive - 1)) = lo32 a <;> simp_all [denseAt]

theorem removeR_inv (ix : EIndex) (hinv : Inv ix) (x : UInt64) (r : Rec) (ht : ix.tryGet x = some r) :
    Inv (removeR ix x r.dense) := by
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
  · intro j hj1 hj
    rw [removeR_size] at hj
    rw [removeR_denseAt _ _ _ _ hj hds]
    have hm : (removeR ix x r.dense).maxId = ix.maxId := rfl
    rw [hm]
    split
    · rw [hxl, ← hdx]; exact hinv.dense_max _ hd1 hds
    · split
      · exact hinv.dense_max _ hi1 his
      · exact hinv.dense_max _ hj1 hj
  · exact hinv.max_le
  · exact hinv.no_range

/-- The swap at the end of `ensure` (entity_index.c 170-180): the entity's
    slot `d` trades places with the first not-alive slot. -/
def swapR (ix : EIndex) (e : UInt64) (d : Nat) : EIndex :=
  let a := ix.alive
  let eS := ix.denseAt a
  let ix := ix.modRec eS (fun r => { r with dense := d })
  let ix := ix.modRec (lo32 e) (fun r => { r with dense := a })
  let ix := ix.setDense d eS
  let ix := ix.setDense a e
  { ix with alive := a + 1 }

theorem ensure_dead_eq (ix : EIndex) (hinv : Inv ix) (e : UInt64)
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

/-- The state `ensure` builds for an id with no slot yet (entity_index.c
    157-163): the entity pushed at the end of the dense array. -/
def pushR (ix : EIndex) (e : UInt64) : EIndex :=
  let ix := ix.ensurePage (lo32 e)
  let ix := { ix with dense := ix.dense.push e }
  let ix := ix.modRec (lo32 e) (fun r => { r with dense := ix.dense.size - 1 })
  { ix with maxId := if lo32 e > ix.maxId then lo32 e else ix.maxId }

theorem ensure_alive_eq (ix : EIndex) (e : UInt64)
    (hd0 : (ix.recOf e).dense ≠ 0) (hda : (ix.recOf e).dense < ix.alive)
    (hde : ix.denseAt (ix.recOf e).dense = e) :
    ix.ensure e = .ok (ix.ensurePage (lo32 e)) := by
  simp only [denseAt, recOf, Array.getD_eq_getD_getElem?] at hd0 hda hde
  unfold ensure
  simp [hd0, hda, hde, lo32_lo32, pure, Except.pure,
    denseAt, recOf, ensurePage]

theorem ensure_new_eq (ix : EIndex) (hinv : Inv ix) (e : UInt64)
    (hd0 : (ix.recOf e).dense = 0) :
    ix.ensure e = .ok (swapR (pushR ix e) e ix.dense.size) := by
  have hal := hinv.alive_le
  have ha1 := hinv.alive_pos
  have hne : ix.dense ≠ #[] := by intro h; simp [h] at hal; omega
  have hns : ¬ ix.dense.size + 1 ≤ ix.alive := by omega
  have ha0 : ix.alive ≠ 0 := by omega
  by_cases hA : ix.alive = ix.dense.size
  · simp only [recOf] at hd0
    unfold ensure
    simp [hd0, hne, hA, lo32_lo32, bind, Except.bind, pure, Except.pure, getAny, rangesOnEnsure,
      activeRange, hinv.no_range, Array.set!,
      denseAt, recOf, hasPage, setRec, setDense, modRec, isAlive, tryGet, tryGetAny, swapR, pushR, ensurePage]
  · have has : ix.alive < ix.dense.size := by omega
    have hpg := hinv.dense_page _ ha1 has
    have hrc := hinv.dense_rec _ ha1 has
    have hx : lo32 e ≠ lo32 (ix.denseAt ix.alive) := by
      intro h; rw [recOf_congr ix h, hrc] at hd0; omega
    simp only [denseAt, recOf, hasPage, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem has,
      Option.getD_some] at hpg hrc hx hd0
    rw [← Std.HashSet.mem_iff_contains] at hpg
    unfold ensure
    simp [hd0, hne, hns, hA, hpg, hrc, hx, Ne.symm hx, has, ha0, Std.HashMap.getElem_insert, lo32_lo32, bind, Except.bind, pure, Except.pure,
      getAny, rangesOnEnsure, activeRange, hinv.no_range, Array.getElem?_setIfInBounds, Array.set!,
      Array.getElem?_push, denseAt, recOf, hasPage, setRec, setDense, modRec, isAlive, tryGet, tryGetAny,
      swapR, pushR, ensurePage, Std.HashMap.getElem?_insert, beq_iff_eq]
    split
    · rfl
    · omega

/-! ### Views of the states the operations build -/

theorem swapR_size (ix : EIndex) (e : UInt64) (d : Nat) : (swapR ix e d).dense.size = ix.dense.size := by
  simp [swapR, setDense, modRec, setRec, Array.set!]

theorem swapR_alive (ix : EIndex) (e : UInt64) (d : Nat) : (swapR ix e d).alive = ix.alive + 1 := rfl
theorem swapR_maxId (ix : EIndex) (e : UInt64) (d : Nat) : (swapR ix e d).maxId = ix.maxId := rfl
theorem swapR_hasPage (ix : EIndex) (e : UInt64) (d : Nat) : (swapR ix e d).hasPage = ix.hasPage := rfl
theorem swapR_active (ix : EIndex) (e : UInt64) (d : Nat) : (swapR ix e d).active = ix.active := rfl

theorem swapR_denseAt (ix : EIndex) (e : UInt64) (d j : Nat) (hj : j < ix.dense.size)
    (hd : d < ix.dense.size) :
    (swapR ix e d).denseAt j =
      if j = ix.alive then e else if j = d then ix.denseAt ix.alive else ix.denseAt j := by
  simp only [swapR, denseAt, setDense, modRec, setRec, Array.getD_eq_getD_getElem?, Array.set!,
    Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases h1 : ix.alive = j <;> by_cases h2 : d = j
  · subst h1; simp_all
  · subst h1; simp_all
  · subst h2; have : ¬ (d = ix.alive) := by omega
    simp [h1, this, hd]
  · have : ¬ (j = ix.alive) := by omega
    have : ¬ (j = d) := by omega
    simp_all

theorem swapR_recOf_dense (ix : EIndex) (e : UInt64) (d : Nat) (a : UInt64) :
    ((swapR ix e d).recOf a).dense =
      if lo32 e = lo32 a then ix.alive
      else if lo32 (ix.denseAt ix.alive) = lo32 a then d
      else (ix.recOf a).dense := by
  simp only [swapR, recOf, setDense, modRec, setRec, Std.HashMap.getElem?_insert, beq_iff_eq, lo32_lo32]
  by_cases h1 : lo32 e = lo32 a <;> by_cases h2 : lo32 (ix.denseAt ix.alive) = lo32 a <;>
    simp_all [denseAt]

theorem removeR_alive (ix : EIndex) (x : UInt64) (d : Nat) : (removeR ix x d).alive = ix.alive - 1 := rfl

/-! ### `ensurePage` and `pushR` keep the invariant -/

theorem ensurePage_size (ix : EIndex) (a : UInt64) : (ix.ensurePage a).dense.size = ix.dense.size := rfl
theorem ensurePage_alive (ix : EIndex) (a : UInt64) : (ix.ensurePage a).alive = ix.alive := rfl
theorem ensurePage_denseAt (ix : EIndex) (a : UInt64) : (ix.ensurePage a).denseAt = ix.denseAt := rfl
theorem ensurePage_recOf (ix : EIndex) (a : UInt64) : (ix.ensurePage a).recOf = ix.recOf := rfl
theorem ensurePage_maxId (ix : EIndex) (a : UInt64) : (ix.ensurePage a).maxId = ix.maxId := rfl

theorem ensurePage_hasPage (ix : EIndex) (a b : UInt64) (h : ix.hasPage b = true) :
    (ix.ensurePage a).hasPage b = true := by
  simp only [hasPage, ensurePage] at h ⊢
  rw [Std.HashSet.contains_insert]; simp [h]

theorem ensurePage_hasPage_self (ix : EIndex) (a : UInt64) : (ix.ensurePage a).hasPage a = true := by
  simp only [hasPage, ensurePage]
  rw [Std.HashSet.contains_insert]; simp

theorem Inv.ensurePage {ix : EIndex} (hinv : Inv ix) (a : UInt64) : Inv (ix.ensurePage a) where
  alive_pos := hinv.alive_pos
  alive_le := hinv.alive_le
  dense_rec := hinv.dense_rec
  dense_page := fun i h1 h2 => ensurePage_hasPage ix a _ (hinv.dense_page i h1 h2)
  rec_dense := hinv.rec_dense
  dense_max := hinv.dense_max
  max_le := hinv.max_le
  no_range := hinv.no_range

theorem pushR_size (ix : EIndex) (e : UInt64) : (pushR ix e).dense.size = ix.dense.size + 1 := by
  simp [pushR, ensurePage, modRec, setRec]

theorem pushR_alive (ix : EIndex) (e : UInt64) : (pushR ix e).alive = ix.alive := rfl

theorem pushR_denseAt (ix : EIndex) (e : UInt64) (j : Nat) :
    (pushR ix e).denseAt j = if j = ix.dense.size then e else ix.denseAt j := by
  simp only [pushR, denseAt, ensurePage, modRec, setRec, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> simp_all

theorem pushR_recOf_dense (ix : EIndex) (e a : UInt64) :
    ((pushR ix e).recOf a).dense = if lo32 e = lo32 a then ix.dense.size else (ix.recOf a).dense := by
  simp only [pushR, recOf, ensurePage, modRec, setRec, Std.HashMap.getElem?_insert, beq_iff_eq, lo32_lo32,
    Array.size_push]
  split <;> simp_all

theorem pushR_hasPage (ix : EIndex) (e a : UInt64) (h : ix.hasPage a = true ∨ lo32 a = lo32 e) :
    (pushR ix e).hasPage a = true := by
  have : (pushR ix e).hasPage = (ix.ensurePage (lo32 e)).hasPage := rfl
  rw [this]
  rcases h with h | h
  · exact ensurePage_hasPage ix _ a h
  · rw [hasPage_congr _ h, ← hasPage_lo32]; exact ensurePage_hasPage_self ix _

theorem pushR_maxId (ix : EIndex) (e : UInt64) :
    (pushR ix e).maxId = if lo32 e > ix.maxId then lo32 e else ix.maxId := rfl

theorem pushR_active (ix : EIndex) (e : UInt64) : (pushR ix e).active = ix.active := rfl

theorem lo32_le (x : UInt64) : lo32 x ≤ 0xFFFFFFFF := by
  unfold lo32 ENTITY_MASK
  exact UInt64.and_le_right

theorem pushR_inv (ix : EIndex) (hinv : Inv ix) (e : UInt64) (hd0 : (ix.recOf e).dense = 0) :
    Inv (pushR ix e) := by
  have hal := hinv.alive_le
  -- no slot holds e's id
  have hno : ∀ j, 1 ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ lo32 e := by
    intro j h1 h2 h
    have := hinv.dense_rec j h1 h2
    rw [recOf_congr ix h, hd0] at this; omega
  constructor
  · rw [pushR_alive]; exact hinv.alive_pos
  · rw [pushR_alive, pushR_size]; omega
  · intro j h1 h2
    rw [pushR_size] at h2
    rw [pushR_denseAt, pushR_recOf_dense]
    by_cases hj : j = ix.dense.size
    · simp [hj]
    · have hj' : j < ix.dense.size := by omega
      have := hno j h1 hj'
      simp [hj, Ne.symm this, hinv.dense_rec j h1 hj']
  · intro j h1 h2
    rw [pushR_size] at h2
    rw [pushR_denseAt]
    by_cases hj : j = ix.dense.size
    · simp only [hj, ite_true]; exact pushR_hasPage ix e e (Or.inr rfl)
    · simp only [hj, ite_false]
      exact pushR_hasPage ix e _ (Or.inl (hinv.dense_page j h1 (by omega)))
  · intro a ha
    rw [pushR_recOf_dense] at ha ⊢
    rw [pushR_size]
    by_cases h : lo32 e = lo32 a
    · simp only [h, ite_true] at ha ⊢
      refine ⟨by omega, ?_⟩
      rw [pushR_denseAt]; simp [h]
    · simp only [h, ite_false] at ha ⊢
      obtain ⟨hk, hkl⟩ := hinv.rec_dense a ha
      refine ⟨by omega, ?_⟩
      rw [pushR_denseAt]; simp [show (ix.recOf a).dense ≠ ix.dense.size by omega, hkl]
  · intro j h1 h2
    rw [pushR_size] at h2
    rw [pushR_denseAt, pushR_maxId]
    by_cases hj : j = ix.dense.size
    · simp only [hj, ite_true]; split <;> simp_all
    · simp only [hj, ite_false]
      have := hinv.dense_max j h1 (by omega)
      split
      · exact UInt64.le_trans this (UInt64.le_of_lt (by assumption))
      · exact this
  · rw [pushR_maxId]; split
    · exact lo32_le e
    · exact hinv.max_le
  · rw [pushR_active]; exact hinv.no_range

theorem swapR_inv (P : EIndex) (hinv : Inv P) (e : UInt64) (hd0 : (P.recOf e).dense ≠ 0)
    (hda : P.alive ≤ (P.recOf e).dense) : Inv (swapR P e (P.recOf e).dense) := by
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
  · intro j hj1 hj
    rw [swapR_size] at hj
    rw [swapR_denseAt _ _ _ _ hj hds, swapR_maxId]
    split
    · rw [← hdl]; exact hinv.dense_max _ hd1 hds
    · split
      · exact hinv.dense_max _ ha1 has
      · exact hinv.dense_max _ hj1 hj
  · rw [swapR_maxId]; exact hinv.max_le
  · rw [swapR_active]; exact hinv.no_range

/-! ### `newId` -/

/-- `newId` recycling the first not-alive slot (entity_index.c 294-297). -/
def recycleR (ix : EIndex) : EIndex := { ix with alive := ix.alive + 1 }

/-- `newId` allocating a fresh id past `maxId` (entity_index.c 298-301, 265-289). -/
def freshR (ix : EIndex) : EIndex :=
  let d := ix.alive
  let id := ix.maxId + 1
  let ix := { ix with dense := ix.dense.push 0 }
  let ix := { ix with alive := ix.alive + 1 }
  let ix := { ix with maxId := id }
  let ix := ix.setDense d id
  (ix.ensurePage id).modRec id (fun r => { r with dense := d })

theorem newId_recycle_eq (ix : EIndex) (h : ix.alive ≠ ix.dense.size) :
    ix.newId = .ok (recycleR ix, ix.denseAt ix.alive) := by
  unfold newId; simp [h, pure, Except.pure, recycleR]

theorem lo32_of_le {x : UInt64} (h : x ≤ 0xFFFFFFFF) : lo32 x = x := by
  unfold lo32 ENTITY_MASK
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  have hx : x.toNat ≤ 4294967295 := by
    have := UInt64.le_iff_toNat_le.mp h; simpa using this
  have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem freshId_lo32 (ix : EIndex) (h : ix.maxId < 0xFFFFFFFF) : lo32 (ix.maxId + 1) = ix.maxId + 1 := by
  apply lo32_of_le
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  apply UInt64.le_iff_toNat_le.mpr
  rw [UInt64.toNat_add]
  simp at h1 ⊢; omega

/-- No record of the invariant's index names an id past `maxId`. -/
theorem Inv.rec_le_max {ix : EIndex} (hinv : Inv ix) (a : UInt64) (h : (ix.recOf a).dense ≠ 0) :
    lo32 a ≤ ix.maxId := by
  obtain ⟨hk, hkl⟩ := hinv.rec_dense a h
  rw [← hkl]; exact hinv.dense_max _ (by omega) hk

theorem freshId_fresh (ix : EIndex) (hinv : Inv ix) (h : ix.maxId < 0xFFFFFFFF) :
    (ix.recOf (ix.maxId + 1)).dense = 0 := by
  apply Classical.byContradiction
  intro hne
  have := hinv.rec_le_max _ hne
  rw [freshId_lo32 ix h] at this
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  have h2 := UInt64.le_iff_toNat_le.mp this
  rw [UInt64.toNat_add] at h2
  simp at h1 h2; omega

theorem newId_fresh_eq (ix : EIndex) (hinv : Inv ix) (h : ix.alive = ix.dense.size)
    (hm : ix.maxId < 0xFFFFFFFF) :
    ix.newId = .ok (freshR ix, ix.maxId + 1) := by
  have hf := freshId_fresh ix hinv hm
  have hl := freshId_lo32 ix hm
  have hnm : ¬ (0xFFFFFFFF ≤ ix.maxId) := by
    intro h'; exact absurd (UInt64.lt_of_lt_of_le hm h') (UInt64.lt_irrefl _)
  simp only [recOf, hl] at hf
  unfold newId newIdIntern
  simp [h, hnm, hf, hl, pure, Except.pure, exists_, tryGetAny, activeRange,
    hinv.no_range, recOf, freshR]

theorem newId_overflow (ix : EIndex) (h : ix.alive = ix.dense.size) (hm : 0xFFFFFFFF ≤ ix.maxId) :
    ∃ f, ix.newId = .error f ∧ f.code = .invalidOperation := by
  unfold newId newIdIntern
  simp [h, hm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem Inv.recycle {ix : EIndex} (hinv : Inv ix) (h : ix.alive ≠ ix.dense.size) : Inv (recycleR ix) where
  alive_pos := by simp [recycleR]
  alive_le := by have := hinv.alive_le; simp [recycleR]; omega
  dense_rec := hinv.dense_rec
  dense_page := hinv.dense_page
  rec_dense := hinv.rec_dense
  dense_max := hinv.dense_max
  max_le := hinv.max_le
  no_range := hinv.no_range

theorem freshR_size (ix : EIndex) : (freshR ix).dense.size = ix.dense.size + 1 := by
  simp [freshR, setDense, ensurePage, modRec, setRec, Array.set!]

theorem freshR_alive (ix : EIndex) : (freshR ix).alive = ix.alive + 1 := rfl
theorem freshR_maxId (ix : EIndex) : (freshR ix).maxId = ix.maxId + 1 := rfl
theorem freshR_active (ix : EIndex) : (freshR ix).active = ix.active := rfl

theorem freshR_denseAt (ix : EIndex) (h : ix.alive = ix.dense.size) (j : Nat) :
    (freshR ix).denseAt j = if j = ix.dense.size then ix.maxId + 1 else ix.denseAt j := by
  simp only [freshR, denseAt, setDense, ensurePage, modRec, setRec, Array.getD_eq_getD_getElem?, Array.set!,
    Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push, h]
  by_cases hj : ix.dense.size = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

theorem freshR_recOf_dense (ix : EIndex) (hm : ix.maxId < 0xFFFFFFFF) (a : UInt64) :
    ((freshR ix).recOf a).dense = if ix.maxId + 1 = lo32 a then ix.alive else (ix.recOf a).dense := by
  simp only [freshR, recOf, setDense, ensurePage, modRec, setRec, Std.HashMap.getElem?_insert, beq_iff_eq,
    freshId_lo32 ix hm]
  split <;> simp_all

theorem freshR_hasPage (ix : EIndex) (hm : ix.maxId < 0xFFFFFFFF) (a : UInt64)
    (h : ix.hasPage a = true ∨ lo32 a = ix.maxId + 1) : (freshR ix).hasPage a = true := by
  have : (freshR ix).hasPage = (ix.ensurePage (ix.maxId + 1)).hasPage := rfl
  rw [this]
  rcases h with h | h
  · exact ensurePage_hasPage ix _ a h
  · rw [← freshId_lo32 ix hm] at h
    rw [hasPage_congr _ h]; exact ensurePage_hasPage_self ix _

theorem Inv.fresh {ix : EIndex} (hinv : Inv ix) (h : ix.alive = ix.dense.size)
    (hm : ix.maxId < 0xFFFFFFFF) : Inv (freshR ix) := by
  have hl := freshId_lo32 ix hm
  have hm1 := UInt64.lt_iff_toNat_lt.mp hm
  -- every slot's id is at most maxId, so none is the new id
  have hno : ∀ j, 1 ≤ j → j < ix.dense.size → lo32 (ix.denseAt j) ≠ ix.maxId + 1 := by
    intro j h1 h2 he
    have := UInt64.le_iff_toNat_le.mp (hinv.dense_max j h1 h2)
    rw [he, UInt64.toNat_add] at this
    simp at hm1 this; omega
  have hle : ix.maxId ≤ ix.maxId + 1 := by
    apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_add]; simp at hm1 ⊢; omega
  constructor
  · rw [freshR_alive]; omega
  · rw [freshR_alive, freshR_size]; omega
  · intro j h1 h2
    rw [freshR_size] at h2
    rw [freshR_denseAt ix h, freshR_recOf_dense ix hm]
    by_cases hj : j = ix.dense.size
    · simp [hj, hl, h]
    · have hj' : j < ix.dense.size := by omega
      have := hno j h1 hj'
      simp [hj, Ne.symm this, hinv.dense_rec j h1 hj']
  · intro j h1 h2
    rw [freshR_size] at h2
    rw [freshR_denseAt ix h]
    by_cases hj : j = ix.dense.size
    · simp only [hj, ite_true]; exact freshR_hasPage ix hm _ (Or.inr hl)
    · simp only [hj, ite_false]
      exact freshR_hasPage ix hm _ (Or.inl (hinv.dense_page j h1 (by omega)))
  · intro a ha
    rw [freshR_recOf_dense ix hm] at ha ⊢
    rw [freshR_size]
    by_cases hx : ix.maxId + 1 = lo32 a
    · simp only [hx, ite_true] at ha ⊢
      refine ⟨by omega, ?_⟩
      rw [freshR_denseAt ix h]; simp [h, hx, lo32_lo32]
    · simp only [hx, ite_false] at ha ⊢
      obtain ⟨hk, hkl⟩ := hinv.rec_dense a ha
      refine ⟨by omega, ?_⟩
      rw [freshR_denseAt ix h]; simp [show (ix.recOf a).dense ≠ ix.dense.size by omega, hkl]
  · intro j h1 h2
    rw [freshR_size] at h2
    rw [freshR_denseAt ix h, freshR_maxId]
    by_cases hj : j = ix.dense.size
    · simp [hj, hl]
    · simp only [hj, ite_false]
      exact UInt64.le_trans (hinv.dense_max j h1 (by omega)) hle
  · rw [freshR_maxId]
    apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_add]; simp at hm1 ⊢; omega
  · rw [freshR_active]; exact hinv.no_range

/-! ### `makeAlive` (entity_index.c 220-228) -/

theorem Inv.page_of_rec {ix : EIndex} (hinv : Inv ix) {a : UInt64} (h : (ix.recOf a).dense ≠ 0) :
    ix.hasPage a = true := by
  obtain ⟨hk, hkl⟩ := hinv.rec_dense a h
  rw [← hasPage_congr ix hkl]; exact hinv.dense_page _ (by omega) hk

theorem makeAlive_zero (ix : EIndex) (e : UInt64) (h : (ix.recOf e).dense = 0) : ix.makeAlive e = ix := by
  unfold makeAlive tryGetAny; simp [h]

theorem makeAlive_set (ix : EIndex) (hinv : Inv ix) (e : UInt64) (h : (ix.recOf e).dense ≠ 0) :
    ix.makeAlive e = ix.setDense (ix.recOf e).dense e := by
  unfold makeAlive tryGetAny; simp [h, hinv.page_of_rec h]

theorem setDense_size (ix : EIndex) (d : Nat) (v : UInt64) : (ix.setDense d v).dense.size = ix.dense.size := by
  simp [setDense, Array.set!]
theorem setDense_recOf (ix : EIndex) (d : Nat) (v : UInt64) : (ix.setDense d v).recOf = ix.recOf := rfl
theorem setDense_hasPage (ix : EIndex) (d : Nat) (v : UInt64) : (ix.setDense d v).hasPage = ix.hasPage := rfl
theorem setDense_alive (ix : EIndex) (d : Nat) (v : UInt64) : (ix.setDense d v).alive = ix.alive := rfl
theorem setDense_maxId (ix : EIndex) (d : Nat) (v : UInt64) : (ix.setDense d v).maxId = ix.maxId := rfl
theorem setDense_active (ix : EIndex) (d : Nat) (v : UInt64) : (ix.setDense d v).active = ix.active := rfl

theorem setDense_denseAt (ix : EIndex) (d j : Nat) (v : UInt64) (hd : d < ix.dense.size) :
    (ix.setDense d v).denseAt j = if j = d then v else ix.denseAt j := by
  simp only [setDense, denseAt, Array.getD_eq_getD_getElem?, Array.set!, Array.getElem?_setIfInBounds]
  by_cases h : d = j
  · subst h; simp [hd]
  · simp [h, Ne.symm h]

/-- Writing a handle of the same 32-bit id into an id's slot keeps the invariant. -/
theorem Inv.setDense_same {ix : EIndex} (hinv : Inv ix) (e : UInt64) (h : (ix.recOf e).dense ≠ 0) :
    Inv (ix.setDense (ix.recOf e).dense e) := by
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
  · intro j h1 h2
    rw [setDense_size] at h2
    rw [setDense_denseAt _ _ _ _ hk, setDense_maxId]
    split
    · rw [← hkl]; exact hinv.dense_max _ hk1 hk
    · exact hinv.dense_max j h1 h2
  · exact hinv.max_le
  · rw [setDense_active]; exact hinv.no_range

/-- A handle in an alive slot is alive. -/
theorem Inv.alive_of_slot {ix : EIndex} (hinv : Inv ix) {j : Nat} (h1 : 1 ≤ j) (h2 : j < ix.alive) :
    ix.isAlive (ix.denseAt j) = true := by
  have hs : j < ix.dense.size := by have := hinv.alive_le; omega
  have hr := hinv.dense_rec j h1 hs
  have hp := hinv.dense_page j h1 hs
  unfold isAlive tryGet tryGetAny
  simp [hp, hr, show j ≠ 0 by omega, show ¬ ix.alive ≤ j by omega]

/-! ### Operations, as the world calls them -/

/-- The entity index operations the world API performs. -/
inductive Op where
  /-- `flecs_entities_ensure` (entity_index.c 139-186) -/
  | ensure (e : UInt64)
  /-- `flecs_entities_make_alive` then `flecs_entities_ensure`, as `ecs_make_alive`
      (entity.c 2785-2786) and prefab instantiation (instantiate.c 66-67) call them -/
  | makeAlive (e : UInt64)
  /-- `flecs_entities_remove` (entity_index.c 188-218), as `ecs_delete` calls it -/
  | remove (e : UInt64)
  /-- `flecs_entities_new_id` (entity_index.c 291-302), as `ecs_new` calls it -/
  | newId
  deriving Repr

/-- The guard the world API checks before an `ensure` (entity.c 2771-2778,
    instantiate.c 62-64): no other incarnation of the id is alive. -/
def Admits (ix : EIndex) : Op → Prop
  | .ensure e | .makeAlive e => ∀ h, ix.isAlive h = true → lo32 h = lo32 e → h = e
  | _ => True

def run (ix : EIndex) : Op → Except Fail EIndex
  | .ensure e => ix.ensure e
  | .makeAlive e => (ix.makeAlive e).ensure e
  | .remove e => ix.remove e
  | .newId => (·.1) <$> ix.newId

open Classical in
/-- One step: an operation the guard rejects, or one that fails, leaves the index unchanged. -/
noncomputable def step (ix : EIndex) (op : Op) : EIndex :=
  if Admits ix op then
    match run ix op with
    | .ok ix' => ix'
    | .error _ => ix
  else ix

theorem remove_none (ix : EIndex) (x : UInt64) (h : ix.tryGet x = none) : ix.remove x = .ok ix := by
  unfold remove; simp [h, pure, Except.pure]

/-- The three outcomes of `ensure` under the invariant and the guard. -/
theorem ensure_cases (ix : EIndex) (hinv : Inv ix) (e : UInt64)
    (hg : ∀ h, ix.isAlive h = true → lo32 h = lo32 e → h = e) :
    ((ix.recOf e).dense ≠ 0 ∧ (ix.recOf e).dense < ix.alive ∧ ix.ensure e = .ok (ix.ensurePage (lo32 e))) ∨
    ((ix.recOf e).dense ≠ 0 ∧ ix.alive ≤ (ix.recOf e).dense ∧
      ix.ensure e = .ok (swapR (ix.ensurePage (lo32 e)) e (ix.recOf e).dense)) ∨
    ((ix.recOf e).dense = 0 ∧ ix.ensure e = .ok (swapR (pushR ix e) e ix.dense.size)) := by
  by_cases h0 : (ix.recOf e).dense = 0
  · exact Or.inr (Or.inr ⟨h0, ensure_new_eq ix hinv e h0⟩)
  · by_cases hl : (ix.recOf e).dense < ix.alive
    · left
      obtain ⟨_, hkl⟩ := hinv.rec_dense e h0
      have hal := hinv.alive_of_slot (j := (ix.recOf e).dense) (by omega) hl
      have he := hg _ hal hkl
      exact ⟨h0, hl, ensure_alive_eq ix e h0 hl he⟩
    · exact Or.inr (Or.inl ⟨h0, by omega, ensure_dead_eq ix hinv e h0 (by omega)⟩)

theorem ensure_inv (ix : EIndex) (hinv : Inv ix) (e : UInt64)
    (hg : ∀ h, ix.isAlive h = true → lo32 h = lo32 e → h = e) {ix' : EIndex}
    (h : ix.ensure e = .ok ix') : Inv ix' := by
  rcases ensure_cases ix hinv e hg with ⟨_, _, he⟩ | ⟨h0, hl, he⟩ | ⟨h0, he⟩ <;> rw [he] at h <;> cases h
  · exact hinv.ensurePage _
  · have := swapR_inv (ix.ensurePage (lo32 e)) (hinv.ensurePage _) e h0 hl
    exact this
  · have := hinv.alive_pos; have := hinv.alive_le
    have hP := pushR_inv ix hinv e h0
    have hd : ((pushR ix e).recOf e).dense = ix.dense.size := by rw [pushR_recOf_dense]; simp
    have := swapR_inv (pushR ix e) hP e (by rw [hd]; omega) (by rw [hd, pushR_alive]; exact hinv.alive_le)
    rwa [hd] at this

/-- The guard carries over to the state `makeAlive` writes. -/
theorem makeAlive_admits (ix : EIndex) (hinv : Inv ix) (e : UInt64) (h0 : (ix.recOf e).dense ≠ 0) :
    ∀ h, (ix.setDense (ix.recOf e).dense e).isAlive h = true → lo32 h = lo32 e → h = e := by
  obtain ⟨hk, _⟩ := hinv.rec_dense e h0
  intro h ha hl
  cases ht : (ix.setDense (ix.recOf e).dense e).tryGet h with
  | none => simp [isAlive, ht] at ha
  | some r =>
    obtain ⟨hr, _, _, _, hdx⟩ := tryGet_some ht
    rw [setDense_recOf] at hr
    subst hr
    rw [setDense_denseAt _ _ _ _ hk, recOf_congr ix hl] at hdx
    simp at hdx; exact hdx.symm

theorem run_inv (ix : EIndex) (hinv : Inv ix) (op : Op) (hg : Admits ix op) {ix' : EIndex}
    (h : run ix op = .ok ix') : Inv ix' := by
  cases op with
  | ensure e => exact ensure_inv ix hinv e hg h
  | makeAlive e =>
    simp only [run] at h
    by_cases h0 : (ix.recOf e).dense = 0
    · rw [makeAlive_zero ix e h0] at h; exact ensure_inv ix hinv e hg h
    · rw [makeAlive_set ix hinv e h0] at h
      exact ensure_inv _ (hinv.setDense_same e h0) e (makeAlive_admits ix hinv e h0) h
  | remove x =>
    simp only [run] at h
    cases ht : ix.tryGet x with
    | none => rw [remove_none ix x ht] at h; cases h; exact hinv
    | some r => rw [remove_eq ix hinv x r ht] at h; cases h; exact removeR_inv ix hinv x r ht
  | newId =>
    simp only [run] at h
    by_cases ha : ix.alive = ix.dense.size
    · by_cases hm : ix.maxId < 0xFFFFFFFF
      · rw [newId_fresh_eq ix hinv ha hm] at h; cases h; exact hinv.fresh ha hm
      · have hm' : 0xFFFFFFFF ≤ ix.maxId := UInt64.not_lt.mp hm
        obtain ⟨f, hf, _⟩ := newId_overflow ix ha hm'
        rw [hf] at h; cases h
    · rw [newId_recycle_eq ix ha] at h; cases h; exact hinv.recycle ha

/-- **The invariant holds after every step.** -/
theorem step_inv (ix : EIndex) (hinv : Inv ix) (op : Op) : Inv (step ix op) := by
  unfold step
  split
  · next hg =>
    split
    · next ix' h => exact run_inv ix hinv op hg h
    · exact hinv
  · exact hinv

/-- **No internal assert fires.** Under the invariant and the world's guard,
    every operation succeeds, except `newId` once all 2^32 ids are used. -/
theorem run_no_internal_error (ix : EIndex) (hinv : Inv ix) (op : Op) (hg : Admits ix op)
    (f : Fail) (h : run ix op = .error f) : op = .newId ∧ f.code = .invalidOperation := by
  cases op with
  | ensure e =>
    rcases ensure_cases ix hinv e hg with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;>
      simp only [run] at h <;> rw [he] at h <;> cases h
  | makeAlive e =>
    simp only [run] at h
    by_cases h0 : (ix.recOf e).dense = 0
    · rw [makeAlive_zero ix e h0] at h
      rcases ensure_cases ix hinv e hg with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> rw [he] at h <;> cases h
    · rw [makeAlive_set ix hinv e h0] at h
      rcases ensure_cases _ (hinv.setDense_same e h0) e (makeAlive_admits ix hinv e h0) with
        ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> rw [he] at h <;> cases h
  | remove x =>
    simp only [run] at h
    cases ht : ix.tryGet x with
    | none => rw [remove_none ix x ht] at h; cases h
    | some r => rw [remove_eq ix hinv x r ht] at h; cases h
  | newId =>
    simp only [run] at h
    by_cases ha : ix.alive = ix.dense.size
    · by_cases hm : ix.maxId < 0xFFFFFFFF
      · rw [newId_fresh_eq ix hinv ha hm] at h; cases h
      · have hm' : 0xFFFFFFFF ≤ ix.maxId := UInt64.not_lt.mp hm
        obtain ⟨f', hf, hc⟩ := newId_overflow ix ha hm'
        rw [hf] at h; cases h; exact ⟨rfl, hc⟩
    · rw [newId_recycle_eq ix ha] at h; cases h

/-! ### What each step does to one id's current handle -/

/-- The handle an id's slot holds: the live handle when the id is alive, the
    next one `newId` hands out when it is not. -/
def stored (ix : EIndex) (a : UInt64) : UInt64 := ix.denseAt (ix.recOf a).dense

/-- An alive handle is the one its id's slot holds. -/
theorem stored_of_alive {ix : EIndex} {h : UInt64} (ha : ix.isAlive h = true) :
    stored ix h = h ∧ (ix.recOf h).dense ≠ 0 := by
  cases ht : ix.tryGet h with
  | none => simp [isAlive, ht] at ha
  | some r =>
    obtain ⟨hr, _, hd0, _, hdx⟩ := tryGet_some ht
    subst hr; exact ⟨hdx, hd0⟩

theorem swapR_stored (P : EIndex) (hinv : Inv P) (e k : UInt64) (hd0 : (P.recOf e).dense ≠ 0)
    (hda : P.alive ≤ (P.recOf e).dense) (hk : (P.recOf k).dense ≠ 0) (hek : lo32 e ≠ lo32 k) :
    ((swapR P e (P.recOf e).dense).recOf k).dense ≠ 0 ∧
      stored (swapR P e (P.recOf e).dense) k = stored P k := by
  obtain ⟨hds, hdl⟩ := hinv.rec_dense e hd0
  obtain ⟨hks, hkl⟩ := hinv.rec_dense k hk
  have ha1 := hinv.alive_pos
  have has : P.alive < P.dense.size := by omega
  have hrS := hinv.dense_rec _ ha1 has
  unfold stored
  rw [swapR_recOf_dense]
  by_cases h2 : lo32 (P.denseAt P.alive) = lo32 k
  · have hne : (P.recOf e).dense ≠ P.alive := by
      intro h; apply hek; rw [← h2, ← hdl, h]
    simp only [hek, h2, ite_true, ite_false]
    refine ⟨hd0, ?_⟩
    rw [swapR_denseAt _ _ _ _ hds hds, recOf_congr P h2.symm, hrS]
    simp [hne]
  · simp only [hek, h2, ite_false]
    refine ⟨hk, ?_⟩
    rw [swapR_denseAt _ _ _ _ hks hds]
    have n1 : (P.recOf k).dense ≠ P.alive := by intro h; apply h2; rw [← hkl, h]
    have n2 : (P.recOf k).dense ≠ (P.recOf e).dense := by intro h; apply hek; rw [← hkl, h, hdl]
    simp [n1, n2]

theorem ensure_stored (ix : EIndex) (hinv : Inv ix) (e k : UInt64)
    (hg : ∀ h, ix.isAlive h = true → lo32 h = lo32 e → h = e) (hk : (ix.recOf k).dense ≠ 0)
    (hek : lo32 e ≠ lo32 k) {ix' : EIndex} (h : ix.ensure e = .ok ix') :
    (ix'.recOf k).dense ≠ 0 ∧ stored ix' k = stored ix k := by
  rcases ensure_cases ix hinv e hg with ⟨_, _, he⟩ | ⟨h0, hl, he⟩ | ⟨h0, he⟩ <;> rw [he] at h <;> cases h
  · exact ⟨hk, rfl⟩
  · exact swapR_stored (ix.ensurePage (lo32 e)) (hinv.ensurePage _) e k h0 hl hk hek
  · have hd : ((pushR ix e).recOf e).dense = ix.dense.size := by rw [pushR_recOf_dense]; simp
    have := hinv.alive_pos; have := hinv.alive_le
    have hkP : ((pushR ix e).recOf k).dense = (ix.recOf k).dense := by
      rw [pushR_recOf_dense]; simp [hek]
    have hs := swapR_stored (pushR ix e) (pushR_inv ix hinv e h0) e k (by rw [hd]; omega)
      (by rw [hd, pushR_alive]; exact hinv.alive_le) (by rw [hkP]; exact hk) hek
    rw [hd] at hs
    refine ⟨hs.1, ?_⟩
    rw [hs.2]
    unfold stored
    rw [hkP, pushR_denseAt]
    have := (hinv.rec_dense k hk).1
    simp [show (ix.recOf k).dense ≠ ix.dense.size by omega]

/-- `step` on an operation that does not name `k` through `ensure` or
    `make_alive`: `k` keeps a slot, and its handle is unchanged or, when the
    step deleted `k`'s live handle, that handle's next generation. -/
def Op.revives (k : UInt64) : Op → Bool
  | .ensure e | .makeAlive e => lo32 e == lo32 k
  | _ => false

def Op.removes (k : UInt64) : Op → Bool
  | .remove x => lo32 x == lo32 k
  | _ => false

theorem step_stored (ix : EIndex) (hinv : Inv ix) (op : Op) (k : UInt64) (hk : (ix.recOf k).dense ≠ 0)
    (hnr : op.revives k = false) :
    ((step ix op).recOf k).dense ≠ 0 ∧
      (stored (step ix op) k = stored ix k ∨
        (op.removes k = true ∧ stored (step ix op) k = genInc (stored ix k))) := by
  unfold step
  split
  · next hg =>
    split
    · next ix' h =>
      cases op with
      | ensure e =>
        have hek : lo32 e ≠ lo32 k := by simpa [Op.revives] using hnr
        exact ⟨(ensure_stored ix hinv e k hg hk hek h).1, Or.inl (ensure_stored ix hinv e k hg hk hek h).2⟩
      | makeAlive e =>
        have hek : lo32 e ≠ lo32 k := by simpa [Op.revives] using hnr
        simp only [run] at h
        by_cases h0 : (ix.recOf e).dense = 0
        · rw [makeAlive_zero ix e h0] at h
          exact ⟨(ensure_stored ix hinv e k hg hk hek h).1, Or.inl (ensure_stored ix hinv e k hg hk hek h).2⟩
        · rw [makeAlive_set ix hinv e h0] at h
          have hs := ensure_stored _ (hinv.setDense_same e h0) e k (makeAlive_admits ix hinv e h0)
            (by rw [setDense_recOf]; exact hk) hek h
          refine ⟨hs.1, Or.inl ?_⟩
          rw [hs.2]
          unfold stored
          rw [setDense_recOf, setDense_denseAt _ _ _ _ (hinv.rec_dense e h0).1]
          have : (ix.recOf k).dense ≠ (ix.recOf e).dense := by
            intro he; apply hek
            rw [← (hinv.rec_dense e h0).2, ← (hinv.rec_dense k hk).2, he]
          simp [this]
      | remove x =>
        simp only [run] at h
        cases ht : ix.tryGet x with
        | none => rw [remove_none ix x ht] at h; cases h; exact ⟨hk, Or.inl rfl⟩
        | some r =>
          rw [remove_eq ix hinv x r ht] at h; cases h
          obtain ⟨hr, _, hd0, hdl, hdx⟩ := tryGet_some ht
          have hal := hinv.alive_le
          have hds : r.dense < ix.dense.size := by omega
          have his : ix.alive - 1 < ix.dense.size := by omega
          have hi1 : 1 ≤ ix.alive - 1 := by omega
          obtain ⟨hks, hkl⟩ := hinv.rec_dense k hk
          unfold stored
          rw [removeR_recOf]
          by_cases h1 : lo32 x = lo32 k
          · simp only [h1, ite_true]
            refine ⟨by simp; omega, Or.inr ⟨by simp [Op.removes, h1], ?_⟩⟩
            rw [removeR_denseAt _ _ _ _ his hds, recOf_congr ix h1.symm, ← hr, hdx]; simp
          · by_cases h2 : lo32 (ix.denseAt (ix.alive - 1)) = lo32 k
            · have hne : r.dense ≠ ix.alive - 1 := by
                intro h; apply h1; rw [← h2, ← hdx, h]
              simp only [h1, h2, ite_true, ite_false]
              refine ⟨by simp; omega, Or.inl ?_⟩
              rw [removeR_denseAt _ _ _ _ hds hds, recOf_congr ix h2.symm,
                hinv.dense_rec _ hi1 his]
              simp [hne]
            · simp only [h1, h2, ite_false]
              refine ⟨hk, Or.inl ?_⟩
              rw [removeR_denseAt _ _ _ _ hks hds]
              have n1 : (ix.recOf k).dense ≠ ix.alive - 1 := by intro h; apply h2; rw [← hkl, h]
              have n2 : (ix.recOf k).dense ≠ r.dense := by intro h; apply h1; rw [← hkl, h, hdx]
              simp [n1, n2]
      | newId =>
        simp only [run] at h
        by_cases ha : ix.alive = ix.dense.size
        · by_cases hm : ix.maxId < 0xFFFFFFFF
          · rw [newId_fresh_eq ix hinv ha hm] at h; cases h
            have hkm := hinv.rec_le_max k hk
            have hne : ix.maxId + 1 ≠ lo32 k := by
              intro he; rw [← he] at hkm
              have h1 := UInt64.lt_iff_toNat_lt.mp hm
              have h2 := UInt64.le_iff_toNat_le.mp hkm
              rw [UInt64.toNat_add] at h2; simp at h1 h2; omega
            have hks := (hinv.rec_dense k hk).1
            unfold stored
            rw [freshR_recOf_dense ix hm, freshR_denseAt ix ha]
            simp [hne, hk, show (ix.recOf k).dense ≠ ix.dense.size by omega]
          · have hm' : 0xFFFFFFFF ≤ ix.maxId := UInt64.not_lt.mp hm
            obtain ⟨f, hf, _⟩ := newId_overflow ix ha hm'
            rw [hf] at h; cases h
        · rw [newId_recycle_eq ix ha] at h; cases h; exact ⟨hk, Or.inl rfl⟩
    · exact ⟨hk, Or.inl rfl⟩
  · exact ⟨hk, Or.inl rfl⟩

/-! ### Programs -/

/-- Run a program of entity index operations, step by step. -/
noncomputable def runAll (ix : EIndex) (prog : List Op) : EIndex := prog.foldl step ix

theorem step_of_run {ix ix' : EIndex} {op : Op} (hg : Admits ix op) (h : run ix op = .ok ix') :
    step ix op = ix' := by
  unfold step; simp [hg, h]

theorem isAlive_of {ix : EIndex} {a : UInt64} (hp : ix.hasPage a = true) (h0 : (ix.recOf a).dense ≠ 0)
    (hl : (ix.recOf a).dense < ix.alive) (hd : ix.denseAt (ix.recOf a).dense = a) : ix.isAlive a = true := by
  unfold isAlive tryGet tryGetAny
  simp [hp, h0, hd, show ¬ ix.alive ≤ (ix.recOf a).dense by omega]

/-- Deleting an alive handle leaves its slot holding the next generation. -/
theorem step_remove_alive (ix : EIndex) (hinv : Inv ix) (x : UInt64) (hx : ix.isAlive x = true) :
    ((step ix (.remove x)).recOf x).dense ≠ 0 ∧ stored (step ix (.remove x)) x = genInc x := by
  cases ht : ix.tryGet x with
  | none => simp [isAlive, ht] at hx
  | some r =>
    have hs : step ix (.remove x) = removeR ix x r.dense :=
      step_of_run trivial (by simp only [run]; exact remove_eq ix hinv x r ht)
    obtain ⟨_, _, hd0, hdl, _⟩ := tryGet_some ht
    have hal := hinv.alive_le
    have hds : r.dense < ix.dense.size := by omega
    have his : ix.alive - 1 < ix.dense.size := by omega
    rw [hs]
    unfold stored
    rw [removeR_recOf]
    simp only [ite_true]
    refine ⟨by simp; omega, ?_⟩
    rw [removeR_denseAt _ _ _ _ his hds]; simp

theorem genInc_ne_of_lt (e : UInt64) (m : Nat) (h1 : 1 ≤ m) (h2 : m < 65536) : iterN genInc m e ≠ e := by
  intro h
  rw [iterate_genInc] at h
  have hg := congrArg generation h
  unfold genIter at hg
  rw [gen_of_pack'] at hg
  -- the generation of `e` is below 2^16
  have hb : generation e &&& 0xFFFF = generation e := by
    have := congrArg generation (unpack e)
    rw [gen_of_pack'] at this; exact this
  have hn := congrArg UInt64.toNat hg
  have hb' := congrArg UInt64.toNat hb
  simp only [UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.toUInt64] at hn hb'
  have hm : (UInt64.ofNat m).toNat = m := by simp; omega
  rw [hm] at hn
  have h64 : (65535 : Nat) % 2 ^ 64 = 2 ^ 16 - 1 := by decide
  rw [h64, Nat.and_two_pow_sub_one_eq_mod] at hn hb'
  omega

theorem runAll_cons (ix : EIndex) (op : Op) (rest : List Op) :
    runAll ix (op :: rest) = runAll (step ix op) rest := rfl

theorem runAll_stored (s : EIndex) (hinv : Inv s) (k e : UInt64) (hk : (s.recOf k).dense ≠ 0) (n : Nat)
    (hs : stored s k = iterN genInc n e) (prog : List Op) (hnr : ∀ op ∈ prog, op.revives k = false) :
    ∃ c, c ≤ (prog.filter (·.removes k)).length ∧ Inv (runAll s prog) ∧
      ((runAll s prog).recOf k).dense ≠ 0 ∧ stored (runAll s prog) k = iterN genInc (n + c) e := by
  induction prog generalizing s n with
  | nil => exact ⟨0, by simp, hinv, hk, by simpa [runAll] using hs⟩
  | cons op rest ih =>
    rw [runAll_cons]
    have hop := hnr op (by simp)
    obtain ⟨hk', hcase⟩ := step_stored s hinv op k hk hop
    have hinv' := step_inv s hinv op
    have hrest : ∀ o ∈ rest, o.revives k = false := fun o ho => hnr o (by simp [ho])
    rcases hcase with hsame | ⟨hrm, hnext⟩
    · obtain ⟨c, hc, h1, h2, h3⟩ := ih (step s op) hinv' hk' n (by rw [hsame, hs]) hrest
      refine ⟨c, ?_, h1, h2, h3⟩
      simp only [List.filter_cons]; split
      · simp only [List.length_cons]; omega
      · omega
    · obtain ⟨c, hc, h1, h2, h3⟩ := ih (step s op) hinv' hk' (n + 1) (by rw [hnext, hs]; rfl) hrest
      refine ⟨c + 1, ?_, h1, h2, by rw [h3]; congr 1; omega⟩
      simp only [List.filter_cons, hrm, ite_true, List.length_cons]; omega

/-- **A deleted handle stays dead.** Delete an alive handle `e`, then run
    any program that does not `ensure` or `make_alive` a handle of `e`'s id
    and deletes that id fewer than 65,535 more times: `e` is not alive.
    (EntitiesComponents.md "Deletion" and "Liveliness Checking": a deleted
    entity is not alive, and a recycled id gets a new version.) -/
theorem deleted_handle_stays_dead (ix : EIndex) (hinv : Inv ix) (e : UInt64) (he : ix.isAlive e = true)
    (prog : List Op) (hnr : ∀ op ∈ prog, op.revives e = false)
    (hfew : (prog.filter (·.removes e)).length < 65535) :
    (runAll (step ix (.remove e)) prog).isAlive e = false := by
  obtain ⟨hk, hs⟩ := step_remove_alive ix hinv e he
  obtain ⟨c, hc, _, _, hfin⟩ := runAll_stored _ (step_inv ix hinv _) e e hk 1
    (by rw [hs]; rfl) prog hnr
  cases hal : (runAll (step ix (.remove e)) prog).isAlive e
  · rfl
  · have := (stored_of_alive hal).1
    rw [hfin] at this
    exact absurd this (genInc_ne_of_lt e (1 + c) (by omega) (by omega))

/-! ### The bound is exact: the generation wraps (F13) -/

/-- Delete `h` and create an entity: with no other dead slot, `newId`
    recycles `h`'s slot as `h`'s next generation. -/
theorem cycle_step (ix : EIndex) (hinv : Inv ix) (hfull : ix.alive = ix.dense.size) (h : UInt64)
    (hh : ix.isAlive h = true) :
    Inv (step (step ix (.remove h)) .newId) ∧
      (step (step ix (.remove h)) .newId).alive = (step (step ix (.remove h)) .newId).dense.size ∧
      (step (step ix (.remove h)) .newId).isAlive (genInc h) = true := by
  cases ht : ix.tryGet h with
  | none => simp [isAlive, ht] at hh
  | some r =>
    obtain ⟨hr, hp, hd0, hdl, _⟩ := tryGet_some ht
    have hal := hinv.alive_le
    have hds : r.dense < ix.dense.size := by omega
    have his : ix.alive - 1 < ix.dense.size := by omega
    have h1 : step ix (.remove h) = removeR ix h r.dense :=
      step_of_run trivial (by simp only [run]; exact remove_eq ix hinv h r ht)
    have hne : (removeR ix h r.dense).alive ≠ (removeR ix h r.dense).dense.size := by
      rw [removeR_alive, removeR_size]; omega
    have h2 : step (removeR ix h r.dense) .newId = recycleR (removeR ix h r.dense) :=
      step_of_run trivial (by simp only [run]; rw [newId_recycle_eq _ hne]; rfl)
    have hinv1 := removeR_inv ix hinv h r ht
    rw [h1, h2]
    refine ⟨hinv1.recycle hne, ?_, ?_⟩
    · show (removeR ix h r.dense).alive + 1 = (removeR ix h r.dense).dense.size
      rw [removeR_alive, removeR_size]; omega
    · have hrec : (recycleR (removeR ix h r.dense)).recOf (genInc h) = { dense := ix.alive - 1 } := by
        show (removeR ix h r.dense).recOf (genInc h) = _
        rw [removeR_recOf, genInc_lo32]; simp
      apply isAlive_of
      · show (removeR ix h r.dense).hasPage (genInc h) = true
        show ix.hasPage (genInc h) = true
        rw [hasPage_congr ix (genInc_lo32 h)]; exact hp
      · rw [hrec]; simp; omega
      · rw [hrec]; show ix.alive - 1 < (removeR ix h r.dense).alive + 1
        rw [removeR_alive]; omega
      · rw [hrec]; show (removeR ix h r.dense).denseAt (ix.alive - 1) = genInc h
        rw [removeR_denseAt _ _ _ _ his hds]; simp

/-- `n` rounds of: delete the current handle of `e`'s id, create an entity. -/
def cycles (e : UInt64) : Nat → List Op
  | 0 => []
  | n + 1 => cycles e n ++ [.remove (iterN genInc n e), .newId]

theorem runAll_append (ix : EIndex) (p q : List Op) : runAll ix (p ++ q) = runAll (runAll ix p) q := by
  simp [runAll, List.foldl_append]

theorem cycles_state (ix : EIndex) (hinv : Inv ix) (hfull : ix.alive = ix.dense.size) (e : UInt64)
    (he : ix.isAlive e = true) (n : Nat) :
    Inv (runAll ix (cycles e n)) ∧ (runAll ix (cycles e n)).alive = (runAll ix (cycles e n)).dense.size ∧
      (runAll ix (cycles e n)).isAlive (iterN genInc n e) = true := by
  induction n with
  | zero => exact ⟨hinv, hfull, he⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [cycles, runAll_append]
    have := cycle_step _ h1 h2 _ h3
    exact this

/-- **The generation wraps.** In an index with no dead slot, 65,536 rounds of
    deleting `e`'s current handle and creating an entity make `e` itself
    alive again: the bound of `deleted_handle_stays_dead` is exact. The
    program names `e`'s id in 65,536 deletes: `e`'s own and 65,535 more. -/
theorem generation_wraps (ix : EIndex) (hinv : Inv ix) (hfull : ix.alive = ix.dense.size) (e : UInt64)
    (he : ix.isAlive e = true) :
    (runAll ix (cycles e 65536)).isAlive e = true := by
  have := (cycles_state ix hinv hfull e he 65536).2.2
  rwa [genInc_period] at this

/-! ### Every program from the empty index -/

theorem Inv.empty : Inv ({} : EIndex) where
  alive_pos := by decide
  alive_le := by decide
  dense_rec := fun i h1 h2 => by simp at h2; omega
  dense_page := fun i h1 h2 => by simp at h2; omega
  rec_dense := fun a h => by simp [recOf] at h
  dense_max := fun i h1 h2 => by simp at h2; omega
  max_le := by decide
  no_range := rfl

/-- The invariant holds in every state a program reaches from the empty index. -/
theorem reachable_inv (prog : List Op) : Inv (runAll {} prog) := by
  suffices ∀ ix, Inv ix → Inv (runAll ix prog) from this _ Inv.empty
  induction prog with
  | nil => intro ix h; exact h
  | cons op rest ih => intro ix h; rw [runAll_cons]; exact ih _ (step_inv ix h op)

end Flecs.EIndex
