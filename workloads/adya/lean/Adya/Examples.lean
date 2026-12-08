import Adya.CeroneGotsman
import Adya.PL2Plus

/-!
# The thesis's example histories

Concrete histories for the anomalies the thesis uses to separate the levels (Sections 3.2, 4.1
and 4.3), each with the levels it satisfies and violates. Transactions and objects are numbers;
`T0` is the initial transaction. Objects: `x = 0`, `y = 1`. Unless said otherwise, version orders
follow transaction numbers.

| history          | anomaly                        | allowed by        | rejected by     |
|------------------|--------------------------------|-------------------|-----------------|
| `HdirtyRead`     | reads an aborted write (G1a)   | PL-1              | PL-2            |
| `HreadSkew`      | G-single                       | PL-2              | PL-2+           |
| `HlostUpdate`    | G-single                       | PL-2              | PL-2+           |
| `HwriteSkew`     | G2 with two `rw` edges         | PL-SI (so PL-2+)  | PL-3            |
| `HblindWrites`   | concurrent blind writes        | PL-3              | PL-SI at the times given, but PL-SI at other times |

Together they show the hierarchy PL-1 ⊋ PL-2 ⊋ PL-2+ ⊋ PL-3 is strict (`hierarchy_strict`),
and that PL-SI and PL-3 are incomparable only relative to fixed times (`HblindWrites`).
-/

open Relation

namespace Adya

namespace History

/-! ## Dirty read: `T1` writes `x1` and aborts; `T2` reads `x1`. -/

abbrev HdirtyRead : History Nat Nat :=
  simple [0, 2] [(0, 0), (1, 0)] [(2, 0, 1)] id (by intro a _ b _ h; exact h)

theorem HdirtyRead_PL1 : HdirtyRead.PL1 := by
  rintro ⟨a, ha⟩
  have := TG.irrefl_of_rank id (fun x y (h : HdirtyRead.WW x y) => by
    obtain ⟨-, z, hn⟩ := h; exact (simple_vo.mp hn.1).2.2) ha
  exact Nat.lt_irrefl _ this

theorem HdirtyRead_not_PL2 : ¬ HdirtyRead.PL2 := fun h =>
  h (Or.inl ⟨2, 0, 1, 0, by decide, ⟨by decide, by decide, rfl⟩, by decide⟩)

/-! ## Read skew: `T1` writes `x1`, `y1`; `T2` reads `x0` (before) and `y1` (after). -/

abbrev HreadSkew : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (0, 1), (1, 0), (1, 1)] [(2, 0, 0), (2, 1, 1)] id
    (by intro a _ b _ h; exact h)

theorem HreadSkew_PL2 : HreadSkew.PL2 := simple_PL2 (by decide)

theorem HreadSkew_GSingle : HreadSkew.GSingle := by
  refine ⟨2, 1, ⟨by decide, by decide, 0, 0, simple_readsInst.mpr ⟨by decide, by decide, by decide⟩,
    simple_next ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
      (by intro c _ _ h; simp at h; omega)⟩, ?_⟩
  exact Star.single (Or.inr ⟨by decide, show (2 : Nat) ∈ [0, 1, 2] by decide, 1,
    simple_readsInst.mpr ⟨by decide, by decide, by decide⟩⟩)

theorem HreadSkew_not_PL2plus : ¬ HreadSkew.PL2plus := fun h => h.2 HreadSkew_GSingle

/-! ## Lost update: `T1` and `T2` both read `x0` and write `x`; `x0 ≪ x1 ≪ x2`. -/

abbrev HlostUpdate : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (1, 0), (2, 0)] [(1, 0, 0), (2, 0, 0)] id (by intro a _ b _ h; exact h)

theorem HlostUpdate_PL2 : HlostUpdate.PL2 := simple_PL2 (by decide)

theorem HlostUpdate_GSingle : HlostUpdate.GSingle := by
  refine ⟨2, 1, ⟨by decide, by decide, 0, 0, simple_readsInst.mpr ⟨by decide, by decide, by decide⟩,
    simple_next ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
      (by intro c _ _ h; simp at h; omega)⟩, ?_⟩
  exact Star.single (Or.inl ⟨by decide, 0, simple_next ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by decide) (by intro c _ _ h; simp at h; omega)⟩)

theorem HlostUpdate_not_PL2plus : ¬ HlostUpdate.PL2plus := fun h => h.2 HlostUpdate_GSingle

/-! ## Write skew: `T1` reads `x0`, `y0` and writes `x1`; `T2` reads `x0`, `y0` and writes `y2`. -/

abbrev HwriteSkew : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (0, 1), (1, 0), (2, 1)] [(1, 0, 0), (1, 1, 0), (2, 0, 0), (2, 1, 0)] id
    (by intro a _ b _ h; exact h)

theorem HwriteSkew_G2 : HwriteSkew.G2 := by
  -- `T1 →rw T2` (T1 read `y0`, T2 installed `y2`) and `T2 →rw T1` (T2 read `x0`, T1 installed `x1`)
  refine ⟨1, 2, ⟨by decide, by decide, 1, 0, simple_readsInst.mpr ⟨by decide, by decide, by decide⟩,
    simple_next ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
      (by intro c _ hc h; simp at hc h; omega)⟩, ?_⟩
  exact Star.single (Or.inr ⟨by decide, by decide, 0, 0,
    simple_readsInst.mpr ⟨by decide, by decide, by decide⟩,
    simple_next ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
      (by intro c _ _ h; simp at h; omega)⟩)

theorem HwriteSkew_not_PL3 : ¬ HwriteSkew.PL3 := fun h => h.2 HwriteSkew_G2

/-- Start times: `T0` 0, `T1` 2, `T2` 3. -/
def wsStart : Nat → Nat
  | 0 => 0
  | 1 => 2
  | _ => 3

/-- Commit times: `T0` 1, `T1` 5, `T2` 6. `T1` and `T2` run concurrently. -/
def wsCommit : Nat → Nat
  | 0 => 1
  | 1 => 5
  | _ => 6

/-- The scheduler's time order for write skew: both writers start after `T0` commits and run
concurrently. -/
def τwriteSkew : TimeOrder HwriteSkew :=
  TimeOrder.ofTimes HwriteSkew wsStart wsCommit
    (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> decide)
    (by
      intro i j hi hj _
      simp at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide)

theorem HwriteSkew_SI : HwriteSkew.SI τwriteSkew := by
  refine ⟨?_, ?_⟩
  · intro i x j k hi hrd hji
    obtain ⟨hr, hw, rfl⟩ := simple_rd.mp hrd
    -- every start (2, 3) of a reader is before every commit (5, 6) of a writer other than `T0`
    have hlate : ∀ m, HwriteSkew.Installs m x → m ≠ j →
        τwriteSkew.lt (.s i) (.c m) ∨ (τwriteSkew.lt (.c m) (.s i) ∧ HwriteSkew.VO x m j) := by
      intro m hm hmj
      left
      have hm1 : m = 0 ∨ m = 1 ∨ m = 2 := by simpa using (simple_installs.mp hm).1
      have hj0 : j = 0 := by simp at hr; omega
      have hi12 : i = 1 ∨ i = 2 := by simp at hr; omega
      subst hj0
      show wsStart i < wsCommit m
      rcases hm1 with rfl | rfl | rfl
      · exact absurd rfl hmj
      · rcases hi12 with rfl | rfl <;> decide
      · rcases hi12 with rfl | rfl <;> decide
    have hj0 : j = 0 := by simp at hr; omega
    have hi12 : i = 1 ∨ i = 2 := by simp at hr; omega
    subst hj0
    refine ⟨by decide, (simple_final_of_writes hw).symm, ?_, hlate⟩
    show wsCommit 0 < wsStart i
    rcases hi12 with rfl | rfl <;> decide
  · intro i j x hi hj hne
    have hi' := simple_installs.mp hi
    have hj' := simple_installs.mp hj
    have hx : x ∈ [0, 1] := by have := hi'.2; simp at this ⊢; omega
    have key : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∀ x ∈ [0, 1],
        (i, x) ∈ [(0, 0), (0, 1), (1, 0), (2, 1)] → (j, x) ∈ [(0, 0), (0, 1), (1, 0), (2, 1)] →
        i ≠ j → wsCommit i < wsStart j ∨ wsCommit j < wsStart i := by decide
    exact key i hi'.1 j hj'.1 x hx hi'.2 hj'.2 hne

theorem HwriteSkew_VOFollowsCommits : HwriteSkew.VOFollowsCommits τwriteSkew := by
  intro x i j h
  obtain ⟨⟨hi, -⟩, ⟨hj, -⟩, hlt⟩ := simple_vo.mp h
  have key : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], i < j → wsCommit i < wsCommit j := by decide
  exact key i hi j hj hlt

/-- Write skew is PL-SI, at the times above. -/
theorem HwriteSkew_PLSI : HwriteSkew.PLSI τwriteSkew :=
  PLSI_of_SI HwriteSkew_SI HwriteSkew_VOFollowsCommits

theorem HwriteSkew_PL2plus : HwriteSkew.PL2plus := PLSI.PL2plus HwriteSkew_PLSI

/-! ## Concurrent blind writes (the thesis's H_blindnonSI)

`T1` and `T2` both overwrite `x` without reading it and run concurrently. The history is
serializable (`T0, T1, T2`), but Snapshot Write forbids concurrent writers of the same object,
so at these times it is not PL-SI. At other times (`T2` starting after `T1` commits) it is:
`PL3.exists_PLSI`. -/

abbrev HblindWrites : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (1, 0), (2, 0)] [] id (by intro a _ b _ h; exact h)

theorem HblindWrites_PL3 : HblindWrites.PL3 :=
  ⟨simple_PL2 (by decide), fun ⟨_, _, h, _⟩ => simple_noRW_of_nil h⟩

/-- `T0` in `[0, 1]`, `T1` in `[2, 4]`, `T2` in `[3, 5]`. -/
def τblind : TimeOrder HblindWrites :=
  TimeOrder.ofTimes HblindWrites wsStart (fun t => match t with | 0 => 1 | 1 => 4 | _ => 5)
    (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> decide)
    (by
      intro i j hi hj _
      simp at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide)

theorem HblindWrites_not_PLSI : ¬ HblindWrites.PLSI τblind := by
  rintro ⟨-, h⟩
  refine h (Or.inl ⟨1, 2, Or.inr ⟨by decide, 0, simple_next ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by decide) (by intro c _ _ h; simp at h; omega)⟩, ?_⟩)
  rintro ⟨-, -, -, h⟩
  change 4 < 3 at h
  omega

theorem HblindWrites_PLSI_elsewhen : ∃ τ : TimeOrder HblindWrites, HblindWrites.PLSI τ :=
  PL3.exists_PLSI HblindWrites_PL3

/-! ## The hierarchy is strict -/

/-- PL-1 ⊋ PL-2 ⊋ PL-2+ ⊋ PL-3 (and PL-2+ ⊋ PL-SI-at-some-times ⊄ PL-3). -/
theorem hierarchy_strict :
    (∃ H : History Nat Nat, H.PL1 ∧ ¬ H.PL2) ∧
    (∃ H : History Nat Nat, H.PL2 ∧ ¬ H.PL2plus) ∧
    (∃ H : History Nat Nat, H.PL2plus ∧ ¬ H.PL3) ∧
    (∃ (H : History Nat Nat) (τ : TimeOrder H), H.PLSI τ ∧ ¬ H.PL3) ∧
    (∃ (H : History Nat Nat) (τ : TimeOrder H), H.PL3 ∧ ¬ H.PLSI τ) :=
  ⟨⟨_, HdirtyRead_PL1, HdirtyRead_not_PL2⟩,
   ⟨_, HreadSkew_PL2, HreadSkew_not_PL2plus⟩,
   ⟨_, HwriteSkew_PL2plus, HwriteSkew_not_PL3⟩,
   ⟨_, _, HwriteSkew_PLSI, HwriteSkew_not_PL3⟩,
   ⟨_, τblind, HblindWrites_PL3, HblindWrites_not_PLSI⟩⟩

end History

end Adya
