import Adya.MoreLevels

/-!
# Basic consistency (Section 4.1.2)

**Definition 11 (basic consistency, after Weihl).** A transaction has basic consistency if the
values it reads are the same as if it had run after a serial execution of some subset of the
committed update transactions, each update transaction executing the same steps as in the
actual history.

**Theorem (§4.1.2).** If all update transactions are serializable, a transaction has basic
consistency iff it commits with at least PL-2+ guarantees. The thesis argues sufficiency in
prose and necessity by example (G1a, G1b and G-single can each break basic consistency).

Here, with values replaced by versions (two reads see the same value when they see the same
version):

* `basicConsistent_of_noGSingle`: **sufficiency**, per transaction. If the update transactions
  are serializable, and `Tq` reads only final committed versions, is on no G1c cycle, and is the
  source of no G-single cycle's anti-dependency, then `Tq` has basic consistency. The subset is
  the update transactions `Tq` depends on, in the updates' serial order. (Excluding G1c matters
  here for the same reason as in Theorem 2+: see `PL2Plus.lean`.)
* `PL2plus.basicConsistent`: under PL-2+, every committed transaction has basic consistency.
* `basic_consistency_needs_PL2plus`: **necessity**, by example, as in the thesis: in read skew
  (G-single, update transactions serializable, PL-2 holds) and in a dirty read (G1a), the reader
  has no basic consistency.
-/

open Relation

namespace Adya

namespace History

variable {T O : Type} (H : History T O)

/-- The update transactions are serializable: a strict total order on the committed
transactions, extending the version order, in which every read of an *update* transaction sees
the latest version before it. -/
structure UpdSerialOrder where
  lt : T → T → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, H.Committed a → H.Committed b → a ≠ b → lt a b ∨ lt b a
  vo : ∀ x a b, H.VO x a b → lt a b
  reads : ∀ r x w k, H.Committed r → H.Update r → H.rd r x w k → w ≠ r →
    H.Committed w ∧ k = H.final w x ∧ lt w r ∧
      ∀ w', H.Installs w' x → lt w' r → w' = w ∨ H.VO x w' w

/-- A witness of **basic consistency** for `q`: a set `S` of committed update transactions (not
containing `q`) and a serial order of `S` such that every member of `S` reads what it read in
the history, and `q` reads the final state of that serial run. -/
structure BasicWitness (q : T) where
  S : T → Prop
  lt : T → T → Prop
  S_upd : ∀ s, S s → H.Committed s ∧ H.Update s
  q_not : ¬ S q
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, S a → S b → a ≠ b → lt a b ∨ lt b a
  /-- Each member of `S` executes the same steps: its reads of others' data return the latest
  version written before it in the serial run. -/
  same_steps : ∀ s x w k, S s → H.rd s x w k → w ≠ s →
    S w ∧ k = H.final w x ∧ lt w s ∧ ∀ w', S w' → 0 < H.nw w' x → lt w' s → w' = w ∨ lt w' w
  /-- `q` reads the state after the whole serial run of `S`. -/
  reads : ∀ x w k, H.rd q x w k → w ≠ q →
    S w ∧ k = H.final w x ∧ ∀ w', S w' → 0 < H.nw w' x → w' = w ∨ lt w' w

/-- **Basic consistency** for `q`. -/
def BasicConsistent (q : T) : Prop := Nonempty (H.BasicWitness q)

variable {H}

/-- **Sufficiency.** -/
theorem basicConsistent_of_noGSingle (U : H.UpdSerialOrder) {q : T} (hq : H.Committed q)
    (h1a : ∀ x w k, H.rd q x w k → H.Committed w)
    (h1b : ∀ x w k, w ≠ q → H.rd q x w k → k = H.final w x)
    (h1c : ¬ TransGen H.Dep q q)
    (hs : ¬ ∃ u, H.RW q u ∧ Star H.Dep u q) : H.BasicConsistent q := by
  -- `S`: the update transactions `q` depends on
  refine ⟨{
    S := fun s => H.Update s ∧ TransGen H.Dep s q
    lt := U.lt
    S_upd := fun s hs => ⟨(TG.cases_head hs.2).elim fun _ h => h.1.committed.1, hs.1⟩
    q_not := fun h => h1c h.2
    irrefl := U.irrefl
    trans := U.trans
    total := fun a b ha hb hne => U.total a b
      ((TG.cases_head ha.2).elim fun _ h => h.1.committed.1)
      ((TG.cases_head hb.2).elim fun _ h => h.1.committed.1) hne
    same_steps := ?_
    reads := ?_ }⟩
  · rintro s x w k ⟨hsu, hsq⟩ hrd hws
    have hsc : H.Committed s := (TG.cases_head hsq).elim fun _ h => h.1.committed.1
    obtain ⟨hwc, hk, hlt, hlatest⟩ := U.reads s x w k hsc hsu hrd hws
    have hinst : H.Installs w x := ⟨hwc, H.rd_writes hrd⟩
    have hwr : H.WR w s := ⟨hws, hsc, x, hinst, hk ▸ hrd⟩
    refine ⟨⟨⟨x, hinst.2⟩, TG.of_head_star (WR.dep hwr) (TG.toStar hsq)⟩, hk, hlt, ?_⟩
    rintro w' ⟨-, hw'q⟩ hw'x hw's
    have hw'c : H.Committed w' := (TG.cases_head hw'q).elim fun _ h => h.1.committed.1
    rcases hlatest w' ⟨hw'c, hw'x⟩ hw's with h | h
    · exact Or.inl h
    · exact Or.inr (U.vo x _ _ h)
  · intro x w k hrd hwq
    have hwc := h1a x w k hrd
    have hk := h1b x w k hwq hrd
    have hinst : H.Installs w x := ⟨hwc, H.rd_writes hrd⟩
    have hri : H.ReadsInst q x w := ⟨hinst, hk ▸ hrd⟩
    have hwr : H.WR w q := ⟨hwq, hq, x, hri⟩
    refine ⟨⟨⟨x, hinst.2⟩, .single (WR.dep hwr)⟩, hk, ?_⟩
    rintro w' ⟨-, hw'q⟩ hw'x
    have hw'c : H.Committed w' := (TG.cases_head hw'q).elim fun _ h => h.1.committed.1
    by_cases heq : w' = w
    · exact Or.inl heq
    · rcases VO.total ⟨hw'c, hw'x⟩ hinst heq with h | h
      · exact Or.inr (U.vo x _ _ h)
      · -- `q` depends on `w'` yet read `x_w ≪ x_w'`: a G1c or G-single cycle through `q`
        exfalso
        obtain ⟨n, hn, hnw'⟩ := VO.exists_next h
        have hnstar : Star H.Dep n w' := by
          rcases hnw' with rfl | h'
          · exact Star.refl _
          · exact TG.toStar (TG.mono (fun _ _ h => WW.dep h) (VO.ww_chain h'))
        by_cases hnq : n = q
        · subst hnq; exact h1c (TG.of_star_trans hnstar hw'q)
        · exact hs ⟨n, ⟨Ne.symm hnq, hq, x, w, hri, hn⟩, Star.trans hnstar (TG.toStar hw'q)⟩

/-- Under PL-2+ (and serializable update transactions) every committed transaction has basic
consistency. -/
theorem PL2plus.basicConsistent (h : H.PL2plus) (U : H.UpdSerialOrder) {q : T}
    (hq : H.Committed q) : H.BasicConsistent q := by
  obtain ⟨hG1, hGs⟩ := h
  refine basicConsistent_of_noGSingle U hq ?_ ?_ ?_ ?_
  · intro x w k hrd
    exact Classical.byContradiction fun hc => hG1 (Or.inl ⟨q, x, w, k, hq, hrd, hc⟩)
  · intro x w k hwq hrd
    exact Classical.byContradiction fun hk => hG1 (Or.inr (Or.inl ⟨q, x, w, k, hq, Ne.symm hwq, hrd, hk⟩))
  · exact fun h => hG1 (Or.inr (Or.inr ⟨q, h⟩))
  · rintro ⟨u, hqu, huq⟩
    exact hGs ⟨q, u, hqu, huq⟩

/-! ## Necessity, by example -/

/-- In read skew the update transactions are trivially serializable (they read nothing). -/
def HreadSkew_upd : HreadSkew.UpdSerialOrder where
  lt a b := a < b
  irrefl a := Nat.lt_irrefl a
  trans _ _ _ h₁ h₂ := Nat.lt_trans h₁ h₂
  total a b _ _ hne := by omega
  vo x a b h := (simple_vo.mp h).2.2
  reads r x w k _ hu hrd _ := by
    exfalso
    obtain ⟨hr, -, -⟩ := simple_rd.mp hrd
    have := simple_update_iff.mp hu
    simp at hr this; omega

/-- The reader of read skew (G-single) has no basic consistency: it saw `T1`'s `y1` but not
`T1`'s `x1`, and no serial order puts `T1` both before and after `T0`. -/
theorem HreadSkew_not_basicConsistent : ¬ HreadSkew.BasicConsistent 2 := by
  rintro ⟨W⟩
  -- `T2` read `x0`: `T0` is the last writer of `x` in the run, so `T1` (also in it) is before `T0`
  have h₁ := W.reads 0 0 0 (simple_rd.mpr ⟨by decide, by decide, rfl⟩) (by decide)
  have h₂ := W.reads 1 1 0 (simple_rd.mpr ⟨by decide, by decide, rfl⟩) (by decide)
  have a := h₁.2.2 1 h₂.1 (simple_nw_pos.mpr (by decide))
  have b := h₂.2.2 0 h₁.1 (simple_nw_pos.mpr (by decide))
  rcases a with h | ha
  · exact absurd h (by decide)
  · rcases b with h | hb
    · exact absurd h (by decide)
    · exact W.irrefl 0 (W.trans _ _ _ hb ha)

def HdirtyRead_upd : HdirtyRead.UpdSerialOrder where
  lt a b := a < b
  irrefl a := Nat.lt_irrefl a
  trans _ _ _ h₁ h₂ := Nat.lt_trans h₁ h₂
  total a b _ _ hne := by omega
  vo x a b h := (simple_vo.mp h).2.2
  reads r x w k _ hu hrd _ := by
    exfalso
    obtain ⟨hr, -, -⟩ := simple_rd.mp hrd
    have := simple_update_iff.mp hu
    simp at hr this; omega

/-- The reader of a dirty read (G1a) has no basic consistency: it read an aborted version. -/
theorem HdirtyRead_not_basicConsistent : ¬ HdirtyRead.BasicConsistent 2 := by
  rintro ⟨W⟩
  have h := W.reads 0 1 0 (simple_rd.mpr ⟨by decide, by decide, rfl⟩) (by decide)
  exact absurd (W.S_upd 1 h.1).1 (by decide)

/-- **Necessity, by example**: with serializable update transactions, G-single (under PL-2) and
G1a each break basic consistency. -/
theorem basic_consistency_needs_PL2plus :
    (∃ (H : History Nat Nat) (_ : H.UpdSerialOrder) (q : Nat),
      H.Committed q ∧ H.PL2 ∧ ¬ H.BasicConsistent q) ∧
    (∃ (H : History Nat Nat) (_ : H.UpdSerialOrder) (q : Nat),
      H.Committed q ∧ H.G1a ∧ ¬ H.BasicConsistent q) :=
  ⟨⟨_, HreadSkew_upd, 2, by decide, HreadSkew_PL2, HreadSkew_not_basicConsistent⟩,
   ⟨_, HdirtyRead_upd, 2, by decide, ⟨2, 0, 1, 0, by decide, simple_rd.mpr ⟨by decide, by decide, rfl⟩,
      by decide⟩, HdirtyRead_not_basicConsistent⟩⟩

end History

end Adya
