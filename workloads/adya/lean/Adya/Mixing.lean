import Adya.Flexibility
import Adya.Serializability

/-!
# Mixed histories and the Mixing Theorem (Section 3.3)

Real systems let each transaction choose its isolation level. The thesis handles such *mixed*
histories with the **mixed serialization graph** MSG(H), which keeps only the edges that matter
at the level of the transaction they constrain:

* write-dependency edges, always (every level, PL-1 included, proscribes G0);
* read-dependency edges *into* a PL-2 or PL-3 transaction (those may not read uncommitted or
  inconsistent data);
* anti-dependency edges *out of* a PL-3 transaction (only PL-3 protects against having what it
  read overwritten).

**Definition 10.** H is *mixing-correct* if MSG(H) is acyclic and no PL-2 or PL-3 transaction
reads an aborted or intermediate version (no G1a, G1b for them).

**Mixing Theorem.** If H is mixing-correct, each transaction is provided the guarantees of its
level. The thesis states this informally. Here it is made precise, and proved in both directions
(`mixingCorrect_iff`): H is mixing-correct exactly when there is **one serial order of the
committed transactions** in which

* versions are installed in order (as PL-1 asks);
* every PL-2 or PL-3 transaction reads only final versions of committed transactions that come
  before it (as PL-2 asks);
* every PL-3 transaction reads exactly what it would read if the transactions ran one at a time
  in that order (as PL-3 asks).

When every transaction has the same level, mixing-correctness is that level
(`mixingCorrect_all_pl1/2/3`). And the thesis's argument that lock-based systems produce
mixing-correct histories is proved too (`mixingCorrect_of_locking`): long write locks for
everybody (no P0), short read locks for PL-2 and PL-3 readers (no P1 for them), long read locks
for PL-3 readers (no P2 for them).

The thesis also warns (with H_mixing) that a mixing-correct history may still show a PL-3
transaction a state that violates an application invariant, because a lower-level transaction
wrote inconsistent data; that is a statement about values, outside this model.
-/

open Relation

namespace Adya

namespace History

/-- The isolation level a transaction asks for. -/
inductive Level
  | pl1
  | pl2
  | pl3
  deriving DecidableEq, Repr

variable {T O : Type} (H : History T O) (lv : T → Level)

/-- **MSG(H)**: write-dependencies; read-dependencies into PL-2/PL-3 transactions;
anti-dependencies out of PL-3 transactions. -/
def MSG (a b : T) : Prop := H.WW a b ∨ (H.WR a b ∧ lv b ≠ .pl1) ∨ (H.RW a b ∧ lv a = .pl3)

/-- An aborted read by a PL-2 or PL-3 transaction. -/
def G1aMixed : Prop := ∃ r x w k, H.Committed r ∧ lv r ≠ .pl1 ∧ H.rd r x w k ∧ ¬ H.Committed w

/-- An intermediate read by a PL-2 or PL-3 transaction. -/
def G1bMixed : Prop :=
  ∃ r x w k, H.Committed r ∧ lv r ≠ .pl1 ∧ r ≠ w ∧ H.rd r x w k ∧ k ≠ H.final w x

/-- **Definition 10, mixing-correct.** -/
def MixingCorrect : Prop := ¬ H.G1aMixed lv ∧ ¬ H.G1bMixed lv ∧ ∀ a, ¬ TransGen (H.MSG lv) a a

/-- One serial order explaining every transaction at its own level. -/
structure MixedSerialOrder where
  lt : T → T → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, H.Committed a → H.Committed b → a ≠ b → lt a b ∨ lt b a
  /-- PL-1: versions are installed in order. -/
  vo : ∀ x a b, H.VO x a b → lt a b
  /-- PL-2: reads see final committed versions of earlier transactions. -/
  reads2 : ∀ r x w k, H.Committed r → lv r ≠ .pl1 → H.rd r x w k → w ≠ r →
    H.Committed w ∧ k = H.final w x ∧ lt w r
  /-- PL-3: reads see the latest such version. -/
  reads3 : ∀ r x w k, H.Committed r → lv r = .pl3 → H.rd r x w k → w ≠ r →
    ∀ w', H.Installs w' x → lt w' r → w' = w ∨ H.VO x w' w

variable {H lv}

theorem MSG.committed {a b : T} (h : H.MSG lv a b) : H.Committed a ∧ H.Committed b := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h.committed
  · exact h.committed
  · exact h.committed

theorem MixedSerialOrder.msg_lt (S : MixedSerialOrder H lv) {a b : T} (h : H.MSG lv a b) :
    S.lt a b := by
  rcases h with ⟨-, x, hn⟩ | ⟨⟨hne, hb, x, hw, hr⟩, hlv⟩ | ⟨⟨hne, ha, x, w, ⟨hw, hr⟩, hn⟩, hlv⟩
  · exact S.vo x a b hn.1
  · exact (S.reads2 b x a _ hb hlv hr hne).2.2
  · by_cases hwa : w = a
    · subst hwa; exact S.vo x w b hn.1
    · rcases S.total a b ha hn.1.2.1.1 hne with h | h
      · exact h
      · rcases S.reads3 a x w _ ha hlv hr hwa b hn.1.2.1 h with rfl | h'
        · exact absurd rfl hn.ne
        · exact (VO.asymm h' hn.1).elim

/-- **The Mixing Theorem**, made precise: mixing-correct histories are exactly those with one
serial order that explains every transaction at its own level. -/
theorem mixingCorrect_iff : H.MixingCorrect lv ↔ Nonempty (MixedSerialOrder H lv) := by
  constructor
  · rintro ⟨h1a, h1b, hac⟩
    obtain ⟨f, hf, hinj⟩ := exists_rank (H.MSG lv) hac H.txns (fun _ _ h => h.committed)
    have hvo : ∀ x a b, H.VO x a b → f a < f b := fun x a b h =>
      TG.irrefl_of_rank f (fun _ _ h => hf _ _ (Or.inl h)) (VO.ww_chain h)
    have hr2 : ∀ r x w k, H.Committed r → lv r ≠ .pl1 → H.rd r x w k → w ≠ r →
        H.Committed w ∧ k = H.final w x ∧ H.ReadsInst r x w := by
      intro r x w k hr hlv hrd hwr
      have hwc : H.Committed w :=
        Classical.byContradiction fun hc => h1a ⟨r, x, w, k, hr, hlv, hrd, hc⟩
      have hk : k = H.final w x :=
        Classical.byContradiction fun hk => h1b ⟨r, x, w, k, hr, hlv, Ne.symm hwr, hrd, hk⟩
      exact ⟨hwc, hk, ⟨hwc, H.rd_writes hrd⟩, hk ▸ hrd⟩
    refine ⟨{
      lt := fun a b => f a < f b
      irrefl := fun a => Nat.lt_irrefl _
      trans := fun a b c h₁ h₂ => Nat.lt_trans h₁ h₂
      total := fun a b ha hb hne => by
        rcases Nat.lt_trichotomy (f a) (f b) with h | h | h
        · exact Or.inl h
        · exact absurd (hinj a b ha hb h) hne
        · exact Or.inr h
      vo := hvo
      reads2 := fun r x w k hr hlv hrd hwr => by
        obtain ⟨hwc, hk, hri⟩ := hr2 r x w k hr hlv hrd hwr
        exact ⟨hwc, hk, hf _ _ (Or.inr (Or.inl ⟨⟨hwr, hr, x, hri⟩, hlv⟩))⟩
      reads3 := ?_ }⟩
    intro r x w k hr hlv3 hrd hwr w' hw' hlt
    have hlv : lv r ≠ .pl1 := by rw [hlv3]; decide
    obtain ⟨-, -, hri⟩ := hr2 r x w k hr hlv hrd hwr
    by_cases heq : w' = w
    · exact Or.inl heq
    · rcases VO.total hw' hri.1 heq with h | h
      · exact Or.inr h
      · exfalso
        obtain ⟨n, hn, hnw'⟩ := VO.exists_next h
        have hle : f n ≤ f w' := by
          rcases hnw' with rfl | h'
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (hvo x _ _ h')
        by_cases hnr : n = r
        · subst hnr; exact absurd hlt (Nat.not_lt.mpr hle)
        · have := hf _ _ (Or.inr (Or.inr ⟨⟨Ne.symm hnr, hr, x, w, hri, hn⟩, hlv3⟩))
          omega
  · rintro ⟨S⟩
    refine ⟨?_, ?_, fun a ha => ?_⟩
    · rintro ⟨r, x, w, k, hr, hlv, hrd, hw⟩
      by_cases hwr : w = r
      · subst hwr; exact hw hr
      · exact hw (S.reads2 r x w k hr hlv hrd hwr).1
    · rintro ⟨r, x, w, k, hr, hlv, hne, hrd, hk⟩
      exact hk (S.reads2 r x w k hr hlv hrd (Ne.symm hne)).2.1
    · have : ∀ {a b : T}, TransGen (H.MSG lv) a b → S.lt a b := by
        intro a b hab
        induction hab with
        | single h => exact S.msg_lt h
        | tail _ h ih => exact S.trans _ _ _ ih (S.msg_lt h)
      exact S.irrefl a (this ha)

/-! ## Homogeneous histories -/

theorem mixingCorrect_all_pl3 : H.MixingCorrect (fun _ => .pl3) ↔ H.PL3 := by
  have hmsg : ∀ a b, H.MSG (fun _ => .pl3) a b ↔ H.Conf a b := by
    intro a b
    simp only [MSG, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  constructor
  · rintro ⟨h1a, h1b, hac⟩
    refine PL3_of_acyclic ?_ ?_ (fun a ha => hac a (TG.mono (fun x y h => (hmsg x y).mpr h) ha))
    · rintro ⟨r, x, w, k, hr, hrd, hw⟩; exact h1a ⟨r, x, w, k, hr, by simp, hrd, hw⟩
    · rintro ⟨r, x, w, k, hr, hne, hrd, hk⟩; exact h1b ⟨r, x, w, k, hr, by simp, hne, hrd, hk⟩
  · rintro ⟨hG1, hG2⟩
    have hac := dsg_acyclic_iff.mpr ⟨fun h => hG1 (Or.inr (Or.inr h)), hG2⟩
    refine ⟨?_, ?_, fun a ha => hac a (TG.mono (fun x y h => (hmsg x y).mp h) ha)⟩
    · rintro ⟨r, x, w, k, hr, -, hrd, hw⟩; exact hG1 (Or.inl ⟨r, x, w, k, hr, hrd, hw⟩)
    · rintro ⟨r, x, w, k, hr, -, hne, hrd, hk⟩; exact hG1 (Or.inr (Or.inl ⟨r, x, w, k, hr, hne, hrd, hk⟩))

theorem mixingCorrect_all_pl2 : H.MixingCorrect (fun _ => .pl2) ↔ H.PL2 := by
  have hmsg : ∀ a b, H.MSG (fun _ => .pl2) a b ↔ H.Dep a b := by
    intro a b
    simp only [MSG, ne_eq, reduceCtorEq, not_false_eq_true, and_true, and_false, or_false]
    rfl
  constructor
  · rintro ⟨h1a, h1b, hac⟩ (⟨r, x, w, k, hr, hrd, hw⟩ | ⟨r, x, w, k, hr, hne, hrd, hk⟩ | ⟨a, ha⟩)
    · exact h1a ⟨r, x, w, k, hr, by simp, hrd, hw⟩
    · exact h1b ⟨r, x, w, k, hr, by simp, hne, hrd, hk⟩
    · exact hac a (TG.mono (fun x y h => (hmsg x y).mpr h) ha)
  · intro hG1
    refine ⟨?_, ?_, fun a ha => hG1 (Or.inr (Or.inr ⟨a, TG.mono (fun x y h => (hmsg x y).mp h) ha⟩))⟩
    · rintro ⟨r, x, w, k, hr, -, hrd, hw⟩; exact hG1 (Or.inl ⟨r, x, w, k, hr, hrd, hw⟩)
    · rintro ⟨r, x, w, k, hr, -, hne, hrd, hk⟩; exact hG1 (Or.inr (Or.inl ⟨r, x, w, k, hr, hne, hrd, hk⟩))

theorem mixingCorrect_all_pl1 : H.MixingCorrect (fun _ => .pl1) ↔ H.PL1 := by
  have hmsg : ∀ a b, H.MSG (fun _ => .pl1) a b ↔ H.WW a b := by
    intro a b
    simp [MSG]
  constructor
  · rintro ⟨-, -, hac⟩ ⟨a, ha⟩
    exact hac a (TG.mono (fun x y h => (hmsg x y).mpr h) ha)
  · intro h
    refine ⟨fun ⟨_, _, _, _, _, h', _⟩ => h' rfl, fun ⟨_, _, _, _, _, h', _⟩ => h' rfl, ?_⟩
    exact fun a ha => h ⟨a, TG.mono (fun x y h => (hmsg x y).mp h) ha⟩

/-! ## Lock-based mixed histories are mixing-correct -/

variable (E : Execution H)

/-- No P1 for readers at PL-2 or PL-3 (short read locks). -/
def NoP1Mixed : Prop := ∀ i j x w k k', lv j ≠ .pl1 → i ≠ j → k < H.nw i x → H.rd j x w k' →
  E.wtime i x k < E.rtime j x w k' → E.etime i < E.rtime j x w k'

/-- No P2 for readers at PL-3 (long read locks). -/
def NoP2Mixed : Prop := ∀ i j x w k k', lv i = .pl3 → i ≠ j → H.rd i x w k → k' < H.nw j x →
  E.rtime i x w k < E.wtime j x k' → E.etime i < E.wtime j x k'

variable {E}

/-- **Lock-based mixed histories are mixing-correct** (the thesis's argument in §3.3): with
single-version storage, long write locks for all, short read locks for PL-2/PL-3 readers and
long read locks for PL-3 readers, every MSG edge goes forward in end time. -/
theorem mixingCorrect_of_locking (h0 : NoP0 E) (h1 : NoP1Mixed (lv := lv) E)
    (h2 : NoP2Mixed (lv := lv) E) (sv : SingleVersion E) : H.MixingCorrect lv := by
  have hmsg : ∀ a b, H.MSG lv a b → E.etime a < E.etime b := by
    rintro a b (h | ⟨⟨hne, -, x, ha, hr⟩, hlv⟩ | ⟨⟨hne, -, x, w, ⟨hw, hr⟩, hn⟩, hlv⟩)
    · exact ww_etime h0 sv h
    · have := h1 a b x a _ _ hlv hne ha.final_lt hr (E.read_after_write b x a _ hr)
      have := E.read_before_end b x a _ hr
      omega
    · by_cases hwa : w = a
      · subst hwa
        exact TG.irrefl_of_rank E.etime (fun _ _ h => ww_etime h0 sv h) (VO.ww_chain hn.1)
      · have hb := hn.1.2.1
        have := h2 a b x w _ _ hlv hne hr hb.final_lt (sv.latest a x w _ b hr hwa hn.1)
        have := E.write_before_end b x _ hb.final_lt
        omega
  refine ⟨?_, ?_, fun a ha => Nat.lt_irrefl _ (TG.irrefl_of_rank E.etime hmsg ha)⟩
  · rintro ⟨r, x, w, k, hr, hlv, hrd, hw⟩
    have hwr : w ≠ r := by rintro rfl; exact hw hr
    have h₁ := sv.undo r x w k hrd hwr hw
    have h₂ := h1 w r x w k k hlv hwr (H.rd_valid hrd) hrd (E.read_after_write r x w k hrd)
    omega
  · rintro ⟨r, x, w, k, -, hlv, hne, hrd, hk⟩
    have hlt := H.rd_valid hrd
    have hfin : H.final w x < H.nw w x := by simp only [final]; omega
    have hkf : k < H.final w x := by simp only [final] at hk ⊢; omega
    have h₁ := sv.latest_own r x w k _ hrd (Ne.symm hne) hkf hfin
    have h₂ := h1 w r x w k k hlv (Ne.symm hne) hlt hrd (E.read_after_write r x w k hrd)
    have h₃ := E.write_before_end w x _ hfin
    omega

end History

end Adya
