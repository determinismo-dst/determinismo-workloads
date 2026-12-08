import Adya.Phenomena
import Adya.TopoSort

/-!
# PL-3 is (conflict-)serializability

Thesis, Section 3.4: "PL-3 provides conflict-serializability". The thesis does not prove this; it
cites the multi-version serializability theorem of Bernstein, Hadzilacos and Goodman [BHG87]
and Gray and Reuter [GR93]. Here it is proved for Adya's histories.

## What "serializable" means here

A *serial order* is a strict total order `lt` on the committed transactions such that running
them one after the other in that order explains the history:

* versions are installed in serial order (`x_a ≪ x_b` implies `a` before `b`);
* every read a committed transaction makes of *another* transaction's data returns what the
  serial run would give it: the final version of a committed transaction that comes earlier,
  and no other earlier transaction installed a later version of that object in between.

(Reads of a transaction's own writes are not constrained: the model does not keep the order of
events inside a transaction.) This is the multi-version "view" of a serial history with the
given version order, i.e. conflict-serializability with respect to `≪`.

## The theorem

`PL3_iff_serializable`: a history satisfies PL-3 (no G1, no G2) exactly when it has a serial
order.

* (⇐) Every DSG edge points forward in a serial order, so there is no cycle (no G1c, no G2), and
  reads only see committed final versions (no G1a, G1b).
* (⇒) No G1c and no G2 make the DSG acyclic (`dsg_acyclic_iff`); a topological sort of it
  (`exists_rank`) is the serial order. The work is in showing reads see the latest preceding
  version: a later version, installed by a transaction ordered before the reader, would give an
  anti-dependency edge pointing backwards.
-/

open Relation

namespace Adya

namespace History

variable {T O : Type}

/-- A serial order that explains the history `H`. -/
structure SerialOrder (H : History T O) where
  /-- `lt a b`: `a` runs before `b`. -/
  lt : T → T → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, H.Committed a → H.Committed b → a ≠ b → lt a b ∨ lt b a
  /-- Versions are installed in serial order. -/
  vo : ∀ x a b, H.VO x a b → lt a b
  /-- A read of another transaction's data returns the latest version installed before the
  reader runs. -/
  reads : ∀ r x w k, H.Committed r → H.rd r x w k → w ≠ r →
    H.Committed w ∧ k = H.final w x ∧ lt w r ∧
      ∀ w', H.Installs w' x → lt w' r → w' = w ∨ H.VO x w' w

/-- `H` is serializable: some serial order explains it. -/
def Serializable (H : History T O) : Prop := Nonempty (SerialOrder H)

variable {H : History T O}

/-- In a serial order every DSG edge points forward. -/
theorem SerialOrder.conf_lt (S : SerialOrder H) {a b : T} (h : H.Conf a b) : S.lt a b := by
  rcases h with (⟨-, x, hn⟩ | ⟨hne, hb, x, hw, hr⟩) | ⟨hne, ha, x, w, ⟨hw, hr⟩, hn⟩
  · exact S.vo x a b hn.1
  · exact (S.reads b x a _ hb hr hne).2.2.1
  · by_cases hwa : w = a
    · subst hwa; exact S.vo x w b hn.1
    · obtain ⟨-, -, -, hlatest⟩ := S.reads a x w _ ha hr hwa
      rcases S.total a b ha hn.1.2.1.1 hne with h | h
      · exact h
      · rcases hlatest b hn.1.2.1 h with rfl | h'
        · exact absurd rfl hn.ne
        · exact (VO.asymm h' hn.1).elim

theorem SerialOrder.transGen_lt (S : SerialOrder H) {a b : T} (h : TransGen H.Conf a b) :
    S.lt a b := by
  induction h with
  | single h => exact S.conf_lt h
  | tail _ h ih => exact S.trans _ _ _ ih (S.conf_lt h)

/-- (⇐) A serializable history satisfies PL-3. -/
theorem PL3_of_serializable (h : H.Serializable) : H.PL3 := by
  obtain ⟨S⟩ := h
  have hac : ∀ a, ¬ TransGen H.Conf a a := fun a ha => S.irrefl a (S.transGen_lt ha)
  obtain ⟨h1c, h2⟩ := dsg_acyclic_iff.mp hac
  refine ⟨?_, h2⟩
  rintro (⟨r, x, w, k, hr, hrd, hw⟩ | ⟨r, x, w, k, hr, hne, hrd, hk⟩ | h1c')
  · by_cases hwr : w = r
    · subst hwr; exact hw hr
    · exact hw (S.reads r x w k hr hrd hwr).1
  · exact hk (S.reads r x w k hr hrd (Ne.symm hne)).2.1
  · exact h1c h1c'

/-- A serial order exists for any acyclic relation that contains every DSG edge (and only
relates committed transactions), provided there are no aborted or intermediate reads; it can be
chosen to extend that relation. With the DSG itself this is PL-3 ⇒ serializable; with extra
edges (real time, in `MoreLevels.lean`) it gives stronger orders. -/
theorem exists_serialOrder_extending (R : T → T → Prop) (hconf : ∀ a b, H.Conf a b → R a b)
    (hcomm : ∀ a b, R a b → H.Committed a ∧ H.Committed b) (hac : ∀ a, ¬ TransGen R a a)
    (hG1a : ¬ H.G1a) (hG1b : ¬ H.G1b) : ∃ S : SerialOrder H, ∀ a b, R a b → S.lt a b := by
  obtain ⟨f, hf, hinj⟩ := exists_rank R hac H.txns hcomm
  have hfT : ∀ a b, TransGen H.Conf a b → f a < f b := fun a b h =>
    TG.irrefl_of_rank f (fun x y h => hf x y (hconf x y h)) h
  have hvo : ∀ x a b, H.VO x a b → f a < f b := fun x a b h =>
    hfT a b (TG.mono (fun _ _ h => Dep.conf (WW.dep h)) (VO.ww_chain h))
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
    reads := ?_ }, fun a b h => hf a b h⟩
  intro r x w k hr hrd hwr
  have hwc : H.Committed w := Classical.byContradiction fun hc => hG1a ⟨r, x, w, k, hr, hrd, hc⟩
  have hk : k = H.final w x :=
    Classical.byContradiction fun hk => hG1b ⟨r, x, w, k, hr, Ne.symm hwr, hrd, hk⟩
  have hinst : H.Installs w x := ⟨hwc, H.rd_writes hrd⟩
  have hreads : H.ReadsInst r x w := ⟨hinst, hk ▸ hrd⟩
  have hwr_edge : H.WR w r := ⟨hwr, hr, x, hreads⟩
  refine ⟨hwc, hk, hf _ _ (hconf _ _ (Dep.conf (WR.dep hwr_edge))), ?_⟩
  intro w' hw' hlt
  by_cases heq : w' = w
  · exact Or.inl heq
  · rcases VO.total hw' hinst heq with h | h
    · exact Or.inr h
    · exfalso
      obtain ⟨n, hn, hnw'⟩ := VO.exists_next h
      have hle : f n ≤ f w' := by
        rcases hnw' with rfl | h'
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (hvo x _ _ h')
      by_cases hnr : n = r
      · subst hnr; exact absurd hlt (Nat.not_lt.mpr hle)
      · have hrw : H.RW r n := ⟨Ne.symm hnr, hr, x, w, hreads, hn⟩
        have := hf _ _ (hconf _ _ (RW.conf hrw))
        omega

/-- (⇒) A history satisfying PL-3 is serializable. -/
theorem serializable_of_PL3 (h : H.PL3) : H.Serializable := by
  obtain ⟨hG1, hG2⟩ := h
  have hac : ∀ a, ¬ TransGen H.Conf a a :=
    dsg_acyclic_iff.mpr ⟨fun h => hG1 (Or.inr (Or.inr h)), hG2⟩
  obtain ⟨S, -⟩ := exists_serialOrder_extending H.Conf (fun _ _ h => h) (fun _ _ h => h.committed)
    hac (fun h => hG1 (Or.inl h)) (fun h => hG1 (Or.inr (Or.inl h)))
  exact ⟨S⟩

/-- **PL-3 is serializability** (thesis §3.4, cited there from [BHG87]). -/
theorem PL3_iff_serializable : H.PL3 ↔ H.Serializable :=
  ⟨serializable_of_PL3, PL3_of_serializable⟩

end History

end Adya
