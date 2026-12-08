import Adya.Serializability
import Adya.Build

/-!
# Predicates and phantoms (Sections 3.1.3, 3.2)

SQL reads and writes rows by condition (`WHERE dept = 'Sales'`), so the thesis models
**predicate-based operations**.

* A predicate `P` names the relations it ranges over and a condition on object versions.
* **Version set (Definition 1).** A predicate-based operation selects one version of *every*
  object in `P`'s relations (unborn and dead versions included; these never match): `Vset(P)`.
  The objects whose selected version satisfies the condition *match* `P`.
* **Predicate read-dependency (Def. 2):** `Tⱼ` performs `rⱼ(P: Vset(P))` and some version
  installed by `Tᵢ` is in `Vset(P)`.
* **Overwriting (Def. 3):** `Tⱼ` overwrites an operation on `P` if it installs `xⱼ` such that the
  selected `x_k` is earlier (`x_k ≪ xⱼ`) and exactly one of `x_k`, `xⱼ` matches `P`: `Tⱼ`
  changes the set of matched objects. **Predicate anti-dependency (Def. 4):** `Tⱼ` overwrites a
  predicate read of `Tᵢ`. **Predicate write-dependency (Def. 5):** `Tⱼ` overwrites a predicate
  write of `Tᵢ`, or performs a predicate write whose version set contains a version of `Tᵢ`.
* G0–G2 now count predicate edges too; **G2-item** counts cycles with at least one *item*
  anti-dependency. **PL-2.99** proscribes G1 and G2-item, so it allows **phantoms** (cycles whose
  anti-dependencies are all predicate ones); **PL-3** proscribes G1 and G2.
* **G1-predB** (non-atomic predicate reads with respect to transactions): `Tᵢ` overwrites
  `Tⱼ`'s predicate read, yet some version of `Tᵢ` is in that read's version set. **PL-2″**
  proscribes G1 and G1-predB.

This file builds predicate histories on top of item histories (`PHistory`) and proves:

* **conservativity** (`PL3_iff_of_noPred`, `PL299_iff_of_noPred`): with no predicate
  operations, every level is the item level of `Phenomena.lean`;
* the hierarchy PL-3 ⇒ PL-2.99 ⇒ PL-2 ⇒ PL-1, and PL-2″ ⇒ PL-2;
* **PL-3 gives a serial order that also explains predicate reads** (`serial_of_PL3`): in it,
  every committed transaction's item reads see the latest versions, and every predicate read
  sees the same *matches* as the state just before the reader runs. (The converse fails: a later
  version that restores the match makes the state agree while a predicate anti-dependency still
  points backwards; conflict-based PL-3 is stricter than state-based serializability for
  predicates.)
* the thesis's examples: **H_phantom** is PL-2.99 but not PL-3 (`Hphantom_PL299`,
  `Hphantom_not_PL3`); **H_atomicreads** is PL-2 but not PL-2″.

G1-predA (PL-2′) is not formalized: it depends on the order of the item writes a predicate
write generates, which this model does not keep.
-/

open Relation

namespace Adya

/-- An Adya history with predicate-based reads and writes. `P` is the type of predicates. -/
structure PHistory (T O P : Type) extends History T O where
  /-- `inRel p x`: object `x` belongs to one of `p`'s relations. -/
  inRel : P → O → Prop
  /-- `sat p x t`: the version of `x` installed by `t` satisfies `p`'s condition. -/
  sat : P → O → T → Prop
  /-- `prd t p V`: `t` performed a predicate read of `p` with version set `V` (for each object,
  the writer and index of the selected version). -/
  prd : T → P → (O → T × Nat) → Prop
  /-- `pwr t p V`: `t` performed a predicate write (update or delete) of `p` with version set `V`. -/
  pwr : T → P → (O → T × Nat) → Prop

namespace PHistory

variable {T O P : Type} (H : PHistory T O P)

/-- The selected version of `x` in `V` is the installed `x_k`. -/
def SelInst (V : O → T × Nat) (x : O) (k : T) : Prop :=
  V x = (k, H.final k x) ∧ H.Installs k x

/-- **Overwriting (Def. 3)**: `j` installs a later version of an object of the version set that
changes whether it matches `p`. -/
def Overwrites (j : T) (p : P) (V : O → T × Nat) : Prop :=
  ∃ x k, H.inRel p x ∧ H.SelInst V x k ∧ H.VO x k j ∧ (H.sat p x k ↔ ¬ H.sat p x j)

/-- **Predicate read-dependency (Def. 2)**, `i →wr j`. -/
def PWR (i j : T) : Prop :=
  i ≠ j ∧ H.Committed j ∧ ∃ p V, H.prd j p V ∧ ∃ x, H.inRel p x ∧ H.SelInst V x i

/-- **Predicate anti-dependency (Def. 4)**, `i →rw j`. -/
def PRW (i j : T) : Prop := i ≠ j ∧ H.Committed i ∧ ∃ p V, H.prd i p V ∧ H.Overwrites j p V

/-- **Predicate write-dependency (Def. 5)**, `i →ww j`. -/
def PWW (i j : T) : Prop :=
  i ≠ j ∧ H.Committed i ∧ H.Committed j ∧
    ((∃ p V, H.pwr i p V ∧ H.Overwrites j p V) ∨
     (∃ q V, H.pwr j q V ∧ ∃ x, H.inRel q x ∧ H.SelInst V x i))

/-- All write-dependencies. -/
def AWW (i j : T) : Prop := H.WW i j ∨ H.PWW i j
/-- All read-dependencies. -/
def AWR (i j : T) : Prop := H.WR i j ∨ H.PWR i j
/-- All anti-dependencies. -/
def ARW (i j : T) : Prop := H.RW i j ∨ H.PRW i j
/-- All dependencies. -/
def ADep (i j : T) : Prop := H.AWW i j ∨ H.AWR i j
/-- All DSG edges. -/
def AConf (i j : T) : Prop := H.ADep i j ∨ H.ARW i j

/-- A predicate operation selected a version of an aborted transaction. -/
def PredAborted : Prop :=
  ∃ r p V x, H.Committed r ∧ (H.prd r p V ∨ H.pwr r p V) ∧ H.inRel p x ∧
    (V x).1 ≠ r ∧ ¬ H.Committed (V x).1

/-- A predicate operation selected an intermediate version of another transaction. -/
def PredIntermediate : Prop :=
  ∃ r p V x, H.Committed r ∧ (H.prd r p V ∨ H.pwr r p V) ∧ H.inRel p x ∧
    (V x).1 ≠ r ∧ (V x).2 ≠ H.final (V x).1 x

def G0 : Prop := ∃ a, TransGen H.AWW a a
def G1a : Prop := H.toHistory.G1a ∨ H.PredAborted
def G1b : Prop := H.toHistory.G1b ∨ H.PredIntermediate
def G1c : Prop := ∃ a, TransGen H.ADep a a
def G1 : Prop := H.G1a ∨ H.G1b ∨ H.G1c
/-- **G2**: a cycle with one or more anti-dependency edges, item or predicate. -/
def G2 : Prop := ∃ a b, H.ARW a b ∧ Star H.AConf b a
/-- **G2-item**: a cycle with one or more *item* anti-dependency edges. -/
def G2item : Prop := ∃ a b, H.RW a b ∧ Star H.AConf b a
/-- **G1-predB**: `Tᵢ` overwrites `Tⱼ`'s predicate read whose version set contains a version
of `Tᵢ`. -/
def G1predB : Prop :=
  ∃ i j p V, i ≠ j ∧ H.Committed i ∧ H.Committed j ∧ H.prd j p V ∧ H.Overwrites i p V ∧
    ∃ x, H.inRel p x ∧ (V x).1 = i

def PL1 : Prop := ¬ H.G0
def PL2 : Prop := ¬ H.G1
def PL2dd : Prop := ¬ H.G1 ∧ ¬ H.G1predB
def PL299 : Prop := ¬ H.G1 ∧ ¬ H.G2item
def PL3 : Prop := ¬ H.G1 ∧ ¬ H.G2

variable {H}

/-! ## Basic facts -/

theorem Overwrites.installs {j : T} {p : P} {V : O → T × Nat} (h : H.Overwrites j p V) :
    ∃ x, H.Installs j x := by
  obtain ⟨x, k, -, -, hvo, -⟩ := h
  exact ⟨x, hvo.2.1⟩

theorem AConf.committed {a b : T} (h : H.AConf a b) : H.Committed a ∧ H.Committed b := by
  rcases h with (h | h) | h
  · rcases h with h | ⟨-, ha, hb, -⟩
    · exact h.committed
    · exact ⟨ha, hb⟩
  · rcases h with h | ⟨-, hb, p, V, -, x, -, hsel⟩
    · exact h.committed
    · exact ⟨hsel.2.1, hb⟩
  · rcases h with h | ⟨-, ha, p, V, -, ho⟩
    · exact h.committed
    · obtain ⟨x, hx⟩ := ho.installs; exact ⟨ha, hx.1⟩

theorem ADep.aconf {a b : T} (h : H.ADep a b) : H.AConf a b := Or.inl h

/-! ## Hierarchy -/

theorem PL3.PL299 (h : H.PL3) : H.PL299 :=
  ⟨h.1, fun ⟨a, b, hab, hba⟩ => h.2 ⟨a, b, Or.inl hab, hba⟩⟩

theorem PL299.PL2 (h : H.PL299) : H.PL2 := h.1

theorem PL2.PL1 (h : H.PL2) : H.PL1 := fun ⟨a, ha⟩ =>
  h (Or.inr (Or.inr ⟨a, TG.mono (fun _ _ h => Or.inl h) ha⟩))

theorem PL2dd.PL2 (h : H.PL2dd) : H.PL2 := h.1

/-! ## Conservativity: without predicates, the item levels -/

/-- No predicate operations. -/
def NoPred (H : PHistory T O P) : Prop := (∀ t p V, ¬ H.prd t p V) ∧ ∀ t p V, ¬ H.pwr t p V

theorem aconf_iff_of_noPred (h : H.NoPred) {a b : T} : H.AConf a b ↔ H.Conf a b := by
  constructor
  · intro hc
    rcases hc with (hc | hc) | hc
    · rcases hc with hc | ⟨-, -, -, (⟨p, V, hw, -⟩ | ⟨q, V, hw, -⟩)⟩
      · exact Or.inl (Or.inl hc)
      · exact absurd hw (h.2 _ _ _)
      · exact absurd hw (h.2 _ _ _)
    · rcases hc with hc | ⟨-, -, p, V, hr, -⟩
      · exact Or.inl (Or.inr hc)
      · exact absurd hr (h.1 _ _ _)
    · rcases hc with hc | ⟨-, -, p, V, hr, -⟩
      · exact Or.inr hc
      · exact absurd hr (h.1 _ _ _)
  · rintro ((h' | h') | h')
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inl (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inl h')

theorem adep_iff_of_noPred (h : H.NoPred) {a b : T} : H.ADep a b ↔ H.Dep a b := by
  constructor
  · intro hc
    rcases hc with hc | hc
    · rcases hc with hc | ⟨-, -, -, (⟨p, V, hw, -⟩ | ⟨q, V, hw, -⟩)⟩
      · exact Or.inl hc
      · exact absurd hw (h.2 _ _ _)
      · exact absurd hw (h.2 _ _ _)
    · rcases hc with hc | ⟨-, -, p, V, hr, -⟩
      · exact Or.inr hc
      · exact absurd hr (h.1 _ _ _)
  · rintro (h' | h')
    · exact Or.inl (Or.inl h')
    · exact Or.inr (Or.inl h')

theorem G1_iff_of_noPred (h : H.NoPred) : H.G1 ↔ H.toHistory.G1 := by
  have hpa : ¬ H.PredAborted := fun ⟨_, _, _, _, _, hop, _⟩ => by
    rcases hop with hop | hop
    · exact h.1 _ _ _ hop
    · exact h.2 _ _ _ hop
  have hpi : ¬ H.PredIntermediate := fun ⟨_, _, _, _, _, hop, _⟩ => by
    rcases hop with hop | hop
    · exact h.1 _ _ _ hop
    · exact h.2 _ _ _ hop
  constructor
  · rintro ((h' | h') | (h' | h') | ⟨a, ha⟩)
    · exact Or.inl h'
    · exact absurd h' hpa
    · exact Or.inr (Or.inl h')
    · exact absurd h' hpi
    · exact Or.inr (Or.inr ⟨a, TG.mono (fun _ _ h' => (adep_iff_of_noPred h).mp h') ha⟩)
  · rintro (h' | h' | ⟨a, ha⟩)
    · exact Or.inl (Or.inl h')
    · exact Or.inr (Or.inl (Or.inl h'))
    · exact Or.inr (Or.inr ⟨a, TG.mono (fun _ _ h' => (adep_iff_of_noPred h).mpr h') ha⟩)

theorem PL3_iff_of_noPred (h : H.NoPred) : H.PL3 ↔ H.toHistory.PL3 := by
  have hg2 : H.G2 ↔ H.toHistory.G2 := by
    constructor
    · rintro ⟨a, b, (hab | ⟨-, -, p, V, hr, -⟩), hba⟩
      · exact ⟨a, b, hab, Star.mono (fun _ _ h' => (aconf_iff_of_noPred h).mp h') hba⟩
      · exact absurd hr (h.1 _ _ _)
    · rintro ⟨a, b, hab, hba⟩
      exact ⟨a, b, Or.inl hab, Star.mono (fun _ _ h' => (aconf_iff_of_noPred h).mpr h') hba⟩
  simp only [PL3, History.PL3, G1_iff_of_noPred h, hg2]

theorem PL299_iff_of_noPred (h : H.NoPred) : H.PL299 ↔ H.toHistory.PL299 := by
  have hg2 : H.G2item ↔ H.toHistory.G2item := by
    constructor
    · rintro ⟨a, b, hab, hba⟩
      exact ⟨a, b, hab, Star.mono (fun _ _ h' => (aconf_iff_of_noPred h).mp h') hba⟩
    · rintro ⟨a, b, hab, hba⟩
      exact ⟨a, b, hab, Star.mono (fun _ _ h' => (aconf_iff_of_noPred h).mpr h') hba⟩
  simp only [PL299, History.PL299, G1_iff_of_noPred h, hg2]

/-! ## PL-3 with predicates gives a serial order -/

/-- A serial order explaining item reads and the matches of predicate reads. -/
structure PSerialOrder (H : PHistory T O P) where
  lt : T → T → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, H.Committed a → H.Committed b → a ≠ b → lt a b ∨ lt b a
  vo : ∀ x a b, H.VO x a b → lt a b
  reads : ∀ r x w k, H.Committed r → H.rd r x w k → w ≠ r →
    H.Committed w ∧ k = H.final w x ∧ lt w r ∧
      ∀ w', H.Installs w' x → lt w' r → w' = w ∨ H.VO x w' w
  /-- A predicate read sees, for every object, the match status of the latest version
  installed before the reader. -/
  preads : ∀ r p V x k w, H.Committed r → H.prd r p V → H.inRel p x → k ≠ r →
    H.SelInst V x k → H.Installs w x → lt w r →
    (∀ w', H.Installs w' x → lt w' r → w' = w ∨ H.VO x w' w) →
    (H.sat p x w ↔ H.sat p x k)

theorem serial_of_PL3 (h : H.PL3) : Nonempty (PSerialOrder H) := by
  classical
  obtain ⟨hG1, hG2⟩ := h
  have hac : ∀ a, ¬ TransGen H.AConf a a := by
    intro a ha
    -- a cycle of all edges is a G1c or a G2 cycle
    have key : ∀ {b}, TransGen H.AConf a b →
        TransGen H.ADep a b ∨ ∃ u v, H.ARW u v ∧ Star H.AConf a u ∧ Star H.AConf v b := by
      intro b hab
      clear hG1 hG2
      induction hab with
      | single h =>
        rcases h with h | h
        · exact Or.inl (.single h)
        · exact Or.inr ⟨_, _, h, Star.refl _, Star.refl _⟩
      | @tail b c hab hbc ih =>
        rcases ih with ih | ⟨u, v, huv, hau, hvb⟩
        · rcases hbc with h | h
          · exact Or.inl (.tail ih h)
          · exact Or.inr ⟨b, c, h, Star.mono (fun _ _ h => ADep.aconf h) (TG.toStar ih), Star.refl _⟩
        · exact Or.inr ⟨u, v, huv, hau, Star.tail hvb hbc⟩
    rcases key ha with h | ⟨u, v, huv, hau, hva⟩
    · exact hG1 (Or.inr (Or.inr ⟨a, h⟩))
    · exact hG2 ⟨u, v, huv, Star.trans hva hau⟩
  obtain ⟨f, hf, hinj⟩ := exists_rank H.AConf hac H.txns (fun _ _ h => h.committed)
  have hvo : ∀ x a b, H.VO x a b → f a < f b := fun x a b h =>
    TG.irrefl_of_rank f (fun _ _ h => hf _ _ (Or.inl (Or.inl (Or.inl h)))) (History.VO.ww_chain h)
  have hitem : H.toHistory.PL3 := by
    refine History.PL3_of_acyclic (fun h => hG1 (Or.inl (Or.inl h))) (fun h => hG1 (Or.inr (Or.inl (Or.inl h))))
      (fun a ha => hac a (TG.mono (fun x y h => ?_) ha))
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
  obtain ⟨S, hS⟩ := History.exists_serialOrder_extending (H := H.toHistory) H.AConf
    (fun a b h => by
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h))
    (fun _ _ h => h.committed) hac (fun h => hG1 (Or.inl (Or.inl h)))
    (fun h => hG1 (Or.inr (Or.inl (Or.inl h))))
  refine ⟨{
    lt := S.lt
    irrefl := S.irrefl
    trans := S.trans
    total := S.total
    vo := S.vo
    reads := S.reads
    preads := ?_ }⟩
  intro r p V x k w hr hprd hx hkr hsel hw hwr hlatest
  -- `k`'s version is read by `r`, so `k` runs before it; `w` is the latest before `r`
  have hkr' : S.lt k r := hS _ _ (Or.inl (Or.inr (Or.inr ⟨hkr, hr, p, V, hprd, x, hx, hsel⟩)))
  rcases hlatest k hsel.2 hkr' with rfl | hvo'
  · exact Iff.rfl
  · by_cases hdiff : (H.sat p x k ↔ ¬ H.sat p x w)
    · -- `w` changed the match of `x`: a predicate anti-dependency `r → w`, against the order
      exfalso
      have hrw : H.PRW r w :=
        ⟨by rintro rfl; exact S.irrefl _ hwr, hr, p, V, hprd, x, k, hx, hsel, hvo', hdiff⟩
      exact S.irrefl r (S.trans _ _ _ (hS _ _ (Or.inr (Or.inr hrw))) hwr)
    · constructor
      · exact fun hmw => Classical.byContradiction fun hmk =>
          hdiff ⟨fun h => absurd h hmk, fun h => absurd hmw h⟩
      · exact fun hmk => Classical.byContradiction fun hmw => hdiff ⟨fun _ => hmw, fun _ => hmk⟩

/-! ## Examples -/

section Examples

open History

/-- **H_phantom**: `r1(Dept=Sales: x0, 10; y0, 10) r2(Sum0, 20) w2(z2=10 in Sales) w2(Sum2, 30)
c2 r1(Sum2, 30) c1`, `[Sum0 ≪ Sum2, z_init ≪ z2]`. Objects `x = 0`, `y = 1`, `z = 2` (an
employee: unborn until `T2` inserts it), `Sum = 3`; `T0` creates them. `T1` sums the Sales
salaries by a predicate read, then reads the stored total, which `T2` updated after inserting
`z`. -/
abbrev Hphantom : PHistory Nat Nat Unit where
  toHistory := simple [0, 1, 2] [(0, 0), (0, 1), (0, 2), (0, 3), (2, 2), (2, 3)]
    [(1, 0, 0), (1, 1, 0), (1, 3, 2), (2, 3, 0)] id (by intro a _ b _ h; exact h)
  inRel _ x := x ≤ 2
  sat _ x t := x ≤ 1 ∨ (x = 2 ∧ t = 2)
  prd t _ V := t = 1 ∧ V = fun _ => (0, 0)
  pwr _ _ _ := False

theorem Hphantom_noG1 : ¬ Hphantom.G1 := by
  rintro ((h | ⟨r, p, V, x, hr, hop, hx, hne, hc⟩) | (h | ⟨r, p, V, x, hr, hop, hx, hne, hk⟩) | ⟨a, ha⟩)
  · exact simple_noG1a (by decide) h
  · rcases hop with ⟨rfl, rfl⟩ | hop
    · exact hc (show (0 : Nat) ∈ [0, 1, 2] by decide)
    · exact hop
  · exact simple_noG1b h
  · rcases hop with ⟨rfl, rfl⟩ | hop
    · simp only at hx
      exact hk (simple_final_of_writes (by simp; omega)).symm
    · exact hop
  · -- every dependency, item or predicate, goes forward in the order `T0, T2, T1`
    let f : Nat → Nat := fun t => match t with | 0 => 0 | 2 => 1 | _ => 2
    have hitem : ∀ a ∈ [0, 1, 2], ∀ b ∈ [0, 1, 2], Hphantom.Dep a b → f a < f b := by decide
    have hdep : ∀ a b, Hphantom.ADep a b → f a < f b := by
      rintro a b ((h | ⟨-, -, -, (⟨p, V, hw, -⟩ | ⟨q, V, hw, -⟩)⟩) | (h | ⟨-, hb, p, V, ⟨rfl, rfl⟩, x, hx, hsel⟩))
      · exact hitem a h.committed.1 b h.committed.2 (Or.inl h)
      · exact hw.elim
      · exact hw.elim
      · exact hitem a h.committed.1 b h.committed.2 (Or.inr h)
      · have : a = 0 := (Prod.mk.inj hsel.1).1.symm
        subst this; decide
    exact Nat.lt_irrefl _ (TG.irrefl_of_rank f hdep ha)

/-- H_phantom is allowed by PL-2.99: it has no cycle through an item anti-dependency (it has no
item anti-dependency at all). -/
theorem Hphantom_PL299 : Hphantom.PL299 := by
  refine ⟨Hphantom_noG1, ?_⟩
  rintro ⟨a, b, hab, -⟩
  have hnone : ∀ a ∈ [0, 1, 2], ∀ b ∈ [0, 1, 2], ¬ Hphantom.RW a b := by decide
  exact hnone a hab.committed.1 b hab.committed.2 hab

/-- … but not by PL-3: `T2` inserted a Sales employee `T1`'s predicate read did not see
(`T1 →rw T2`, a predicate anti-dependency), and `T1` read `T2`'s total (`T2 →wr T1`). -/
theorem Hphantom_not_PL3 : ¬ Hphantom.PL3 := by
  rintro ⟨-, h⟩
  refine h ⟨1, 2, Or.inr ⟨by decide, by decide, (), fun _ => (0, 0), ⟨rfl, rfl⟩,
    2, 0, by decide, ⟨?_, simple_installs.mpr ⟨by decide, by decide⟩⟩, ?_, ?_⟩,
    Star.single (Or.inl (Or.inr (Or.inl (by decide))))⟩
  · show (0, 0) = (0, Hphantom.final 0 2)
    rw [simple_final_of_writes (by decide)]
  · exact simple_vo.mpr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
  · simp

/-- **PL-2.99 is strictly weaker than PL-3**: phantoms. -/
theorem PL299_strictly_weaker : ∃ H : PHistory Nat Nat Unit, H.PL299 ∧ ¬ H.PL3 :=
  ⟨Hphantom, Hphantom_PL299, Hphantom_not_PL3⟩

/-- **H_atomicreads**: `T1` updates `x`, `y`, `z` (moving `z` out of the queried departments);
`T2`'s predicate read selects `x1`, `y1` but the old `z0`. -/
abbrev Hatomicreads : PHistory Nat Nat Unit where
  toHistory := simple [0, 1, 2] [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
    [(2, 0, 1), (2, 1, 1)] id (by intro a _ b _ h; exact h)
  inRel _ x := x ≤ 2
  sat _ x t := x ≤ 1 ∨ (x = 2 ∧ t = 0)
  prd t _ V := t = 2 ∧ V = fun x => if x ≤ 1 then (1, 0) else (0, 0)
  pwr _ _ _ := False

theorem Hatomicreads_PL2 : Hatomicreads.PL2 := by
  rintro ((h | ⟨r, p, V, x, hr, hop, hx, hne, hc⟩) | (h | ⟨r, p, V, x, hr, hop, hx, hne, hk⟩) | ⟨a, ha⟩)
  · exact simple_noG1a (by decide) h
  · rcases hop with ⟨rfl, rfl⟩ | hop
    · by_cases hx1 : x ≤ 1
      · exact hc (by simp only [hx1, ite_true]; decide)
      · exact hc (by simp only [hx1, ite_false]; decide)
    · exact hop
  · exact simple_noG1b h
  · rcases hop with ⟨rfl, rfl⟩ | hop
    · simp only at hx
      by_cases hx1 : x ≤ 1
      · simp only [hx1, ite_true] at hk
        exact hk (simple_final_of_writes (by simp; omega)).symm
      · simp only [hx1, ite_false] at hk
        exact hk (simple_final_of_writes (by simp; omega)).symm
    · exact hop
  · have hitem : ∀ a ∈ [0, 1, 2], ∀ b ∈ [0, 1, 2], Hatomicreads.Dep a b → a < b := by decide
    have hdep : ∀ a b, Hatomicreads.ADep a b → a < b := by
      rintro a b ((h | ⟨-, -, -, (⟨p, V, hw, -⟩ | ⟨q, V, hw, -⟩)⟩) | (h | ⟨-, hb, p, V, ⟨rfl, rfl⟩, x, hx, hsel⟩))
      · exact hitem a h.committed.1 b h.committed.2 (Or.inl h)
      · exact hw.elim
      · exact hw.elim
      · exact hitem a h.committed.1 b h.committed.2 (Or.inr h)
      · have := hsel.1
        simp only at this
        split at this
        · have := (Prod.mk.inj this).1; omega
        · have := (Prod.mk.inj this).1; omega
    exact Nat.lt_irrefl _ (TG.irrefl_of_rank id hdep ha)

/-- H_atomicreads exhibits G1-predB: `T1` changed whether `z` matches, yet `T2`'s predicate read
saw some of `T1`'s versions. So PL-2″ is strictly stronger than PL-2. -/
theorem Hatomicreads_not_PL2dd : ¬ Hatomicreads.PL2dd := by
  rintro ⟨-, h⟩
  refine h ⟨1, 2, (), fun x => if x ≤ 1 then (1, 0) else (0, 0), by decide, by decide, by decide,
    ⟨rfl, rfl⟩, ⟨2, 0, by decide, ⟨?_, simple_installs.mpr ⟨by decide, by decide⟩⟩, ?_, by simp⟩,
    0, by decide, by simp⟩
  · simp only [show ¬ (2 ≤ 1) by decide, ite_false]
    rw [simple_final_of_writes (by decide)]
  · exact simple_vo.mpr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

end Examples

end PHistory

end Adya
