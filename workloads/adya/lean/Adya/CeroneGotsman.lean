import Adya.SnapshotIsolation
import Adya.TopoSort

/-!
# Snapshot Isolation without the scheduler: Cerone and Gotsman's characterisation

Adya's PL-SI is relative to a time-precedes order chosen by the scheduler (Definition 15), so
whether a history "is SI" depends on start and commit times that a client usually cannot
observe. Cerone and Gotsman ("Analysing Snapshot Isolation", PODC 2016 / J. ACM 2018) showed
that SI can be recognised from the dependency graph alone: a history is SI iff every cycle of
its dependency graph contains two *adjacent* anti-dependency edges. Equivalently, the relation

  `DR = Dep ; RW?`  ("a dependency edge, optionally followed by one anti-dependency edge")

has no cycle.

This file proves that characterisation for Adya's PL-SI, over Adya's histories:

* `SIrealizable_iff`: **some time-precedes order makes `H` PL-SI iff `H` has no aborted or
  intermediate reads (G1a, G1b) and `DR` is acyclic.**
* `CG_iff_noCGCycle`: `DR` is acyclic iff the DSG has no cycle that, read from a dependency
  edge, has no two consecutive anti-dependency edges; i.e. every DSG cycle has two adjacent
  `rw` edges (a cycle made only of `rw` edges has at least two, all adjacent).
* `PL3.exists_PLSI`: **every PL-3 (serializable) history is PL-SI for a suitable time order.**
  The thesis's examples of serializable histories that are not SI (H_blindnonSI,
  H_serialnonSI) depend on the times the scheduler happened to choose; with times chosen to fit,
  serializability implies SI. (See `Examples.lean` for H_blindnonSI.)

The direction "PL-SI ⇒ `DR` acyclic" is the easy one: a dependency edge goes from a commit to a
later start, and an anti-dependency edge from a start to a later commit, so each `DR` step moves
forward in commit order. For the converse, commit times come from a topological sort of `DR`,
and each transaction starts right after the last commit of a transaction it depends on directly.
-/

open Relation

namespace Adya

/-! ## Maxima over a list -/

/-- The largest value of `h` on the list `l` (0 when empty). -/
def maxOver {α : Type _} (l : List α) (h : α → Nat) : Nat := l.foldr (fun a m => max (h a) m) 0

theorem le_maxOver {α : Type _} {l : List α} {h : α → Nat} {a : α} (ha : a ∈ l) :
    h a ≤ maxOver l h := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b t ih =>
    simp only [maxOver, List.foldr] at ih ⊢
    rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · have := ih ha'; omega

theorem maxOver_le {α : Type _} {l : List α} {h : α → Nat} {n : Nat} (hn : ∀ a ∈ l, h a ≤ n) :
    maxOver l h ≤ n := by
  induction l with
  | nil => simp [maxOver]
  | cons b t ih =>
    simp only [maxOver, List.foldr] at ih ⊢
    have h₁ := hn b (List.mem_cons_self ..)
    have h₂ := ih (fun a ha => hn a (List.mem_cons_of_mem _ ha))
    omega

theorem exists_of_lt_maxOver {α : Type _} {l : List α} {h : α → Nat} {n : Nat}
    (hn : n < maxOver l h) : ∃ a ∈ l, n < h a := by
  induction l with
  | nil => simp [maxOver] at hn
  | cons b t ih =>
    simp only [maxOver, List.foldr] at ih hn
    by_cases hb : n < h b
    · exact ⟨b, List.mem_cons_self .., hb⟩
    · obtain ⟨a, ha, hlt⟩ := ih (by omega)
      exact ⟨a, List.mem_cons_of_mem _ ha, hlt⟩

namespace History

variable {T O : Type} (H : History T O)

/-- `DR = Dep ; RW?`: a dependency edge, optionally followed by an anti-dependency edge. -/
def DR (a b : T) : Prop := ∃ c, H.Dep a c ∧ (c = b ∨ H.RW c b)

/-- Cerone and Gotsman's condition: `DR` has no cycle. -/
def CG : Prop := ∀ a, ¬ TransGen H.DR a a

variable {H}

theorem Dep.dr {a b : T} (h : H.Dep a b) : H.DR a b := ⟨b, h, Or.inl rfl⟩

theorem DR.committed {a b : T} (h : H.DR a b) : H.Committed a ∧ H.Committed b := by
  obtain ⟨c, hac, rfl | hcb⟩ := h
  · exact hac.committed
  · exact ⟨hac.committed.1, hcb.committed.2⟩

/-! ## PL-SI implies Cerone and Gotsman's condition -/

theorem CG_of_PLSI {τ : TimeOrder H} (h : H.PLSI τ) : H.CG := by
  obtain ⟨hsi, hvo⟩ := SI_of_PLSI h
  have hdr : ∀ a b, H.DR a b → τ.lt (.c a) (.c b) := by
    rintro a b ⟨c, hac, rfl | hcb⟩
    · exact TimeOrder.cc_of_cs hac.committed.2 (SI.dep_cs hsi hvo hac)
    · exact τ.trans _ _ _ (SI.dep_cs hsi hvo hac) (SI.rw_sc hsi hvo hcb)
  have hpath : ∀ {a b : T}, TransGen H.DR a b → τ.lt (.c a) (.c b) := by
    intro a b hab
    induction hab with
    | single h => exact hdr _ _ h
    | tail _ h ih => exact τ.trans _ _ _ ih (hdr _ _ h)
  exact fun a ha => τ.irrefl _ (hpath ha)

/-! ## Cerone and Gotsman's condition gives a time order making the history PL-SI -/

theorem exists_PLSI_of_CG (h1a : ¬ H.G1a) (h1b : ¬ H.G1b) (hcg : H.CG) :
    ∃ τ : TimeOrder H, H.PLSI τ := by
  classical
  -- commit order: a topological sort of `DR`
  obtain ⟨f, hf, -⟩ := exists_rank H.DR hcg H.txns (fun _ _ h => h.committed)
  -- start of `j`: just after the last commit among the transactions `j` directly depends on
  let g : T → Nat := fun j => maxOver H.txns (fun l => if H.Dep l j then f l + 1 else 0)
  have hg1 : ∀ l j, H.Dep l j → f l + 1 ≤ g j := by
    intro l j hl
    have := le_maxOver (h := fun l => if H.Dep l j then f l + 1 else 0) hl.committed.1
    simpa [hl] using this
  have hg2 : ∀ n j, n < g j → ∃ l, H.Dep l j ∧ n < f l + 1 := by
    intro n j hn
    obtain ⟨l, -, hl⟩ := exists_of_lt_maxOver hn
    by_cases hd : H.Dep l j
    · exact ⟨l, hd, by simpa [hd] using hl⟩
    · simp [hd] at hl
  have hg3 : ∀ j, g j ≤ f j := by
    intro j
    apply maxOver_le
    intro l _
    by_cases hd : H.Dep l j
    · have := hf l j (Dep.dr hd); simp [hd]; omega
    · simp [hd]
  let τ : TimeOrder H := TimeOrder.ofTimes H (fun t => 2 * g t) (fun t => 2 * f t + 1)
    (fun t _ => by have := hg3 t; omega) (fun _ _ _ _ _ => by omega)
  refine ⟨τ, ?_, ?_⟩
  · rintro (h | h | ⟨a, ha⟩)
    · exact h1a h
    · exact h1b h
    · exact hcg a (TG.mono (fun _ _ h => Dep.dr h) ha)
  · rintro (⟨i, j, hij, hsd⟩ | ⟨i, j, hij, hji⟩)
    · have hd : H.Dep i j := by
        rcases hij with h | h
        · exact WR.dep h
        · exact WW.dep h
      refine hsd ⟨hd.ne, hd.committed.1, hd.committed.2, ?_⟩
      show 2 * f i + 1 < 2 * g j
      have := hg1 i j hd; omega
    · -- every edge `x → y` of a G-SIb path leaves from at or before a direct dependency of `y`
      have hstep : ∀ x y, (H.Dep x y ∨ H.SD τ x y) → ∃ l, H.Dep l y ∧ f x ≤ f l := by
        rintro x y (h | ⟨-, -, -, h⟩)
        · exact ⟨x, h, Nat.le_refl _⟩
        · change 2 * f x + 1 < 2 * g y at h
          obtain ⟨l, hl, hlt⟩ := hg2 (f x) y (by omega)
          exact ⟨l, hl, by omega⟩
      have key : ∀ {x y}, TransGen (fun a b => H.Dep a b ∨ H.SD τ a b) x y →
          ∃ l, H.Dep l y ∧ f x ≤ f l := by
        intro x y hxy
        induction hxy with
        | single h => exact hstep _ _ h
        | @tail y z _ hyz ih =>
          obtain ⟨l', hl', hle'⟩ := ih
          obtain ⟨l, hl, hle⟩ := hstep _ _ hyz
          have := hf l' y (Dep.dr hl')
          exact ⟨l, hl, by omega⟩
      rcases Star.cases_head hji with rfl | ⟨c, h₁, h₂⟩
      · exact hij.ne rfl
      · obtain ⟨l, hl, hle⟩ := key (TG.of_head_star h₁ h₂)
        have := hf l j ⟨i, hl, Or.inr hij⟩
        omega

/-- **Cerone–Gotsman for PL-SI.** A history can be given start and commit times under which it
is PL-SI exactly when it has no aborted or intermediate reads and `Dep ; RW?` is acyclic. -/
theorem SIrealizable_iff : (∃ τ : TimeOrder H, H.PLSI τ) ↔ ¬ H.G1a ∧ ¬ H.G1b ∧ H.CG := by
  constructor
  · rintro ⟨τ, h⟩
    exact ⟨fun h' => h.1 (Or.inl h'), fun h' => h.1 (Or.inr (Or.inl h')), CG_of_PLSI h⟩
  · rintro ⟨h1, h2, h3⟩
    exact exists_PLSI_of_CG h1 h2 h3

/-- **Serializable histories are SI for a suitable time order.** -/
theorem PL3.exists_PLSI (h : H.PL3) : ∃ τ : TimeOrder H, H.PLSI τ := by
  obtain ⟨hG1, hG2⟩ := h
  have hac := dsg_acyclic_iff.mpr ⟨fun h => hG1 (Or.inr (Or.inr h)), hG2⟩
  refine exists_PLSI_of_CG (fun h => hG1 (Or.inl h)) (fun h => hG1 (Or.inr (Or.inl h))) ?_
  intro a ha
  have hconf : ∀ x y, H.DR x y → TransGen H.Conf x y := by
    rintro x y ⟨c, hxc, rfl | hcy⟩
    · exact .single (Dep.conf hxc)
    · exact .tail (.single (Dep.conf hxc)) (RW.conf hcy)
  have hpath : ∀ {x y : T}, TransGen H.DR x y → TransGen H.Conf x y := by
    intro x y hxy
    induction hxy with
    | single h => exact hconf _ _ h
    | tail _ h ih => exact TransGen.trans ih (hconf _ _ h)
  exact hac a (hpath ha)

/-! ## The condition as a statement about cycles -/

/-- No two consecutive labels are both `rw`. -/
def NoRR : List Lbl → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => ¬ (a = .rw ∧ b = .rw) ∧ NoRR (b :: t)

theorem NoRR_append : ∀ (l₁ l₂ : List Lbl), NoRR l₁ → NoRR l₂ → (∀ t, l₂ ≠ .rw :: t) →
    NoRR (l₁ ++ l₂)
  | [], _, _, h₂, _ => h₂
  | [_], [], _, _, _ => trivial
  | [_], b :: t, _, h₂, h₃ => ⟨fun ⟨_, hb⟩ => h₃ t (by rw [hb]), h₂⟩
  | _ :: b :: t, l₂, ⟨h, h₁⟩, h₂, h₃ => ⟨h, NoRR_append (b :: t) l₂ h₁ h₂ h₃⟩

/-- A DSG cycle with no two adjacent anti-dependency edges: read from one of its dependency
edges, no two consecutive edges are anti-dependencies (and the last and first edges are not
both, since the first is a dependency). -/
def CGCycle (H : History T O) : Prop :=
  ∃ a l ls, l ≠ Lbl.rw ∧ Walk H.dsg a a (l :: ls) ∧ NoRR (l :: ls)

theorem dsg_dep_of_ne_rw {l : Lbl} {a b : T} (hl : l ≠ .rw) (h : H.dsg l a b) : H.Dep a b := by
  cases l with
  | ww => exact Or.inl h
  | wr => exact Or.inr h
  | rw => exact absurd rfl hl
  | sd => exact h.elim

theorem dr_walk {a b : T} (h : H.DR a b) :
    ∃ l ls, l ≠ Lbl.rw ∧ Walk H.dsg a b (l :: ls) ∧ NoRR (l :: ls) ∧ (ls = [] ∨ ls = [.rw]) := by
  obtain ⟨c, hac, hcb⟩ := h
  have : ∃ l, l ≠ Lbl.rw ∧ H.dsg l a c := by
    rcases hac with h | h
    · exact ⟨.ww, by decide, h⟩
    · exact ⟨.wr, by decide, h⟩
  obtain ⟨l, hl, he⟩ := this
  rcases hcb with rfl | hcb
  · exact ⟨l, [], hl, Walk.single he, trivial, Or.inl rfl⟩
  · exact ⟨l, [.rw], hl, Walk.cons he (Walk.single hcb), ⟨fun ⟨h, _⟩ => hl h, trivial⟩, Or.inr rfl⟩

theorem walk_of_transGen_dr {a b : T} (h : TransGen H.DR a b) :
    ∃ l ls, l ≠ Lbl.rw ∧ Walk H.dsg a b (l :: ls) ∧ NoRR (l :: ls) := by
  induction h with
  | single h =>
    obtain ⟨l, ls, hl, hw, hn, -⟩ := dr_walk h
    exact ⟨l, ls, hl, hw, hn⟩
  | tail _ h ih =>
    obtain ⟨l, ls, hl, hw, hn⟩ := ih
    obtain ⟨l', ls', hl', hw', hn', -⟩ := dr_walk h
    refine ⟨l, ls ++ l' :: ls', hl, ?_, ?_⟩
    · have := Walk.append hw hw'
      simpa using this
    · have := NoRR_append (l :: ls) (l' :: ls') hn hn' (by intro t ht; injection ht with ht; exact hl' ht)
      simpa using this

theorem transGen_dr_of_walk : ∀ (n : Nat) (ls : List Lbl), ls.length = n → ∀ (a b : T) (l : Lbl),
    l ≠ Lbl.rw → Walk H.dsg a b (l :: ls) → NoRR (l :: ls) → TransGen H.DR a b := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro ls hlen a b l hl hw hn
    cases hw with
    | @cons _ c _ _ _ hac hcb =>
      have hdep := dsg_dep_of_ne_rw hl hac
      cases ls with
      | nil =>
        cases hcb
        exact .single (Dep.dr hdep)
      | cons l' ls' =>
        by_cases hl' : l' = .rw
        · subst hl'
          cases hcb with
          | @cons _ d _ _ _ hcd hdb =>
            have hdr : H.DR a d := ⟨c, hdep, Or.inr hcd⟩
            cases ls' with
            | nil =>
              cases hdb
              exact .single hdr
            | cons l'' ls'' =>
              obtain ⟨-, h₁, h₂⟩ := hn
              have hl'' : l'' ≠ .rw := fun h => h₁ ⟨rfl, h⟩
              have := ih ls''.length (by simp at hlen; omega) ls'' rfl d b l'' hl'' hdb h₂
              exact TG.of_head_star hdr (TG.toStar this)
        · have := ih ls'.length (by simp at hlen; omega) ls' rfl c b l' hl' hcb hn.2
          exact TG.of_head_star (Dep.dr hdep) (TG.toStar this)

/-- Cerone and Gotsman's condition, as a statement about the DSG's cycles. -/
theorem CG_iff_noCGCycle : H.CG ↔ ¬ H.CGCycle := by
  constructor
  · rintro h ⟨a, l, ls, hl, hw, hn⟩
    exact h a (transGen_dr_of_walk _ ls rfl a a l hl hw hn)
  · intro h a ha
    obtain ⟨l, ls, hl, hw, hn⟩ := walk_of_transGen_dr ha
    exact h ⟨a, l, ls, hl, hw, hn⟩

end History

end Adya
