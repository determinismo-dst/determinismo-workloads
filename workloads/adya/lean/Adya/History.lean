import Adya.Relation

/-!
# Histories, the version order and the direct serialization graph

Thesis: Chapter 3.1 (the database model, histories, the version order `≪`) and Definitions 2–8
(read-, anti- and write-dependencies, the direct serialization graph DSG).

## The model, and how it differs from the thesis

The thesis's database holds objects; each transaction `Tᵢ` writes versions `xᵢ:1, xᵢ:2, …` of the
objects it updates, and its last version of `x`, written `xᵢ`, is the one it *installs* if it
commits. A history is a partial order of read/write/commit/abort events together with a
*version order* `≪`: a total order, per object, on the installed versions (it need not agree with
the order in which transactions wrote or committed).

This file keeps exactly the information the thesis's isolation definitions use, and drops the
rest:

* `txns` lists the committed transactions. Every other transaction is aborted (the thesis's
  levels are stated for complete histories, where each transaction commits or aborts).
* `nw t x` is how many times `t` wrote `x`. Versions are `x_t:0 … x_t:(nw t x − 1)` (counted
  from 0, unlike the thesis), and the installed one is the last, `final t x = nw t x − 1`.
* `rd t x w k` says `t` performed a read of `x` that returned version `x_w:k`.
* The version order is given by a position `pos x t` of each installed version of `x`. Only
  installed versions are ordered, as in the thesis, and positions are injective on them.

What is dropped is the order of events (the thesis's partial order `E`). None of the
graph-based definitions (G0–G2, G-single, G-SI) depend on it, apart from G1b, whose "a later
write" is captured by the version index. Reads of a transaction's own writes are allowed and,
as in the thesis, create no edge. Predicates (Vset, phantoms) are not modelled: this is the
"item" part of the theory, where PL-2.99 and PL-3 coincide (see `Phenomena.lean`). `T_init`,
the transaction that creates every object, can be taken to be an ordinary committed
transaction placed first in every version order; nothing below needs it.
-/

open Relation

namespace Adya

/-- An Adya history over item reads and writes. `T` is the type of transactions and `O` the type
of objects. -/
structure History (T O : Type) where
  /-- The committed transactions. Any transaction not in this list aborted. -/
  txns : List T
  /-- `nw t x`: the number of versions of `x` that `t` wrote. -/
  nw : T → O → Nat
  /-- `rd t x w k`: `t` read version `k` of `x` written by `w` (the thesis's `r_t(x_w:k)`). -/
  rd : T → O → T → Nat → Prop
  /-- Position of the installed version `x_t` in the version order of `x`. -/
  pos : O → T → Nat
  /-- A read returns a version that was written. -/
  rd_valid : ∀ {t x w k}, rd t x w k → k < nw w x
  /-- The version order is a total order: two installed versions of `x` in the same position
  are the same version. -/
  pos_inj : ∀ {x : O} {a b : T}, a ∈ txns → 0 < nw a x → b ∈ txns → 0 < nw b x →
    pos x a = pos x b → a = b

namespace History

variable {T O : Type} (H : History T O)

/-! ## Basic notions -/

/-- `t` committed. -/
def Committed (t : T) : Prop := t ∈ H.txns

instance [DecidableEq T] (t : T) : Decidable (H.Committed t) :=
  inferInstanceAs (Decidable (t ∈ H.txns))

/-- `t` installs a version of `x`: it committed and wrote `x`. -/
def Installs (t : T) (x : O) : Prop := H.Committed t ∧ 0 < H.nw t x

/-- The index of `t`'s final (installed) version of `x`. -/
def final (t : T) (x : O) : Nat := H.nw t x - 1

/-- The version order: `VO x a b` is the thesis's `x_a ≪ x_b`. -/
def VO (x : O) (a b : T) : Prop := H.Installs a x ∧ H.Installs b x ∧ H.pos x a < H.pos x b

/-- `x_b` is the version of `x` immediately after `x_a` in the version order. -/
def Next (x : O) (a b : T) : Prop :=
  H.VO x a b ∧ ∀ c, H.Installs c x → ¬ (H.pos x a < H.pos x c ∧ H.pos x c < H.pos x b)

/-- `t` read the installed version `x_w` (as opposed to an intermediate or aborted one). -/
def ReadsInst (t : T) (x : O) (w : T) : Prop := H.Installs w x ∧ H.rd t x w (H.final w x)

/-! ## Direct dependencies (Definitions 2, 4, 5) and the DSG (Definition 8)

All three kinds relate two *different committed* transactions (the DSG's nodes are the committed
transactions; the thesis speaks of conflicts between "two different committed transactions"). -/

/-- **Directly write-depends** (Def. 5, item part): `a` installs `x_a` and `b` installs the next
version of `x`. Edge `a →ww b`. -/
def WW (a b : T) : Prop := a ≠ b ∧ ∃ x, H.Next x a b

/-- **Directly read-depends** (Def. 2, item part): `a` installs `x_a` and `b` reads it.
Edge `a →wr b`. -/
def WR (a b : T) : Prop := a ≠ b ∧ H.Committed b ∧ ∃ x, H.ReadsInst b x a

/-- **Directly anti-depends** (Def. 4, item part): `a` reads some installed version `x_w`, and `b`
installs the next version of `x`. Edge `a →rw b`. (`w` may be `a` itself: reading your own
write and then being overwritten is an anti-dependency too.) -/
def RW (a b : T) : Prop :=
  a ≠ b ∧ H.Committed a ∧ ∃ x w, H.ReadsInst a x w ∧ H.Next x w b

/-- **Directly depends** (Def. 6): a write- or read-dependency. -/
def Dep (a b : T) : Prop := H.WW a b ∨ H.WR a b

/-- **Directly conflict-depends** (Def. 7): any DSG edge. -/
def Conf (a b : T) : Prop := H.Dep a b ∨ H.RW a b

/-- Edge labels. `sd` (start-dependency) is only used by the start-ordered graph of
`SnapshotIsolation.lean`; the DSG has no `sd` edges. -/
inductive Lbl
  | ww
  | wr
  | rw
  | sd
  deriving DecidableEq, Repr

/-- The direct serialization graph DSG(H), as a labelled graph on transactions. -/
def dsg : Lbl → T → T → Prop
  | .ww => H.WW
  | .wr => H.WR
  | .rw => H.RW
  | .sd => fun _ _ => False

/-! ## The version order -/

variable {H}

theorem Installs.committed {t : T} {x : O} (h : H.Installs t x) : H.Committed t := h.1

theorem VO.irrefl {x : O} {a : T} : ¬ H.VO x a a := fun h => Nat.lt_irrefl _ h.2.2

theorem VO.ne {x : O} {a b : T} (h : H.VO x a b) : a ≠ b := by
  rintro rfl; exact VO.irrefl h

theorem VO.trans {x : O} {a b c : T} (h₁ : H.VO x a b) (h₂ : H.VO x b c) : H.VO x a c :=
  ⟨h₁.1, h₂.2.1, Nat.lt_trans h₁.2.2 h₂.2.2⟩

theorem VO.asymm {x : O} {a b : T} (h₁ : H.VO x a b) (h₂ : H.VO x b a) : False :=
  VO.irrefl (VO.trans h₁ h₂)

/-- The version order of each object is total on its installed versions. -/
theorem VO.total {x : O} {a b : T} (ha : H.Installs a x) (hb : H.Installs b x) (hne : a ≠ b) :
    H.VO x a b ∨ H.VO x b a := by
  rcases Nat.lt_trichotomy (H.pos x a) (H.pos x b) with h | h | h
  · exact Or.inl ⟨ha, hb, h⟩
  · exact absurd (H.pos_inj ha.1 ha.2 hb.1 hb.2 h) hne
  · exact Or.inr ⟨hb, ha, h⟩

theorem Next.vo {x : O} {a b : T} (h : H.Next x a b) : H.VO x a b := h.1

theorem Next.ne {x : O} {a b : T} (h : H.Next x a b) : a ≠ b := h.1.ne

/-- If `x_b` comes right after `x_a`, every later version of `x` is `x_b` or after it. -/
theorem Next.le_of_vo {x : O} {a b c : T} (h : H.Next x a b) (hc : H.VO x a c) :
    b = c ∨ H.VO x b c := by
  by_cases hbc : b = c
  · exact Or.inl hbc
  · rcases VO.total h.1.2.1 hc.2.1 hbc with h' | h'
    · exact Or.inr h'
    · exact absurd ⟨hc.2.2, h'.2.2⟩ (h.2 c hc.2.1)

/-- Consecutive versions form chains: `x_a ≪ x_b` holds exactly when there is a sequence of
immediate successors from `x_a` to `x_b`. -/
theorem VO.chain {x : O} {a b : T} (h : H.VO x a b) : TransGen (H.Next x) a b := by
  suffices key : ∀ n a b, H.pos x b - H.pos x a = n → H.VO x a b → TransGen (H.Next x) a b from
    key _ a b rfl h
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a b hn hab
    by_cases hmid : ∃ c, H.Installs c x ∧ H.pos x a < H.pos x c ∧ H.pos x c < H.pos x b
    · obtain ⟨c, hc, h₁, h₂⟩ := hmid
      have hac : H.VO x a c := ⟨hab.1, hc, h₁⟩
      have hcb : H.VO x c b := ⟨hc, hab.2.1, h₂⟩
      exact TransGen.trans (ih _ (by omega) a c rfl hac) (ih _ (by omega) c b rfl hcb)
    · exact .single ⟨hab, fun c hc hc' => hmid ⟨c, hc, hc'⟩⟩

theorem TransGen.next_vo {x : O} {a b : T} (h : TransGen (H.Next x) a b) : H.VO x a b := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact VO.trans ih h.1

/-- Every version of `x` before the last has an immediate successor (lying at or before any
given later version). -/
theorem VO.exists_next {x : O} {a c : T} (h : H.VO x a c) :
    ∃ b, H.Next x a b ∧ (b = c ∨ H.VO x b c) := by
  obtain ⟨b, hab, hbc⟩ := TG.cases_head (VO.chain h)
  refine ⟨b, hab, ?_⟩
  rcases Star.cases_head hbc with rfl | ⟨d, hbd, hdc⟩
  · exact Or.inl rfl
  · exact Or.inr (TransGen.next_vo (TG.of_head_star hbd hdc))

/-! ## Edges -/

theorem WW.ne {a b : T} (h : H.WW a b) : a ≠ b := h.1
theorem WR.ne {a b : T} (h : H.WR a b) : a ≠ b := h.1
theorem RW.ne {a b : T} (h : H.RW a b) : a ≠ b := h.1

theorem Next.ww {x : O} {a b : T} (h : H.Next x a b) : H.WW a b := ⟨h.ne, x, h⟩

/-- Versions in order are linked by write-dependencies. -/
theorem VO.ww_chain {x : O} {a b : T} (h : H.VO x a b) : TransGen H.WW a b :=
  TG.mono (fun _ _ h => Next.ww h) (VO.chain h)

theorem WW.committed {a b : T} (h : H.WW a b) : H.Committed a ∧ H.Committed b := by
  obtain ⟨-, x, hn⟩ := h; exact ⟨hn.1.1.1, hn.1.2.1.1⟩

theorem WR.committed {a b : T} (h : H.WR a b) : H.Committed a ∧ H.Committed b := by
  obtain ⟨-, hb, x, hr⟩ := h; exact ⟨hr.1.1, hb⟩

theorem RW.committed {a b : T} (h : H.RW a b) : H.Committed a ∧ H.Committed b := by
  obtain ⟨-, ha, x, w, -, hn⟩ := h; exact ⟨ha, hn.1.2.1.1⟩

theorem Dep.committed {a b : T} (h : H.Dep a b) : H.Committed a ∧ H.Committed b := by
  rcases h with h | h
  · exact h.committed
  · exact h.committed

theorem Dep.ne {a b : T} (h : H.Dep a b) : a ≠ b := by
  rcases h with h | h
  · exact h.ne
  · exact h.ne

theorem Conf.committed {a b : T} (h : H.Conf a b) : H.Committed a ∧ H.Committed b := by
  rcases h with h | h
  · exact h.committed
  · exact h.committed

theorem Conf.ne {a b : T} (h : H.Conf a b) : a ≠ b := by
  rcases h with h | h
  · exact h.ne
  · exact h.ne

theorem WW.dep {a b : T} (h : H.WW a b) : H.Dep a b := Or.inl h
theorem WR.dep {a b : T} (h : H.WR a b) : H.Dep a b := Or.inr h
theorem Dep.conf {a b : T} (h : H.Dep a b) : H.Conf a b := Or.inl h
theorem RW.conf {a b : T} (h : H.RW a b) : H.Conf a b := Or.inr h

/-- A read returns a version of a transaction that wrote the object. -/
theorem rd_writes {t w : T} {x : O} {k : Nat} (h : H.rd t x w k) : 0 < H.nw w x := by
  have := H.rd_valid h; omega

/-! ### The labelled DSG and the plain relations -/

theorem dsg_ww_iff {a b : T} : edgeWith H.dsg (· = Lbl.ww) a b ↔ H.WW a b := by
  constructor
  · rintro ⟨l, rfl, h⟩; exact h
  · intro h; exact ⟨.ww, rfl, h⟩

theorem dsg_dep_iff {a b : T} : edgeWith H.dsg (fun l => l = .ww ∨ l = .wr) a b ↔ H.Dep a b := by
  constructor
  · rintro ⟨l, hl, h⟩
    rcases hl with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨.ww, Or.inl rfl, h⟩
    · exact ⟨.wr, Or.inr rfl, h⟩

theorem dsg_nonrw_iff {a b : T} : edgeWith H.dsg (· ≠ Lbl.rw) a b ↔ H.Dep a b := by
  constructor
  · rintro ⟨l, hl, h⟩
    cases l with
    | ww => exact Or.inl h
    | wr => exact Or.inr h
    | rw => exact absurd rfl hl
    | sd => exact h.elim
  · rintro (h | h)
    · exact ⟨.ww, by decide, h⟩
    · exact ⟨.wr, by decide, h⟩

theorem dsg_any_iff {a b : T} : edgeWith H.dsg (fun _ => True) a b ↔ H.Conf a b := by
  constructor
  · rintro ⟨l, -, h⟩
    cases l with
    | ww => exact Or.inl (Or.inl h)
    | wr => exact Or.inl (Or.inr h)
    | rw => exact Or.inr h
    | sd => exact h.elim
  · rintro ((h | h) | h)
    · exact ⟨.ww, trivial, h⟩
    · exact ⟨.wr, trivial, h⟩
    · exact ⟨.rw, trivial, h⟩

end History

end Adya
