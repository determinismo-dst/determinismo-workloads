import Adya.Examples
import Adya.Serializability

/-!
# More committed levels: PL-CS, PL-3U and PL-SS (Sections 4.6, 4.7, 4.9)

* **Cursor stability, PL-CS (§4.6).** The *labelled* DSG, LDSG(H), labels each edge with the
  object that causes it. **G-cursor(x)**: LDSG(H) has a cycle with one anti-dependency edge and
  one or more write-dependency edges, all labelled `x`. PL-CS proscribes G1 and G-cursor. It
  rules out lost updates on a single object (`HlostUpdate_not_PLCS`) but not read skew across
  two objects (`HreadSkew_PLCS`), so PL-2+ ⊊ PL-CS ⊊ PL-2.
* **Update serializability, PL-3U (§4.7).** **G-update(Tᵢ)**: the DSG restricted to the update
  transactions and `Tᵢ` has a cycle with one or more anti-dependency edges. PL-3U proscribes G1
  and G-update for every transaction. The read-only transactions need not agree with each other
  on the order of updates (`HlongFork`, the "long fork"), so PL-3 ⊊ PL-3U ⊊ PL-2+.
  **No-update-conflict-misses**: if `Tᵢ` depends on `Tⱼ`, it does not miss the effects of any
  update transaction `Tⱼ` depends or anti-depends on. The thesis says this is equivalent to "no
  G-update" by an argument like Theorem 2+'s; `GUpdate_iff_updateConflictMiss` proves it for
  read-only transactions, assuming (as the level's setting does) that the update transactions
  among themselves have no conflict cycle.
* **Strict serializability, PL-SS (§4.9).** The real-time serialization graph adds an edge
  `Tᵢ → Tⱼ` when `Tᵢ` commits before `Tⱼ` starts (a start-dependency). PL-SS proscribes G1 and
  any cycle in it. `PLSS_iff`: PL-SS is exactly a serial order that also respects real time.
  `HstaleRead` is serializable but not strictly serializable.
-/

open Relation

namespace Adya

namespace History

variable {T O : Type}

/-! ## Cursor stability -/

section CursorStability

variable (H : History T O)

/-- Write-dependency labelled `x`. -/
def WWx (x : O) (a b : T) : Prop := a ≠ b ∧ H.Next x a b

/-- Read-dependency labelled `x`. -/
def WRx (x : O) (a b : T) : Prop := a ≠ b ∧ H.Committed b ∧ H.ReadsInst b x a

/-- Anti-dependency labelled `x`. -/
def RWx (x : O) (a b : T) : Prop := a ≠ b ∧ H.Committed a ∧ ∃ w, H.ReadsInst a x w ∧ H.Next x w b

/-- Dependency labelled `x`. -/
def DepX (x : O) (a b : T) : Prop := H.WWx x a b ∨ H.WRx x a b

/-- The labelled DSG, LDSG(H): edge labels are (kind, object). -/
def ldsg : Lbl × O → T → T → Prop
  | (.ww, x) => H.WWx x
  | (.wr, x) => H.WRx x
  | (.rw, x) => H.RWx x
  | (.sd, _) => fun _ _ => False

/-- **G-cursor(x)**, relationally: an `rw` edge `a → b` labelled `x`, and a path back from `b`
to `a` of dependency edges labelled `x` containing at least one write-dependency. -/
def GCursorAt (x : O) : Prop :=
  ∃ a b, H.RWx x a b ∧ ∃ c d, Star (H.DepX x) b c ∧ H.WWx x c d ∧ Star (H.DepX x) d a

/-- G-cursor(x) as in the thesis: a cycle of LDSG(H), all labelled `x`, with exactly one
anti-dependency edge and at least one write-dependency edge. -/
def GCursorCycle [DecidableEq O] (x : O) : Prop :=
  ∃ a ls, Walk H.ldsg a a ls ∧ (∀ e ∈ ls, e.2 = x) ∧ ls.count (Lbl.rw, x) = 1 ∧ (Lbl.ww, x) ∈ ls

/-- G-cursor for some object. -/
def GCursor : Prop := ∃ x, H.GCursorAt x

/-- **PL-CS** proscribes G1 and G-cursor. -/
def PLCS : Prop := ¬ H.G1 ∧ ¬ H.GCursor

variable {H}

theorem ldsg_depx_iff {x : O} {a b : T} :
    edgeWith H.ldsg (fun e => e = (Lbl.ww, x) ∨ e = (Lbl.wr, x)) a b ↔ H.DepX x a b := by
  constructor
  · rintro ⟨e, he, h⟩
    rcases he with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩

theorem GCursorAt_iff_GCursorCycle [DecidableEq O] {x : O} : H.GCursorAt x ↔ H.GCursorCycle x := by
  constructor
  · rintro ⟨a, b, hab, c, d, hbc, hcd, hda⟩
    obtain ⟨l₁, hw₁, hp₁⟩ := (star_iff_walk _).mp (Star.mono (fun _ _ h => ldsg_depx_iff.mpr h) hbc)
    obtain ⟨l₂, hw₂, hp₂⟩ := (star_iff_walk _).mp (Star.mono (fun _ _ h => ldsg_depx_iff.mpr h) hda)
    refine ⟨a, (Lbl.rw, x) :: (l₁ ++ (Lbl.ww, x) :: l₂),
      Walk.cons (show H.ldsg (.rw, x) a b from hab) (Walk.append hw₁ (Walk.cons (show H.ldsg (.ww, x) c d from hcd) hw₂)),
      ?_, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.mem_append] at he
      rcases he with rfl | (he | rfl | he)
      · rfl
      · rcases hp₁ e he with rfl | rfl <;> rfl
      · rfl
      · rcases hp₂ e he with rfl | rfl <;> rfl
    · have h₁ : l₁.count (Lbl.rw, x) = 0 :=
        List.count_eq_zero.mpr (fun h => by rcases hp₁ _ h with h' | h' <;> cases h')
      have h₂ : l₂.count (Lbl.rw, x) = 0 :=
        List.count_eq_zero.mpr (fun h => by rcases hp₂ _ h with h' | h' <;> cases h')
      simp [List.count_append, h₁, h₂]
    · simp
  · rintro ⟨a, ls, hw, hobj, hc, hww⟩
    have hmem : (Lbl.rw, x) ∈ ls := List.count_pos_iff.mp (by omega)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    have hc' : l₁.count (Lbl.rw, x) + l₂.count (Lbl.rw, x) = 0 := by
      simp [List.count_append] at hc; omega
    -- every other edge is a dependency labelled `x`
    have hdep : ∀ e ∈ l₂ ++ l₁, e = (Lbl.ww, x) ∨ e = (Lbl.wr, x) ∨ e = (Lbl.sd, x) := by
      intro e he
      have hex : e.2 = x := by
        apply hobj e
        rcases List.mem_append.mp he with h | h
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
        · exact List.mem_append.mpr (Or.inl h)
      have hne : e ≠ (Lbl.rw, x) := by
        rintro rfl
        simp at he
        rcases he with h | h
        · have := List.count_pos_iff.mpr h; omega
        · have := List.count_pos_iff.mpr h; omega
      obtain ⟨k, o⟩ := e
      simp only at hex; subst hex
      cases k with
      | ww => exact Or.inl rfl
      | wr => exact Or.inr (Or.inl rfl)
      | rw => exact absurd rfl hne
      | sd => exact Or.inr (Or.inr rfl)
    obtain ⟨u, hau, hrest⟩ := Walk.split hw
    cases hrest with
    | @cons _ v _ _ _ huv hva =>
      have hcyc : Walk H.ldsg v u (l₂ ++ l₁) := Walk.append hva hau
      have hwwm : (Lbl.ww, x) ∈ l₂ ++ l₁ := by
        rcases List.mem_append.mp hww with h | h
        · exact List.mem_append.mpr (Or.inr h)
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h (by simp)
          · exact List.mem_append.mpr (Or.inl h)
      obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hwwm
      rw [hm] at hcyc
      obtain ⟨c, hvc, hrest'⟩ := Walk.split hcyc
      cases hrest' with
      | @cons _ d _ _ _ hcd hdv =>
        have hp : ∀ e ∈ m₁ ++ (Lbl.ww, x) :: m₂, e = (Lbl.ww, x) ∨ e = (Lbl.wr, x) ∨ e = (Lbl.sd, x) := by
          rw [← hm]; exact hdep
        have hsd : ∀ {y z : T} {ls : List (Lbl × O)}, Walk H.ldsg y z ls →
            (∀ e ∈ ls, e = (Lbl.ww, x) ∨ e = (Lbl.wr, x) ∨ e = (Lbl.sd, x)) → Star (H.DepX x) y z := by
          intro y z ls hw hp
          induction hw with
          | nil => exact Star.refl _
          | @cons y' z' _ e _ he _ ih =>
            have hpe := hp e (List.mem_cons_self ..)
            have hrest := ih (fun e' h => hp e' (List.mem_cons_of_mem _ h))
            rcases hpe with rfl | rfl | rfl
            · exact Star.head (Or.inl he) hrest
            · exact Star.head (Or.inr he) hrest
            · exact he.elim
        refine ⟨u, v, huv, c, d, hsd hvc (fun e he => hp e (by simp [he])), hcd,
          hsd hdv (fun e he => hp e (by simp [he]))⟩

theorem GCursorAt.GSingle {x : O} (h : H.GCursorAt x) : H.GSingle := by
  obtain ⟨a, b, ⟨hne, ha, w, hw, hn⟩, c, d, hbc, hcd, hda⟩ := h
  have hdx : ∀ y z, H.DepX x y z → H.Dep y z := by
    rintro y z (⟨hne', hn'⟩ | ⟨hne', hz, hr⟩)
    · exact Or.inl ⟨hne', x, hn'⟩
    · exact Or.inr ⟨hne', hz, x, hr⟩
  refine ⟨a, b, ⟨hne, ha, x, w, hw, hn⟩, ?_⟩
  exact Star.trans (Star.mono hdx hbc)
    (Star.head (Or.inl ⟨hcd.1, x, hcd.2⟩) (Star.mono hdx hda))

theorem PL2plus.PLCS (h : H.PL2plus) : H.PLCS :=
  ⟨h.1, fun ⟨_, hx⟩ => h.2 (GCursorAt.GSingle hx)⟩

theorem PLCS.PL2 (h : H.PLCS) : H.PL2 := h.1

end CursorStability

/-! ## Update serializability -/

section UpdateSerializability

variable (H : History T O)

/-- An update transaction: it wrote something. -/
def Update (t : T) : Prop := ∃ x, 0 < H.nw t x

/-- The nodes of the graph used for `Tᵢ`: the update transactions and `Tᵢ`. -/
def InU (i t : T) : Prop := H.Update t ∨ t = i

/-- DSG edges between nodes of that graph. -/
def ConfIn (i a b : T) : Prop := H.Conf a b ∧ H.InU i a ∧ H.InU i b

/-- **G-update(Tᵢ)**: the DSG of the update transactions and `Tᵢ` has a cycle with at least one
anti-dependency edge. -/
def GUpdate (i : T) : Prop := ∃ a b, H.RW a b ∧ H.InU i a ∧ H.InU i b ∧ Star (H.ConfIn i) b a

/-- **PL-3U** proscribes G1 and G-update (for every committed transaction). -/
def PL3U : Prop := ¬ H.G1 ∧ ∀ i, H.Committed i → ¬ H.GUpdate i

/-- DSG edges between update transactions. -/
def ConfU (a b : T) : Prop := H.Conf a b ∧ H.Update a ∧ H.Update b

/-- **No-update-conflict-misses** for `Tᵢ`: if `Tᵢ` depends on `Tⱼ`, it does not miss the effects
of any update transaction from which a path of conflicts among update transactions leads to
`Tⱼ`. -/
def NoUpdateConflictMisses (i : T) : Prop :=
  ∀ j k, TransGen H.Dep j i → Star H.ConfU k j → ¬ ∃ x m, H.ReadsInst i x m ∧ H.VO x m k

variable {H}

theorem Dep.update_src {a b : T} (h : H.Dep a b) : H.Update a := by
  rcases h with ⟨-, x, hn⟩ | ⟨-, -, x, hr⟩
  · exact ⟨x, hn.1.1.2⟩
  · exact ⟨x, hr.1.2⟩

theorem WW.update {a b : T} (h : H.WW a b) : H.Update a ∧ H.Update b := by
  obtain ⟨-, x, hn⟩ := h
  exact ⟨⟨x, hn.1.1.2⟩, ⟨x, hn.1.2.1.2⟩⟩

theorem RW.update_tgt {a b : T} (h : H.RW a b) : H.Update b := by
  obtain ⟨-, -, x, w, -, hn⟩ := h
  exact ⟨x, hn.1.2.1.2⟩

/-- A dependency path between nodes of the graph stays in the graph (every intermediate node is
the source of a dependency edge, so an update transaction). -/
theorem star_dep_confIn {i a b : T} (h : Star H.Dep a b) (_ha : H.InU i a) (hb : H.InU i b) :
    Star (H.ConfIn i) a b := by
  induction h with
  | refl => exact Star.refl _
  | @tail y z hay hyz ih =>
    have hy : H.InU i y := Or.inl hyz.update_src
    exact Star.tail (ih hy) ⟨Dep.conf hyz, hy, hb⟩

theorem GSingle.GUpdate {a b : T} (hab : H.RW a b) (hba : Star H.Dep b a) : H.GUpdate a :=
  ⟨a, b, hab, Or.inr rfl, Or.inl hab.update_tgt,
    star_dep_confIn hba (Or.inl hab.update_tgt) (Or.inr rfl)⟩

theorem GUpdate.G2 {i : T} (h : H.GUpdate i) : H.G2 := by
  obtain ⟨a, b, hab, -, -, hba⟩ := h
  exact ⟨a, b, hab, Star.mono (fun _ _ h => h.1) hba⟩

theorem PL3.PL3U (h : H.PL3) : H.PL3U := ⟨h.1, fun _ _ hg => h.2 (GUpdate.G2 hg)⟩

theorem PL3U.PL2plus (h : H.PL3U) : H.PL2plus := by
  refine ⟨h.1, ?_⟩
  rintro ⟨a, b, hab, hba⟩
  exact h.2 a hab.committed.1 (GSingle.GUpdate hab hba)

/-! ### No-update-conflict-misses, for read-only transactions -/

theorem conf_out_of_readOnly {i u : T} (hro : ¬ H.Update i) (h : H.Conf i u) : H.RW i u := by
  rcases h with h | h
  · exact absurd h.update_src hro
  · exact h

theorem conf_into_readOnly {i v : T} (hro : ¬ H.Update i) (h : H.Conf v i) : H.Dep v i := by
  rcases h with h | h
  · exact h
  · exact absurd h.update_tgt hro

/-- A path from a node other than the read-only `Tᵢ` either stays among update transactions,
or reaches `Tᵢ` a first time through an edge `v → Tᵢ` and goes on from there. -/
theorem confIn_first_visit {i s t : T} (hro : ¬ H.Update i) (hs : s ≠ i)
    (h : Star (H.ConfIn i) s t) :
    Star H.ConfU s t ∨ ∃ v, Star H.ConfU s v ∧ H.ConfIn i v i ∧ Star (H.ConfIn i) i t := by
  induction h with
  | refl => exact Or.inl (Star.refl _)
  | @tail y z hsy hyz ih =>
    rcases ih with ih | ⟨v, hsv, hvi, hit⟩
    · by_cases hz : z = i
      · subst hz; exact Or.inr ⟨y, ih, hyz, Star.refl _⟩
      · have hy : y ≠ i := by
          rintro rfl
          obtain ⟨b, -, hb⟩ | heq := (show (∃ b, Star H.ConfU s b ∧ H.ConfU b y) ∨ s = y from by
            rcases ih with _ | ⟨h₁, h₂⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨_, h₁, h₂⟩)
          · exact hro hb.2.2
          · exact hs heq
        exact Or.inl (Star.tail ih ⟨hyz.1, hyz.2.1.resolve_right hy, hyz.2.2.resolve_right hz⟩)
    · exact Or.inr ⟨v, hsv, hvi, Star.tail hit hyz⟩

/-- **No-update-conflict-misses ⇔ no G-update**, for a read-only committed transaction, when the
update transactions have no conflict cycle among themselves. -/
theorem GUpdate_iff_updateConflictMiss {i : T} (hi : H.Committed i) (hro : ¬ H.Update i)
    (hU : ∀ a, ¬ TransGen H.ConfU a a) : H.GUpdate i ↔ ¬ H.NoUpdateConflictMisses i := by
  have confU_confIn : ∀ {a b : T}, Star H.ConfU a b → Star (H.ConfIn i) a b := fun h =>
    Star.mono (fun _ _ h => ⟨h.1, Or.inl h.2.1, Or.inl h.2.2⟩) h
  constructor
  · -- a cycle through `i` leaves it by an anti-dependency and comes back by a dependency
    rintro ⟨a, b, hab, ha, hb, hba⟩ hno
    have hcyc : TransGen (H.ConfIn i) a a := TG.of_head_star ⟨RW.conf hab, ha, hb⟩ hba
    -- rotate the cycle to start at `i` (if it avoids `i`, it is a cycle of update transactions)
    have hii : TransGen (H.ConfIn i) i i := by
      by_cases hbi : b = i
      · subst hbi; exact TG.trans_star (TG.of_star_tail hba ⟨RW.conf hab, ha, hb⟩) (Star.refl _)
      · rcases confIn_first_visit hro hbi hba with hu | ⟨v, hbv, hvi, hia⟩
        · by_cases hai : a = i
          · subst hai
            rcases hu with _ | ⟨_, hlast⟩
            · exact absurd rfl hbi
            · exact absurd hlast.2.2 hro
          · exact absurd (TG.of_star_tail hu ⟨RW.conf hab, (ha.resolve_right hai), hab.update_tgt⟩)
              (hU b)
        · exact TG.of_star_trans hia (TG.of_star_tail (Star.trans (Star.single ⟨RW.conf hab, ha, hb⟩) (confU_confIn hbv)) hvi)
    obtain ⟨u, hiu, hui⟩ := TG.cases_head hii
    have hrw : H.RW i u := conf_out_of_readOnly hro hiu.1
    rcases confIn_first_visit hro (Ne.symm hrw.ne) hui with hu | ⟨v, huv, hvi, -⟩
    · rcases Star.cases_head hu |>.symm with ⟨c, hc, -⟩ | heq
      · -- a path of update transactions cannot end at the read-only `i`
        rcases hu with _ | ⟨_, hlast⟩
        · exact hrw.ne rfl
        · exact hro hlast.2.2
      · exact hrw.ne heq.symm
    · obtain ⟨-, -, x, m, hrd, hn⟩ := hrw
      exact hno v u (.single (conf_into_readOnly hro hvi.1)) huv ⟨x, m, hrd, hn.1⟩
  · -- a miss gives the cycle `i →rw u →ww* k →conf* j →dep+ i`
    intro hmiss
    have hex : ∃ j k, TransGen H.Dep j i ∧ Star H.ConfU k j ∧
        ∃ x m, H.ReadsInst i x m ∧ H.VO x m k := by
      refine Classical.byContradiction fun hne => hmiss ?_
      intro j k hji hkj hm
      exact hne ⟨j, k, hji, hkj, hm⟩
    obtain ⟨j, k, hji, hkj, x, m, hrd, hvo⟩ := hex
    obtain ⟨u, hn, huk⟩ := VO.exists_next hvo
    have hui : u ≠ i := by rintro rfl; exact hro ⟨x, hn.1.2.1.2⟩
    have hrw : H.RW i u := ⟨Ne.symm hui, hi, x, m, hrd, hn⟩
    have hjU : H.Update j := (TG.cases_head hji |>.elim fun _ h => h.1.update_src)
    have huk' : Star (H.ConfIn i) u k := by
      rcases huk with rfl | h
      · exact Star.refl _
      · exact confU_confIn (TG.toStar (TG.mono
          (fun _ _ h => ⟨Dep.conf (WW.dep h), (WW.update h).1, (WW.update h).2⟩) (VO.ww_chain h)))
    refine ⟨i, u, hrw, Or.inr rfl, Or.inl hrw.update_tgt, ?_⟩
    exact Star.trans huk' (Star.trans (confU_confIn hkj)
      (star_dep_confIn (TG.toStar hji) (Or.inl hjU) (Or.inr rfl)))

end UpdateSerializability

/-! ## Strict serializability -/

section StrictSerializability

variable (H : History T O) (τ : TimeOrder H)

/-- The real-time serialization graph: DSG edges, and `a → b` when `a` commits before `b`
starts (a start-dependency). -/
def RSG (a b : T) : Prop := H.Conf a b ∨ H.SD τ a b

/-- **PL-SS** proscribes G1 and every cycle of the real-time serialization graph. -/
def PLSS : Prop := ¬ H.G1 ∧ ∀ a, ¬ TransGen (H.RSG τ) a a

variable {H τ}

/-- **PL-SS is serializability in an order that respects real time.** -/
theorem PLSS_iff : H.PLSS τ ↔ ∃ S : SerialOrder H, ∀ a b, H.SD τ a b → S.lt a b := by
  constructor
  · rintro ⟨hG1, hac⟩
    obtain ⟨S, hS⟩ := exists_serialOrder_extending (H.RSG τ) (fun _ _ h => Or.inl h)
      (fun _ _ h => by rcases h with h | h; exact h.committed; exact ⟨h.2.1, h.2.2.1⟩)
      hac (fun h => hG1 (Or.inl h)) (fun h => hG1 (Or.inr (Or.inl h)))
    exact ⟨S, fun a b h => hS a b (Or.inr h)⟩
  · rintro ⟨S, hS⟩
    refine ⟨(PL3_of_serializable ⟨S⟩).1, fun a ha => ?_⟩
    have : ∀ {x y : T}, TransGen (H.RSG τ) x y → S.lt x y := by
      intro x y hxy
      induction hxy with
      | single h => rcases h with h | h; exact S.conf_lt h; exact hS _ _ h
      | tail _ h ih => rcases h with h | h; exact S.trans _ _ _ ih (S.conf_lt h); exact S.trans _ _ _ ih (hS _ _ h)
    exact S.irrefl a (this ha)

theorem PLSS.PL3 (h : H.PLSS τ) : H.PL3 :=
  PL3_of_serializable (by obtain ⟨S, -⟩ := PLSS_iff.mp h; exact ⟨S⟩)

end StrictSerializability

/-! ## Examples -/

/-- Lost update violates cursor stability (on `x`). -/
theorem HlostUpdate_not_PLCS : ¬ HlostUpdate.PLCS := by
  rintro ⟨-, h⟩
  refine h ⟨0, 2, 1, ⟨by decide, by decide, 0, by decide, by decide⟩, 1, 2, Star.refl _,
    ⟨by decide, by decide⟩, Star.refl _⟩

/-- Read skew is allowed by cursor stability (its cycle uses two objects). -/
theorem HreadSkew_PLCS : HreadSkew.PLCS := by
  refine ⟨HreadSkew_PL2, ?_⟩
  rintro ⟨x, a, b, hab, c, d, hbc, hcd, hda⟩
  -- on each object the labelled edges, anti-dependencies included, have no cycle
  have hx : x = 0 ∨ x = 1 := by
    have := hcd.2.1.2.1.2
    have := simple_nw_pos.mp this
    simp at this; omega
  let f : Nat → Nat → Nat := fun x t => if x = 0 then (match t with | 0 => 0 | 1 => 2 | _ => 1) else t
  have hin : ∀ y z, (HreadSkew.DepX x y z ∨ HreadSkew.RWx x y z) → y ∈ [0, 1, 2] ∧ z ∈ [0, 1, 2] := by
    rintro y z ((⟨-, hn⟩ | ⟨-, hz, hr⟩) | ⟨-, hy, w, -, hn⟩)
    · exact ⟨hn.1.1.1, hn.1.2.1.1⟩
    · exact ⟨hr.1.1, hz⟩
    · exact ⟨hy, hn.1.2.1.1⟩
  have hdec : ∀ x ∈ [0, 1], ∀ y ∈ [0, 1, 2], ∀ z ∈ [0, 1, 2],
      (HreadSkew.WWx x y z ∨ HreadSkew.WRx x y z ∨
        (y ≠ z ∧ y ∈ [0, 1, 2] ∧ ∃ w ∈ [0, 1, 2], HreadSkew.ReadsInst y x w ∧ HreadSkew.Next x w z)) →
      f x y < f x z := by
    unfold WWx WRx Committed; decide
  have hrank : ∀ y z, (HreadSkew.DepX x y z ∨ HreadSkew.RWx x y z) → f x y < f x z := by
    intro y z h
    obtain ⟨hy, hz⟩ := hin y z h
    apply hdec x (by rcases hx with rfl | rfl <;> decide) y hy z hz
    rcases h with (h | h) | ⟨hne, hy', w, hw, hn⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hne, hy', w, hw.1.1, hw, hn⟩)
  have hpath : ∀ {y z}, Star (HreadSkew.DepX x) y z → f x y ≤ f x z := fun h =>
    TG.star_le_of_rank (f x) (fun y z h => hrank y z (Or.inl h)) h
  have h₁ := hrank a b (Or.inr hab)
  have h₂ := hpath hbc
  have h₃ := hrank c d (Or.inl (Or.inl hcd))
  have h₄ := hpath hda
  omega

/-- The long fork: two read-only transactions see the two independent updates in different
orders. Every transaction's view is consistent with the updates, so it is PL-3U, but there is no
single serial order. -/
abbrev HlongFork : History Nat Nat :=
  simple [0, 1, 2, 3, 4] [(0, 0), (0, 1), (1, 0), (2, 1)]
    [(3, 0, 1), (3, 1, 0), (4, 0, 0), (4, 1, 2)] id (by intro a _ b _ h; exact h)

theorem HlongFork_not_PL3 : ¬ HlongFork.PL3 := by
  rintro ⟨-, h⟩
  -- `T3 →rw T2 →wr T4 →rw T1 →wr T3`
  exact h ⟨3, 2, by decide, Star.tail (Star.tail (Star.single (show HlongFork.Conf 2 4 by decide))
    (show HlongFork.Conf 4 1 by decide)) (show HlongFork.Conf 1 3 by decide)⟩

theorem simple_update_iff {txns : List Nat} {writes : List (Nat × Nat)}
    {reads : List (Nat × Nat × Nat)} {rank : Nat → Nat}
    {hrank : ∀ a ∈ txns, ∀ b ∈ txns, rank a = rank b → a = b} {t : Nat} :
    (simple txns writes reads rank hrank).Update t ↔ ∃ e ∈ writes, e.1 = t := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(t, x), simple_nw_pos.mp hx, rfl⟩
  · rintro ⟨⟨t', x⟩, he, rfl⟩
    exact ⟨x, simple_nw_pos.mpr he⟩

theorem HlongFork_PL3U : HlongFork.PL3U := by
  refine ⟨simple_PL2 (by decide), ?_⟩
  intro i hi hg
  obtain ⟨a, b, hab, ha, hb, hba⟩ := hg
  have hcyc : TransGen (HlongFork.ConfIn i) a a := TG.of_head_star ⟨RW.conf hab, ha, hb⟩ hba
  -- for each `i`, a rank on the graph of the update transactions and `i`
  let f : Nat → Nat → Nat := fun i t =>
    if i = 3 then (match t with | 0 => 0 | 1 => 1 | 3 => 2 | 2 => 3 | _ => 4)
    else if i = 4 then (match t with | 0 => 0 | 2 => 1 | 4 => 2 | 1 => 3 | _ => 4)
    else t
  have hdec : ∀ i ∈ [0, 1, 2, 3, 4], ∀ y ∈ [0, 1, 2, 3, 4], ∀ z ∈ [0, 1, 2, 3, 4],
      HlongFork.Conf y z → ((∃ e ∈ [(0, 0), (0, 1), (1, 0), (2, 1)], e.1 = y) ∨ y = i) →
      ((∃ e ∈ [(0, 0), (0, 1), (1, 0), (2, 1)], e.1 = z) ∨ z = i) → f i y < f i z := by
    decide
  have := no_cycle_of_rank (R := HlongFork.ConfIn i) (l := [0, 1, 2, 3, 4]) (f i)
    (fun y z h => h.1.committed)
    (fun y hy z hz h => hdec i hi y hy z hz h.1
      (by rcases h.2.1 with h' | h'; exact Or.inl (simple_update_iff.mp h'); exact Or.inr h')
      (by rcases h.2.2 with h' | h'; exact Or.inl (simple_update_iff.mp h'); exact Or.inr h'))
    hcyc
  omega

theorem HlongFork_PL2plus : HlongFork.PL2plus := PL3U.PL2plus HlongFork_PL3U

/-- Stale read: `T1` writes `x1` and commits; `T2` starts afterwards and reads `x0`. Serializable
(`T0, T2, T1`) but not in real-time order. -/
abbrev HstaleRead : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (1, 0)] [(2, 0, 0)] id (by intro a _ b _ h; exact h)

/-- `Tt` runs during `[2t, 2t + 1]`. -/
def τstale : TimeOrder HstaleRead :=
  TimeOrder.ofTimes HstaleRead (fun t => 2 * t) (fun t => 2 * t + 1)
    (fun _ _ => by omega) (fun _ _ _ _ _ => by omega)

theorem HstaleRead_PL3 : HstaleRead.PL3 := by
  refine PL3_of_acyclic (simple_noG1a (by decide)) simple_noG1b ?_
  intro a ha
  let f : Nat → Nat := fun t => match t with | 0 => 0 | 1 => 2 | _ => 1
  have := no_cycle_of_rank (R := HstaleRead.Conf) (l := [0, 1, 2]) f (fun _ _ h => h.committed)
    (by decide) ha
  omega

theorem HstaleRead_not_PLSS : ¬ HstaleRead.PLSS τstale := by
  rintro ⟨-, h⟩
  -- `T2 →rw T1` and `T1` commits (time 3) before `T2` starts (time 4)
  refine h 2 (.tail (.single (Or.inl (Or.inr (show HstaleRead.RW 2 1 by decide))))
    (Or.inr (show HstaleRead.SD τstale 1 2 from ⟨by decide, by decide, by decide, ?_⟩)))
  show 2 * 1 + 1 < 2 * 2
  omega

/-- Write skew is not PL-3U: both writers are update transactions. -/
theorem HwriteSkew_not_PL3U : ¬ HwriteSkew.PL3U := by
  rintro ⟨-, h⟩
  refine h 1 (by decide) ⟨1, 2, by decide, Or.inr rfl, Or.inl ⟨1, by decide⟩, Star.single ?_⟩
  exact ⟨Or.inr (by decide), Or.inl ⟨1, by decide⟩, Or.inr rfl⟩

/-- The new separations: PL-2+ ⊊ PL-CS ⊊ PL-2, PL-3 ⊊ PL-3U ⊊ PL-2+ (strictly above), and
PL-SS ⊊ PL-3. -/
theorem more_levels_strict :
    (∃ H : History Nat Nat, H.PLCS ∧ ¬ H.PL2plus) ∧
    (∃ H : History Nat Nat, H.PL2 ∧ ¬ H.PLCS) ∧
    (∃ H : History Nat Nat, H.PL3U ∧ ¬ H.PL3) ∧
    (∃ H : History Nat Nat, H.PL2plus ∧ ¬ H.PL3U) ∧
    (∃ (H : History Nat Nat) (τ : TimeOrder H), H.PL3 ∧ ¬ H.PLSS τ) :=
  ⟨⟨_, HreadSkew_PLCS, HreadSkew_not_PL2plus⟩,
   ⟨_, HlostUpdate_PL2, HlostUpdate_not_PLCS⟩,
   ⟨_, HlongFork_PL3U, HlongFork_not_PL3⟩,
   ⟨_, HwriteSkew_PL2plus, HwriteSkew_not_PL3U⟩,
   ⟨_, τstale, HstaleRead_PL3, HstaleRead_not_PLSS⟩⟩

end History

end Adya
