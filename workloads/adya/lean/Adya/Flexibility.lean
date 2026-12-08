import Adya.Examples

/-!
# The Flexibility Theorem (Section 3.4)

The ANSI standard, as read by Berenson et al., defines isolation levels by *preventing*
patterns of events, which amounts to describing a locking implementation:

* **P0 (dirty write)**: `w1(x) … w2(x)` while `T1` is still running;
* **P1 (dirty read)**: `w1(x) … r2(x)` while `T1` is still running;
* **P2 (fuzzy read)**: `r1(x) … w2(x)` while `T1` is still running.

READ UNCOMMITTED proscribes P0, READ COMMITTED P0–P1, REPEATABLE READ P0–P2 (SERIALIZABLE adds
P3, the predicate form of P2, not modelled here). The thesis's **Flexibility Theorem** says its
graph-based levels allow everything the preventative interpretation allows, and strictly more:

* **containment**: a history allowed by the preventative interpretation at a level is allowed
  by the corresponding PL level;
* **strictness**: some histories are allowed by the PL level but not by the preventative one.

## The model

The preventative phenomena talk about the timing of events, so a history is paired with an
`Execution`: a time for each write, each read and each transaction's end (commit or abort).

The containment direction also needs the assumption behind the preventative reading: data is
stored in a single version, as in a locking system (`SingleVersion`): the version order is the
order of the final writes; a read returns the latest value of the object at the time of the
read, so it sees neither a version that was already overwritten nor one later undone by an
abort. The thesis uses these facts informally ("a reader sees only final committed state that
cannot later abort").

## Results

* `PL1_of_preventative`: single version + no P0 ⇒ PL-1.
* `PL2_of_preventative`: single version + no P0, P1 ⇒ PL-2.
* `PL3_of_preventative`: single version + no P0, P1, P2 ⇒ PL-3 (for item histories; the thesis
  says this case is immediate from locking being serializable, without proof).
* `strict_P0`, `strict_P1`, `strict_P2`: serializable (PL-3) histories whose executions exhibit
  P0, P1 and P2 respectively: the multi-version and optimistic executions the new definitions
  were designed to admit.

In every case the proof is the same: under the prohibitions, each DSG edge ends after it
starts in "end time", so a transaction's end time is a rank on the graph.
-/

open Relation

namespace Adya

namespace History

variable {T O : Type}

/-- The timing of a history's events. -/
structure Execution (H : History T O) where
  /-- When transaction `t` wrote version `k` of `x`. -/
  wtime : T → O → Nat → Nat
  /-- When the read `r_t(x_w:k)` happened. -/
  rtime : T → O → T → Nat → Nat
  /-- When `t` committed or aborted. -/
  etime : T → Nat
  write_before_end : ∀ t x k, k < H.nw t x → wtime t x k < etime t
  read_before_end : ∀ t x w k, H.rd t x w k → rtime t x w k < etime t
  read_after_write : ∀ t x w k, H.rd t x w k → wtime w x k < rtime t x w k

variable {H : History T O} (E : Execution H)

/-- No **P0**: once `i` wrote `x`, nobody else writes `x` until `i` ends. -/
def NoP0 : Prop := ∀ i j x k k', i ≠ j → k < H.nw i x → k' < H.nw j x →
  E.wtime i x k < E.wtime j x k' → E.etime i < E.wtime j x k'

/-- No **P1**: once `i` wrote `x`, nobody else reads `x` until `i` ends. -/
def NoP1 : Prop := ∀ i j x w k k', i ≠ j → k < H.nw i x → H.rd j x w k' →
  E.wtime i x k < E.rtime j x w k' → E.etime i < E.rtime j x w k'

/-- No **P2**: once `i` read `x`, nobody else writes `x` until `i` ends. -/
def NoP2 : Prop := ∀ i j x w k k', i ≠ j → H.rd i x w k → k' < H.nw j x →
  E.rtime i x w k < E.wtime j x k' → E.etime i < E.wtime j x k'

/-- Single-version storage, the setting of the preventative interpretation. -/
structure SingleVersion : Prop where
  /-- The version order is the order of the final writes. -/
  vo_time : ∀ x a b, H.VO x a b → E.wtime a x (H.final a x) < E.wtime b x (H.final b x)
  /-- A read of another transaction's `x_w:k` happens before `w` writes `x` again … -/
  latest_own : ∀ j x w k k', H.rd j x w k → w ≠ j → k < k' → k' < H.nw w x →
    E.rtime j x w k < E.wtime w x k'
  /-- … before any later installed version of `x` is written … -/
  latest : ∀ j x w k m, H.rd j x w k → w ≠ j → H.VO x w m →
    E.rtime j x w k < E.wtime m x (H.final m x)
  /-- … and, if `w` aborts, before the abort undoes its write. -/
  undo : ∀ j x w k, H.rd j x w k → w ≠ j → ¬ H.Committed w → E.rtime j x w k < E.etime w

variable {E}

theorem Installs.final_lt {t : T} {x : O} (h : H.Installs t x) : H.final t x < H.nw t x := by
  have := h.2; simp only [final]; omega

theorem ww_etime (h0 : NoP0 E) (sv : SingleVersion E) {a b : T} (h : H.WW a b) :
    E.etime a < E.etime b := by
  obtain ⟨hne, x, hn⟩ := h
  have hb := hn.1.2.1
  have := h0 a b x _ _ hne hn.1.1.final_lt hb.final_lt (sv.vo_time x a b hn.1)
  have := E.write_before_end b x _ hb.final_lt
  omega

theorem wr_etime (h1 : NoP1 E) {a b : T} (h : H.WR a b) : E.etime a < E.etime b := by
  obtain ⟨hne, -, x, ha, hr⟩ := h
  have := h1 a b x a _ _ hne ha.final_lt hr (E.read_after_write b x a _ hr)
  have := E.read_before_end b x a _ hr
  omega

theorem dep_etime (h0 : NoP0 E) (h1 : NoP1 E) (sv : SingleVersion E) {a b : T} (h : H.Dep a b) :
    E.etime a < E.etime b := by
  rcases h with h | h
  · exact ww_etime h0 sv h
  · exact wr_etime h1 h

theorem rw_etime (h0 : NoP0 E) (h2 : NoP2 E) (sv : SingleVersion E) {a b : T} (h : H.RW a b) :
    E.etime a < E.etime b := by
  obtain ⟨hne, -, x, w, ⟨hw, hr⟩, hn⟩ := h
  by_cases hwa : w = a
  · subst hwa
    exact TG.irrefl_of_rank E.etime (fun _ _ h => ww_etime h0 sv h) (VO.ww_chain hn.1)
  · have hb := hn.1.2.1
    have := h2 a b x w _ _ hne hr hb.final_lt (sv.latest a x w _ b hr hwa hn.1)
    have := E.write_before_end b x _ hb.final_lt
    omega

theorem noG1a_of_preventative (h1 : NoP1 E) (sv : SingleVersion E) : ¬ H.G1a := by
  rintro ⟨r, x, w, k, hr, hrd, hw⟩
  have hwr : w ≠ r := by rintro rfl; exact hw hr
  have h₁ := sv.undo r x w k hrd hwr hw
  have h₂ := h1 w r x w k k hwr (H.rd_valid hrd) hrd (E.read_after_write r x w k hrd)
  omega

theorem noG1b_of_preventative (h1 : NoP1 E) (sv : SingleVersion E) : ¬ H.G1b := by
  rintro ⟨r, x, w, k, -, hne, hrd, hk⟩
  have hlt := H.rd_valid hrd
  have hfin : H.final w x < H.nw w x := by simp only [final]; omega
  have hkf : k < H.final w x := by simp only [final] at hk ⊢; omega
  have h₁ := sv.latest_own r x w k _ hrd (Ne.symm hne) hkf hfin
  have h₂ := h1 w r x w k k (Ne.symm hne) hlt hrd (E.read_after_write r x w k hrd)
  have h₃ := E.write_before_end w x _ hfin
  omega

/-- **Flexibility, PL-1.** -/
theorem PL1_of_preventative (h0 : NoP0 E) (sv : SingleVersion E) : H.PL1 := by
  rintro ⟨a, ha⟩
  exact Nat.lt_irrefl _ (TG.irrefl_of_rank E.etime (fun _ _ h => ww_etime h0 sv h) ha)

/-- **Flexibility, PL-2.** -/
theorem PL2_of_preventative (h0 : NoP0 E) (h1 : NoP1 E) (sv : SingleVersion E) : H.PL2 := by
  rintro (h | h | ⟨a, ha⟩)
  · exact noG1a_of_preventative h1 sv h
  · exact noG1b_of_preventative h1 sv h
  · exact Nat.lt_irrefl _ (TG.irrefl_of_rank E.etime (fun _ _ h => dep_etime h0 h1 sv h) ha)

/-- **Flexibility, PL-3** (item histories). -/
theorem PL3_of_preventative (h0 : NoP0 E) (h1 : NoP1 E) (h2 : NoP2 E) (sv : SingleVersion E) :
    H.PL3 := by
  refine ⟨PL2_of_preventative h0 h1 sv, ?_⟩
  rintro ⟨a, b, hab, hba⟩
  have hconf : ∀ x y, H.Conf x y → E.etime x < E.etime y := by
    rintro x y (h | h)
    · exact dep_etime h0 h1 sv h
    · exact rw_etime h0 h2 sv h
  exact Nat.lt_irrefl _ (TG.irrefl_of_rank E.etime hconf (TG.of_head_star (RW.conf hab) hba))

/-! ## Strictness

Two histories, both serializable, under executions that a locking scheduler would not produce.

* `HblindWrites` (`T1`, `T2` overwrite `x` blindly) with `w1(x)` at 2, `w2(x)` at 3 and `T1`
  ending at 4: P0.
* `Hflex`: `T1` reads `x0`, `T2` writes `x2`; serial order `T0, T1, T2`.
  * `w2(x)` at 2, `r1(x0)` at 3, `T2` ending at 4: P1 (the reader ignores an uncommitted write,
    as multi-version and optimistic schemes do).
  * `r1(x0)` at 2, `w2(x)` at 3, `T1` ending at 4: P2 (the writer does not wait for the
    reader). -/

abbrev Hflex : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (2, 0)] [(1, 0, 0)] id (by intro a _ b _ h; exact h)

theorem Hflex_PL3 : Hflex.PL3 := by
  refine ⟨simple_PL2 (by decide), ?_⟩
  have hrw : ∀ a b, Hflex.RW a b → a < b := by
    rintro a b ⟨-, -, x, w, hri, hn⟩
    have hr := (simple_readsInst.mp hri).2.2
    simp at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    have hb := (simple_vo.mp hn.1).2
    simp at hb
    omega
  have hconf : ∀ a b, Hflex.Conf a b → a < b := by
    rintro a b (h | h)
    · exact simple_dep_rank (by decide) h
    · exact hrw a b h
  rintro ⟨a, b, hab, hba⟩
  exact Nat.lt_irrefl _ (TG.irrefl_of_rank id hconf (TG.of_head_star (RW.conf hab) hba))

section SimpleExec

variable {txns : List Nat} {writes : List (Nat × Nat)} {reads : List (Nat × Nat × Nat)}
  {rank : Nat → Nat} {hrank : ∀ a ∈ txns, ∀ b ∈ txns, rank a = rank b → a = b}

theorem simple_lt_nw {t x k : Nat} :
    k < (simple txns writes reads rank hrank).nw t x ↔ (t, x) ∈ writes ∧ k = 0 := by
  by_cases h : (t, x) ∈ writes <;> simp [simple, h]

/-- An execution of a `simple` history from one write time, one read time and one end time
per transaction (enough when each transaction writes or reads at most once). -/
def simpleExec (wt rt et : Nat → Nat) (hw : ∀ e ∈ writes, wt e.1 < et e.1)
    (hr : ∀ e ∈ reads, rt e.1 < et e.1 ∧ wt e.2.2 < rt e.1) :
    Execution (simple txns writes reads rank hrank) where
  wtime t _ _ := wt t
  rtime t _ _ _ := rt t
  etime := et
  write_before_end := by
    intro t x k hk
    exact hw (t, x) (simple_lt_nw.mp hk).1
  read_before_end := by
    intro t x w k ⟨h, _, _⟩
    exact (hr (t, x, w) h).1
  read_after_write := by
    intro t x w k ⟨h, _, _⟩
    exact (hr (t, x, w) h).2

end SimpleExec

/-- Times for P1 on `Hflex`: `T0` writes at 0, ends at 1; `T2` writes at 2; `T1` reads at 3;
`T2` ends at 4; `T1` ends at 5. -/
def EflexP1 : Execution Hflex :=
  simpleExec (fun t => match t with | 2 => 2 | _ => 0) (fun _ => 3)
    (fun t => match t with | 0 => 1 | 1 => 5 | _ => 4) (by decide) (by decide)

theorem strict_P1 : ∃ (H : History Nat Nat) (E : Execution H), H.PL3 ∧ ¬ NoP1 E := by
  refine ⟨Hflex, EflexP1, Hflex_PL3, fun h => ?_⟩
  have := h 2 1 0 0 0 0 (by decide) (simple_lt_nw.mpr ⟨by decide, rfl⟩) ⟨by decide, by decide, rfl⟩
    (by decide)
  exact absurd this (by decide)

/-- Times for P2 on `Hflex`: `T0` writes at 0, ends at 1; `T1` reads at 2; `T2` writes at 3;
`T1` ends at 4; `T2` ends at 5. -/
def EflexP2 : Execution Hflex :=
  simpleExec (fun t => match t with | 2 => 3 | _ => 0) (fun _ => 2)
    (fun t => match t with | 0 => 1 | 1 => 4 | _ => 5) (by decide) (by decide)

theorem strict_P2 : ∃ (H : History Nat Nat) (E : Execution H), H.PL3 ∧ ¬ NoP2 E := by
  refine ⟨Hflex, EflexP2, Hflex_PL3, fun h => ?_⟩
  have := h 1 2 0 0 0 0 (by decide) ⟨by decide, by decide, rfl⟩ (simple_lt_nw.mpr ⟨by decide, rfl⟩)
    (by decide)
  exact absurd this (by decide)

/-- Times for P0 on `HblindWrites`: `T0` writes at 0, ends at 1; `T1` writes at 2; `T2` writes
at 3; `T1` ends at 4; `T2` ends at 5. -/
def EblindP0 : Execution HblindWrites :=
  simpleExec (fun t => match t with | 0 => 0 | 1 => 2 | _ => 3) (fun _ => 0)
    (fun t => match t with | 0 => 1 | 1 => 4 | _ => 5) (by decide) (by decide)

theorem strict_P0 : ∃ (H : History Nat Nat) (E : Execution H), H.PL3 ∧ ¬ NoP0 E := by
  refine ⟨HblindWrites, EblindP0, HblindWrites_PL3, fun h => ?_⟩
  have := h 1 2 0 0 0 (by decide) (simple_lt_nw.mpr ⟨by decide, rfl⟩)
    (simple_lt_nw.mpr ⟨by decide, rfl⟩) (by decide)
  exact absurd this (by decide)

/-! ## The containment hypotheses can all hold

A check that the hypotheses of `PL3_of_preventative` are not contradictory: the serial
execution of `Hflex` (`T0`, then `T1`, then `T2`) satisfies all of them. -/

/-- `T0` writes at 0, ends at 1; `T1` reads at 2, ends at 3; `T2` writes at 4, ends at 5. -/
def EflexSerial : Execution Hflex :=
  simpleExec (fun t => match t with | 2 => 4 | _ => 0) (fun _ => 2)
    (fun t => match t with | 0 => 1 | 1 => 3 | _ => 5) (by decide) (by decide)

theorem EflexSerial_preventative :
    NoP0 EflexSerial ∧ NoP1 EflexSerial ∧ NoP2 EflexSerial ∧ SingleVersion EflexSerial := by
  have hW : ∀ {t x k : Nat}, k < Hflex.nw t x → t ∈ [0, 2] ∧ x = 0 ∧ k = 0 := by
    intro t x k hk
    have := simple_lt_nw.mp hk
    simp at this ⊢; omega
  have hR : ∀ {t x w k : Nat}, Hflex.rd t x w k → t = 1 ∧ x = 0 ∧ w = 0 ∧ k = 0 := by
    intro t x w k ⟨h, _, hk⟩
    simp at h; omega
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j x k k' hij hk hk' hlt
    obtain ⟨hi, -, -⟩ := hW hk
    obtain ⟨hj, -, -⟩ := hW hk'
    have key : ∀ i ∈ [0, 2], ∀ j ∈ [0, 2], i ≠ j →
        EflexSerial.wtime i 0 0 < EflexSerial.wtime j 0 0 →
        EflexSerial.etime i < EflexSerial.wtime j 0 0 := by decide
    exact key i hi j hj hij hlt
  · intro i j x w k k' hij hk hrd hlt
    obtain ⟨hi, -, -⟩ := hW hk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hR hrd
    have key : ∀ i ∈ [0, 2], EflexSerial.wtime i 0 0 < EflexSerial.rtime 1 0 0 0 →
        EflexSerial.etime i < EflexSerial.rtime 1 0 0 0 := by decide
    exact key i hi hlt
  · intro i j x w k k' hij hrd hk' hlt
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hR hrd
    obtain ⟨hj, -, -⟩ := hW hk'
    have key : ∀ j ∈ [0, 2], 1 ≠ j → EflexSerial.rtime 1 0 0 0 < EflexSerial.wtime j 0 0 →
        EflexSerial.etime 1 < EflexSerial.wtime j 0 0 := by decide
    exact key j hj hij hlt
  · intro x a b h
    obtain ⟨⟨ha, haw⟩, ⟨hb, hbw⟩, hlt⟩ := simple_vo.mp h
    have ha' : a ∈ [0, 2] := by simp at haw ⊢; omega
    have hb' : b ∈ [0, 2] := by simp at hbw ⊢; omega
    have key : ∀ a ∈ [0, 2], ∀ b ∈ [0, 2], a < b →
        EflexSerial.wtime a 0 0 < EflexSerial.wtime b 0 0 := by decide
    exact key a ha' b hb' hlt
  · intro j x w k k' hrd _ hkk' hk'
    have := (hW hk').2.2
    omega
  · intro j x w k m hrd _ hvo
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hR hrd
    obtain ⟨-, ⟨-, hmw⟩, hlt⟩ := simple_vo.mp hvo
    have hm : m = 2 := by simp at hmw hlt; omega
    subst hm
    decide
  · intro j x w k hrd _ hc
    obtain ⟨-, -, rfl, -⟩ := hR hrd
    exact absurd (by decide) hc

end History

end Adya
