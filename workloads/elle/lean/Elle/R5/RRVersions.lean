import Elle.R5.RRGraph

/-!
# Round 5: rw-register's version graphs agree with clean interpretations

`version-graphs` (rw_register.clj:647) merges its sources' graphs, skipping a source that would
make a cycle, so each of its edges is one of a source's (`versionGraphs_edge`). The sources that
need no assumption about the database:

- `initialState_sound`: the initial state (`nil`) precedes every other version.
- `wfr_sound`: with `:wfr-keys?`, a transaction's read of a key precedes its write of it, in every
  interpretation in which writes follow reads (`WfrKeys`, Elle's assumption about the database).

The transaction-order, sequential-keys and linearizable-keys sources (each an assumption about
the database too) are left to the hypothesis that every source is sound (`RRKeys` proves the
latter two).

D13's fix steps over versions only `:info` ops wrote: from `a -> b -> c` it adds `a -> c`. An
`:info` writer may have committed or not, so this is sound only from edges that say something
about versions nobody installed: `VQ` asks of an edge `x -> y` the order, and that `x` is `nil`
when no committed writer installed `y`. Then `vq_step`: through an installed `b` the order is
transitive; through one nobody installed `a` is `nil`, version 0, and `c ≠ a` comes later.

- `stepOverInfo_inv`: what `step-over-info`'s loops keep (to a fixpoint, with fuel).
- `stepOverInfo_sound`, `initialState_sound13`, `wfr_sound13`, `sources_sound13`, `vgsOf_sound`:
  so the version graphs D13's fix uses are sound, from the initial state and `:wfr-keys?`.
- `vgsOf_keys`: they keep one entry per key.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister RInterp

variable {h : History} {I : RInterp}

/-! ## Merging keeps edges inside the union -/

theorem vgLink_edge {vgs : VGraphs} {k k' : Nat} {a b x y : Val} (he : VGEdge (vgLink vgs k a b) k' x y) :
    VGEdge vgs k' x y ∨ (k' = k ∧ x = a ∧ y = b) := by
  obtain ⟨es, hkes, hxy⟩ := he
  unfold vgLink at hkes
  rcases amUpdate_mem hkes with hkes | hkes
  · exact Or.inl ⟨es, hkes, hxy⟩
  · simp only [Prod.mk.injEq] at hkes
    obtain ⟨rfl, rfl⟩ := hkes
    have hin : (x, y) ∈ (vgs.lookup k').getD [] ∨ (x, y) = (a, b) := by
      split at hxy
      · exact Or.inl hxy
      · rcases List.mem_append.mp hxy with h1 | h1
        · exact Or.inl h1
        · simp only [List.mem_singleton] at h1; exact Or.inr h1
    rcases hin with hin | hin
    · obtain ⟨l, hl, hm⟩ := mem_lookup_getD hin
      exact Or.inl ⟨l, hl, hm⟩
    · simp only [Prod.mk.injEq] at hin
      exact Or.inr ⟨rfl, hin.1, hin.2⟩

theorem mergeVG_edge {a b : VGraphs} {k : Nat} {x y : Val} (he : VGEdge (mergeVG a b) k x y) :
    VGEdge a k x y ∨ VGEdge b k x y := by
  unfold mergeVG at he
  let P : VGraphs → Prop := fun acc => ∀ k x y, VGEdge acc k x y → VGEdge a k x y ∨ VGEdge b k x y
  refine foldl_inv b _ a P (fun k x y h => Or.inl h) ?_ k x y he
  intro ⟨k0, es⟩ hk0 acc hacc
  refine foldl_inv es _ acc P hacc ?_
  intro ⟨x0, y0⟩ hxy0 acc' hacc' k x y he
  rcases vgLink_edge he with he | ⟨rfl, rfl, rfl⟩
  · exact hacc' k x y he
  · exact Or.inr ⟨es, hk0, hxy0⟩

/-- **Each edge of `version-graphs` is one of a source's.** -/
theorem versionGraphs_edge {opts : Opts} {k : Nat} {x y : Val} (he : VGEdge (versionGraphs opts h).1 k x y) :
    ∃ src ∈ sources opts h, VGEdge src.2 k x y := by
  unfold versionGraphs versionGraphsFull at he
  simp only [Id.run, bind, pure] at he
  let P : VGraphs × List String × List (Nat × List String) → Prop := fun st =>
    ∀ k x y, VGEdge st.1 k x y → ∃ src ∈ sources opts h, VGEdge src.2 k x y
  generalize hS : forIn (m := Id) (sources opts h) _ _ = S at he
  have key : P S := by
    rw [← hS]
    refine forIn_list_inv _ _ _ P (fun k x y h => by obtain ⟨es, hes, _⟩ := h; cases hes) ?_
    intro ⟨name, a⟩ ha st hst
    split
    · intro k x y he
      rcases mergeVG_edge he with he | he
      · exact hst k x y he
      · exact ⟨(name, a), ha, he⟩
    · exact hst
  exact key k x y he

theorem vgSound_of_sources {opts : Opts} (hs : ∀ src ∈ sources opts h, VGSound h I src.2) :
    VGSound h I (versionGraphs opts h).1 := by
  intro k x y he
  obtain ⟨src, hsrc, he⟩ := versionGraphs_edge he
  exact hs src hsrc k x y he

/-! ## The initial state (rw_register.clj:184) -/

theorem initialState_edge {hl : List Op} {d6 : Bool} {k : Nat} {x y : Val}
    (he : VGEdge (initialStateVersionGraphs hl d6) k x y) : x = .nil ∧ y ≠ .nil := by
  unfold initialStateVersionGraphs at he
  let P : VGraphs → Prop := fun vgs => ∀ k x y, VGEdge vgs k x y → x = .nil ∧ y ≠ .nil
  refine foldl_inv hl _ [] P (fun k x y h => by obtain ⟨es, hes, _⟩ := h; cases hes) ?_ k x y he
  intro o _ vgs hvgs
  split
  · exact hvgs
  · refine foldl_inv _ _ vgs P hvgs ?_
    intro ⟨k0, v⟩ _ acc hacc
    dsimp only
    split
    · exact hacc
    · rename_i hv
      intro k x y he
      rcases vgLink_edge he with he | ⟨rfl, rfl, rfl⟩
      · exact hacc k x y he
      · exact ⟨rfl, fun e => hv (by rw [e]; rfl)⟩

/-- **The initial state's version graph is sound**: `nil` is version 0, before every written one. -/
theorem initialState_sound (hw : WFR h) (hI : I.Clean h) (d6 : Bool) :
    VGSound h I (initialStateVersionGraphs h.toList d6) := by
  intro k x y he
  obtain ⟨rfl, hy⟩ := initialState_edge he
  intro i j hi hj hvi hvj
  have := ver_eq_nil hw hI hi hvi
  subst this
  rcases j with _ | j
  · exact absurd hvj.symm hy
  · omega

/-! ## Writes follow reads (rw_register.clj:255) -/

theorem wfr_edge {hl : List Op} {k : Nat} {x y : Val} (he : VGEdge (wfrVersionGraphs hl) k x y) :
    ∃ o ∈ hl, o.isOk = true ∧ (k, x) ∈ extReads o.value ∧ (extWrites o.value).lookup k = some y := by
  unfold wfrVersionGraphs at he
  let P : VGraphs → Prop := fun vgs => ∀ k x y, VGEdge vgs k x y →
    ∃ o ∈ hl, o.isOk = true ∧ (k, x) ∈ extReads o.value ∧ (extWrites o.value).lookup k = some y
  refine foldl_inv _ _ [] P (fun k x y h => by obtain ⟨es, hes, _⟩ := h; cases hes) ?_ k x y he
  intro o ho vgs hvgs
  refine foldl_inv _ _ vgs P hvgs ?_
  intro ⟨k0, v⟩ hr acc hacc
  dsimp only
  split
  · exact hacc
  · split
    · rename_i v' hl'
      intro k x y he
      rcases vgLink_edge he with he | ⟨rfl, rfl, rfl⟩
      · exact hacc k x y he
      · exact ⟨o, (List.mem_filter.mp ho).1, (List.mem_filter.mp ho).2, hr, hl'⟩
    · exact hacc

/-- **`:wfr-keys?`'s version graph is sound** in every interpretation in which writes follow reads. -/
theorem wfr_sound (hw : WFR h) (hI : I.Clean h) (hW : WfrKeys h I) : VGSound h I (wfrVersionGraphs h.toList) := by
  intro k x y he
  obtain ⟨o, ho, hok, hr, hl⟩ := wfr_edge he
  obtain ⟨hoat, hokt⟩ := idx_op hw.idx ho hok
  have hfw : fw h o.index k = some y := by unfold fw; rw [hoat]; exact hl
  intro i j hi hj hvi hvj
  obtain ⟨i0, hi0, hext, hv0, -⟩ := extRead_of hI hoat hokt (extReads_first hr).extReadAt
  have := ver_inj hw hI hi hi0 (hvi.trans hv0.symm); subst this
  obtain ⟨p, hp, hvp⟩ := ord_pos hI (hI.okCom _ _ hoat hokt) hfw
  have hp' : p < (I.ord k).length := (List.getElem?_eq_some_iff.mp hp).1
  have := ver_inj hw hI hj (show p + 1 ≤ (I.ord k).length by omega) (hvj.trans hvp.symm); subst this
  have := hW _ k i p hext hp
  omega

/-- The sources this round covers are sound: the initial state, and writes-follow-reads where the
database keeps it. -/
theorem sources_sound (hw : WFR h) (hI : I.Clean h) {opts : Opts}
    (hord : opts.txnOrder = none) (hseq : opts.sequentialKeys = false) (hlin : opts.linearizableKeys = false)
    (hwfr : opts.wfrKeys = true → WfrKeys h I) : ∀ src ∈ sources opts h, VGSound h I src.2 := by
  intro src hsrc
  unfold sources at hsrc
  simp only [hord, hseq, hlin, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append,
    List.nil_append, List.mem_cons] at hsrc
  rcases hsrc with rfl | hsrc
  · exact initialState_sound hw hI _
  · split at hsrc
    · rename_i hk
      simp only [List.mem_singleton] at hsrc; subst hsrc
      exact wfr_sound hw hI (hwfr hk)
    · cases hsrc

/-! ## D13's fix: stepping over versions only `:info` ops wrote (rw_register.clj, D13) -/

/-- What D13's fix needs of a version-graph edge `x -> y` of key `k`: the order soundness asks for
(`x` at an earlier version than `y`), and, when no committed writer installed `y`, that `x` is the
initial `nil`. An `:info` writer's value may be installed or not; stepping over it is sound only
when the graph says nothing from a value it would not order. -/
def VQ (h : History) (I : RInterp) (k : Nat) (x y : Val) : Prop :=
  (∀ i j, i ≤ (I.ord k).length → j ≤ (I.ord k).length → ver h I k i = x → ver h I k j = y → i < j) ∧
  ((∀ p, p ≤ (I.ord k).length → ver h I k p ≠ y) → x = .nil)

/-- Every edge as `VQ` asks. -/
def VGSound13 (h : History) (I : RInterp) (vgs : VGraphs) : Prop := ∀ k x y, VGEdge vgs k x y → VQ h I k x y

theorem VGSound13.sound {vgs : VGraphs} (hs : VGSound13 h I vgs) : VGSound h I vgs :=
  fun k x y he => (hs k x y he).1

/-- **Stepping over a written value is sound**: from `a -> b -> c` with `b` written (so not `nil`)
and `c ≠ a`, the edge `a -> c`. Where a committed writer installed `b`, `a` precedes it and it
precedes `c`; where none did, `a` is `nil`, version 0, and `c`, not `nil`, comes later. -/
theorem vq_step (hw : WFR h) (hI : I.Clean h) {k : Nat} {a b c : Val} (hab : VQ h I k a b) (hbc : VQ h I k b c)
    (hb : b ≠ .nil) (hca : c ≠ a) : VQ h I k a c := by
  constructor
  · intro i j hi hj hvi hvj
    by_cases hq : ∃ q, q ≤ (I.ord k).length ∧ ver h I k q = b
    · obtain ⟨q, hq, hvq⟩ := hq
      exact Nat.lt_trans (hab.1 i q hi hq hvi hvq) (hbc.1 q j hq hj hvq hvj)
    · have ha := hab.2 (fun p hp hv => hq ⟨p, hp, hv⟩)
      subst ha
      have := ver_eq_nil hw hI hi hvi
      subst this
      rcases j with _ | j
      · exact absurd hvj.symm hca
      · omega
  · intro hc
    exact absurd (hbc.2 hc) hb

/-- A value an op writes is an integer. -/
theorem extWrites_ne_nil (hw : WFR h) {i : Nat} {o : Op} (ho : h[i]? = some o) {k : Nat} {v : Val}
    (hm : (k, v) ∈ extWrites o.value) : v ≠ .nil := fw_ne_nil hw (fw_of_mem ho hm)

theorem edge_of_lookup {vgs : VGraphs} {k : Nat} {a b : Val} (hm : (a, b) ∈ (vgs.lookup k).getD []) :
    VGEdge vgs k a b := by
  cases hl : vgs.lookup k with
  | none => rw [hl] at hm; cases hm
  | some es => rw [hl] at hm; exact ⟨es, lookup_mem hl, hm⟩

/-- **What `step-over-info` keeps**: any property of the version graphs that adding `a -> c` keeps,
whenever the graphs as they stood when the pass began had `a -> b` and `b -> c` with `b` written
(`infoOnly` lists its writers) and `c ≠ a`. -/
theorem stepOverInfo_inv (hl : List Op) (P : VGraphs → Prop) {vgs : VGraphs} (h0 : P vgs)
    (hstep : ∀ o0 out k a b c, P o0 → P out → (a, b) ∈ (o0.lookup k).getD [] → (b, c) ∈ (o0.lookup k).getD [] →
      idxGet (extIndex extWrites hl true) k b ≠ [] → c ≠ a → P (vgLink out k a c)) :
    P (stepOverInfo hl vgs) := by
  unfold stepOverInfo
  simp only [Id.run, bind, pure]
  refine forIn_list_inv vgs vgs _ P h0 ?_
  intro ⟨k, _⟩ _ out hout
  dsimp only
  apply loop_inv (β := VGraphs × Bool × Nat) _ (fun st => st.2.2) (fun st => P st.1) (fun st => P st.1)
  · intro ⟨o0, ch, fuel⟩ hst
    simp only at hst ⊢
    by_cases hc : (ch && decide (fuel > 0)) = true
    · simp only [hc, ↓reduceIte, Id.run]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨?_, by omega⟩
      refine forIn_list_inv _ (o0, false) _ (fun st : VGraphs × Bool => P st.1) hst ?_
      intro ⟨a, b⟩ hab s1 hs1
      dsimp only
      split
      · rename_i hinfo
        refine forIn_list_inv _ (s1.1, s1.2) _ (fun st : VGraphs × Bool => P st.1) hs1 ?_
        intro ⟨b', c⟩ hbc s2 hs2
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hcond
          obtain ⟨⟨rfl, hca⟩, -⟩ := hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hinfo
          exact hstep o0 s2.1 k a b' c hst hs2 hab hbc hinfo.1 hca
        · exact hs2
      · exact hs1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Id.run]
      exact hst
  · exact hout

/-- **D13's `step-over-info` keeps the version graphs sound**: each edge it adds steps over a
value an op wrote, between two different values (`vq_step`). -/
theorem stepOverInfo_sound (hw : WFR h) (hI : I.Clean h) {vgs : VGraphs} (hs : VGSound13 h I vgs) :
    VGSound13 h I (stepOverInfo h.toList vgs) := by
  refine stepOverInfo_inv h.toList (VGSound13 h I) hs ?_
  intro o0 out k a b c h0 hout hab hbc hne hca
  have hbn : b ≠ .nil := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨o, ho, -, hm⟩ := idxGet_op13 hw.idx hi
    exact extWrites_ne_nil hw ho hm
  have hq := vq_step hw hI (h0 k a b (edge_of_lookup hab)) (h0 k b c (edge_of_lookup hbc)) hbn hca
  intro k' x y he
  rcases vgLink_edge he with he | ⟨rfl, rfl, rfl⟩
  · exact hout k' x y he
  · exact hq

/-! ## One entry per key -/

theorem vgLink_keys {vgs : VGraphs} (hk : (vgs.map (·.1)).Nodup) (k : Nat) (a b : Val) :
    ((vgLink vgs k a b).map (·.1)).Nodup := amPut_keys _ _ _ hk

theorem mergeVG_keys {a : VGraphs} (hk : (a.map (·.1)).Nodup) (b : VGraphs) : ((mergeVG a b).map (·.1)).Nodup := by
  unfold mergeVG
  refine foldl_inv b _ a (fun acc => (acc.map (·.1)).Nodup) hk ?_
  intro ⟨k, es⟩ _ acc hacc
  refine foldl_inv es _ acc (fun acc => (acc.map (·.1)).Nodup) hacc ?_
  intro ⟨x, y⟩ _ acc' hacc'
  exact vgLink_keys hacc' k x y

/-- The version graphs have one entry per key. -/
theorem versionGraphs_keys {opts : Opts} : (((versionGraphs opts h).1).map (·.1)).Nodup := by
  unfold versionGraphs versionGraphsFull
  simp only [Id.run, bind, pure]
  let P : VGraphs × List String × List (Nat × List String) → Prop := fun st => (st.1.map (·.1)).Nodup
  generalize hS : forIn (m := Id) (sources opts h) _ _ = S
  have key : P S := by
    rw [← hS]
    refine forIn_list_inv _ _ _ P List.nodup_nil ?_
    intro ⟨name, a⟩ _ st hst
    split
    · exact mergeVG_keys hst a
    · exact hst
  exact key

/-- So do the version graphs `graph` uses, stepped over or not. -/
theorem vgsOf_keys {opts : Opts} : ((vgsOf opts h).map (·.1)).Nodup := by
  unfold vgsOf
  split
  · exact stepOverInfo_inv h.toList (fun vgs => (vgs.map (·.1)).Nodup) versionGraphs_keys
      (fun _ out k a _ c _ hout _ _ _ _ => vgLink_keys hout k a c)
  · exact versionGraphs_keys

/-- **The initial state's version graph is sound for D13's fix**: its edges leave `nil`. -/
theorem initialState_sound13 (hw : WFR h) (hI : I.Clean h) (d6 : Bool) :
    VGSound13 h I (initialStateVersionGraphs h.toList d6) :=
  fun k x y he => ⟨initialState_sound hw hI d6 k x y he, fun _ => (initialState_edge he).1⟩

/-- **`:wfr-keys?`'s version graph is sound for D13's fix**: its edges enter a value an `:ok`
transaction installed. -/
theorem wfr_sound13 (hw : WFR h) (hI : I.Clean h) (hW : WfrKeys h I) :
    VGSound13 h I (wfrVersionGraphs h.toList) := by
  intro k x y he
  refine ⟨wfr_sound hw hI hW k x y he, fun hn => ?_⟩
  obtain ⟨o, ho, hok, -, hl⟩ := wfr_edge he
  obtain ⟨hoat, hokt⟩ := idx_op hw.idx ho hok
  have hfw : fw h o.index k = some y := by unfold fw; rw [hoat]; exact hl
  obtain ⟨p, hp, hvp⟩ := ord_pos hI (hI.okCom _ _ hoat hokt) hfw
  have hp' : p < (I.ord k).length := (List.getElem?_eq_some_iff.mp hp).1
  exact absurd hvp (hn (p + 1) (by omega))

/-- The sources this round covers are sound for D13's fix too. -/
theorem sources_sound13 (hw : WFR h) (hI : I.Clean h) {opts : Opts}
    (hord : opts.txnOrder = none) (hseq : opts.sequentialKeys = false) (hlin : opts.linearizableKeys = false)
    (hwfr : opts.wfrKeys = true → WfrKeys h I) : ∀ src ∈ sources opts h, VGSound13 h I src.2 := by
  intro src hsrc
  unfold sources at hsrc
  simp only [hord, hseq, hlin, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append,
    List.nil_append, List.mem_cons] at hsrc
  rcases hsrc with rfl | hsrc
  · exact initialState_sound13 hw hI _
  · split at hsrc
    · rename_i hk
      simp only [List.mem_singleton] at hsrc; subst hsrc
      exact wfr_sound13 hw hI (hwfr hk)
    · cases hsrc

theorem vgSound13_of_sources {opts : Opts} (hs : ∀ src ∈ sources opts h, VGSound13 h I src.2) :
    VGSound13 h I (versionGraphs opts h).1 := by
  intro k x y he
  obtain ⟨src, hsrc, he⟩ := versionGraphs_edge he
  exact hs src hsrc k x y he

/-- **The version graphs `graph` uses are sound**, with D13's fix or without, from sources sound
for D13's fix. -/
theorem vgsOf_sound (hw : WFR h) (hI : I.Clean h) {opts : Opts}
    (hs : ∀ src ∈ sources opts h, VGSound13 h I src.2) : VGSound13 h I (vgsOf opts h) := by
  unfold vgsOf
  split
  · exact stepOverInfo_sound hw hI (vgSound13_of_sources hs)
  · exact vgSound13_of_sources hs

end Elle.R5.RR
