import Elle.R5.RRCycle
import Elle.R5.NoThrowLA

/-!
# Round 5: rw-register's check throws no exception

rw-register's `analyze` (rw_register.clj:909) throws from two places: `wr-graph` when a value has
two writers ("value written by more than one op"), and the cycle analysis, when a step has no
explanation or a cycle doesn't classify. Neither fires on a well-formed register history, without
D13's fix (with or without D6's and D1's) and with no search timing out:

- `extIndex_sorted`: each list of `ext-index` is increasing, because ops are indexed in history
  order and an op adds itself once per key. With one writer per value (`ok_writer_unique`), a
  writer list has at most one entry, so `wrGraph_some`.
- `rr_explains`: every edge of the analysis has an explanation (the `wr` and `ww`/`rw` explainers
  are complete on their own graphs, which needs the version graphs' keys to be distinct), and a
  step that is neither `ww`, `wr` nor `rw` goes forward.
- `cycles_noThrow_of`: for any analysis with those two properties, `cycles` returns. Round 5's
  list-append argument, for any analysis.
- `rr_analyze_noThrow`, `rr_check_noThrow`: so `analyze` returns and `check` reports.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister

variable {h : History} {opts : Opts} {extra : Extra}

/-! ## Any analysis whose edges explain and whose other steps go forward -/

/-- What the cycle analysis needs of an analysis to never throw. -/
structure Explains (a : Analysis) : Prop where
  expl : ∀ x y, a.graph.HasPair x y → a.explain x y ≠ none
  fwd : ∀ x y s, a.graph.HasPair x y → a.explain x y = some s →
    (s.type ≠ "ww" ∧ s.type ≠ "wr" ∧ s.type ≠ "rw") → x < y

theorem classify_some_of {a : Analysis} (ha : Explains a) {c : List Nat} (hc : ClosedWalk a.graph c)
    {steps : List Step} (hexp : explainCycle a c = some steps) (d20 : Bool) : classify steps d20 ≠ none := by
  intro hn
  obtain ⟨hlen, hclosed, hpairs⟩ := hc
  have hne : c ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  obtain ⟨hl, hst⟩ := explainCycle_spec hexp hne
  have htypes := Elle.R5.classify_none_types hn
  have hfwd : ∀ i, i < steps.length → c.getD i 0 < c.getD (i + 1) 0 := by
    intro i hi
    exact ha.fwd _ _ _ (hpairs i (by omega)) (hst i hi) (htypes _ (List.getElem_mem hi))
  have := Elle.R5.lt_chain (f := fun i => c.getD i 0) steps.length (by omega) hfwd
  have hhd : c.getD 0 0 = c.getD steps.length 0 := by
    have h1 : c.getLast? = c[steps.length]? := by rw [List.getLast?_eq_getElem?, hl]; rfl
    have h2 : c.head? = c[0]? := by cases c <;> rfl
    rw [hclosed, h1] at h2
    simp only [List.getD_eq_getElem?_getD, ← h2]
  omega

/-- **`cycle-in-scc-of-type` does not throw** in any subgraph of an analysis that explains. -/
theorem cycleInSccOfType_noThrow_of {a : Analysis} (ha : Explains a) {o : Order} (hO : OrderOK o)
    {g : Graph} (hsub : ∀ x y, g.HasPair x y → a.graph.HasPair x y) (sp : String × Spec) (d20 : Bool) :
    ∃ r, cycleInSccOfType g o a sp d20 = .ok r := by
  unfold cycleInSccOfType
  simp only
  split
  · exact ⟨_, rfl⟩
  · next c hc =>
    have hw := Elle.R5.closedWalk_project (Elle.R5.bfsSearch_closedWalk hO hc)
    have hwA : ClosedWalk a.graph c := ⟨hw.1, hw.2.1, fun i hi => hsub _ _ (hw.2.2 i hi)⟩
    obtain ⟨steps, hsteps⟩ := Elle.R5.explainCycle_some (fun i hi => ha.expl _ _ (hwA.2.2 i hi))
    rw [hsteps]
    simp only
    cases hcl : classify steps d20 with
    | none => exact absurd hcl (classify_some_of ha hwA hsteps d20)
    | some t =>
      simp only
      split <;> exact ⟨_, rfl⟩

/-- **`cycles` returns** on an analysis that explains, when no search times out. -/
theorem cycles_noThrow_of {a : Analysis} (ha : Explains a) {o : Order} (hO : OrderOK o) (d20 : Bool) :
    ∃ m, cyclesE a o [] d20 = .ok m := by
  apply Elle.R5.cyclesE_noThrow
  intro scc
  apply Elle.R5.cycleCasesInSccE_noThrow
  intro sp
  exact cycleInSccOfType_noThrow_of ha hO (fun x y hxy => (Elle.R5.select_pair hxy).1) sp d20

/-! ## Version graphs with distinct keys -/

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
theorem versionGraphs_keys : (((versionGraphs opts h).1).map (·.1)).Nodup := by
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

/-! ## Every edge explains -/

theorem explainOpDeps_ne_none {vgs : VGraphs} (hk : (vgs.map (·.1)).Nodup) {aKvs bKvs : List (Nat × Val)}
    {k : Nat} {av bv : Val} (ha : (k, av) ∈ aKvs) (hb : bKvs.lookup k = some bv) (he : VGEdge vgs k av bv) :
    explainOpDeps vgs aKvs bKvs ≠ none := by
  obtain ⟨es, hes, hxy⟩ := he
  unfold explainOpDeps
  refine Elle.R5.findSome_ne_none ha ?_
  simp only [lookup_nodup hk hes, hb]
  rw [if_pos (List.any_eq_true.mpr ⟨(av, bv), hxy, by simp⟩)]
  simp

theorem explainWr_ne_none {d6 : Bool} {a b k : Nat} {v : Val} (hw : (k, v) ∈ extWrites (mopsAt h a))
    (hr : (k, v) ∈ rdOf d6 (mopsAt h b)) : explainWr h d6 a b ≠ none := by
  unfold explainWr
  refine Elle.R5.findSome_ne_none hw ?_
  simp only
  rw [if_pos (List.any_eq_true.mpr ⟨(k, v), hr, by simp⟩)]
  simp

theorem explainWwRw_ne_none {vgs : VGraphs} (hk : (vgs.map (·.1)).Nodup) {d6 : Bool} {u : List (Nat × Nat × Nat)}
    {a b k : Nat} {v1 v2 : Val} (hb : (k, v2) ∈ extWrites (mopsAt h b)) (he : VGEdge vgs k v1 v2)
    (ha : (k, v1) ∈ extWrites (mopsAt h a) ∨ ((k, v1) ∈ rdOf d6 (mopsAt h a) ∧ u.contains (a, b, k) = false)) :
    explainWwRw vgs h d6 u a b ≠ none := by
  have hl : (extWrites (mopsAt h b)).lookup k = some v2 := lookup_nodup (extWrites_keys _) hb
  unfold explainWwRw
  split
  · simp
  · next hnone =>
    rcases ha with ha | ha
    · exact absurd hnone (explainOpDeps_ne_none hk ha hl he)
    · obtain ⟨ha, hnu⟩ := ha
      intro hc
      rw [Option.map_eq_none_iff] at hc
      refine Elle.R5.findSome_ne_none ha ?_ hc
      have := explainOpDeps_ne_none hk (List.mem_singleton_self (k, v1)) hl he
      cases hx : explainOpDeps vgs [(k, v1)] (extWrites (mopsAt h b)) with
      | none => exact absurd hx this
      | some k' =>
        obtain ⟨av, bv, hm, -, -⟩ := explainOpDeps_some hx
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        have hnm : (a, b, k') ∉ u := by simpa using hnu
        simp [hnm]

theorem wr_pair_explained (hw : WFR h) {d6 : Bool} {gwr : Graph} (hg : wrGraph h.toList false d6 = some gwr)
    {x y : Nat} (hxy : gwr.HasPair x y) : explainWr h d6 x y ≠ none := by
  obtain ⟨k, v, ox, oy, hox, -, hmx, hoy, -, hmy⟩ := wrGraph_pair hw.idx hg hxy
  exact explainWr_ne_none (by rw [mopsAt_of hox]; exact hmx) (by rw [mopsAt_of hoy]; exact hmy)

theorem tg_pair_explained (hw : WFR h) {u : List (Nat × Nat × Nat)} {x y : Nat}
    (hxy : (rrWwRw opts h u).graph.HasPair x y) : (rrWwRw opts h u).explain x y ≠ none := by
  obtain ⟨-, k, v1, v2, hedge, ⟨oy, hoy, -, hmy⟩, ox, hox, -, hmx⟩ := txnGraph_pair hw.idx hxy
  exact explainWwRw_ne_none versionGraphs_keys (by rw [mopsAt_of hoy]; exact hmy) hedge
    (by rw [mopsAt_of hox]; exact hmx)

theorem extra_explained (hw : WFR h) (he : ExtraOK extra) {an : Analysis} (han : an ∈ extraAnalysesOf extra h)
    {x y : Nat} (hpair : an.graph.HasPair x y) : an.explain x y ≠ none := by
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp only [extraAnalysesOf, List.mem_singleton,
    List.not_mem_nil] at han
  all_goals subst han
  · exact Elle.R5.processGraph_explained hw.idx false hpair
  · exact Elle.R5.processGraph_explained hw.idx true hpair
  · exact Elle.R5.realtimeGraph_explained hw.idx false hpair
  · exact Elle.R5.realtimeGraph_explained hw.idx true hpair

theorem extra_forward (hw : WFR h) (he : ExtraOK extra) {an : Analysis} (han : an ∈ extraAnalysesOf extra h)
    {x y : Nat} (hpair : an.graph.HasPair x y) : x < y := by
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp only [extraAnalysesOf, List.mem_singleton,
    List.not_mem_nil] at han
  all_goals subst han
  · exact (Elle.R5.processGraph_edge hw.idx false hpair).1
  · exact (Elle.R5.processGraph_edge hw.idx true hpair).1
  · exact (Elle.R5.realtimeGraph_edge hw.idx false hpair).1
  · exact (Elle.R5.realtimeGraph_edge hw.idx true hpair).1

theorem un_explained {u : List (Nat × Nat × Nat)} {x y : Nat} (hpair : (unGraph u).HasPair x y) :
    explainUn u x y ≠ none := by
  obtain ⟨k, hk⟩ := unGraph_pair' hpair
  exact explainUn_ne_none hk

/-- **rw-register's analysis explains**, in either pass: every edge has an explanation, and a step
that is neither `ww`, `wr` nor `rw` is one of the process or real-time graph's, which go forward. -/
theorem rr_explainsU (hw : WFR h) (he : ExtraOK extra) {gwr : Graph}
    (hg : wrGraph h.toList false opts.fixD6 = some gwr) (u : List (Nat × Nat × Nat)) :
    Explains (rrAnalysisU opts extra h gwr u) where
  expl x y hxy := by
    unfold rrAnalysisU at hxy ⊢
    split at hxy
    · rename_i hc
      rw [if_pos hc]
      obtain ⟨an, han, hpair⟩ := combine_pair hxy
      rw [combine_explain]
      refine Elle.R5.findSome_ne_none han ?_
      simp only [List.cons_append, List.nil_append, List.mem_cons] at han
      rcases han with rfl | rfl | han
      · exact wr_pair_explained hw hg hpair
      · exact tg_pair_explained hw hpair
      · exact extra_explained hw he han hpair
    · rename_i hc
      rw [if_neg hc]
      obtain ⟨an, han, hpair⟩ := combine_pair hxy
      rw [combine_explain]
      refine Elle.R5.findSome_ne_none han ?_
      simp only [List.cons_append, List.nil_append, List.mem_cons] at han
      rcases han with rfl | rfl | rfl | han
      · exact wr_pair_explained hw hg hpair
      · exact tg_pair_explained hw hpair
      · exact un_explained hpair
      · exact extra_explained hw he han hpair
  fwd x y s hxy hs ht := by
    have hwr : explainWr h opts.fixD6 x y ≠ some s := fun hm => absurd (explainWr_some hm).1 ht.2.1
    have hwwrw : explainWwRw (versionGraphs opts h).1 h opts.fixD6 u x y ≠ some s := by
      intro hm
      rcases (explainWwRw_some hm).2 with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 ht.1
      · exact absurd h1 ht.2.2
    have hun : explainUn u x y ≠ some s := fun hm => absurd (explainUn_some hm).1 ht.1
    unfold rrAnalysisU at hxy hs
    split at hxy
    · rename_i hc
      rw [if_pos hc] at hs
      obtain ⟨an, han, hpair⟩ := combine_pair hxy
      simp only [List.cons_append, List.nil_append, List.mem_cons] at han
      rw [combine_explain, List.findSome?_append] at hs
      simp only [List.findSome?_cons, List.findSome?_nil, rrWr, rrWwRw] at hs
      rcases han with rfl | rfl | han
      · have := wr_pair_explained hw hg hpair
        cases hm : explainWr h opts.fixD6 x y with
        | none => exact absurd hm this
        | some s' => rw [hm] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm hwr
      · have := tg_pair_explained hw hpair
        simp only [rrWwRw] at this
        cases hm : explainWr h opts.fixD6 x y with
        | some s' => rw [hm] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm hwr
        | none =>
          rw [hm] at hs; simp only at hs
          cases hm2 : explainWwRw (versionGraphs opts h).1 h opts.fixD6 u x y with
          | none => exact absurd hm2 this
          | some s' => rw [hm2] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm2 hwwrw
      · exact extra_forward hw he han hpair
    · rename_i hc
      rw [if_neg hc] at hs
      obtain ⟨an, han, hpair⟩ := combine_pair hxy
      simp only [List.cons_append, List.nil_append, List.mem_cons] at han
      rw [combine_explain, List.findSome?_append] at hs
      simp only [List.findSome?_cons, List.findSome?_nil, rrWr, rrWwRw] at hs
      rcases han with rfl | rfl | rfl | han
      · have := wr_pair_explained hw hg hpair
        cases hm : explainWr h opts.fixD6 x y with
        | none => exact absurd hm this
        | some s' => rw [hm] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm hwr
      · have := tg_pair_explained hw hpair
        simp only [rrWwRw] at this
        cases hm : explainWr h opts.fixD6 x y with
        | some s' => rw [hm] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm hwr
        | none =>
          rw [hm] at hs; simp only at hs
          cases hm2 : explainWwRw (versionGraphs opts h).1 h opts.fixD6 u x y with
          | none => exact absurd hm2 this
          | some s' => rw [hm2] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm2 hwwrw
      · have := un_explained (u := u) hpair
        cases hm : explainWr h opts.fixD6 x y with
        | some s' => rw [hm] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm hwr
        | none =>
          rw [hm] at hs; simp only at hs
          cases hm2 : explainWwRw (versionGraphs opts h).1 h opts.fixD6 u x y with
          | some s' => rw [hm2] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm2 hwwrw
          | none =>
            rw [hm2] at hs; simp only at hs
            cases hm3 : explainUn u x y with
            | none => exact absurd hm3 this
            | some s' => rw [hm3] at hs; simp only [Option.some_or, Option.some.injEq] at hs; subst hs; exact absurd hm3 hun
      · exact extra_forward hw he han hpair

/-- The first pass's analysis explains. -/
theorem rr_explains (hw : WFR h) (he : ExtraOK extra) {gwr : Graph}
    (hg : wrGraph h.toList false opts.fixD6 = some gwr) : Explains (rrAnalysis opts extra h gwr) := by
  rw [rrAnalysis_eq]; exact rr_explainsU hw he hg []

/-! ## One writer per value: `wr-graph` returns -/

/-- Two completed ops that write the same value to a key are the same op. -/
theorem ok_writer_unique (hw : WFR h) {w w' k : Nat} {v : Val} {o o' : Op} (ho : h[w]? = some o)
    (ho' : h[w']? = some o') (ht : o.type = .ok) (ht' : o'.type = .ok) (hm : (k, v) ∈ extWrites o.value)
    (hm' : (k, v) ∈ extWrites o'.value) : w = w' := by
  obtain ⟨j, m, hj, hfr, hk, hv⟩ := extWrites_write hm
  obtain ⟨j', m', hj', hfr', hk', hv'⟩ := extWrites_write hm'
  have hw1 : m.f = .w := (hw.rw o (op_mem h ho) m (List.mem_of_getElem? hj)).resolve_left hfr
  have hw2 : m'.f = .w := (hw.rw o' (op_mem h ho') m' (List.mem_of_getElem? hj')).resolve_left hfr'
  exact (hw.wf.uniqW w w' j j' o o' m m' ho ho' (by rw [ht]; decide) (by rw [ht']; decide)
    hj hj' hw1 hw2 (hk.trans hk'.symm) (hv.trans hv'.symm)).1

/-- Lists of an index: increasing, with their entries at most `n`; `n` only in lists of keys
outside `L` (the pairs left to add `n` to). -/
def InnerInv (n : Nat) (L : List (Nat × Val)) (idx : List (Nat × List (Val × List Nat))) : Prop :=
  ∀ k vr, (k, vr) ∈ idx → ∀ v rs, (v, rs) ∈ vr →
    rs.Pairwise (· < ·) ∧ (∀ r ∈ rs, r ≤ n) ∧ (n ∈ rs → k ∉ L.map (·.1))

theorem inner_sorted (n : Nat) :
    ∀ (L : List (Nat × Val)), (L.map (·.1)).Nodup → ∀ idx, InnerInv n L idx →
      InnerInv n [] (L.foldl (fun idx kv => amUpdate idx kv.1 [] fun vr => amUpdate vr kv.2 [] (· ++ [n])) idx) := by
  intro L
  induction L with
  | nil => intro _ idx hi; exact hi
  | cons kv L ih =>
    obtain ⟨k, v⟩ := kv
    intro hn idx hi
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.foldl_cons]
    apply ih hn.2
    intro k' vr' hkvr v' rs' hvrs
    rcases amUpdate_mem hkvr with hkvr | hkvr
    · obtain ⟨h1, h2, h3⟩ := hi k' vr' hkvr v' rs' hvrs
      exact ⟨h1, h2, fun hr hk => h3 hr (List.mem_cons_of_mem _ hk)⟩
    · simp only [Prod.mk.injEq] at hkvr
      obtain ⟨rfl, rfl⟩ := hkvr
      rcases amUpdate_mem hvrs with hvrs | hvrs
      · obtain ⟨vr, hvr, hm⟩ := mem_lookup_getD (m := idx) (k := k') (x := (v', rs')) hvrs
        obtain ⟨h1, h2, h3⟩ := hi k' vr hvr v' rs' hm
        exact ⟨h1, h2, fun hr _ => h3 hr List.mem_cons_self⟩
      · simp only [Prod.mk.injEq] at hvrs
        obtain ⟨rfl, rfl⟩ := hvrs
        have hold : ∀ r ∈ ((((idx.lookup k').getD []).lookup v').getD []), r < n := by
          intro r hr
          obtain ⟨rs, hrs, hm⟩ := mem_lookup_getD hr
          obtain ⟨vr, hvr, hm'⟩ := mem_lookup_getD (m := idx) (k := k') (x := (v', rs)) hrs
          obtain ⟨-, h2, h3⟩ := hi k' vr hvr v' rs hm'
          have hle := h2 r hm
          have hne : r ≠ n := fun e => h3 (e ▸ hm) List.mem_cons_self
          omega
        have hsorted : ((((idx.lookup k').getD []).lookup v').getD []).Pairwise (· < ·) := by
          cases hl : idx.lookup k' with
          | none => simp
          | some vr =>
            simp only [Option.getD_some]
            cases hl' : vr.lookup v' with
            | none => simp
            | some rs => simp only [Option.getD_some]; exact (hi k' vr (lookup_mem hl) v' rs (lookup_mem hl')).1
        refine ⟨List.pairwise_append.mpr ⟨hsorted, List.pairwise_singleton _ _,
          fun a ha b hb => by simp at hb; subst hb; exact hold a ha⟩, ?_, fun _ => hn.1⟩
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact Nat.le_of_lt (hold r hr)
        · simp at hr; omega

theorem outer_sorted (ext : List Mop → List (Nat × Val)) (hkeys : ∀ txn, ((ext txn).map (·.1)).Nodup) :
    ∀ (O : List Op), O.Pairwise (fun a b => a.index < b.index) → ∀ idx,
      (∀ k vr, (k, vr) ∈ idx → ∀ v rs, (v, rs) ∈ vr → rs.Pairwise (· < ·) ∧ ∀ r ∈ rs, ∀ o ∈ O, r < o.index) →
      ∀ k vr, (k, vr) ∈ O.foldl (fun idx o => (ext o.value).foldl
        (fun idx kv => amUpdate idx kv.1 [] fun vr => amUpdate vr kv.2 [] (· ++ [o.index])) idx) idx →
        ∀ v rs, (v, rs) ∈ vr → rs.Pairwise (· < ·) := by
  intro O
  induction O with
  | nil => intro _ idx hi k vr hkvr v rs hvrs; exact (hi k vr hkvr v rs hvrs).1
  | cons o O ih =>
    intro hp idx hi
    rw [List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    apply ih hp.2
    have hinner := inner_sorted o.index (ext o.value) (hkeys _) idx (by
      intro k vr hkvr v rs hvrs
      obtain ⟨h1, h2⟩ := hi k vr hkvr v rs hvrs
      refine ⟨h1, fun r hr => Nat.le_of_lt (h2 r hr o List.mem_cons_self), fun hr => ?_⟩
      exact absurd (h2 _ hr o List.mem_cons_self) (Nat.lt_irrefl _))
    intro k vr hkvr v rs hvrs
    obtain ⟨h1, h2, -⟩ := hinner k vr hkvr v rs hvrs
    exact ⟨h1, fun r hr o' ho' => Nat.lt_of_le_of_lt (h2 r hr) (hp.1 o' ho')⟩

theorem history_sorted (hix : IdxOK h) : h.toList.Pairwise (fun a b => a.index < b.index) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [Array.length_toList] at hi hj
  simp only [Array.getElem_toList, hix i hi, hix j hj]
  exact hij

/-- **Each list of `ext-index` is increasing**: ops are added in history order, each once per key. -/
theorem extIndex_sorted (hix : IdxOK h) (ext : List Mop → List (Nat × Val))
    (hkeys : ∀ txn, ((ext txn).map (·.1)).Nodup) {k : Nat} {v : Val} :
    (idxGet (extIndex ext h.toList) k v).Pairwise (· < ·) := by
  have key := outer_sorted ext hkeys (oks h.toList) ((history_sorted hix).filter _) [] (by
    intro k vr hkvr; cases hkvr)
  unfold idxGet
  cases hl : (extIndex ext h.toList).lookup k with
  | none => simp
  | some vr =>
    cases hl' : vr.lookup v with
    | none => simp [hl']
    | some rs =>
      simp only [Option.bind_some, hl', Option.getD_some]
      exact key k vr (lookup_mem hl) v rs (lookup_mem hl')

theorem pairwise_lt_eq {l : List Nat} (hs : l.Pairwise (· < ·)) (he : ∀ a ∈ l, ∀ b ∈ l, a = b) :
    l = [] ∨ ∃ w, l = [w] := by
  match l, hs with
  | [], _ => exact Or.inl rfl
  | [w], _ => exact Or.inr ⟨w, rfl⟩
  | a :: b :: l, hs =>
    have hab := List.rel_of_pairwise_cons hs (List.mem_cons_self (a := b) (l := l))
    have := he a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    omega

/-- **`wr-graph` returns**: no value has two writers. -/
theorem wrGraph_some (hw : WFR h) (d6 : Bool) : ∃ g, wrGraph h.toList false d6 = some g := by
  unfold wrGraph
  simp only [bind, pure, Bool.false_eq_true, ↓reduceIte]
  apply option_bind_exists _ (fun a => ⟨a, rfl⟩)
  apply forIn_option_some
  intro ⟨k, vr⟩ _ b
  apply option_bind_exists _ (fun a => ⟨_, rfl⟩)
  apply forIn_option_some
  intro ⟨v, readers⟩ _ c
  simp only
  have hone := pairwise_lt_eq (extIndex_sorted (k := k) (v := v) hw.idx extWrites extWrites_keys)
    (fun a ha b hb => by
      obtain ⟨oa, hoa, hta, hma⟩ := idxGet_op hw.idx ha
      obtain ⟨ob, hob, htb, hmb⟩ := idxGet_op hw.idx hb
      exact ok_writer_unique hw hoa hob hta htb hma hmb)
  rcases hone with hone | ⟨w, hone⟩
  · rw [hone]; exact ⟨_, rfl⟩
  · rw [hone]; exact ⟨_, rfl⟩

/-! ## The check -/

/-- **rw-register's `analyze` throws no exception** on a well-formed register history, without
D13's fix (with or without D6's and D1's), with no extra graph, the process graph or the real-time
graph, and no search timing out. -/
theorem rr_analyze_noThrow (hw : WFR h) (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    (h13 : opts.fixD13 = false) (hcuts : opts.cuts = []) :
    ∃ m, analyze opts h extra o = .ok m := by
  obtain ⟨gwr, hg⟩ := wrGraph_some hw opts.fixD6
  have hgw : graphWith opts extra h false = .ok (rrAnalysis opts extra h gwr) := by
    unfold graphWith
    simp only [h13, bind, pure, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, hg]
    rfl
  have hgw2 : graphWith opts extra h true =
      .ok (rrAnalysisU opts extra h gwr (unreadPairsRR h.toList (versionGraphs opts h).1 false opts.fixD6)) := by
    unfold graphWith rrAnalysisU
    simp only [h13, bind, pure, Bool.false_eq_true, ↓reduceIte, hg]
    split <;> rfl
  obtain ⟨cyc, hc⟩ := cycles_noThrow_of (rr_explains (opts := opts) hw he hg) hO opts.fixD20
  obtain ⟨cyc2, hc2⟩ := cycles_noThrow_of (rr_explainsU (opts := opts) hw he hg
    (unreadPairsRR h.toList (versionGraphs opts h).1 false opts.fixD6)) hO opts.fixD20
  unfold analyze
  simp only [bind, pure, h13, Bool.false_eq_true, ↓reduceIte]
  rw [hgw]
  simp only [Except.bind]
  rw [hcuts, hc]
  simp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  rw [hgw2]
  simp only [Except.bind]
  rw [hc2]
  exact ⟨_, rfl⟩

/-- **rw-register's `check` reports**, never `.thrown`, under the same conditions. -/
theorem rr_check_noThrow (hw : WFR h) (he : ExtraOK (additionalGraphs opts)) {o : Order} (hO : OrderOK o)
    (h13 : opts.fixD13 = false) (hcuts : opts.cuts = []) :
    ∃ r, check opts h o = .result r := by
  obtain ⟨m, hm⟩ := rr_analyze_noThrow hw he hO h13 hcuts
  unfold check
  rw [hm]
  exact ⟨_, rfl⟩

end Elle.R5.RR
