import Elle.R5.RRVersions
import Elle.R5.Analyze

/-!
# Round 5: Theorem 1 for rw-register

For a register history as the service hands it to Elle (`WFR`), every clean interpretation
(`RInterp.Clean`) whose version orders agree with the version graphs Elle infers (`VGSound`):

- `rr_pair`: every edge of the analysis leaves an `:ok` op and joins two different ops (the `wr`
  graph has no loop in a clean interpretation: a transaction never reads its own write externally).
- `rr_step_lift`: every explained step lifts into the interpretation's DSG (`StepLift`): `wr` to a
  read dependency, `ww` to a path of write dependencies, `rw` to an anti-dependency followed by
  write dependencies (or write dependencies alone, when the reader installed the next version
  itself), `process` and `realtime` to the session and real-time orders.
- `rr_cycle_clean`: so every cycle Elle reports for the analysis shows what `classify` names it.
- `rr_analyze_cycle_clean`: every cycle case rw-register's check reports, whether or not a search
  times out, without D13's and D1's fixes, with or without D6's.
- `rr_analyze_cycle_clean_wfr`: the same, with the version graphs from the initial state and, where
  the database keeps writes after reads, `:wfr-keys?`.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister RInterp

variable {h : History} {I : RInterp} {opts : Opts} {extra : Extra}

theorem mopsAt_of {b : Nat} {o : Op} (ho : h[b]? = some o) : mopsAt h b = o.value := by
  simp [mopsAt, ho]

theorem extWrites_nil : extWrites [] = [] := rfl

theorem fw_of_lookup {b k : Nat} {v : Val} (hl : (extWrites (mopsAt h b)).lookup k = some v) : fw h b k = some v := by
  unfold fw
  cases hb : h[b]? with
  | none => rw [mopsAt, hb] at hl; simp [extWrites_nil] at hl
  | some o => rw [mopsAt_of hb] at hl; exact hl

/-- A committed op of an interpretation is `:ok` or `:info`; one whose external read returned a
written value is `:ok` (`:info` reads are `nil`). -/
theorem com_ok_of_read (hw : WFR h) (hI : I.Clean h) {d6 : Bool} {b k : Nat} {v : Val} (hb : I.com b)
    (hr : (k, v) ∈ rdOf d6 (mopsAt h b)) (hv : v ≠ .nil) : ∃ ob, h[b]? = some ob ∧ ob.type = .ok := by
  obtain ⟨ob, hob, ht⟩ := hI.comPoss b hb
  refine ⟨ob, hob, ht.resolve_right fun hinfo => ?_⟩
  rw [mopsAt_of hob] at hr
  obtain ⟨j, m, hj, hfr, -, hmv, -⟩ := rdOf_ext hr
  exact hv (hmv ▸ hw.nilReads ob (op_mem h hob) (by rw [hinfo]; decide) m (List.mem_of_getElem? hj) hfr)

/-- An op does not read externally a value it writes, in a clean interpretation. -/
theorem no_self_read (hw : WFR h) (hI : I.Clean h) {d6 : Bool} {x k : Nat} {o : Op} {v : Val}
    (ho : h[x]? = some o) (hok : o.type = .ok) (hwr : (k, v) ∈ extWrites o.value) (hr : (k, v) ∈ rdOf d6 o.value) :
    False := by
  have hfw := fw_of_mem ho hwr
  obtain ⟨i, hi, -, hvi, hne⟩ := extRead_of hI ho hok (rdOf_ext hr)
  obtain ⟨p, hp, hvp⟩ := ord_pos hI (hI.okCom _ _ ho hok) hfw
  have hp' : p < (I.ord k).length := (List.getElem?_eq_some_iff.mp hp).1
  have := ver_inj hw hI hi (show p + 1 ≤ (I.ord k).length by omega) (hvi.trans hvp.symm); subst this
  rcases hne with h0 | h0
  · omega
  · exact h0 (by simpa using hp)

/-- **Every edge of the analysis leaves an `:ok` op and joins two different ops.** -/
theorem rr_pair (hw : WFR h) (hI : I.Clean h) (he : ExtraOK extra) {gwr : Graph}
    (hg : wrGraph h.toList false opts.fixD6 = some gwr) {x y : Nat}
    (hxy : (rrAnalysis opts extra h gwr).graph.HasPair x y) :
    (∃ ox, h[x]? = some ox ∧ ox.type = .ok) ∧ x ≠ y := by
  obtain ⟨an, han, hpair⟩ := combine_pair hxy
  simp only [List.cons_append, List.nil_append, List.mem_cons] at han
  rcases han with rfl | rfl | han
  · obtain ⟨k, v, ox, oy, hox, hokx, hmx, hoy, hoky, hmy⟩ := wrGraph_pair hw.idx hg hpair
    refine ⟨⟨ox, hox, hokx⟩, fun e => ?_⟩
    subst e; rw [hox] at hoy; cases hoy
    exact no_self_read hw hI hox hokx hmx hmy
  · obtain ⟨hne, -, -, -, -, -, ox, hox, hokx, -⟩ := txnGraph_pair hw.idx hpair
    exact ⟨⟨ox, hox, hokx⟩, hne⟩
  · rcases he with rfl | rfl | rfl | rfl | rfl <;> simp only [extraAnalysesOf, List.mem_singleton,
      List.not_mem_nil] at han
    all_goals subst han
    · exact ⟨processGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.processGraph_edge hw.idx _ hpair).1⟩
    · exact ⟨processGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.processGraph_edge hw.idx _ hpair).1⟩
    · exact ⟨realtimeGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.realtimeGraph_edge hw.idx _ hpair).1⟩
    · exact ⟨realtimeGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.realtimeGraph_edge hw.idx _ hpair).1⟩

theorem processGraph_unread {intoInfo : Bool} {a b : Nat} {s : Step}
    (hs : (processGraph h intoInfo).explain a b = some s) : s.unread = false := by
  unfold processGraph at hs
  simp only [Id.run, bind, pure] at hs
  split at hs
  · split at hs
    · cases hs; rfl
    · cases hs
  · cases hs

theorem realtimeGraph_unread {noInfo : Bool} {a b : Nat} {s : Step}
    (hs : (realtimeGraph h noInfo).explain a b = some s) : s.unread = false := by
  unfold realtimeGraph at hs
  simp only [Id.run, bind, pure] at hs
  split at hs
  · split at hs
    · split at hs
      · cases hs; rfl
      · cases hs
    · cases hs
  · cases hs

/-- **Each explained step lifts** into every clean interpretation whose version orders agree with
the version graphs, when its target committed (as every vertex of a cycle did). -/
theorem rr_step_lift (hw : WFR h) (hI : I.Clean h) (he : ExtraOK extra) (hS : VGSound h I (versionGraphs opts h).1)
    {gwr : Graph} (hg : wrGraph h.toList false opts.fixD6 = some gwr) {a b : Nat} {s : Step}
    (hab : (rrAnalysis opts extra h gwr).graph.HasPair a b) (hb : I.com b)
    (hs : (rrAnalysis opts extra h gwr).explain a b = some s) :
    StepLift (dsg h I) s a b ∧ s.unread = false := by
  obtain ⟨⟨oa, hoa, hoka⟩, hne⟩ := rr_pair hw hI he hg hab
  have hca : I.com a := hI.okCom a oa hoa hoka
  unfold rrAnalysis at hs
  rw [combine_explain, List.findSome?_append] at hs
  simp only [List.findSome?_cons, List.findSome?_nil] at hs
  cases hwr : explainWr h opts.fixD6 a b with
  | some s' =>
    rw [hwr] at hs; simp only [Option.some_or] at hs; cases hs
    obtain ⟨ht, hu, k, v, hmw, hmr⟩ := explainWr_some hwr
    rw [mopsAt_of hoa] at hmw
    have hfa := fw_of_mem hoa hmw
    have hv := fw_ne_nil hw hfa
    obtain ⟨ob, hob, hokb⟩ := com_ok_of_read hw hI hb hmr hv
    rw [mopsAt_of hob] at hmr
    obtain ⟨i, hi, hext, hvi, -⟩ := extRead_of hI hob hokb (rdOf_ext hmr)
    obtain ⟨p, hp, hvp⟩ := ord_pos hI hca hfa
    have hp' : p < (I.ord k).length := (List.getElem?_eq_some_iff.mp hp).1
    have := ver_inj hw hI hi (show p + 1 ≤ (I.ord k).length by omega) (hvi.trans hvp.symm); subst this
    exact ⟨Or.inr (Or.inl ⟨ht, k, p, hext, hp, hne⟩), hu⟩
  | none =>
    rw [hwr] at hs; simp only [Option.none_or] at hs
    cases hwwrw : explainWwRw (versionGraphs opts h).1 h opts.fixD6 a b with
    | some s' =>
      rw [hwwrw] at hs; simp only [Option.some_or] at hs; cases hs
      obtain ⟨hu, ⟨ht, k, av, bv, hmw, hl, hedge⟩ | ⟨ht, k, av, bv, hmr, hl, hedge⟩⟩ := explainWwRw_some hwwrw
      · rw [mopsAt_of hoa] at hmw
        have hfa := fw_of_mem hoa hmw
        have hfb := fw_of_lookup hl
        obtain ⟨pa, hpa, hvpa⟩ := ord_pos hI hca hfa
        obtain ⟨pb, hpb, hvpb⟩ := ord_pos hI hb hfb
        have hpa' : pa < (I.ord k).length := (List.getElem?_eq_some_iff.mp hpa).1
        have hpb' : pb < (I.ord k).length := (List.getElem?_eq_some_iff.mp hpb).1
        have := (hS k av bv hedge).2 (pa + 1) (pb + 1) (by omega) (by omega) hvpa hvpb
        exact ⟨Or.inl ⟨ht, Or.inl (ord_plus (by omega) hpa hpb)⟩, hu⟩
      · rw [mopsAt_of hoa] at hmr
        obtain ⟨i, hi, hext, hvi, -⟩ := extRead_of hI hoa hoka (rdOf_ext hmr)
        have hfb := fw_of_lookup hl
        obtain ⟨pb, hpb, hvpb⟩ := ord_pos hI hb hfb
        have hpb' : pb < (I.ord k).length := (List.getElem?_eq_some_iff.mp hpb).1
        have hipb := (hS k av bv hedge).2 i (pb + 1) hi (by omega) hvi hvpb
        have hic : (I.ord k)[i]? = some (I.ord k)[i] := List.getElem?_eq_getElem (by omega)
        refine ⟨Or.inr (Or.inr (Or.inl ⟨ht, ?_⟩)), hu⟩
        by_cases hca' : (I.ord k)[i] = a
        · right
          rw [hca'] at hic
          rcases Nat.lt_or_ge i pb with hlt | hge
          · exact ord_plus hlt hic hpb
          · have : i = pb := by omega
            subst this; rw [hic] at hpb; cases hpb; exact absurd rfl hne
        · left
          exact ⟨_, ⟨k, i, hext, hic, Ne.symm hca'⟩, ord_star (by omega) hic hpb⟩
    | none =>
      rw [hwwrw] at hs; simp only [Option.none_or] at hs
      obtain ⟨ob, hob, hobt⟩ := hI.comPoss b hb
      have hobi : ob.type ≠ .invoke := by rcases hobt with hobt | hobt <;> rw [hobt] <;> decide
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp only [extraAnalysesOf, List.findSome?_cons,
          List.findSome?_nil] at hs
      · cases hs
      · have hs' : (processGraph h).explain a b = some s := by
          cases hx : (processGraph h).explain a b <;> rw [hx] at hs <;> simp_all
        obtain ⟨ht, oa', ob', hoa', hob', hproc, hlt⟩ := Elle.R4.LA.processGraph_explain hs'
        rw [hoa] at hoa'; cases hoa'; rw [hob] at hob'; cases hob'
        have hab' : a < b := by rw [op_index_ix hw.idx hoa, op_index_ix hw.idx hob] at hlt; exact hlt
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hne, ⟨oa, ob, hoa, hoka, hob, hproc⟩, hb, ?_⟩))),
          processGraph_unread hs'⟩
        exact lt_invIdx_of_proc_ix hw.idx hoa hob (by rw [hoka]; decide) hobi hproc hab'
      · have hs' : (processGraph h true).explain a b = some s := by
          cases hx : (processGraph h true).explain a b <;> rw [hx] at hs <;> simp_all
        obtain ⟨ht, oa', ob', hoa', hob', hproc, hlt⟩ := Elle.R4.LA.processGraph_explain hs'
        rw [hoa] at hoa'; cases hoa'; rw [hob] at hob'; cases hob'
        have hab' : a < b := by rw [op_index_ix hw.idx hoa, op_index_ix hw.idx hob] at hlt; exact hlt
        refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hne, ⟨oa, ob, hoa, hoka, hob, hproc⟩, hb, ?_⟩))),
          processGraph_unread hs'⟩
        exact lt_invIdx_of_proc_ix hw.idx hoa hob (by rw [hoka]; decide) hobi hproc hab'
      · have hs' : (realtimeGraph h).explain a b = some s := by
          cases hx : (realtimeGraph h).explain a b <;> rw [hx] at hs <;> simp_all
        obtain ⟨ht, oa', ob', ib, hoa', hob', hinv, hlt⟩ := Elle.R4.LA.realtimeGraph_explain hs'
        rw [hoa] at hoa'; cases hoa'; rw [hob] at hob'; cases hob'
        obtain ⟨hlt', hne'⟩ := lt_invIdx_of_realtime_ix hw.idx hoa hob hobi hinv hlt
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hne', ⟨oa, hoa, hoka⟩, hb, hlt'⟩))), realtimeGraph_unread hs'⟩
      · have hs' : (realtimeGraph h true).explain a b = some s := by
          cases hx : (realtimeGraph h true).explain a b <;> rw [hx] at hs <;> simp_all
        obtain ⟨ht, oa', ob', ib, hoa', hob', hinv, hlt⟩ := Elle.R4.LA.realtimeGraph_explain hs'
        rw [hoa] at hoa'; cases hoa'; rw [hob] at hob'; cases hob'
        obtain ⟨hlt', hne'⟩ := lt_invIdx_of_realtime_ix hw.idx hoa hob hobi hinv hlt
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hne', ⟨oa, hoa, hoka⟩, hb, hlt'⟩))), realtimeGraph_unread hs'⟩

/-- **Theorem 1 for a cycle of rw-register's analysis.** Every cycle Elle reports for the analysis
(a closed walk of its edges, explained to `steps`) shows, in every clean interpretation whose
version orders agree with the version graphs, what `classify` names it. -/
theorem rr_cycle_clean (hw : WFR h) (hI : I.Clean h) (he : ExtraOK extra) (hS : VGSound h I (versionGraphs opts h).1)
    {gwr : Graph} (hg : wrGraph h.toList false opts.fixD6 = some gwr) {ops : List Nat} {steps : List Step}
    (hrep : Reported (rrAnalysis opts extra h gwr).graph (rrAnalysis opts extra h gwr) ops steps) :
    Claim (dsg h I) steps := by
  obtain ⟨⟨hlen2, hclosed, hpairs⟩, hexp⟩ := hrep
  have hops : ops ≠ [] := by intro e; rw [e] at hlen2; simp at hlen2
  obtain ⟨hlen, hstep⟩ := explainCycle_spec hexp hops
  have hne : steps ≠ [] := by intro e; rw [e] at hlen; simp at hlen; omega
  have hlift : ∀ i (hi : i < steps.length),
      StepLift (dsg h I) steps[i] (ops.getD i 0) (ops.getD (i + 1) 0) ∧ steps[i].unread = false := by
    intro i hi
    have hpair := hpairs i (by omega)
    have hb : I.com (ops.getD (i + 1) 0) := by
      have hsrc : ∀ j, j + 1 < ops.length → I.com (ops.getD j 0) := by
        intro j hj
        obtain ⟨⟨o, ho, hok⟩, -⟩ := rr_pair hw hI he hg (hpairs j hj)
        exact hI.okCom _ o ho hok
      by_cases hlast : i + 1 < steps.length
      · exact hsrc (i + 1) (by omega)
      · have hi1 : i + 1 = steps.length := by omega
        have : ops.getD (i + 1) 0 = ops.getD 0 0 := by
          have h1 : ops.getLast? = ops[i + 1]? := by rw [List.getLast?_eq_getElem?, hlen, hi1]; rfl
          have h2 : ops.head? = ops[0]? := by cases ops <;> rfl
          rw [hclosed, h1] at h2
          simp only [List.getD_eq_getElem?_getD, ← h2]
        rw [this]
        exact hsrc 0 (by omega)
    exact rr_step_lift hw hI he hS hg hpair hb (hstep i hi)
  rcases lift_cycle (dsg h I) (dsg_rw_irrefl I) ops steps hlen hne hclosed (fun i hi => (hlift i hi).1) with
    ⟨⟨s, hs, hu⟩, -⟩ | hc
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    rw [(hlift i hi).2] at hu; cases hu
  · exact hc

/-- **Theorem 1 for every cycle rw-register's check reports.** For a register history as the
service hands it to Elle, without D13's and D1's fixes, with or without D6's, and the process or
real-time graph:
every cycle case `analyze` reports, whether or not a search times out, shows what `classify`
names it in every clean interpretation whose version orders agree with each version-graph source. -/
theorem rr_analyze_cycle_clean (hw : WFR h) (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    (h13 : opts.fixD13 = false) (h1 : opts.fixD1 = false) (hI : I.Clean h)
    (hsrc : ∀ src ∈ sources opts h, VGSound h I src.2) {m : Anomalies}
    (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat}
    {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : Claim (dsg h I) steps := by
  unfold analyze at ha
  simp only [bind, pure, h1, Bool.not_false, ↓reduceIte] at ha
  obtain ⟨an, han, ha⟩ := except_bind_ok ha
  obtain ⟨gwr, hg, rfl⟩ := graphWith_ok h13 han
  obtain ⟨cyc, hcyc, ha⟩ := except_bind_ok ha
  have hok := cyclesE_ok hO hcyc
  have hall : CyclesOK (fun _ steps => Claim (dsg h I) steps) m := by
    simp only [Except.pure] at ha
    obtain ⟨m', hm', ha⟩ := except_bind_ok ha
    cases hm'
    simp only [Except.ok.injEq] at ha
    have base : CyclesOK (fun _ steps => Claim (dsg h I) steps) cyc :=
      cyclesOK_mono (fun c steps hr => rr_cycle_clean hw hI he (vgSound_of_sources hsrc) hg hr) hok
    rw [← ha]
    repeat' first
      | exact base
      | apply addCases_other
      | split
  exact hall k cs hk c steps hcs

/-- **Theorem 1 for rw-register, the sources covered.** With the version graphs from the initial
state and, where the database keeps writes after reads, `:wfr-keys?`: every cycle case the check
reports shows what `classify` names it in every clean interpretation. -/
theorem rr_analyze_cycle_clean_wfr (hw : WFR h) (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    (h13 : opts.fixD13 = false) (h1 : opts.fixD1 = false)
    (hord : opts.txnOrder = none) (hseq : opts.sequentialKeys = false) (hlin : opts.linearizableKeys = false)
    (hI : I.Clean h) (hwfr : opts.wfrKeys = true → WfrKeys h I) {m : Anomalies}
    (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat}
    {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : Claim (dsg h I) steps :=
  rr_analyze_cycle_clean hw he hO h13 h1 hI (sources_sound hw hI hord hseq hlin hwfr) ha hk hcs

end Elle.R5.RR
