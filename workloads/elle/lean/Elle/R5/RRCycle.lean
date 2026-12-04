import Elle.R5.RRVersions
import Elle.R5.Analyze

/-!
# Round 5: Theorem 1 for rw-register

For a register history as the service hands it to Elle (`WFR`), every clean interpretation
(`RInterp.Clean`) whose version orders agree with the version graphs Elle infers (`VGSound`):

- `rr_pair`: every edge of the analysis leaves a committed op and joins two different ops (the `wr`
  graph has no loop in a clean interpretation: a transaction never reads its own write externally).
  With D13's fix an edge may leave an `:info` writer: in the `wr` graph it committed, since an
  `:ok` read returned its write (`com_of_read`); in the `ww` graph it committed where no read sees a
  write that never committed (`com_of_observed`, `ReadsCommitted`); either way the edge's step is
  `wr` or `ww` (`SrcOK`).
- `rr_step_lift`: every explained step lifts into the interpretation's DSG (`StepLift`): `wr` to a
  read dependency, `ww` to a path of write dependencies, `rw` to an anti-dependency followed by
  write dependencies (or write dependencies alone, when the reader installed the next version
  itself), `process` and `realtime` to the session and real-time orders. With D1's fix, an unread
  pair's `ww` step lifts to write dependencies or a G-single (`un_lift`).
- `rr_cycle_cleanU`, `rr_cycle_clean`: so every cycle Elle reports for the analysis shows what
  `classify` names it, or a G-single through one of D1's unread steps.
- `rr_analyze_clean`: every cycle case rw-register's check reports, whether or not a search times
  out, with or without D13's, D6's and D1's fixes, in every clean interpretation whose version
  orders agree with the version graphs `graph` uses. `rr_analyze_cycle_clean` (without D13's fix,
  from sound sources), `rr_analyze_cycle_clean13` (from sources sound for D13's fix),
  `rr_analyze_claim`: without D1's fix, what `classify` names.
- `rr_analyze_cycle_clean_wfr`: the same, with the version graphs from the initial state and, where
  the database keeps writes after reads, `:wfr-keys?`; with D13's fix, where no read sees a write
  that never committed.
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

/-- A micro-op writes each value an op writes last. -/
theorem ext_write_mop (hw : WFR h) {w k : Nat} {ow : Op} {v : Val} (how : h[w]? = some ow)
    (hm : (k, v) ∈ extWrites ow.value) : ∃ m ∈ ow.value, m.f = .w ∧ m.k = k ∧ m.v = v := by
  obtain ⟨j, m, hj, hfr, hk, hv⟩ := extWrites_write hm
  have hmem := List.mem_of_getElem? hj
  exact ⟨m, hmem, (hw.rw ow (op_mem h how) m hmem).resolve_left hfr, hk, hv⟩

/-- Two ops that write the same value of a key are one: values are written once per key. -/
theorem writer_eq (hw : WFR h) {x w k : Nat} {ox ow : Op} {v : Val} (hox : h[x]? = some ox) (how : h[w]? = some ow)
    (hxi : ox.type ≠ .invoke) (hwi : ow.type ≠ .invoke) (hm : (k, v) ∈ extWrites ox.value)
    {m' : Mop} (hm' : m' ∈ ow.value) (hf' : m'.f = .w) (hk' : m'.k = k) (hv' : m'.v = v) : x = w := by
  obtain ⟨j, m, hj, hfr, hk, hv⟩ := extWrites_write hm
  have hw1 : m.f = .w := (hw.rw ox (op_mem h hox) m (List.mem_of_getElem? hj)).resolve_left hfr
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hm'
  exact (hw.wf.uniqW x w j j' ox ow m m' hox how hxi hwi hj hj' hw1 hf' (hk.trans hk'.symm) (hv.trans hv'.symm)).1

/-- **An op that wrote a value an `:ok` op read externally committed**, in a clean interpretation:
the read returned a version a committed writer installed, and only one op writes that value. So an
`:info` writer of the `wr` graph (with D13's fix) committed. -/
theorem com_of_read (hw : WFR h) (hI : I.Clean h) {d6 : Bool} {x y k : Nat} {ox oy : Op} {v : Val}
    (hox : h[x]? = some ox) (hxi : ox.type ≠ .invoke) (hm : (k, v) ∈ extWrites ox.value)
    (hoy : h[y]? = some oy) (hoky : oy.type = .ok) (hr : (k, v) ∈ rdOf d6 oy.value) : I.com x := by
  obtain ⟨i, hi, -, hvi, -⟩ := extRead_of hI hoy hoky (rdOf_ext hr)
  have hv := extWrites_ne_nil hw hox hm
  rcases i with _ | p
  · exact absurd hvi.symm hv
  · have hp : (I.ord k)[p]? = some (I.ord k)[p] := List.getElem?_eq_getElem (by omega)
    obtain ⟨hc, v', hf, hv'⟩ := ver_succ hI hp
    have : v' = v := hv'.symm.trans hvi
    subst this
    obtain ⟨ow, how, hmw⟩ := mem_of_fw hf
    obtain ⟨m', hm', hf', hk', hv'⟩ := ext_write_mop hw how hmw
    have := writer_eq hw hox how hxi (com_ne_invoke hI hc how) hm hm' hf' hk' hv'
    rw [this]; exact hc

/-- **An op an `:ok` op read a value of committed**, where no read sees a write that never committed
(`ReadsCommitted`): D13's observed `:info` writers. -/
theorem com_of_observed (hw : WFR h) (hI : I.Clean h) (hRC : ReadsCommitted h I) {x : Nat} {ox : Op}
    (hox : h[x]? = some ox) (hxi : ox.type ≠ .invoke) (hobs : Observed h ox) : I.com x := by
  obtain ⟨k, v, hm, r, hr, m, hmr, hf, hk, hv⟩ := hobs
  obtain ⟨hrm, hrok⟩ := List.mem_filter.mp hr
  obtain ⟨hrat, hrt⟩ := idx_op hw.idx hrm hrok
  rcases hRC _ _ hrat hrt m hmr hf with h0 | ⟨m', hm', hf', hk', hv'⟩ | ⟨w, ow, m', hc, how, hm', hf', hk', hv'⟩
  · exact absurd (hv.symm.trans h0) (extWrites_ne_nil hw hox hm)
  · have := writer_eq hw hox hrat hxi (by rw [hrt]; decide) hm hm' hf' (hk'.trans hk) (hv'.trans hv)
    rw [this]; exact hI.okCom _ _ hrat hrt
  · have := writer_eq hw hox how hxi (com_ne_invoke hI hc how) hm hm' hf' (hk'.trans hk) (hv'.trans hv)
    rw [this]; exact hc

/-- What an edge of the analysis says of the op it leaves: the op committed, and it is `:ok`, or
the edge's step is a `wr` or a `ww` one (with D13's fix, `:info` writers leave only such edges). -/
def SrcOK (h : History) (I : RInterp) (vgs : VGraphs) (d6 : Bool) (x y : Nat) : Prop :=
  I.com x ∧ ((∃ ox, h[x]? = some ox ∧ ox.type = .ok) ∨ explainWr h d6 x y ≠ none ∨
    explainOpDeps vgs (extWrites (mopsAt h x)) (extWrites (mopsAt h y)) ≠ none)

theorem srcOK_ok (hI : I.Clean h) {vgs : VGraphs} {d6 : Bool} {x y : Nat} {ox : Op} (hox : h[x]? = some ox)
    (hok : ox.type = .ok) : SrcOK h I vgs d6 x y :=
  ⟨hI.okCom _ _ hox hok, Or.inl ⟨ox, hox, hok⟩⟩

/-- The extra graph's edges leave `:ok` ops and go forward. -/
theorem extra_pair (hw : WFR h) (he : ExtraOK extra) {an : Analysis} (han : an ∈ extraAnalysesOf extra h)
    {x y : Nat} (hpair : an.graph.HasPair x y) : (∃ ox, h[x]? = some ox ∧ ox.type = .ok) ∧ x ≠ y := by
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [extraAnalysesOf, List.mem_singleton,
    List.not_mem_nil] at han
  all_goals subst han
  · exact ⟨processGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.processGraph_edge hw.idx _ hpair).1⟩
  · exact ⟨processGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.processGraph_edge hw.idx _ hpair).1⟩
  · exact ⟨realtimeGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.realtimeGraph_edge hw.idx _ hpair).1⟩
  · exact ⟨realtimeGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.realtimeGraph_edge hw.idx _ hpair).1⟩
  · exact ⟨realtimePerKeyGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.realtimePerKeyGraph_edge hw.idx _ hpair).1⟩
  · exact ⟨realtimePerKeyGraph_src_ok_ix hw.idx _ hpair, Nat.ne_of_lt (Elle.R5.realtimePerKeyGraph_edge hw.idx _ hpair).1⟩

/-- **The `wr` graph's edges leave committed ops and have no loop**, in a clean interpretation:
each joins a writer of a value to an `:ok` reader of it (`com_of_read`), and a transaction never
reads its own write externally. -/
theorem wr_pair (hw : WFR h) (hI : I.Clean h) {vgs : VGraphs} {d13 d6 : Bool} {gwr : Graph}
    (hg : wrGraph h.toList d13 d6 = some gwr) {x y : Nat} (hpair : gwr.HasPair x y) :
    SrcOK h I vgs d6 x y ∧ x ≠ y := by
  obtain ⟨k, v, ox, oy, hox, hokx, hmx, hoy, hoky, hmy⟩ := wrGraph_pair hw.idx hg hpair
  have hxi : ox.type ≠ .invoke := by rcases hokx with h1 | ⟨-, h1⟩ <;> rw [h1] <;> decide
  refine ⟨⟨com_of_read hw hI hox hxi hmx hoy hoky hmy, Or.inr (Or.inl (explainWr_ne_none
    (by rw [mopsAt_of hox]; exact hmx) (by rw [mopsAt_of hoy]; exact hmy)))⟩, fun e => ?_⟩
  subst e; rw [hox] at hoy; cases hoy
  exact no_self_read hw hI hox hoky hmx hmy

/-- **The `ww`/`rw` graph's edges leave committed ops**: `:ok` ones, or (with D13's fix, for
models prohibiting G1a) `:info` writers an `:ok` read observed, which committed where reads see
only committed writes, and whose edges a `ww` step explains. -/
theorem tg_pair (hw : WFR h) (hI : I.Clean h) {vgs : VGraphs} (hk : (vgs.map (·.1)).Nodup) {d13 g1a d6 : Bool}
    (hRC : d13 = true → ReadsCommitted h I) {u : List (Nat × Nat × Nat)} {x y : Nat}
    (hxy : (versionGraphsToTxnGraph h.toList vgs d13 g1a d6 u).HasPair x y) : SrcOK h I vgs d6 x y ∧ x ≠ y := by
  obtain ⟨hne, k, v1, v2, hedge, ⟨oy, hoy, -, hmy⟩, ox, hox, hx⟩ := txnGraph_pair hw.idx hxy
  refine ⟨?_, hne⟩
  rcases hx with ⟨hokx | ⟨h13, -, hinfo, hobs⟩, hmx⟩ | ⟨hokx, -, -⟩
  · exact srcOK_ok hI hox hokx
  · refine ⟨com_of_observed hw hI (hRC h13) hox (by rw [hinfo]; decide) hobs, Or.inr (Or.inr ?_)⟩
    rw [mopsAt_of hox, mopsAt_of hoy]
    exact explainOpDeps_ne_none hk hmx (lookup_nodup (extWrites_keys _) hmy) hedge
  · exact srcOK_ok hI hox hokx

/-- **Every edge of the analysis leaves a committed op and joins two different ops**, in either
pass, with or without D13's fix. -/
theorem rr_pair (hw : WFR h) (hI : I.Clean h) (hRC : opts.fixD13 = true → ReadsCommitted h I) (he : ExtraOK extra)
    {gwr : Graph} (hg : wrGraph h.toList opts.fixD13 opts.fixD6 = some gwr) {u : List (Nat × Nat × Nat)}
    (hu : UnreadOK h (vgsOf opts h) opts.fixD13 opts.fixD6 u) {x y : Nat}
    (hxy : (rrAnalysisU opts extra h gwr u).graph.HasPair x y) :
    SrcOK h I (vgsOf opts h) opts.fixD6 x y ∧ x ≠ y := by
  unfold rrAnalysisU at hxy
  have hex : ∀ {an : Analysis}, an ∈ extraAnalysesOf extra h → an.graph.HasPair x y →
      SrcOK h I (vgsOf opts h) opts.fixD6 x y ∧ x ≠ y := by
    intro an han hpair
    obtain ⟨⟨ox, hox, hok⟩, hne⟩ := extra_pair hw he han hpair
    exact ⟨srcOK_ok hI hox hok, hne⟩
  have htg : (rrWwRw opts h u).graph.HasPair x y → SrcOK h I (vgsOf opts h) opts.fixD6 x y ∧ x ≠ y :=
    fun hpair => tg_pair hw hI vgsOf_keys hRC hpair
  split at hxy
  · obtain ⟨an, han, hpair⟩ := combine_pair hxy
    simp only [List.cons_append, List.nil_append, List.mem_cons] at han
    rcases han with rfl | rfl | han
    · exact wr_pair hw hI hg hpair
    · exact htg hpair
    · exact hex han hpair
  · obtain ⟨an, han, hpair⟩ := combine_pair hxy
    simp only [List.cons_append, List.nil_append, List.mem_cons] at han
    rcases han with rfl | rfl | rfl | han
    · exact wr_pair hw hI hg hpair
    · exact htg hpair
    · obtain ⟨k, hk⟩ := unGraph_pair' hpair
      obtain ⟨hne, -, -, or, -, hor, hokr, -⟩ := hu _ _ _ hk
      exact ⟨srcOK_ok hI hor hokr, hne⟩
    · exact hex han hpair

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

theorem realtimePerKeyGraph_unread {fixed : Bool} {a b : Nat} {s : Step}
    (hs : (realtimePerKeyGraph h fixed).explain a b = some s) : s.unread = false := by
  unfold realtimePerKeyGraph at hs
  simp only [Id.run, bind, pure] at hs
  split at hs
  · split at hs
    · split at hs
      · cases hs; rfl
      · cases hs
    · cases hs
  · cases hs

/-- A `wr` step lifts to the DSG's `wr`. -/
theorem wr_lift (hw : WFR h) (hI : I.Clean h) {d6 : Bool} {a b : Nat} {oa : Op} {s : Step} (hoa : h[a]? = some oa)
    (hca : I.com a) (hne : a ≠ b) (hb : I.com b) (hs : explainWr h d6 a b = some s) :
    StepLift (dsg h I) s a b ∧ s.unread = false := by
  obtain ⟨ht, hu, k, v, hmw, hmr⟩ := explainWr_some hs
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

/-- When the `ww` explainer finds a key, the step is `ww`. -/
theorem explainWwRw_ww {vgs : VGraphs} {d6 : Bool} {u : List (Nat × Nat × Nat)} {a b : Nat} {s : Step}
    (hd : explainOpDeps vgs (extWrites (mopsAt h a)) (extWrites (mopsAt h b)) ≠ none)
    (hs : explainWwRw vgs h d6 u a b = some s) : s.type = "ww" := by
  unfold explainWwRw at hs
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hd
  rw [hk] at hs; cases hs; rfl

theorem explainWwRw_of_deps {vgs : VGraphs} {d6 : Bool} {u : List (Nat × Nat × Nat)} {a b : Nat}
    (hd : explainOpDeps vgs (extWrites (mopsAt h a)) (extWrites (mopsAt h b)) ≠ none) :
    explainWwRw vgs h d6 u a b ≠ none := by
  unfold explainWwRw
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hd
  rw [hk]; simp

/-- A `ww` step lifts to successive writes; an `rw` step to an anti-dependency then writes, or to
writes alone. -/
theorem wwrw_lift (hw : WFR h) (hI : I.Clean h) {vgs : VGraphs} (hS : VGSound h I vgs) {d6 : Bool}
    {u : List (Nat × Nat × Nat)} {a b : Nat} {oa : Op} {s : Step} (hoa : h[a]? = some oa) (hca : I.com a)
    (hrw : oa.type = .ok ∨ explainOpDeps vgs (extWrites (mopsAt h a)) (extWrites (mopsAt h b)) ≠ none)
    (hne : a ≠ b) (hb : I.com b) (hs : explainWwRw vgs h d6 u a b = some s) :
    StepLift (dsg h I) s a b ∧ s.unread = false := by
  obtain ⟨hu, ⟨ht, k, av, bv, hmw, hl, hedge⟩ | ⟨ht, k, av, bv, hmr, hl, hedge⟩⟩ := explainWwRw_some hs
  · rw [mopsAt_of hoa] at hmw
    have hfa := fw_of_mem hoa hmw
    have hfb := fw_of_lookup hl
    obtain ⟨pa, hpa, hvpa⟩ := ord_pos hI hca hfa
    obtain ⟨pb, hpb, hvpb⟩ := ord_pos hI hb hfb
    have hpa' : pa < (I.ord k).length := (List.getElem?_eq_some_iff.mp hpa).1
    have hpb' : pb < (I.ord k).length := (List.getElem?_eq_some_iff.mp hpb).1
    have := hS k av bv hedge (pa + 1) (pb + 1) (by omega) (by omega) hvpa hvpb
    exact ⟨Or.inl ⟨ht, Or.inl (ord_plus (by omega) hpa hpb)⟩, hu⟩
  · have hoka : oa.type = .ok := hrw.resolve_right fun hd => by
      have := explainWwRw_ww hd hs; rw [ht] at this; simp at this
    rw [mopsAt_of hoa] at hmr
    obtain ⟨i, hi, hext, hvi, -⟩ := extRead_of hI hoa hoka (rdOf_ext hmr)
    have hfb := fw_of_lookup hl
    obtain ⟨pb, hpb, hvpb⟩ := ord_pos hI hb hfb
    have hpb' : pb < (I.ord k).length := (List.getElem?_eq_some_iff.mp hpb).1
    have hipb := hS k av bv hedge i (pb + 1) hi (by omega) hvi hvpb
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

/-- **An unread step lifts** (D1's fix): the reader `r` read version `i` of `k`, before the
version `w` installed; `r` installed a version too. If `r`'s came first, `ww` edges join `r` to
`w`. Otherwise the writer after the version `r` read anti-depends on... rather, `r` anti-depends on
it and its writes lead back to `r`'s: a G-single. -/
theorem un_lift (hw : WFR h) (hI : I.Clean h) {vgs : VGraphs} (hS : VGSound h I vgs) {d13 d6 : Bool}
    {u : List (Nat × Nat × Nat)} (hu : UnreadOK h vgs d13 d6 u) {a b : Nat} {s : Step} (hb : I.com b)
    (hs : explainUn u a b = some s) : StepLift (dsg h I) s a b := by
  obtain ⟨ht, hun, k, hk⟩ := explainUn_some hs
  obtain ⟨hne, v1, v2, or, ow, hor, hokr, hmr, hfr, how, -, hmw, hedge⟩ := hu _ _ _ hk
  obtain ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp hfr
  obtain ⟨i, hi, hext, hvi, -⟩ := extRead_of hI hor hokr (rdOf_ext hmr)
  obtain ⟨p3, hp3, -⟩ := ord_pos hI (hI.okCom _ _ hor hokr) hv3
  obtain ⟨p2, hp2, hvp2⟩ := ord_pos hI hb (fw_of_mem how hmw)
  have hp2' : p2 < (I.ord k).length := (List.getElem?_eq_some_iff.mp hp2).1
  have hp3' : p3 < (I.ord k).length := (List.getElem?_eq_some_iff.mp hp3).1
  have hip := hS k v1 v2 hedge i (p2 + 1) hi (by omega) hvi hvp2
  refine Or.inl ⟨ht, ?_⟩
  rcases Nat.lt_trichotomy p3 p2 with hlt | heq | hgt
  · exact Or.inl (ord_plus hlt hp3 hp2)
  · subst heq; rw [hp3] at hp2; cases hp2; exact absurd rfl hne
  · refine Or.inr ⟨hun, ?_⟩
    have hic : (I.ord k)[i]? = some (I.ord k)[i] := List.getElem?_eq_getElem (by omega)
    have hca : (I.ord k)[i] ≠ a := by
      intro e; rw [e] at hic
      have := nodup_idx (hI.ordNodup k) hic hp3
      omega
    exact ⟨a, (I.ord k)[i], ⟨k, i, hext, hic, Ne.symm hca⟩,
      (ord_plus (by omega) hic hp3).mono fun _ _ h => Or.inl (Or.inl h)⟩

/-- A process or real-time step lifts to the session or real-time order. -/
theorem extra_lift (hw : WFR h) (hI : I.Clean h) (he : ExtraOK extra) {a b : Nat} {oa : Op} {s : Step}
    (hoa : h[a]? = some oa) (hoka : oa.type = .ok) (hne : a ≠ b) (hb : I.com b)
    (hs : (extraAnalysesOf extra h).findSome? (fun an => an.explain a b) = some s) :
    StepLift (dsg h I) s a b ∧ s.unread = false := by
  obtain ⟨ob, hob, hobt⟩ := hI.comPoss b hb
  have hobi : ob.type ≠ .invoke := by rcases hobt with hobt | hobt <;> rw [hobt] <;> decide
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [extraAnalysesOf, List.findSome?_cons,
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
  · have hs' : (realtimePerKeyGraph h).explain a b = some s := by
      cases hx : (realtimePerKeyGraph h).explain a b <;> rw [hx] at hs <;> simp_all
    obtain ⟨ht, oa', ob', ib, hoa', hob', hinv, hlt⟩ := Elle.R4.LA.realtimePerKeyGraph_explain hs'
    rw [hoa] at hoa'; cases hoa'; rw [hob] at hob'; cases hob'
    obtain ⟨hlt', hne'⟩ := lt_invIdx_of_realtime_ix hw.idx hoa hob hobi hinv hlt
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hne', ⟨oa, hoa, hoka⟩, hb, hlt'⟩))), realtimePerKeyGraph_unread hs'⟩
  · have hs' : (realtimePerKeyGraph h true).explain a b = some s := by
      cases hx : (realtimePerKeyGraph h true).explain a b <;> rw [hx] at hs <;> simp_all
    obtain ⟨ht, oa', ob', ib, hoa', hob', hinv, hlt⟩ := Elle.R4.LA.realtimePerKeyGraph_explain hs'
    rw [hoa] at hoa'; cases hoa'; rw [hob] at hob'; cases hob'
    obtain ⟨hlt', hne'⟩ := lt_invIdx_of_realtime_ix hw.idx hoa hob hobi hinv hlt
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hne', ⟨oa, hoa, hoka⟩, hb, hlt'⟩))), realtimePerKeyGraph_unread hs'⟩

/-- **Each explained step lifts** into every clean interpretation whose version orders agree with
the version graphs `graph` uses, when its target committed (as every vertex of a cycle did). Only
D1's unread pairs give unread steps. An `:info` source (D13's fix) is explained by `wr` or `ww`. -/
theorem rr_step_lift (hw : WFR h) (hI : I.Clean h) (hRC : opts.fixD13 = true → ReadsCommitted h I)
    (he : ExtraOK extra) (hS : VGSound h I (vgsOf opts h))
    {gwr : Graph} (hg : wrGraph h.toList opts.fixD13 opts.fixD6 = some gwr) {u : List (Nat × Nat × Nat)}
    (hu : UnreadOK h (vgsOf opts h) opts.fixD13 opts.fixD6 u) {a b : Nat} {s : Step}
    (hab : (rrAnalysisU opts extra h gwr u).graph.HasPair a b) (hb : I.com b)
    (hs : (rrAnalysisU opts extra h gwr u).explain a b = some s) :
    StepLift (dsg h I) s a b ∧ (s.unread = true → u ≠ []) := by
  obtain ⟨⟨hca, hsrc⟩, hne⟩ := rr_pair hw hI hRC he hg hu hab
  obtain ⟨oa, hoa, -⟩ := hI.comPoss a hca
  have nu : ∀ {s : Step}, s.unread = false → (s.unread = true → u ≠ []) := by
    intro s h1 h2; rw [h1] at h2; cases h2
  have hrw : explainWr h opts.fixD6 a b = none → (oa.type = .ok ∨
      explainOpDeps (vgsOf opts h) (extWrites (mopsAt h a)) (extWrites (mopsAt h b)) ≠ none) := by
    intro hwr
    rcases hsrc with ⟨ox, hox, hok⟩ | h1 | h1
    · rw [hoa] at hox; cases hox; exact Or.inl hok
    · exact absurd hwr h1
    · exact Or.inr h1
  have hok : explainWr h opts.fixD6 a b = none → explainWwRw (vgsOf opts h) h opts.fixD6 u a b = none →
      oa.type = .ok := fun hwr hww => (hrw hwr).resolve_right fun hd => explainWwRw_of_deps hd hww
  unfold rrAnalysisU at hs
  split at hs
  · rw [combine_explain, List.findSome?_append] at hs
    simp only [List.findSome?_cons, List.findSome?_nil, rrWr, rrWwRw] at hs
    cases hwr : explainWr h opts.fixD6 a b with
    | some s' =>
      rw [hwr] at hs; simp only [Option.some_or] at hs; cases hs
      obtain ⟨h1, h2⟩ := wr_lift hw hI hoa hca hne hb hwr
      exact ⟨h1, nu h2⟩
    | none =>
      rw [hwr] at hs; simp only at hs
      cases hwwrw : explainWwRw (vgsOf opts h) h opts.fixD6 u a b with
      | some s' =>
        rw [hwwrw] at hs; simp only [Option.some_or] at hs; cases hs
        obtain ⟨h1, h2⟩ := wwrw_lift hw hI hS hoa hca (hrw hwr) hne hb hwwrw
        exact ⟨h1, nu h2⟩
      | none =>
        rw [hwwrw] at hs; simp only at hs
        rw [Option.none_or] at hs
        obtain ⟨h1, h2⟩ := extra_lift hw hI he hoa (hok hwr hwwrw) hne hb hs
        exact ⟨h1, nu h2⟩
  · rename_i hc
    rw [combine_explain, List.findSome?_append] at hs
    simp only [List.findSome?_cons, List.findSome?_nil, rrWr, rrWwRw] at hs
    cases hwr : explainWr h opts.fixD6 a b with
    | some s' =>
      rw [hwr] at hs; simp only [Option.some_or] at hs; cases hs
      obtain ⟨h1, h2⟩ := wr_lift hw hI hoa hca hne hb hwr
      exact ⟨h1, nu h2⟩
    | none =>
      rw [hwr] at hs; simp only at hs
      cases hwwrw : explainWwRw (vgsOf opts h) h opts.fixD6 u a b with
      | some s' =>
        rw [hwwrw] at hs; simp only [Option.some_or] at hs; cases hs
        obtain ⟨h1, h2⟩ := wwrw_lift hw hI hS hoa hca (hrw hwr) hne hb hwwrw
        exact ⟨h1, nu h2⟩
      | none =>
        rw [hwwrw] at hs; simp only at hs
        cases hun : explainUn u a b with
        | some s' =>
          rw [hun] at hs; simp only [Option.some_or] at hs; cases hs
          refine ⟨un_lift hw hI hS hu hb hun, fun _ e => ?_⟩
          subst e; simp at hc
        | none =>
          rw [hun] at hs; simp only at hs
          rw [Option.none_or] at hs
          obtain ⟨h1, h2⟩ := extra_lift hw hI he hoa (hok hwr hwwrw) hne hb hs
          exact ⟨h1, nu h2⟩

/-- **Theorem 1 for a cycle of rw-register's analysis**, in either pass, with or without D13's
fix. Every cycle Elle reports for the analysis (a closed walk of its edges, explained to `steps`)
shows, in every clean interpretation whose version orders agree with the version graphs `graph`
uses, what `classify` names it, or, through one of D1's unread pairs, a G-single. -/
theorem rr_cycle_cleanU (hw : WFR h) (hI : I.Clean h) (hRC : opts.fixD13 = true → ReadsCommitted h I)
    (he : ExtraOK extra) (hS : VGSound h I (vgsOf opts h)) {gwr : Graph}
    (hg : wrGraph h.toList opts.fixD13 opts.fixD6 = some gwr)
    {u : List (Nat × Nat × Nat)} (hu : UnreadOK h (vgsOf opts h) opts.fixD13 opts.fixD6 u) {ops : List Nat}
    {steps : List Step}
    (hrep : Reported (rrAnalysisU opts extra h gwr u).graph (rrAnalysisU opts extra h gwr u) ops steps) :
    ((∃ s ∈ steps, s.unread = true) ∧ u ≠ [] ∧ (dsg h I).GSingle .none) ∨ Claim (dsg h I) steps := by
  obtain ⟨⟨hlen2, hclosed, hpairs⟩, hexp⟩ := hrep
  have hops : ops ≠ [] := by intro e; rw [e] at hlen2; simp at hlen2
  obtain ⟨hlen, hstep⟩ := explainCycle_spec hexp hops
  have hne : steps ≠ [] := by intro e; rw [e] at hlen; simp at hlen; omega
  have hlift : ∀ i (hi : i < steps.length),
      StepLift (dsg h I) steps[i] (ops.getD i 0) (ops.getD (i + 1) 0) ∧ (steps[i].unread = true → u ≠ []) := by
    intro i hi
    have hpair := hpairs i (by omega)
    have hb : I.com (ops.getD (i + 1) 0) := by
      have hsrc : ∀ j, j + 1 < ops.length → I.com (ops.getD j 0) :=
        fun j hj => (rr_pair hw hI hRC he hg hu (hpairs j hj)).1.1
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
    exact rr_step_lift hw hI hRC he hS hg hu hpair hb (hstep i hi)
  rcases lift_cycle (dsg h I) (dsg_rw_irrefl I) ops steps hlen hne hclosed (fun i hi => (hlift i hi).1) with
    ⟨⟨s, hs, hun⟩, hg1⟩ | hc
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact Or.inl ⟨⟨_, hs, hun⟩, (hlift i hi).2 hun, hg1⟩
  · exact Or.inr hc

theorem unreadOK_nil {vgs : VGraphs} {d13 d6 : Bool} : UnreadOK h vgs d13 d6 [] := fun _ _ _ hm => by cases hm

/-- **Theorem 1 for a cycle of rw-register's first analysis**: no unread pairs, so what `classify`
names. -/
theorem rr_cycle_clean (hw : WFR h) (hI : I.Clean h) (hRC : opts.fixD13 = true → ReadsCommitted h I)
    (he : ExtraOK extra) (hS : VGSound h I (vgsOf opts h))
    {gwr : Graph} (hg : wrGraph h.toList opts.fixD13 opts.fixD6 = some gwr) {ops : List Nat} {steps : List Step}
    (hrep : Reported (rrAnalysis opts extra h gwr).graph (rrAnalysis opts extra h gwr) ops steps) :
    Claim (dsg h I) steps := by
  rw [rrAnalysis_eq] at hrep
  rcases rr_cycle_cleanU hw hI hRC he hS hg unreadOK_nil hrep with ⟨-, hne, -⟩ | hc
  · exact absurd rfl hne
  · exact hc

/-- What Theorem 1 says of a reported cycle: what `classify` names, or a G-single through one of
D1's unread steps. -/
def RRClean (h : History) (I : RInterp) (steps : List Step) : Prop :=
  ((∃ s ∈ steps, s.unread = true) ∧ (dsg h I).GSingle .none) ∨ Claim (dsg h I) steps

/-- The version graphs `graph` uses, without D13's fix: `version-graphs`'. -/
theorem vgsOf_no13 (h13 : opts.fixD13 = false) : vgsOf opts h = (versionGraphs opts h).1 := by
  simp [vgsOf, h13]

/-- **Theorem 1 for every cycle rw-register's check reports**, with or without D1's, D6's and
D13's fixes. For a register history as the service hands it to Elle, and the process or real-time
graph: every cycle case `analyze` reports, whether or not a search times out, shows in every clean
interpretation whose version orders agree with the version graphs `graph` uses (and, with D13's
fix, in which no read sees a write that never committed) what `classify` names it, or (only with
D1's fix, through one of its unread steps) a G-single. -/
theorem rr_analyze_clean (hw : WFR h) (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    (hI : I.Clean h) (hS : VGSound h I (vgsOf opts h)) (hRC : opts.fixD13 = true → ReadsCommitted h I)
    {m : Anomalies} (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m)
    {c : List Nat} {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : RRClean h I steps := by
  unfold analyze at ha
  simp only [bind, pure, ↓reduceIte] at ha
  rw [show (if opts.fixD13 = true then stepOverInfo h.toList (versionGraphs opts h).fst
    else (versionGraphs opts h).fst) = vgsOf opts h from rfl] at ha
  obtain ⟨an, han, ha⟩ := except_bind_ok ha
  obtain ⟨gwr, hg, rfl⟩ := graphWith_ok han
  obtain ⟨cyc, hcyc, ha⟩ := except_bind_ok ha
  have base : CyclesOK (fun _ steps => RRClean h I steps) cyc :=
    cyclesOK_mono (fun c steps hr => Or.inr (rr_cycle_clean hw hI hRC he hS hg hr)) (cyclesE_ok hO hcyc)
  split at ha
  · obtain ⟨m1, hm1, ha⟩ := except_bind_ok ha
    simp only [Except.pure, Except.ok.injEq] at hm1; subst hm1
    simp only [Except.pure, Except.ok.injEq] at ha
    have hall : CyclesOK (fun _ steps => RRClean h I steps) m := by
      rw [← ha]
      repeat' first
        | exact base
        | apply addCases_other
        | split
    exact hall k cs hk c steps hcs
  split at ha
  · obtain ⟨m1, hm1, ha⟩ := except_bind_ok ha
    simp only [Except.pure, Except.ok.injEq] at hm1; subst hm1
    simp only [Except.pure, Except.ok.injEq] at ha
    have hall : CyclesOK (fun _ steps => RRClean h I steps) m := by
      rw [← ha]
      repeat' first
        | exact base
        | apply addCases_other
        | split
    exact hall k cs hk c steps hcs
  obtain ⟨an2, han2, ha⟩ := except_bind_ok ha
  obtain ⟨gwr2, hg2, rfl⟩ := graphWith_unread_ok han2
  obtain ⟨m2, hm2, ha⟩ := except_bind_ok ha
  have h2 : CyclesOK (fun _ steps => RRClean h I steps) m2 := by
    refine cyclesOK_mono (fun c steps hr => ?_) (cyclesE_ok hO hm2)
    rcases rr_cycle_cleanU hw hI hRC he hS hg2 (unreadPairsRR_ok hw.idx) hr with ⟨h1, -, h3⟩ | hc
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr hc
  obtain ⟨m1, hm1, ha⟩ := except_bind_ok ha
  simp only [Except.pure, Except.ok.injEq] at hm1
  have h1ok : CyclesOK (fun _ steps => RRClean h I steps) m1 := by
    rw [← hm1]
    refine foldl_inv _ _ _ (CyclesOK fun _ steps => RRClean h I steps) base ?_
    intro ⟨t, cse⟩ hmem acc hacc
    dsimp only
    split
    · exact hacc
    · refine addCases_ok hacc t ?_
      intro c steps hc
      simp only [List.mem_singleton] at hc
      subst hc
      obtain ⟨⟨k, cs⟩, hk, hmem⟩ := List.mem_flatMap.mp hmem
      obtain ⟨cse', hcse, he'⟩ := List.mem_filterMap.mp hmem
      cases cse' with
      | cycle c' steps' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at he'
        obtain ⟨-, he'⟩ := he'
        cases he'
        exact h2 k cs hk c steps hcse
      | exists_ _ _ => simp at he'
      | other _ => simp at he'
      | flag => simp at he'
  simp only [Except.pure, Except.ok.injEq] at ha
  have hall : CyclesOK (fun _ steps => RRClean h I steps) m := by
    rw [← ha]
    repeat' first
      | exact h1ok
      | apply addCases_other
      | split
  exact hall k cs hk c steps hcs

/-- **Theorem 1 for every cycle rw-register's check reports**, without D13's fix, from sound
version-graph sources: what `classify` names it, or a G-single through one of D1's unread steps. -/
theorem rr_analyze_cycle_clean (hw : WFR h) (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    (h13 : opts.fixD13 = false) (hI : I.Clean h) (hsrc : ∀ src ∈ sources opts h, VGSound h I src.2)
    {m : Anomalies} (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m)
    {c : List Nat} {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : RRClean h I steps :=
  rr_analyze_clean hw he hO hI (by rw [vgsOf_no13 h13]; exact vgSound_of_sources hsrc)
    (fun e => by rw [h13] at e; cases e) ha hk hcs

/-- **Theorem 1 for every cycle rw-register's check reports**, with or without D13's fix, from
version-graph sources sound for D13's fix (`VGSound13`). -/
theorem rr_analyze_cycle_clean13 (hw : WFR h) (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    (hI : I.Clean h) (hsrc : ∀ src ∈ sources opts h, VGSound13 h I src.2)
    (hRC : opts.fixD13 = true → ReadsCommitted h I)
    {m : Anomalies} (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m)
    {c : List Nat} {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : RRClean h I steps :=
  rr_analyze_clean hw he hO hI (vgsOf_sound hw hI hsrc).sound hRC ha hk hcs

/-- **Theorem 1 for every cycle rw-register's check reports**, without D1's fix: what `classify`
names it, in every clean interpretation whose version orders agree with the version graphs `graph`
uses (with D13's fix, one in which no read sees a write that never committed). -/
theorem rr_analyze_claim (hw : WFR h) (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    (h1 : opts.fixD1 = false) (hI : I.Clean h) (hS : VGSound h I (vgsOf opts h))
    (hRC : opts.fixD13 = true → ReadsCommitted h I) {m : Anomalies}
    (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat}
    {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : Claim (dsg h I) steps := by
  unfold analyze at ha
  simp only [bind, pure, h1, Bool.not_false, ↓reduceIte] at ha
  obtain ⟨an, han, ha⟩ := except_bind_ok ha
  obtain ⟨gwr, hg, rfl⟩ := graphWith_ok han
  obtain ⟨cyc, hcyc, ha⟩ := except_bind_ok ha
  have hok := cyclesE_ok hO hcyc
  have hall : CyclesOK (fun _ steps => Claim (dsg h I) steps) m := by
    simp only [Except.pure] at ha
    obtain ⟨m', hm', ha⟩ := except_bind_ok ha
    cases hm'
    simp only [Except.ok.injEq] at ha
    have base : CyclesOK (fun _ steps => Claim (dsg h I) steps) cyc :=
      cyclesOK_mono (fun c steps hr => rr_cycle_clean hw hI hRC he hS hg hr) hok
    rw [← ha]
    repeat' first
      | exact base
      | apply addCases_other
      | split
  exact hall k cs hk c steps hcs

/-- **Theorem 1 for rw-register, the sources covered**, with or without D13's fix (the deployed
service's). With the version graphs from the initial state and, where the database keeps writes
after reads, `:wfr-keys?`, and with D13's fix where no read sees a write that never committed:
every cycle case the check reports, with or without D1's and D6's fixes, shows what `classify` names
it in every clean interpretation, or a G-single through one of D1's unread steps. -/
theorem rr_analyze_cycle_clean_wfr (hw : WFR h) (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    (hord : opts.txnOrder = none) (hseq : opts.sequentialKeys = false) (hlin : opts.linearizableKeys = false)
    (hI : I.Clean h) (hwfr : opts.wfrKeys = true → WfrKeys h I) (hRC : opts.fixD13 = true → ReadsCommitted h I)
    {m : Anomalies} (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m)
    {c : List Nat} {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : RRClean h I steps :=
  rr_analyze_cycle_clean13 hw he hO hI (sources_sound13 hw hI hord hseq hlin hwfr) hRC ha hk hcs

end Elle.R5.RR
