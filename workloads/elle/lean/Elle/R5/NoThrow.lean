import Elle.R5.Reported
import Elle.R4.Orders

/-!
# Round 5: list-append's cycle analysis throws no exception

`cycle-in-scc-of-type` (txn.clj:758) throws when a pair of the cycle it found has no explanation
("Explainer was unable to explain the relationship", core.clj:445) or when `cycle-explainer`
cannot classify the steps ("Don't know how to classify", txn.clj:526). Neither happens for
list-append's analyses, with the process or real-time graph:

- `pairIndex_symm`: `pair-index` pairs an invocation and a completion both ways, one of each.
- `processGraph_edge`, `realtimeGraph_edge`: those graphs' edges go forward in the history, and
  their own explainers explain each.
- `combined_explained`: every edge of the combined analysis has an explanation.
- `combined_forward`: a step the list-append explainers did not explain goes forward.
- `classify_some`: so a cycle's steps always classify: a cycle of forward steps only would
  return to where it started.
- `cyclesE_noThrow`: `cycles` returns, for every well-formed history, when no search times out.
-/

namespace Elle.R5

open Elle Elle.R4 Elle.R4.LA

variable {h : History}

/-! ## `pair-index` (history.clj:421) pairs both ways -/

/-- **`pair-index` is symmetric**: an invocation and its completion each map to the other, and
exactly one of the two is an invocation. -/
theorem pairIndex_symm (hwf : IdxOK h) {c j : Nat} (hl : (pairIndex h).lookup c = some j) :
    (pairIndex h).lookup j = some c ∧
      ∃ oc oj, h[c]? = some oc ∧ h[j]? = some oj ∧ (oc.type = .invoke ↔ oj.type ≠ .invoke) := by
  unfold pairIndex at hl ⊢
  simp only [Id.run, bind, pure] at hl ⊢
  let P : Nat → List (Nat × Nat) × List (Nat × Nat) → Prop := fun n s =>
    (∀ pr i, s.1.lookup pr = some i → i < n ∧ (∃ oi, h[i]? = some oi ∧ oi.type = .invoke ∧ oi.process = pr) ∧
      s.2.lookup i = none) ∧
    (∀ c j, s.2.lookup c = some j → c < n ∧ j < n ∧ s.2.lookup j = some c ∧
      ∃ oc oj, h[c]? = some oc ∧ h[j]? = some oj ∧ (oc.type = .invoke ↔ oj.type ≠ .invoke))
  refine (fun H => ⟨H.2.2.1, H.2.2.2⟩) ((forIn_array_idx_inv h ([], []) _ P
    ⟨fun pr i h => by simp at h, fun c j h => by simp at h⟩ ?_).2 c j hl)
  · intro n hn s ⟨hrun, hpairs⟩
    have hidx : h[n].index = n := hwf n hn
    have hhn : h[n]? = some h[n] := Array.getElem?_eq_getElem hn
    split
    · rename_i hinv
      refine ⟨_, rfl, ?_, ?_⟩
      · intro pr i hi
        rw [hidx] at hi
        by_cases hpr : pr = h[n].process
        · subst hpr
          rw [lookup_cons_self] at hi; cases hi
          refine ⟨by omega, ⟨h[n], hhn, by simpa [Op.isInvoke] using hinv, rfl⟩, ?_⟩
          cases hn' : s.2.lookup n with
          | none => rfl
          | some j => exact absurd (hpairs n j hn').1 (by omega)
        · rw [lookup_cons_ne hpr, lookup_filter_ne hpr] at hi
          obtain ⟨h1, h2, h3⟩ := hrun pr i hi
          exact ⟨by omega, h2, h3⟩
      · intro c j hcj
        obtain ⟨g1, g2, g3, g4⟩ := hpairs c j hcj
        exact ⟨by omega, by omega, g3, g4⟩
    · rename_i hinv
      have hnot : h[n].type ≠ .invoke := by simpa [Op.isInvoke] using hinv
      split
      · rename_i i hi
        obtain ⟨h1, ⟨oi, hoi, hti, hpi⟩, h3⟩ := hrun _ i hi
        have hin : i ≠ n := by omega
        refine ⟨_, rfl, ?_, ?_⟩
        · intro pr i' hi'
          by_cases hpr : pr = h[n].process
          · subst hpr; rw [lookup_filter_eq] at hi'; cases hi'
          · rw [lookup_filter_ne hpr] at hi'
            obtain ⟨g1, ⟨oi', hoi', hti', hpi'⟩, g3⟩ := hrun pr i' hi'
            have hii : i' ≠ i := by
              intro e; subst e; rw [hoi] at hoi'; cases hoi'; exact hpr (hpi'.symm.trans hpi)
            refine ⟨by omega, ⟨oi', hoi', hti', hpi'⟩, ?_⟩
            rw [hidx, lookup_cons_ne hii, lookup_cons_ne (by omega)]; exact g3
        · intro c j hcj
          rw [hidx] at hcj ⊢
          by_cases hci : c = i
          · subst hci; rw [lookup_cons_self] at hcj; cases hcj
            refine ⟨by omega, by omega, ?_, oi, h[n], hoi, hhn, ?_⟩
            · rw [lookup_cons_ne (Ne.symm hin), lookup_cons_self]
            · simp [hti, hnot]
          · rw [lookup_cons_ne hci] at hcj
            by_cases hcn : c = n
            · subst hcn; rw [lookup_cons_self] at hcj; cases hcj
              refine ⟨by omega, by omega, lookup_cons_self _ _ _, h[c], oi, hhn, hoi, ?_⟩
              simp [hti, hnot]
            · rw [lookup_cons_ne hcn] at hcj
              obtain ⟨g1, g2, g3, g4⟩ := hpairs c j hcj
              have hji : j ≠ i := by intro e; subst e; rw [h3] at g3; cases g3
              refine ⟨by omega, by omega, ?_, g4⟩
              rw [lookup_cons_ne hji, lookup_cons_ne (by omega)]; exact g3
      · refine ⟨_, rfl, ?_, ?_⟩
        · intro pr i' hi'
          obtain ⟨g1, g2, g3⟩ := hrun pr i' hi'
          exact ⟨by omega, g2, g3⟩
        · intro c j hcj
          obtain ⟨g1, g2, g3, g4⟩ := hpairs c j hcj
          exact ⟨by omega, by omega, g3, g4⟩

/-- The completion `pair-index` gives an invocation: its invocation is that op, it comes after it,
and it is not an invocation. -/
theorem completion_pair (hwf : IdxOK h) {o c : Op} (ho : h[o.index]? = some o) (hinv : o.type = .invoke)
    (hc : completion h (pairIndex h) o = some c) :
    invocation h (pairIndex h) c = some o ∧ o.index < c.index ∧ h[c.index]? = some c ∧ c.type ≠ .invoke := by
  unfold completion at hc
  cases hl : (pairIndex h).lookup o.index with
  | none => rw [hl] at hc; cases hc
  | some ci =>
    rw [hl] at hc
    simp only [Option.bind_some] at hc
    have hci : c.index = ci := op_index_ix hwf hc
    obtain ⟨hback, oc, oj, hoc, hoj, hiff⟩ := pairIndex_symm hwf hl
    rw [ho] at hoc; cases hoc
    rw [hc] at hoj; cases hoj
    have hcn : c.type ≠ .invoke := hiff.mp hinv
    refine ⟨?_, ?_, hci ▸ hc, hcn⟩
    · unfold invocation; rw [hci, hback]; simpa using ho
    · rcases pairIndex_ok_ix hwf hback with ⟨oc', hoc', hti⟩ | ⟨hlt, -⟩
      · rw [hc] at hoc'; cases hoc'; exact absurd hti hcn
      · rw [hci]; have := op_index_ix hwf ho; omega

/-! ## The process and real-time graphs (core.clj:286, 371) -/

/-- `process-graph`'s edges go forward, between ops of one process. -/
theorem processGraph_edge (hwf : IdxOK h) (intoInfo : Bool) {x y : Nat}
    (hxy : (processGraph h intoInfo).graph.HasPair x y) :
    x < y ∧ ∃ ox oy, h[x]? = some ox ∧ h[y]? = some oy ∧ ox.process = oy.process := by
  unfold processGraph at hxy
  simp only [Id.run, bind, pure] at hxy
  let P : Nat → Graph × List (Nat × Nat) → Prop := fun n s =>
    (∀ x y, s.1.HasPair x y → x < y ∧ y < n ∧ ∃ ox oy, h[x]? = some ox ∧ h[y]? = some oy ∧ ox.process = oy.process) ∧
    (∀ pr l, s.2.lookup pr = some l → l < n ∧ ∃ ol, h[l]? = some ol ∧ ol.process = pr)
  refine (fun H => ⟨H.1, H.2.2⟩) ((forIn_array_idx_inv h (({} : Graph), ([] : List (Nat × Nat))) _ P
    ⟨fun x y h => by obtain ⟨r, hr⟩ := h; simp at hr, fun pr l h => by simp at h⟩ ?_).1 x y hxy)
  · intro n hn s ⟨hg, hl⟩
    have hidx : h[n].index = n := hwf n hn
    have hhn : h[n]? = some h[n] := Array.getElem?_eq_getElem hn
    have hput : ∀ pr l, (amPut s.2 h[n].process h[n].index).lookup pr = some l →
        l < n + 1 ∧ ∃ ol, h[l]? = some ol ∧ ol.process = pr := by
      intro pr l hpl
      by_cases hpr : pr = h[n].process
      · subst hpr; rw [amPut_self] at hpl; cases hpl; exact ⟨by omega, h[n], by rw [hidx]; exact hhn, rfl⟩
      · rw [amPut_ne _ hpr] at hpl; obtain ⟨a, b⟩ := hl pr l hpl; exact ⟨by omega, b⟩
    have hold : ∀ pr l, s.2.lookup pr = some l → l < n + 1 ∧ ∃ ol, h[l]? = some ol ∧ ol.process = pr :=
      fun pr l hpl => by obtain ⟨a, b⟩ := hl pr l hpl; exact ⟨by omega, b⟩
    have hlink : ∀ (g : Graph) (l : Nat), (∀ x y, g.HasPair x y → x < y ∧ y < n + 1 ∧
        ∃ ox oy, h[x]? = some ox ∧ h[y]? = some oy ∧ ox.process = oy.process) →
        s.2.lookup h[n].process = some l →
        ∀ x y, (g.link l h[n].index Rels.PROCESS).HasPair x y → x < y ∧ y < n + 1 ∧
          ∃ ox oy, h[x]? = some ox ∧ h[y]? = some oy ∧ ox.process = oy.process := by
      intro g l hg' hll x y hxy
      rcases link_pair hxy with ⟨rfl, rfl⟩ | h2
      · obtain ⟨hlt, ol, hol, hpl⟩ := hl _ _ hll
        exact ⟨by omega, by omega, ol, h[n], hol, by rw [hidx]; exact hhn, hpl⟩
      · exact hg' x y h2
    have hg1 : ∀ x y, s.1.HasPair x y → x < y ∧ y < n + 1 ∧
        ∃ ox oy, h[x]? = some ox ∧ h[y]? = some oy ∧ ox.process = oy.process :=
      fun x y hp => by obtain ⟨a, b, c⟩ := hg x y hp; exact ⟨a, by omega, c⟩
    split
    · split
      · rename_i l hll
        split
        · split
          · rename_i l' hll'
            cases hll'
            exact ⟨_, rfl, hlink _ _ (hlink _ _ hg1 hll) hll, hput⟩
          · exact ⟨_, rfl, hlink _ _ hg1 hll, hput⟩
        · exact ⟨_, rfl, hlink _ _ hg1 hll, hold⟩
      · split
        · split
          · rename_i l hll; cases hll
          · exact ⟨_, rfl, hg1, hput⟩
        · exact ⟨_, rfl, hg1, hold⟩
    · split
      · split
        · rename_i l hll; exact ⟨_, rfl, hlink _ _ hg1 hll, hput⟩
        · exact ⟨_, rfl, hg1, hput⟩
      · exact ⟨_, rfl, hg1, hold⟩

theorem processGraph_explain (h : History) (intoInfo : Bool) (x y : Nat) :
    (processGraph h intoInfo).explain x y = match h[x]?, h[y]? with
      | some oa, some ob =>
        if oa.process == ob.process && oa.index < ob.index then some { type := "process" } else none
      | _, _ => none := rfl

theorem processGraph_explained (hwf : IdxOK h) (intoInfo : Bool) {x y : Nat}
    (hxy : (processGraph h intoInfo).graph.HasPair x y) : (processGraph h intoInfo).explain x y ≠ none := by
  obtain ⟨hlt, ox, oy, hox, hoy, hp⟩ := processGraph_edge hwf intoInfo hxy
  rw [processGraph_explain, hox, hoy]
  simp [hp, op_index_ix hwf hox, op_index_ix hwf hoy, hlt]

/-- `realtime-graph`'s edges go forward, and each holds what its explainer checks: the source
completed before the target's invocation. -/
theorem realtimeGraph_edge (hwf : IdxOK h) (noInfo : Bool) {x y : Nat}
    (hxy : (realtimeGraph h noInfo).graph.HasPair x y) :
    x < y ∧ ∃ ox oy oi, h[x]? = some ox ∧ h[y]? = some oy ∧ invocation h (pairIndex h) oy = some oi ∧
      ox.index < oi.index := by
  unfold realtimeGraph at hxy
  simp only [Id.run, bind, pure] at hxy
  let Q : Nat → Nat → Prop := fun x y => x < y ∧ ∃ ox oy oi, h[x]? = some ox ∧ h[y]? = some oy ∧
    invocation h (pairIndex h) oy = some oi ∧ ox.index < oi.index
  let P : Nat → List Nat × Graph → Prop := fun n s =>
    (∀ a ∈ s.1, a < n ∧ ∃ oa, h[a]? = some oa) ∧ (∀ x y, s.2.HasPair x y → Q x y)
  refine (forIn_array_idx_inv h (([] : List Nat), ({} : Graph)) _ P
    ⟨fun a ha => by simp at ha, fun x y h => by obtain ⟨r, hr⟩ := h; simp at hr⟩ ?_).2 x y hxy
  intro n hn s ⟨hb, hg⟩
  have hidx : h[n].index = n := hwf n hn
  have hhn : h[n]? = some h[n] := Array.getElem?_eq_getElem hn
  have hoat : h[h[n].index]? = some h[n] := by rw [hidx]; exact hhn
  have hb1 : ∀ a ∈ s.1, a < n + 1 ∧ ∃ oa, h[a]? = some oa :=
    fun a ha => by obtain ⟨p1, p2⟩ := hb a ha; exact ⟨by omega, p2⟩
  split
  · rename_i hinv
    split
    · rename_i c hc
      obtain ⟨hic, hlt, hcat, -⟩ := completion_pair hwf hoat hinv hc
      split
      · refine ⟨_, rfl, hb1, fun x y hxy => ?_⟩
        rcases foldl_link_pair s.1 s.2 id (fun _ => c.index) (fun _ => Rels.REALTIME) hxy with h1 | ⟨a, ha, rfl, rfl⟩
        · exact hg x y h1
        · obtain ⟨han, oa, hoa⟩ := hb a ha
          refine ⟨by simp only [id]; omega, oa, c, h[n], hoa, hcat, hic, ?_⟩
          rw [op_index_ix hwf hoa, hidx]; exact han
      · refine ⟨_, rfl, hb1, fun x y hxy => ?_⟩
        obtain ⟨r, hr⟩ := hxy
        have key : ∀ (l : List Nat) (g : Graph), (l.foldl (fun g a => (g.addVertex a).addVertex c.index) g).edges = g.edges := by
          intro l
          induction l with
          | nil => intro g; rfl
          | cons a as ih => intro g; simp only [List.foldl_cons]; rw [ih, addVertex_edges, addVertex_edges]
        exact hg x y ⟨r, (key s.1 s.2) ▸ hr⟩
    · exact ⟨_, rfl, hb1, hg⟩
  · refine ⟨_, rfl, fun a ha => ?_, hg⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hb1 a (List.mem_filter.mp ha).1
    · split at ha
      · simp at ha
      · simp only [List.mem_singleton] at ha; subst ha; exact ⟨by omega, h[n], hoat⟩
  · exact ⟨_, rfl, hb1, hg⟩

theorem realtimeGraph_explain (h : History) (noInfo : Bool) (x y : Nat) :
    (realtimeGraph h noInfo).explain x y = match h[x]?, h[y]? with
      | some oa, some ob =>
        match invocation h (pairIndex h) ob with
        | some b => if oa.index < b.index then some { type := "realtime" } else none
        | none => none
      | _, _ => none := rfl

theorem realtimeGraph_explained (hwf : IdxOK h) (noInfo : Bool) {x y : Nat}
    (hxy : (realtimeGraph h noInfo).graph.HasPair x y) : (realtimeGraph h noInfo).explain x y ≠ none := by
  obtain ⟨-, ox, oy, oi, hox, hoy, hi, hlt⟩ := realtimeGraph_edge hwf noInfo hxy
  rw [realtimeGraph_explain, hox, hoy]
  simp [hi, hlt]

/-- **The per-key real-time graph's edges go forward**, from an op that completed before the
target's invocation, as the real-time graph's do: its buffers hold earlier `:ok` ops, per key. -/
theorem realtimePerKeyGraph_edge (hwf : IdxOK h) (fixed : Bool) {x y : Nat}
    (hxy : (realtimePerKeyGraph h fixed).graph.HasPair x y) :
    x < y ∧ ∃ ox oy oi, h[x]? = some ox ∧ h[y]? = some oy ∧ invocation h (pairIndex h) oy = some oi ∧
      ox.index < oi.index := by
  unfold realtimePerKeyGraph at hxy
  simp only [Id.run, bind, pure] at hxy
  let Q : Nat → Nat → Prop := fun x y => x < y ∧ ∃ ox oy oi, h[x]? = some ox ∧ h[y]? = some oy ∧
    invocation h (pairIndex h) oy = some oi ∧ ox.index < oi.index
  let B : Nat → List (String × List Nat) → Prop := fun n pend =>
    ∀ k ops, (k, ops) ∈ pend → ∀ a ∈ ops, a < n ∧ ∃ oa, h[a]? = some oa
  let P : Nat → List (String × List Nat) × Graph → Prop := fun n s =>
    B n s.1 ∧ (∀ x y, s.2.HasPair x y → Q x y)
  refine (forIn_array_idx_inv h (([] : List (String × List Nat)), ({} : Graph)) _ P
    ⟨(fun k ops h => by cases h), (fun x y h => by obtain ⟨r, hr⟩ := h; simp at hr)⟩ ?_).2 x y hxy
  intro n hn s ⟨hb, hg⟩
  have hidx : h[n].index = n := hwf n hn
  have hhn : h[n]? = some h[n] := Array.getElem?_eq_getElem hn
  have hoat : h[h[n].index]? = some h[n] := by rw [hidx]; exact hhn
  have hb1 : B (n + 1) s.1 := fun k ops hk a ha => by obtain ⟨p1, p2⟩ := hb k ops hk a ha; exact ⟨by omega, p2⟩
  split
  · rename_i hinv
    split
    · rename_i c hc
      obtain ⟨hic, hlt, hcat, -⟩ := completion_pair hwf hoat hinv hc
      refine ⟨_, rfl, hb1, ?_⟩
      refine forIn_list_inv _ s.2 _ (fun g => ∀ x y, g.HasPair x y → Q x y) hg ?_
      intro k _ g hg' x y hxy
      simp only [Id.run, ForInStep.value] at hxy
      rcases foldl_link_pair _ g id (fun _ => c.index) (fun _ => Rels.REALTIME) hxy with h1 | ⟨a, ha, rfl, rfl⟩
      · exact hg' x y h1
      · obtain ⟨l, hl, hal⟩ := mem_lookup_getD ha
        obtain ⟨han, oa, hoa⟩ := hb k l hl a hal
        refine ⟨by simp only [id]; omega, oa, c, h[n], hoa, hcat, hic, ?_⟩
        rw [op_index_ix hwf hoa, hidx]; exact han
    · exact ⟨_, rfl, hb1, hg⟩
  · refine ⟨_, rfl, ?_, hg⟩
    refine forIn_list_inv _ s.1 _ (B (n + 1)) hb1 ?_
    intro k _ pend hp k' ops hm a ha
    simp only [Id.run, ForInStep.value] at hm
    rcases amUpdate_mem hm with hm | hm
    · exact hp k' ops hm a ha
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rcases List.mem_append.mp ha with ha | ha
      · simp only [List.mem_singleton] at ha; subst ha; rw [hidx]; exact ⟨by omega, h[n], hhn⟩
      · obtain ⟨l, hl, hal⟩ := mem_lookup_getD (List.mem_filter.mp ha).1
        exact hp k' l hl a hal
  · exact ⟨_, rfl, hb1, hg⟩

theorem realtimePerKeyGraph_explain (h : History) (fixed : Bool) (x y : Nat) :
    (realtimePerKeyGraph h fixed).explain x y = match h[x]?, h[y]? with
      | some oa, some ob =>
        match invocation h (pairIndex h) ob with
        | some b => if oa.index < b.index then some { type := "realtime" } else none
        | none => none
      | _, _ => none := rfl

theorem realtimePerKeyGraph_explained (hwf : IdxOK h) (fixed : Bool) {x y : Nat}
    (hxy : (realtimePerKeyGraph h fixed).graph.HasPair x y) : (realtimePerKeyGraph h fixed).explain x y ≠ none := by
  obtain ⟨-, ox, oy, oi, hox, hoy, hi, hlt⟩ := realtimePerKeyGraph_edge hwf fixed hxy
  rw [realtimePerKeyGraph_explain, hox, hoy]
  simp [hi, hlt]

/-! ## The combined list-append analysis -/

theorem findSome_ne_none {α β : Type} {l : List α} {f : α → Option β} {a : α} (ha : a ∈ l)
    (hf : f a ≠ none) : l.findSome? f ≠ none := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.findSome?_cons]
    split
    · simp
    · next hx =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd hx hf
      · exact ih ha

open Elle.ListAppend in
/-- **Every edge of the combined analysis has an explanation**: the list-append graph's by its own
explainers (round 4's `graph_explain_complete`), the process and real-time graphs' by theirs. -/
theorem combined_explained {flip : Bool} {fx : Fx} {p : Pre} (hwf : WF h) (hp : preprocess h flip fx = .ok p)
    {un : List (Nat × Nat × Nat)} {extra : Extra} (he : ExtraOK extra) {x y : Nat}
    (hxy : (combine ([graph p un] ++ extraAnalysesOf extra h)).graph.HasPair x y) :
    (combine ([graph p un] ++ extraAnalysesOf extra h)).explain x y ≠ none := by
  obtain ⟨an, han, hpair⟩ := combine_pair hxy
  rw [combine_explain]
  refine findSome_ne_none han ?_
  rcases List.mem_append.mp han with han | han
  · simp only [List.mem_singleton] at han; subst han; exact graph_explain_complete hwf hp hpair
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [extraAnalysesOf, List.mem_singleton,
      List.not_mem_nil] at han
    all_goals subst han
    · exact processGraph_explained hwf.index false hpair
    · exact processGraph_explained hwf.index true hpair
    · exact realtimeGraph_explained hwf.index false hpair
    · exact realtimeGraph_explained hwf.index true hpair
    · exact realtimePerKeyGraph_explained hwf.index false hpair
    · exact realtimePerKeyGraph_explained hwf.index true hpair

open Elle.ListAppend in
/-- **A step the list-append explainers did not explain goes forward**: its pair is an edge of the
process or real-time graph, whose edges go forward in the history. -/
theorem combined_forward {flip : Bool} {fx : Fx} {p : Pre} (hwf : WF h) (hp : preprocess h flip fx = .ok p)
    {un : List (Nat × Nat × Nat)} {extra : Extra} (he : ExtraOK extra) {x y : Nat}
    (hxy : (combine ([graph p un] ++ extraAnalysesOf extra h)).graph.HasPair x y) {s : Step}
    (hs : (combine ([graph p un] ++ extraAnalysesOf extra h)).explain x y = some s)
    (ht : s.type ≠ "ww" ∧ s.type ≠ "wr" ∧ s.type ≠ "rw") : x < y := by
  rw [combine_explain, List.findSome?_append] at hs
  simp only [List.findSome?_cons, List.findSome?_nil] at hs
  have hnone : (graph p un).explain x y = none := by
    cases hm : (graph p un).explain x y with
    | none => rfl
    | some s' =>
      rw [hm] at hs
      simp only [Option.some_or, Option.some.injEq] at hs
      subst hs
      rcases graph_explain_some hm with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 ht.1
      · exact absurd h1 ht.2.1
      · exact absurd h1 ht.2.2
      · exact absurd h1 ht.1
  obtain ⟨an, han, hpair⟩ := combine_pair hxy
  rcases List.mem_append.mp han with han | han
  · simp only [List.mem_singleton] at han; subst han
    exact absurd hnone (graph_explain_complete hwf hp hpair)
  · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [extraAnalysesOf, List.mem_singleton,
      List.not_mem_nil] at han
    all_goals subst han
    · exact (processGraph_edge hwf.index false hpair).1
    · exact (processGraph_edge hwf.index true hpair).1
    · exact (realtimeGraph_edge hwf.index false hpair).1
    · exact (realtimeGraph_edge hwf.index true hpair).1
    · exact (realtimePerKeyGraph_edge hwf.index false hpair).1
    · exact (realtimePerKeyGraph_edge hwf.index true hpair).1

/-! ## Classifying and explaining a cycle -/

/-- `cycle-explainer` gives up only on steps that are neither `ww`, `wr` nor `rw` (nor their
predicate forms). -/
theorem classify_none_types {steps : List Step} {d20 : Bool} (h : classify steps d20 = none) :
    ∀ s ∈ steps, s.type ≠ "ww" ∧ s.type ≠ "wr" ∧ s.type ≠ "rw" := by
  unfold classify at h
  simp only [Option.map_eq_none_iff] at h
  have hz : ∀ t, ((steps.filter (·.type == t)).length = 0) → ∀ s ∈ steps, s.type ≠ t := by
    intro t ht s hs he
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at ht
    exact ht s hs (by simp [he])
  intro s hs
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i h1 h2 h3 h4
          simp only [beq_iff_eq] at h1
          refine ⟨hz "ww" (by omega) s hs, hz "wr" (by omega) s hs, hz "rw" (by omega) s hs⟩

theorem lt_chain {f : Nat → Nat} : ∀ n, 1 ≤ n → (∀ i, i < n → f i < f (i + 1)) → f 0 < f n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hf
    by_cases hn : n = 0
    · subst hn; exact hf 0 (by omega)
    · have := ih (by omega) (fun i hi => hf i (by omega))
      have := hf n (by omega)
      omega

open Elle.ListAppend in
/-- **A cycle of the combined analysis always classifies**: if `cycle-explainer` gave up, every
step would go forward and the cycle would come back to where it started. -/
theorem classify_some {flip : Bool} {fx : Fx} {p : Pre} (hwf : WF h) (hp : preprocess h flip fx = .ok p)
    {un : List (Nat × Nat × Nat)} {extra : Extra} (he : ExtraOK extra) {c : List Nat}
    (hc : ClosedWalk (combine ([graph p un] ++ extraAnalysesOf extra h)).graph c) {steps : List Step}
    (hexp : explainCycle (combine ([graph p un] ++ extraAnalysesOf extra h)) c = some steps) (d20 : Bool) :
    classify steps d20 ≠ none := by
  intro hn
  obtain ⟨hlen, hclosed, hpairs⟩ := hc
  have hne : c ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  obtain ⟨hl, hst⟩ := explainCycle_spec hexp hne
  have htypes := classify_none_types hn
  have hfwd : ∀ i, i < steps.length → c.getD i 0 < c.getD (i + 1) 0 := by
    intro i hi
    exact combined_forward hwf hp he (hpairs i (by omega)) (hst i hi) (htypes _ (List.getElem_mem hi))
  have := lt_chain (f := fun i => c.getD i 0) steps.length (by omega) hfwd
  have hhd : c.getD 0 0 = c.getD steps.length 0 := by
    have h1 : c.getLast? = c[steps.length]? := by rw [List.getLast?_eq_getElem?, hl]; rfl
    have h2 : c.head? = c[0]? := by cases c <;> rfl
    rw [hclosed, h1] at h2
    simp only [List.getD_eq_getElem?_getD, ← h2]
  omega

theorem mapM_some_of {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, f a ≠ none) → ∃ r, l.mapM f = some r := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons x xs ih =>
    intro hall
    obtain ⟨r, hr⟩ := ih (fun a ha => hall a (List.mem_cons_of_mem _ ha))
    cases hx : f x with
    | none => exact absurd hx (hall x List.mem_cons_self)
    | some b => exact ⟨b :: r, by rw [List.mapM_cons, hx, hr]; rfl⟩

/-- A walk whose every pair has an explanation explains. -/
theorem explainCycle_some {a : Analysis} {c : List Nat}
    (hall : ∀ i, i + 1 < c.length → a.explain (c.getD i 0) (c.getD (i + 1) 0) ≠ none) :
    ∃ steps, explainCycle a c = some steps := by
  unfold explainCycle
  apply mapM_some_of
  intro pr hpr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpr
  simp only [List.length_zip, List.length_drop] at hi
  rw [List.getElem_zip]
  have := hall i (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem_drop, show i < c.length by omega,
    show i + 1 < c.length by omega, Nat.add_comm] using this

/-! ## No exception from the cycle analysis -/

open Elle.ListAppend in
/-- **`cycle-in-scc-of-type` does not throw**, in any subgraph of the combined analysis: the cycle
the search returns is a closed walk of the subgraph, every pair of it has an explanation, and its
steps classify. -/
theorem cycleInSccOfType_noThrow {flip : Bool} {fx : Fx} {p : Pre} (hwf : WF h)
    (hp : preprocess h flip fx = .ok p) {un : List (Nat × Nat × Nat)} {extra : Extra} (he : ExtraOK extra)
    {o : Order} (hO : OrderOK o) {g : Graph}
    (hsub : ∀ x y, g.HasPair x y → (combine ([graph p un] ++ extraAnalysesOf extra h)).graph.HasPair x y)
    (sp : String × Spec) (d20 : Bool) :
    ∃ r, cycleInSccOfType g o (combine ([graph p un] ++ extraAnalysesOf extra h)) sp d20 = .ok r := by
  unfold cycleInSccOfType
  simp only
  split
  · exact ⟨_, rfl⟩
  · next c hc =>
    have hw := closedWalk_project (bfsSearch_closedWalk hO hc)
    have hwA : ClosedWalk (combine ([graph p un] ++ extraAnalysesOf extra h)).graph c :=
      ⟨hw.1, hw.2.1, fun i hi => hsub _ _ (hw.2.2 i hi)⟩
    obtain ⟨steps, hsteps⟩ := explainCycle_some (fun i hi => combined_explained hwf hp he (hwA.2.2 i hi))
    rw [hsteps]
    simp only
    cases hcl : classify steps d20 with
    | none => exact absurd hcl (classify_some hwf hp he hwA hsteps d20)
    | some t =>
      simp only
      split <;> exact ⟨_, rfl⟩

theorem forIn_except_ok {α σ ε : Type} (l : List α) (f : α → σ → Except ε (ForInStep σ))
    (hf : ∀ a ∈ l, ∀ b, ∃ st, f a b = .ok st) : ∀ (s : σ), ∃ s', forIn l s f = .ok s' := by
  induction l with
  | nil => intro s; exact ⟨s, rfl⟩
  | cons x xs ih =>
    intro s
    rw [List.forIn_cons]
    obtain ⟨st, hst⟩ := hf x List.mem_cons_self s
    rw [hst]
    cases st with
    | done b => exact ⟨b, rfl⟩
    | yield b => exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b

theorem except_bind_exists {ε α β : Type} {x : Except ε α} {f : α → Except ε β} (hx : ∃ a, x = .ok a)
    (hf : ∀ a, ∃ b, f a = .ok b) : ∃ b, x.bind f = .ok b := by
  obtain ⟨a, rfl⟩ := hx
  exact hf a

/-- `cycle-cases-in-scc` returns, with no timeout, when none of its searches throws. -/
theorem cycleCasesInSccE_noThrow {g : Graph} {o : Order} {a : Analysis} {d20 : Bool}
    (hs : ∀ sp, ∃ r, cycleInSccOfType g o a sp d20 = .ok r) : ∃ m, cycleCasesInSccE g o a none d20 = .ok m := by
  unfold cycleCasesInSccE
  simp only [bind, pure]
  apply except_bind_exists
  · apply forIn_except_ok
    intro x hx b
    obtain ⟨sp, rfl⟩ := sccSearches_ok g o a d20 x hx
    obtain ⟨r, hr⟩ := hs sp
    simp only [hr]
    split
    · rename_i e he; cases he
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · intro s; exact ⟨_, rfl⟩

/-- `cycles` returns, with no timeout, when no SCC's cases throw. -/
theorem cyclesE_noThrow {a : Analysis} {o : Order} {d20 : Bool}
    (hs : ∀ scc, ∃ m, cycleCasesInSccE (a.graph.select scc) o a none d20 = .ok m) :
    ∃ m, cyclesE a o [] d20 = .ok m := by
  unfold cyclesE
  simp only [bind, pure, List.lookup]
  split
  all_goals
    apply except_bind_exists
    · apply forIn_except_ok
      intro scc _ b
      obtain ⟨m, hm⟩ := hs scc
      rw [hm]
      apply except_bind_exists
      · exact ⟨m, rfl⟩
      · intro r
        apply except_bind_exists
        · apply forIn_except_ok
          intro _ _ _
          exact ⟨_, rfl⟩
        · intro _; exact ⟨_, rfl⟩
    · intro _; exact ⟨_, rfl⟩

open Elle.ListAppend in
/-- **List-append's cycle analysis throws no exception**: for a well-formed history and the
service's analyses, `cycles` returns when no search times out. With `reported_cycle_clean`, every
cycle it returns holds in every clean interpretation. -/
theorem la_cycles_noThrow {flip : Bool} {fx : Fx} {p : Pre} (hwf : WF h)
    (hp : preprocess h flip fx = .ok p) {un : List (Nat × Nat × Nat)} {extra : Extra} (he : ExtraOK extra)
    {o : Order} (hO : OrderOK o) (d20 : Bool) :
    ∃ m, cyclesE (combine ([graph p un] ++ extraAnalysesOf extra h)) o [] d20 = .ok m := by
  apply cyclesE_noThrow
  intro scc
  apply cycleCasesInSccE_noThrow
  intro sp
  exact cycleInSccOfType_noThrow hwf hp he hO (fun x y hxy => (select_pair hxy).1) sp d20

end Elle.R5
