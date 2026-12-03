import Elle.R5.Search
import Elle.R5.Fallback
import Elle.R4.LACycle

/-!
# Round 5: every cycle Elle reports is a cycle of its graph, so Theorem 1 covers it

Round 4's `la_cycle_clean` holds for any closed walk of the analysis's edges that its explainers
explain. Here, every `Case.cycle` that `cycles` (txn.clj:928) reports, whether or not a search times out,
is one:

- `cycleInSccOfType_ok`: a cycle `cycle-in-scc-of-type` returns is a closed walk of the SCC's
  subgraph, and explains to the steps reported with it.
- `sccSearches_ok`, `cycleCasesInSccE_ok`, `cyclesE_ok`: those are the only cycle cases
  `cycle-cases-in-scc` and `cycles` report; an SCC's subgraph has only edges of the graph.
- `reported_cycle_clean`: so, for list-append, every cycle Elle reports shows, in every clean
  interpretation, the phenomenon `classify`'s branch claims, or a G-single through an unread step.
-/

namespace Elle.R5

open Elle Elle.R4 Elle.R4.LA

/-- What each reported cycle case satisfies. -/
def CyclesOK (P : List Nat → List Step → Prop) (m : Anomalies) : Prop :=
  ∀ k cs, (k, cs) ∈ m → ∀ c steps, Case.cycle c steps ∈ cs → P c steps

theorem amGet_mem {m : Anomalies} {k : String} {v : List Case} (h : amGet m k = some v) : (k, v) ∈ m :=
  lookup_mem h

theorem amPut_ok {P : List Nat → List Step → Prop} {m : Anomalies} (hm : CyclesOK P m) (k : String)
    {v : List Case} (hv : ∀ c steps, Case.cycle c steps ∈ v → P c steps) : CyclesOK P (amPut m k v) := by
  unfold amPut
  split
  · intro k' cs' hk c steps hc
    obtain ⟨⟨k0, v0⟩, hm0, he⟩ := List.mem_map.mp hk
    by_cases hkk : (k0 == k) = true
    · simp only [hkk, ↓reduceIte, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; exact hv c steps hc
    · simp only [hkk, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; exact hm _ _ hm0 c steps hc
  · intro k' cs' hk c steps hc
    rcases List.mem_append.mp hk with hk | hk
    · exact hm k' cs' hk c steps hc
    · simp only [List.mem_singleton, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact hv c steps hc

theorem addCases_ok {P : List Nat → List Step → Prop} {m : Anomalies} (hm : CyclesOK P m) (k : String)
    {cs : List Case} (hcs : ∀ c steps, Case.cycle c steps ∈ cs → P c steps) : CyclesOK P (addCases m k cs) := by
  unfold addCases
  split
  · exact hm
  · unfold amUpdate amPut
    have hold : ∀ c steps, Case.cycle c steps ∈ (amGet m k).getD [] → P c steps := by
      intro c steps h
      cases hg : amGet m k with
      | none => rw [hg] at h; cases h
      | some v => rw [hg] at h; exact hm k v (amGet_mem hg) c steps h
    have hnew : ∀ c steps, Case.cycle c steps ∈ (amGet m k).getD [] ++ cs → P c steps := by
      intro c steps h
      rcases List.mem_append.mp h with h | h
      · exact hold c steps h
      · exact hcs c steps h
    split
    · intro k' cs' hk c steps hc
      obtain ⟨⟨k0, v0⟩, hm0, he⟩ := List.mem_map.mp hk
      by_cases hkk : (k0 == k) = true
      · simp only [hkk, ↓reduceIte, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact hnew c steps hc
      · simp only [hkk, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he; exact hm _ _ hm0 c steps hc
    · intro k' cs' hk c steps hc
      rcases List.mem_append.mp hk with hk | hk
      · exact hm k' cs' hk c steps hc
      · simp only [List.mem_singleton, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact hnew c steps hc

theorem foldl_addCases_ok {P : List Nat → List Step → Prop} :
    ∀ (l : List (String × Case)) (m : Anomalies), CyclesOK P m →
      (∀ t c steps, (t, Case.cycle c steps) ∈ l → P c steps) →
      CyclesOK P (l.foldl (fun m x => addCases m x.1 [x.2]) m) := by
  intro l
  induction l with
  | nil => intro m hm _; exact hm
  | cons x xs ih =>
    intro m hm hl
    rw [List.foldl_cons]
    apply ih _ _ (fun t c steps h => hl t c steps (List.mem_cons_of_mem _ h))
    apply addCases_ok hm
    intro c steps h
    simp only [List.mem_singleton] at h
    obtain ⟨t, x2⟩ := x
    simp only at h
    subst h
    exact hl t c steps List.mem_cons_self

/-! ## `cycle-in-scc-of-type` (txn.clj:758) -/

/-- What a reported cycle of the SCC subgraph `g` satisfies, for the analysis `a`. -/
def Reported (g : Graph) (a : Analysis) (c : List Nat) (steps : List Step) : Prop :=
  ClosedWalk g c ∧ explainCycle a c = some steps

theorem cycleInSccOfType_ok {g : Graph} {o : Order} (hO : OrderOK o) {a : Analysis} {p : String × Spec}
    {d20 : Bool} {c : List Nat} {steps : List Step} {t : String}
    (h : cycleInSccOfType g o a p d20 = .ok (some (c, steps, t))) : Reported g a c steps := by
  unfold cycleInSccOfType at h
  simp only at h
  split at h
  · cases h
  · next c' hc =>
    split at h
    · cases h
    · next steps' hs =>
      split at h
      · cases h
      · split at h
        · split at h
          · cases h; exact ⟨closedWalk_project (bfsSearch_closedWalk hO hc), hs⟩
          · cases h
        · cases h; exact ⟨closedWalk_project (bfsSearch_closedWalk hO hc), hs⟩

/-! ## `cycle-cases-in-scc` (txn.clj:839), with no timeout -/

/-- Searches each made by `cycle-in-scc-of-type` with some spec. -/
def SearchesOK (g : Graph) (o : Order) (a : Analysis) (d20 : Bool)
    (l : List (String × Except String (Option (List Nat × List Step × String)))) : Prop :=
  ∀ x ∈ l, ∃ p, x = (p.1, cycleInSccOfType g o a p d20)

/-- Every search `sccSearches` lists is `cycle-in-scc-of-type` of some spec. -/
theorem sccSearches_ok (g : Graph) (o : Order) (a : Analysis) (d20 : Bool) :
    SearchesOK g o a d20 (sccSearches g o a d20) := by
  intro x hx
  unfold sccSearches at hx
  simp only [Id.run, bind, pure] at hx
  generalize hS : forIn (m := Id) (cycleSpecsFx d20) _ _ = S at hx
  have key : (∀ r, S.1 = some r → SearchesOK g o a d20 r) ∧ SearchesOK g o a d20 S.2.2 := by
    rw [← hS]
    apply forIn_id_inv (fun st : Option (List (String × Except String (Option (List Nat × List Step × String)))) ×
        List String × List (String × Except String (Option (List Nat × List Step × String))) =>
        (∀ r, st.1 = some r → SearchesOK g o a d20 r) ∧ SearchesOK g o a d20 st.2.2)
    · intro sp st hst st' hf
      have hnew : SearchesOK g o a d20 (st.2.2 ++ [(sp.1, cycleInSccOfType g o a sp d20)]) := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hst.2 y hy
        · simp at hy; exact ⟨sp, hy⟩
      split at hf
      · rcases hf with hf | hf <;> cases hf; exact ⟨fun r hr => (by cases hr), hst.2⟩
      · split at hf <;> rcases hf with hf | hf <;> cases hf
        · exact ⟨fun r hr => (by cases hr), hnew⟩
        · exact ⟨fun r hr => (by cases hr), hnew⟩
        · exact ⟨fun r hr => (by cases hr; exact hnew), hnew⟩
    · exact ⟨fun r hr => (by cases hr), fun y hy => (by cases hy)⟩
  split at hx
  · next r hr => exact key.1 r hr x hx
  · exact key.2 x hx

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : x.bind f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem forIn_except_inv {α σ ε : Type} (l : List α) (P : σ → Prop) (f : α → σ → Except ε (ForInStep σ))
    (hf : ∀ a ∈ l, ∀ b, P b → ∀ b', (f a b = .ok (.yield b') ∨ f a b = .ok (.done b')) → P b') :
    ∀ (s s' : σ), P s → forIn l s f = .ok s' → P s' := by
  induction l with
  | nil => intro s s' h e; simp [pure, Except.pure] at e; subst e; exact h
  | cons x xs ih =>
    intro s s' h e
    rw [List.forIn_cons] at e
    cases hfx : f x s with
    | error err => rw [hfx] at e; cases e
    | ok st =>
      rw [hfx] at e
      cases st with
      | done b => simp [bind, Except.bind, pure, Except.pure] at e; subst e
                  exact hf x List.mem_cons_self s h b (Or.inr hfx)
      | yield b =>
        exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b s'
          (hf x List.mem_cons_self s h b (Or.inl hfx)) e

theorem cycleCasesInSccE_ok {g : Graph} {o : Order} (hO : OrderOK o) {a : Analysis} {d20 : Bool}
    {m : Anomalies} (h : cycleCasesInSccE g o a none d20 = .ok m) : CyclesOK (Reported g a) m := by
  unfold cycleCasesInSccE at h
  simp only [bind, pure] at h
  let Found : List (String × Case) → Prop := fun l =>
    ∀ t c steps, (t, Case.cycle c steps) ∈ l → Reported g a c steps
  obtain ⟨s, hF, hm⟩ := except_bind_ok h
  simp only [Except.pure, Except.ok.injEq] at hm
  subst hm
  have hs : Found s := by
    refine forIn_except_inv _ Found _ ?_ [] s (fun t c steps h => by cases h) hF
    intro x hx b hb b' hf
    obtain ⟨p, rfl⟩ := sccSearches_ok g o a d20 x hx
    simp only at hf
    split at hf
    · rcases hf with hf | hf <;> simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at hf
    · next c steps t hc =>
      rcases hf with hf | hf <;> simp only [Except.pure, Except.ok.injEq, reduceCtorEq, ForInStep.yield.injEq] at hf
      subst hf
      intro t' c' steps' hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hb t' c' steps' hm
      · simp only [List.mem_singleton, Prod.mk.injEq, Case.cycle.injEq] at hm
        obtain ⟨-, rfl, rfl⟩ := hm
        exact cycleInSccOfType_ok hO hc
    · rcases hf with hf | hf <;> simp only [Except.pure, Except.ok.injEq, reduceCtorEq, ForInStep.yield.injEq] at hf
      subst hf; exact hb
  refine foldl_addCases_ok (P := Reported g a) _ [] (fun k cs h => by cases h) ?_
  intro t c steps hm
  rcases List.mem_append.mp hm with hm | hm
  · simp at hm
  · exact hs t c steps hm

/-! ## `cycle-cases-in-scc` with a timeout -/

theorem cutState_found {searches : List (String × Except String (Option (List Nat × List Step × String)))}
    {c : Nat} {x : List Nat × List Step × String} (h : x ∈ (cutState searches c).2) :
    ∃ nm, (nm, Except.ok (some x)) ∈ searches := by
  unfold cutState at h
  simp only at h
  obtain ⟨⟨nm, r⟩, hm, hx⟩ := List.mem_filterMap.mp h
  have hm' : (nm, r) ∈ searches := by
    split at hm
    · exact List.mem_of_mem_take hm
    · exact List.mem_of_mem_take (List.mem_of_mem_take hm)
  cases r with
  | error e => simp at hx
  | ok v =>
    cases v with
    | none => simp at hx
    | some x' => simp only [Option.some.injEq] at hx; subst hx; exact ⟨nm, hm'⟩

theorem classify_nil (d20 : Bool) : classify [] d20 = none := by cases d20 <;> rfl

theorem explainCycle_nil (a : Analysis) : explainCycle a [] = some [] := rfl

/-- **With a timeout too**: `cycle-cases-in-scc` reports the fallback cycle (a cycle of the SCC's
subgraph, `fallbackCycle_walk`) and the cycles its searches found before the cut. -/
theorem cycleCasesInSccE_ok_any {g : Graph} {o : Order} (hO : OrderOK o) {a : Analysis} {cut : Option Nat}
    {d20 : Bool} {m : Anomalies} (h : cycleCasesInSccE g o a cut d20 = .ok m) : CyclesOK (Reported g a) m := by
  cases cut with
  | none => exact cycleCasesInSccE_ok hO h
  | some c =>
    unfold cycleCasesInSccE at h
    simp only [bind, pure] at h
    obtain ⟨u, -, h⟩ := except_bind_ok h
    split at h
    · next steps hsteps =>
      split at h
      · next ft hft =>
        simp only [Except.pure, Except.ok.injEq] at h
        subst h
        refine foldl_addCases_ok (P := Reported g a) _ [] (fun k cs h => by cases h) ?_
        intro t cy st hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hm
            rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩
            · cases hm
            · simp only [Case.cycle.injEq] at hm
              obtain ⟨rfl, rfl⟩ := hm
              refine ⟨?_, hsteps⟩
              rcases fallbackCycle_walk (g := g) hO with he | hw
              · rw [he, explainCycle_nil] at hsteps; cases hsteps; rw [classify_nil] at hft; cases hft
              · exact hw
          · simp at hm
        · obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq, Case.cycle.injEq] at he
          obtain ⟨-, rfl, rfl⟩ := he
          obtain ⟨nm, hnm⟩ := cutState_found hx
          obtain ⟨sp, hsp⟩ := sccSearches_ok g o a d20 _ hnm
          simp only [Prod.mk.injEq] at hsp
          exact cycleInSccOfType_ok hO hsp.2.symm
      · cases h
    · cases h

/-! ## `cycles` (txn.clj:928) -/

/-- **Every cycle `cycles` reports is a closed walk of the analysis's graph, explained to the steps
reported with it**, whether or not a search times out (`cuts`). The SCCs are whatever Tarjan's
algorithm returns, since the subgraph of any set of vertices has only edges of the graph. -/
theorem cyclesE_ok {a : Analysis} {o : Order} (hO : OrderOK o) {cuts : List (Nat × Nat)} {d20 : Bool}
    {m : Anomalies} (h : cyclesE a o cuts d20 = .ok m) : CyclesOK (Reported a.graph a) m := by
  unfold cyclesE at h
  simp only [bind, pure] at h
  have h0 : CyclesOK (Reported a.graph a) (List.map (fun x => (x.fst, [Case.flag])) a.anomalies) := by
    intro k cs hk c steps hc
    obtain ⟨_, _, he⟩ := List.mem_map.mp hk
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    simp at hc
  have hflag : ∀ c steps, Case.cycle c steps ∈ [Case.flag] → Reported a.graph a c steps := by
    intro c steps hc; simp at hc
  split at h
  all_goals
    obtain ⟨s, hs, hm⟩ := except_bind_ok h
    simp only [Except.pure, Except.ok.injEq] at hm
    subst hm
    refine forIn_except_inv _ (fun st : Anomalies × Nat => CyclesOK (Reported a.graph a) st.1) _ ?_ _ s ?_ hs
    · intro scc _ b hb b' hf
      rcases hf with hf | hf
      · obtain ⟨r, hr, hf⟩ := except_bind_ok hf
        obtain ⟨m', hm', hf⟩ := except_bind_ok hf
        simp only [Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hf
        subst hf
        have hrok := cycleCasesInSccE_ok_any hO hr
        refine forIn_except_inv _ (CyclesOK (Reported a.graph a)) _ ?_ b.1 m' hb hm'
        intro x hx mm hmm mm' hf'
        rcases hf' with hf' | hf' <;> simp only [Except.pure, Except.ok.injEq, reduceCtorEq, ForInStep.yield.injEq] at hf'
        subst hf'
        apply addCases_ok hmm
        intro c steps hc
        obtain ⟨hw, hx'⟩ := hrok x.1 x.2 hx c steps hc
        exact ⟨closedWalk_select hw, hx'⟩
      · obtain ⟨r, hr, hf⟩ := except_bind_ok hf
        obtain ⟨m', hm', hf⟩ := except_bind_ok hf
        simp [Except.pure] at hf
    · first | exact amPut_ok h0 _ hflag | exact h0

open Elle.ListAppend in
/-- **Theorem 1 for every cycle Elle reports, list-append.** For a well-formed history, models that
prohibit G1a, the main search's graph or D1's second one, and the process or real-time graph:
every cycle case `cycles` reports, whether or not a search times out, shows in every clean interpretation
what `classify`'s branch claims for its steps, or a G-single through one of D1's unread steps.
Round 4's `la_cycle_clean` took the reported cycle to be a closed walk of the analysis's edges;
`cyclesE_ok` proves it is. -/
theorem reported_cycle_clean {h : History} {flip : Bool} {fx : Fx} {p : Pre} {I : Interp}
    {o : Order} (hO : OrderOK o)
    (hwf : WF h) (hp : preprocess h flip fx = .ok p) (hu : unInfoOf fx = false)
    (hI : I.Clean h) {un : List (Nat × Nat × Nat)} (hun : un = [] ∨ un = unreadPairs p)
    {extra : Extra} (he : ExtraOK extra) {cuts : List (Nat × Nat)} {d20 : Bool} {m : Anomalies}
    (hc : cyclesE (combine ([graph p un] ++ extraAnalysesOf extra h)) o cuts d20 = .ok m)
    {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat} {steps : List Step}
    (hcs : Case.cycle c steps ∈ cs) :
    ((∃ s ∈ steps, s.unread = true) ∧ (Interp.dsg h I).GSingle .none) ∨ Claim (Interp.dsg h I) steps := by
  obtain ⟨⟨hlen, hclosed, hpairs⟩, hexp⟩ := cyclesE_ok hO hc k cs hk c steps hcs
  have hne : c ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  have hsteps : steps ≠ [] := by
    intro e
    have := (explainCycle_spec hexp hne).1
    rw [e] at this; simp at this; omega
  exact la_cycle_clean hwf hp hu hI hun he hsteps hclosed hpairs hexp

end Elle.R5
