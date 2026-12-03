import Elle.R5.NoThrow

/-!
# Round 5: Theorem 1 for every cycle list-append's check reports

`analyze` is `elle.list-append/check` up to `result-map`. Its cycle cases come from `cycles` on
the main analysis and, with D1's fix, from `unread-cycles` on the analysis with the unread pairs;
every other case it adds names ops, not cycles. So, with round 4's `la_cycle_clean`:

- `analyze_cycles_ok`: every cycle case `analyze` reports, whether or not a search times out
  (a timed-out SCC reports its fallback cycle), is a closed walk of one of those two analyses,
  explained to the steps reported with it.
- `analyze_cycle_clean`: so it shows, in every clean interpretation, the phenomenon
  `classify`'s branch claims for its steps, or a G-single through one of D1's unread steps.
-/

namespace Elle.R5

open Elle Elle.R4 Elle.R4.LA Elle.ListAppend

theorem cyclesOK_mono {P Q : List Nat → List Step → Prop} (hpq : ∀ c steps, P c steps → Q c steps)
    {m : Anomalies} (hm : CyclesOK P m) : CyclesOK Q m :=
  fun k cs hk c steps hc => hpq c steps (hm k cs hk c steps hc)

theorem cyclesOK_nil (P : List Nat → List Step → Prop) : CyclesOK P [] := fun _ _ h => by cases h

/-- Adding cases that name ops keeps what the cycle cases satisfy. -/
theorem addCases_other {P : List Nat → List Step → Prop} {m : Anomalies} (hm : CyclesOK P m) (k : String)
    {α : Type} (l : List α) (f : α → List Nat) : CyclesOK P (addCases m k (l.map fun x => Case.other (f x))) :=
  addCases_ok hm k (fun c steps hc => by simp at hc)

/-- What a cycle case of list-append satisfies: it is reported by the main analysis or by D1's. -/
def LAReported (h : History) (extra : Extra) (p : Pre) (c : List Nat) (steps : List Step) : Prop :=
  ∃ un : List (Nat × Nat × Nat), (un = [] ∨ un = unreadPairs p) ∧
    Reported (combine ([graph p un] ++ extraAnalysesOf extra h)).graph
      (combine ([graph p un] ++ extraAnalysesOf extra h)) c steps

/-- `unread-cycles` (D1's second pass) reports cycles of its analysis; retyping keeps them. -/
theorem unreadCycles_ok {h : History} {extra : Extra} {p : Pre} {o : Order} (hO : OrderOK o) {d20 : Bool}
    {u : Anomalies} (hu : unreadCycles p extra h o d20 = .ok u) : CyclesOK (LAReported h extra p) u := by
  unfold unreadCycles at hu
  simp only [bind, pure] at hu
  split at hu
  · simp only [Except.pure, Except.ok.injEq] at hu; subst hu; exact cyclesOK_nil _
  · obtain ⟨m, hm, hu⟩ := except_bind_ok hu
    simp only [Except.pure, Except.ok.injEq] at hu
    subst hu
    have hmok := cyclesE_ok hO hm
    refine foldl_addCases_ok _ [] (cyclesOK_nil _) ?_
    intro t c steps hmem
    obtain ⟨⟨k, cs⟩, hk, hmem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨cse, hcse, he⟩ := List.mem_filterMap.mp hmem
    cases cse with
    | cycle c' steps' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨-, he⟩ := he
      cases he
      exact ⟨_, Or.inr rfl, hmok k cs hk c steps hcse⟩
    | exists_ _ _ => simp at he
    | other _ => simp at he
    | flag => simp at he

/-- **Every cycle case list-append's check reports is a cycle of its analysis**, explained to its
steps, whether or not a search times out. -/
theorem analyze_cycles_ok {h : History} {extra : Extra} {o : Order} (hO : OrderOK o) {flip : Bool} {fx : Fx}
    {cuts : List (Nat × Nat)} {m : Anomalies} (ha : analyze h extra o flip cuts fx = .ok m) :
    ∃ p, preprocess h flip fx = .ok p ∧ CyclesOK (LAReported h extra p) m := by
  unfold analyze at ha
  simp only [bind, pure] at ha
  obtain ⟨p, hp, ha⟩ := except_bind_ok ha
  refine ⟨p, hp, ?_⟩
  obtain ⟨cyc, hcyc, ha⟩ := except_bind_ok ha
  have hcok : CyclesOK (LAReported h extra p) cyc :=
    cyclesOK_mono (fun c steps r => ⟨[], Or.inl rfl, r⟩) (cyclesE_ok hO hcyc)
  split at ha
  · split at ha
    · obtain ⟨u, hu, ha⟩ := except_bind_ok ha
      obtain ⟨s, hs, ha⟩ := except_bind_ok ha
      have huok := unreadCycles_ok hO hu
      have hsok : CyclesOK (LAReported h extra p) s := by
        refine forIn_except_inv _ (CyclesOK (LAReported h extra p)) _ ?_ cyc s hcok hs
        intro x hx b hb b' hf
        rcases hf with hf | hf <;> simp only [Except.pure, Except.ok.injEq, reduceCtorEq, ForInStep.yield.injEq] at hf
        subst hf
        apply addCases_ok hb
        intro c steps hc
        exact huok x.1 x.2 hx c steps (List.mem_filter.mp hc).1
      split at ha <;> simp only [Except.pure, Except.ok.injEq] at ha <;> subst ha <;>
        repeat' first
          | exact hsok
          | apply addCases_other
    · split at ha <;> simp only [Except.pure, Except.ok.injEq] at ha <;> subst ha <;>
        repeat' first
          | exact hcok
          | apply addCases_other
  · simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at ha

/-- **Theorem 1 for every cycle list-append's check reports.** For a well-formed history, models
that prohibit G1a (`unInfoOf fx = false`), and the process or real-time graph: every cycle case
`analyze` reports, whether or not a search times out, shows in every clean interpretation the phenomenon
`classify`'s branch claims for its steps, or a G-single through one of D1's unread steps. -/
theorem analyze_cycle_clean {h : History} {extra : Extra} (he : ExtraOK extra) {o : Order} (hO : OrderOK o)
    {flip : Bool} {fx : Fx} (hwf : WF h) (hu : unInfoOf fx = false) {I : Interp} (hI : I.Clean h)
    {cuts : List (Nat × Nat)} {m : Anomalies} (ha : analyze h extra o flip cuts fx = .ok m)
    {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat} {steps : List Step}
    (hcs : Case.cycle c steps ∈ cs) :
    ((∃ s ∈ steps, s.unread = true) ∧ (Interp.dsg h I).GSingle .none) ∨ Claim (Interp.dsg h I) steps := by
  obtain ⟨p, hp, hok⟩ := analyze_cycles_ok hO ha
  obtain ⟨un, hun, ⟨hlen, hclosed, hpairs⟩, hexp⟩ := hok k cs hk c steps hcs
  have hne : c ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  have hsteps : steps ≠ [] := by
    intro e
    have := (explainCycle_spec hexp hne).1
    rw [e] at this; simp at this; omega
  exact la_cycle_clean hwf hp hu hI hun he hsteps hclosed hpairs hexp

end Elle.R5
