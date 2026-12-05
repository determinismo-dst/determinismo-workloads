import Elle.R5.RRNoThrow
import Elle.R5.NoThrowLA
import Elle.Service

/-!
# Round 5: the checks as the service deploys them

The deployed service checks with D3's and D13's fixes (`Service.deployedOpts`), for one
consistency model, with the per-key real-time graph for strict-serializable-per-key. D13's fix
lets `:info` writers into rw-register's `wr` graph and version graphs, adds `ww` edges out of an
`:info` writer an `:ok` read observed (for models prohibiting G1a), and steps over versions only
`:info` ops wrote. Without linearizable keys, rw-register's only version-graph source is the initial
state.

- `additionalGraphs_ok`: without D2's fix (the deployed service has none), every model's extra graph
  is one the theorems cover: none, the process graph, the real-time graph, or the per-key one.
- `rr_deployed_claim`: Theorem 1 for the deployed rw-register check, every model, per-key or not.
  Every cycle case it reports shows what `classify` names it in every clean interpretation in which
  no read sees a write that never committed.
- `rr_deployed_judge`: the service's judgement of a register history is a result, never an exception.
- `la_deployed_claim`: Theorem 1 for the deployed list-append check, every model, per-key or not.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister RInterp

variable {h : History} {I : RInterp}

/-- The options the deployed service checks a history with, for a consistency model `mdl`, per-key
or not, without linearizable keys (elle_service.clj:221: `Service.check` with `deployed`). For
strict-serializable-per-key, `mdl` is strict-serializable and `perKey` is true. -/
def deployedOf (mdl : String) (perKey : Bool) : Opts :=
  { Service.deployedOpts with models := some [mdl], perKey := perKey }

/-- **Without D2's fix, every model's extra graph is covered**: none, the process graph (with or
without D3's `:info` edges), the real-time graph (with or without them), or the per-key one. D2's fix
alone combines the process and real-time graphs. -/
theorem additionalGraphs_ok {o : Opts} (h2 : o.fixD2 = false) : ExtraOK (additionalGraphs o) := by
  unfold ExtraOK additionalGraphs
  simp only [h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals simp

/-- **Theorem 1 for the deployed rw-register check**, every consistency model, per-key or not. For
a register history as the service hands it to Elle: every cycle case the check reports shows what
`classify` names it, in every clean interpretation in which no read sees a write that never
committed. -/
theorem rr_deployed_claim (hw : WFR h) {mdl : String} {pk : Bool} (hI : I.Clean h) (hRC : ReadsCommitted h I)
    {m : Anomalies} (ha : analyze (deployedOf mdl pk) h (additionalGraphs (deployedOf mdl pk)) = .ok m)
    {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat} {steps : List Step}
    (hcs : Case.cycle c steps ∈ cs) : Claim (dsg h I) steps :=
  rr_analyze_claim hw (additionalGraphs_ok rfl) default_orderOK rfl hI
    (vgsOf_sound hw hI (sources_sound13 hw hI rfl rfl rfl (fun e => by cases e))).sound (fun _ => hRC) ha hk hcs

/-- **The deployed service judges every well-formed register history**: a result, never an
exception, every consistency model, per-key or not. -/
theorem rr_deployed_judge (hw : WFR h) (mdl : String) (pk : Bool) :
    ∃ r, Service.judge .register (deployedOf mdl pk) h = .result r := by
  obtain ⟨m, hm⟩ := rr_analyze_noThrow (opts := deployedOf mdl pk) hw (additionalGraphs_ok (o := deployedOf mdl pk) rfl)
    default_orderOK rfl
  unfold Service.judge
  simp only [hm]
  exact ⟨_, rfl⟩

/-- **Theorem 1 for the deployed list-append check**, every consistency model, per-key or not: every
cycle case it reports shows, in every clean interpretation, what `classify` names it (D1's fix is
off, so no step is unread). -/
theorem la_deployed_claim {h : History} (hwf : LA.WF h) {mdl : String} {pk : Bool} {I : Interp} (hI : I.Clean h)
    {m : Anomalies}
    (ha : ListAppend.analyze h (additionalGraphs (deployedOf mdl pk)) {} false (deployedOf mdl pk).cuts
      (ListAppend.fxOf (deployedOf mdl pk)) = .ok m)
    {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat} {steps : List Step}
    (hcs : Case.cycle c steps ∈ cs) :
    ((∃ s ∈ steps, s.unread = true) ∧ (Interp.dsg h I).GSingle .none) ∨ Claim (Interp.dsg h I) steps :=
  Elle.R5.analyze_cycle_clean (additionalGraphs_ok rfl) default_orderOK hwf rfl hI ha hk hcs

end Elle.R5.RR
