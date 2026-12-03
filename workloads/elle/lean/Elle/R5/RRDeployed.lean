import Elle.R5.RRNoThrow
import Elle.Service

/-!
# Round 5: rw-register as the service deploys it

The deployed service checks a register history with D3's and D13's fixes (`Service.deployedOpts`).
D13's fix lets `:info` writers into the `wr` graph and the version graphs, adds `ww` edges out of an
`:info` writer an `:ok` read observed (for models prohibiting G1a), and steps over versions only
`:info` ops wrote. For one consistency model, neither strict-serializable-per-key nor with
linearizable keys, the only version-graph source is the initial state:

- `rr_deployed_claim`: Theorem 1. Every cycle case the check reports shows what `classify` names it
  in every clean interpretation in which no read sees a write that never committed.
- `rr_deployed_judge`: the service's judgement of such a history is a result, never an exception.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister RInterp

variable {h : History} {I : RInterp}

/-- The options the deployed service checks a register history with, for a consistency model
`mdl` (neither strict-serializable-per-key nor with linearizable keys). -/
def deployedRR (mdl : String) : Opts := { Service.deployedOpts with models := some [mdl] }

/-- **Theorem 1 for the deployed rw-register check.** For a register history as the service hands
it to Elle, a model whose extra graph is the process or real-time graph (or none): every cycle case
the check reports shows what `classify` names it, in every clean interpretation in which no read
sees a write that never committed. -/
theorem rr_deployed_claim (hw : WFR h) {mdl : String} (he : ExtraOK (additionalGraphs (deployedRR mdl)))
    (hI : I.Clean h) (hRC : ReadsCommitted h I) {m : Anomalies}
    (ha : analyze (deployedRR mdl) h (additionalGraphs (deployedRR mdl)) = .ok m) {k : String}
    {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat} {steps : List Step} (hcs : Case.cycle c steps ∈ cs) :
    Claim (dsg h I) steps :=
  rr_analyze_claim hw he default_orderOK rfl hI
    (vgsOf_sound hw hI (sources_sound13 hw hI rfl rfl rfl (fun e => by cases e))).sound (fun _ => hRC) ha hk hcs

/-- **The deployed service judges every well-formed register history**: a result, never an
exception, for a model whose extra graph is the process or real-time graph (or none). -/
theorem rr_deployed_judge (hw : WFR h) {mdl : String} (he : ExtraOK (additionalGraphs (deployedRR mdl))) :
    ∃ r, Service.judge .register (deployedRR mdl) h = .result r := by
  obtain ⟨m, hm⟩ := rr_analyze_noThrow (opts := deployedRR mdl) hw he default_orderOK rfl
  unfold Service.judge
  simp only [hm]
  exact ⟨_, rfl⟩

end Elle.R5.RR
