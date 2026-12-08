import Elle.ListAppend
import Stm.Txn

/-!
# The replica's histories, judged by the Lean replica of Elle

A run's committed transactions become a list-append history (`invoke` when a thread calls
`dosync`, `ok` when its transaction commits, with what the committing attempt read and appended),
checked by `Elle.ListAppend.check` (workloads/elle/lean) against a consistency model.
-/

namespace Stm

def Obs.mop : Obs → Elle.Mop
  | .read r v => { f := .r, k := r, v := .list v }
  | .append r x => { f := .append, k := r, v := .int x }

/-- An invocation's micro-ops: reads not yet known (`nil`). -/
def Obs.invokeMop : Obs → Elle.Mop
  | .read r _ => { f := .r, k := r, v := .nil }
  | .append r x => { f := .append, k := r, v := .int x }

/-- The history Elle reads: an invocation carries the micro-ops of the commit it pairs with. -/
def elleHistory (evs : List Ev) : Elle.History :=
  ((List.range evs.length).zip evs).toArray.map fun (idx, e) =>
    match e with
    | .invoke t =>
      let obs := (evs.drop (idx + 1)).findSome? fun
        | .ok t' o => if t' == t then some o else none
        | _ => none
      { index := idx, type := .invoke, process := t, value := (obs.getD []).map Obs.invokeMop }
    | .ok t o => { index := idx, type := .ok, process := t, value := o.map Obs.mop }

/-- Elle's verdict on a history for one consistency model: `none` if valid (or `:unknown` only
because no transaction depends on another, `:empty-transaction-graph`), else the anomaly types
it reports (or what it threw). -/
def judge (evs : List Ev) (model : String) : Option (List String) :=
  match Elle.ListAppend.check { models := some [model] } (elleHistory evs) with
  | .result r =>
    if r.valid == .true_ || r.anomalyTypes.all (· == "empty-transaction-graph") then none
    else some r.anomalyTypes
  | .thrown e => some [s!"thrown: {e}"]

end Stm
