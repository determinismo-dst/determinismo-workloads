import GenConc
import Clj.Sched

/-!
# Theorems over translated code, for every schedule

`examples/conc.clj`, translated by clj2lean (`GenConc`), runs in the world of `Clj/Sched.lean`.
Each theorem is about every interleaving of the program's threads: the outcome list is computed
by Lean's kernel (`decide +kernel`) and `every_schedule` / `outcomes_sound` carry it to every
run.
-/

namespace ConcTheorems

open Clj

def call : Value → List Value → M Value := GenConc.call 100000

/-- A world whose main thread runs the translated function `name` with no arguments. -/
def startOf (name : String) : W := W.start call (.closure ((GenConc.lookup name).getD 0) []) []

def mainIs (n : Int) (w : W) : Bool :=
  match w.mainResult with
  | .ok (.long m) => m == n
  | _ => false

theorem all_of {l : List (W × Bool)} {p : W → Bool} (h : l.all (fun o => o.2 && p o.1) = true) :
    ∀ o ∈ l, o.2 = true ∧ p o.1 = true := by
  intro o ho
  have := List.all_eq_true.mp h o ho
  simpa using this

/-- `(atomic-incs)`: two threads each `(swap! a inc)`. In every schedule, it returns 2. -/
theorem atomic_incs_two :
    ∀ w, ReachR call (startOf "conc/atomic-incs") w → w.final call → mainIs 2 w = true :=
  every_schedule call _ 200 _ (all_of (by decide +kernel))

/-- `(racy-incs)`: two threads each `(reset! a (inc @a))`. Some schedule loses an update: it
returns 1. -/
theorem racy_incs_can_lose :
    ∃ w, ReachR call (startOf "conc/racy-incs") w ∧ w.final call ∧ mainIs 1 w = true := by
  have h : ((startOf "conc/racy-incs").outcomes call 200).any (fun o => o.2 && mainIs 1 o.1) = true := by
    decide +kernel
  obtain ⟨o, ho, hp⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨w, b⟩, rfl⟩ : ∃ x, x = o := ⟨o, rfl⟩
  simp only at hp
  obtain ⟨hb, hm⟩ := hp
  subst hb
  exact ⟨w, outcomes_sound call 200 _ _ ho, outcomes_final call 200 _ _ ho, hm⟩

/-- ... and in every schedule it returns 1 or 2. -/
theorem racy_incs_one_or_two :
    ∀ w, ReachR call (startOf "conc/racy-incs") w → w.final call →
      (mainIs 1 w || mainIs 2 w) = true :=
  every_schedule call _ 200 _ (all_of (p := fun w => mainIs 1 w || mainIs 2 w) (by decide +kernel))

/-- `(handoff)`: a future delivers 42 to a promise the caller waits on. In every schedule, it
returns 42 (and never deadlocks). -/
theorem handoff_42 :
    ∀ w, ReachR call (startOf "conc/handoff") w → w.final call → mainIs 42 w = true :=
  every_schedule call _ 200 _ (all_of (by decide +kernel))

end ConcTheorems

#print axioms ConcTheorems.atomic_incs_two
#print axioms ConcTheorems.racy_incs_can_lose
#print axioms ConcTheorems.racy_incs_one_or_two
#print axioms ConcTheorems.handoff_42
