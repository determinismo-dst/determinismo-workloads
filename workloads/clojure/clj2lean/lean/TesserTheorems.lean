import GenTesser
import Clj.Sched

/-!
# tesser's parallel fold, for every schedule

tesser.core (aphyr/tesser, release 1.0.10) translated from its source by clj2lean with
clojure.core's (`GenTesser`), run in the world of `Clj/Sched.lean`. `t/tesser` reduces chunks on
worker futures (two: the world's `availableProcessors`), each taking the next chunk from one
shared iterator under its lock, and combines each chunk's result into an atom under another lock.
The cases are `examples/tesser.clj`'s; the kernel lists every world each reaches
(`W.checkAll`) or replays a run that ends a given way (`W.endsWith`).

A combiner that commutes and associates gives one result for every schedule (`sum`, `mapped`,
`counted`); one that does not shows the order the chunks were combined in (`strs`, the
docstring's own example: both orders happen).
-/

namespace TesserTheorems

open Clj

def call : Value → List Value → M Value := GenTesser.call 100000

def startOf (name : String) : W := W.start (.closure ((GenTesser.lookup name).getD 0) []) []

def mainIs (v : Value) (w : W) : Bool :=
  match w.mainResult with
  | .ok u => SEq.beq u v
  | _ => false

/-- `(t/tesser [[1 2] [3 4]] (t/fold +))`: 10 in every schedule. -/
theorem sum :
    ∀ w, Reach call (startOf "tesser/sum") w → w.final call → mainIs (.long 10) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "tesser/sum") 2000) _ (by decide +kernel)

/-- `(t/map inc)`, `(t/filter even?)`, `(t/fold +)` over `[[1 2 3] [4 5]]`: 12 in every
schedule. -/
theorem mapped :
    ∀ w, Reach call (startOf "tesser/mapped") w → w.final call → mainIs (.long 12) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "tesser/mapped") 2000) _ (by decide +kernel)

/-- `(t/count)` over `[[1 2] [3] []]`: 3 in every schedule. -/
theorem counted :
    ∀ w, Reach call (startOf "tesser/counted") w → w.final call → mainIs (.long 3) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "tesser/counted") 4000) _ (by decide +kernel)

/-- `(t/tesser [["hi"] ["there"]] (t/fold str))`: in every schedule "hithere" or "therehi" ... -/
theorem strs_one_of_two :
    ∀ w, Reach call (startOf "tesser/strs") w → w.final call →
      (mainIs (.str "hithere") w || mainIs (.str "therehi") w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "tesser/strs") 2000)
    (fun w => mainIs (.str "hithere") w || mainIs (.str "therehi") w) (by decide +kernel)

/-- ... and each happens: the docstring's "therehi" ... -/
theorem strs_therehi :
    ∃ w, Reach call (startOf "tesser/strs") w ∧ w.final call ∧ mainIs (.str "therehi") w = true :=
  W.endsWith_sound call _ (W.findEnd call (startOf "tesser/strs") (mainIs (.str "therehi")) 2000) _
    (by decide +kernel)

/-- ... and "hithere". -/
theorem strs_hithere :
    ∃ w, Reach call (startOf "tesser/strs") w ∧ w.final call ∧ mainIs (.str "hithere") w = true :=
  W.endsWith_sound call _ (W.findEnd call (startOf "tesser/strs") (mainIs (.str "hithere")) 2000) _
    (by decide +kernel)

end TesserTheorems

#print axioms TesserTheorems.sum
#print axioms TesserTheorems.mapped
#print axioms TesserTheorems.counted
#print axioms TesserTheorems.strs_one_of_two
#print axioms TesserTheorems.strs_therehi
#print axioms TesserTheorems.strs_hithere
