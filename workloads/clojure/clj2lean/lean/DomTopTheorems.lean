import GenDomTop
import GenDomTopFixed
import Clj.Sched

/-!
# dom-top's `real-pmap`, for every schedule

dom-top (aphyr/dom-top, release 1.0.11) translated from its source by clj2lean with
clojure.core's (`GenDomTop`; `GenDomTopFixed` with `tests/domtop_fix.patch`), run in the world
of `Clj/Sched.lean`: Java threads, their thread group, interrupts (`Thread.join`, a promise's
deref and `ThreadGroup.interrupt` as JDK 21 has them), promises, atoms. The cases are
`examples/domtop.clj`'s. The kernel lists every world each case reaches (`W.checkAll`) or
replays a run that ends a given way (`W.endsWith`), as in `ConcTheorems.lean`.

`real-pmap`'s docstring: "If any thread throws an exception, all mapping threads are
interrupted, and the original exception is rethrown. This prevents deadlock issues where mapping
threads synchronize on some resource ... but one crashes, causing other threads to block
indefinitely." A thread that crashes before a later one is started interrupts only the threads
live then (`ThreadGroup.interrupt` takes the live threads), so the later one is never
interrupted: `pmap_waiter_deadlocks`. The patch interrupts the group again once every thread is
started, if one has crashed: `pmap_waiter_fixed`.
-/

namespace DomTopTheorems

open Clj

def call : Value → List Value → M Value := GenDomTop.call 100000
def callFixed : Value → List Value → M Value := GenDomTopFixed.call 100000

def startOf (name : String) : W := W.start (.closure ((GenDomTop.lookup name).getD 0) []) []
def startFixed (name : String) : W := W.start (.closure ((GenDomTopFixed.lookup name).getD 0) []) []

def mainIs (v : Value) (w : W) : Bool :=
  match w.mainResult with
  | .ok u => SEq.beq u v
  | _ => false

/-- No step left and the main thread not finished: every thread that has not finished waits. -/
def deadlocked (w : W) : Bool := !w.done 0

/-- Every thread has finished. -/
def allDone (w : W) : Bool := (List.range w.threads.length).all w.done

/-- `(real-pmap inc [1 2 3])`: in every schedule, `[2 3 4]`, every thread finished. -/
theorem pmap_inc :
    ∀ w, Reach call (startOf "domtop/pmap-inc") w → w.final call →
      (mainIs (.vec [.long 2, .long 3, .long 4]) w && allDone w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "domtop/pmap-inc") 2000) _ (by decide +kernel)

/-- An element's f throws `(ex-info "boom" {:x 2})`: in every schedule `real-pmap` rethrows it
(the case returns its data), and every mapping thread has finished. -/
theorem pmap_throws :
    ∀ w, Reach call (startOf "domtop/pmap-throws") w → w.final call →
      (mainIs (.mapv [(.kw "x", .long 2)]) w && allDone w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "domtop/pmap-throws") 2000) _ (by decide +kernel)

/-- One f throws while the other waits on a promise no one delivers: some schedule deadlocks
(the thrower crashes before the waiter is started; the group's interrupt misses it). -/
theorem pmap_waiter_deadlocks :
    ∃ w, Reach call (startOf "domtop/pmap-interrupts-waiter") w ∧ w.final call ∧
      deadlocked w = true :=
  W.endsWith_sound call _
    (W.findEnd call (startOf "domtop/pmap-interrupts-waiter") deadlocked 2000) _ (by decide +kernel)

/-- ... and in every schedule it rethrows the first exception or deadlocks. -/
theorem pmap_waiter_first_or_deadlock :
    ∀ w, Reach call (startOf "domtop/pmap-interrupts-waiter") w → w.final call →
      (mainIs (.str "first") w || deadlocked w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "domtop/pmap-interrupts-waiter") 2000)
    (fun w => mainIs (.str "first") w || deadlocked w) (by decide +kernel)

/-- The control: the thrower waits until the waiter's thread has started. In every schedule it
rethrows the first exception, every thread finished. -/
theorem pmap_started_waiter :
    ∀ w, Reach call (startOf "domtop/pmap-interrupts-started-waiter") w → w.final call →
      (mainIs (.str "first") w && allDone w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "domtop/pmap-interrupts-started-waiter") 2000) _
    (by decide +kernel)

/-- With the patch: in every schedule `real-pmap` rethrows the first exception and every thread
has finished; no deadlock. -/
theorem pmap_waiter_fixed :
    ∀ w, Reach callFixed (startFixed "domtop/pmap-interrupts-waiter") w → w.final callFixed →
      (mainIs (.str "first") w && allDone w) = true :=
  W.checkAll_sound callFixed _ (W.space callFixed (startFixed "domtop/pmap-interrupts-waiter") 2000) _
    (by decide +kernel)

/-- `with-retry`: retried with new bindings until the body returns: `[3 4]`. -/
theorem retries :
    ∀ w, Reach call (startOf "domtop/retries") w → w.final call →
      mainIs (.vec [.long 3, .long 4]) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "domtop/retries") 100) _ (by decide +kernel)

end DomTopTheorems

#print axioms DomTopTheorems.pmap_inc
#print axioms DomTopTheorems.pmap_throws
#print axioms DomTopTheorems.pmap_waiter_deadlocks
#print axioms DomTopTheorems.pmap_waiter_first_or_deadlock
#print axioms DomTopTheorems.pmap_started_waiter
#print axioms DomTopTheorems.pmap_waiter_fixed
#print axioms DomTopTheorems.retries
