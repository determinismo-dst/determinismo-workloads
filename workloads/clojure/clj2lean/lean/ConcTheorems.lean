import GenConc
import Clj.Sched

/-!
# Theorems over translated code, for every schedule

`examples/conc.clj`, translated by clj2lean (`GenConc`), runs in the world of `Clj/Sched.lean`:
atoms, futures, promises, refs and the STM (Clojure 1.12.3), core.async's channels (1.9.865).
For a theorem over every schedule, Lean's kernel (`decide +kernel`) lists every world the
program can reach and checks the list closed under steps (`W.checkAll`), and `W.checkAll_sound`
carries the check to every run. For a theorem that some schedule does something, the kernel
searches a run and replays it (`W.endsWith_sound`).
-/

namespace ConcTheorems

open Clj

def call : Value → List Value → M Value := GenConc.call 100000

/-- A world whose main thread runs the translated function `name` with no arguments. -/
def startOf (name : String) (fixCommute : Bool := false) (fixAlts : Bool := false) : W :=
  W.start (.closure ((GenConc.lookup name).getD 0) []) [] (fixCommute := fixCommute)
    (fixAlts := fixAlts)

def mainIs (v : Value) (w : W) : Bool :=
  match w.mainResult with
  | .ok u => SEq.beq u v
  | _ => false

/-- A transaction failed after its attempts ran out (Java: after `RETRY_LIMIT`, 10,000). The
world's schedules are untimed, so one can starve a transaction that `blockAndBail` would have
waited 100 ms for, again and again; on the JVM it takes that many retries. -/
def gaveUp (w : W) : Bool :=
  match w.mainResult with
  | .error (.thrown x) =>
    SEq.beq x (exceptionV "java.lang.RuntimeException" (.str "Transaction failed after reaching retry limit"))
  | _ => false

/-- `(atomic-incs)`: two threads each `(swap! a inc)`. In every schedule, it returns 2. -/
theorem atomic_incs_two :
    ∀ w, Reach call (startOf "conc/atomic-incs") w → w.final call → mainIs (.long 2) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/atomic-incs") 1000) _ (by decide +kernel)

/-- `(racy-incs)`: two threads each `(reset! a (inc @a))`. Some schedule loses an update: it
returns 1. -/
theorem racy_incs_can_lose :
    ∃ w, Reach call (startOf "conc/racy-incs") w ∧ w.final call ∧ mainIs (.long 1) w = true :=
  W.endsWith_sound call _ (W.findEnd call (startOf "conc/racy-incs") (mainIs (.long 1)) 1000) _
    (by decide +kernel)

/-- ... and in every schedule it returns 1 or 2. -/
theorem racy_incs_one_or_two :
    ∀ w, Reach call (startOf "conc/racy-incs") w → w.final call →
      (mainIs (.long 1) w || mainIs (.long 2) w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/racy-incs") 1000)
    (fun w => mainIs (.long 1) w || mainIs (.long 2) w) (by decide +kernel)

/-- `(handoff)`: a future delivers 42 to a promise the caller waits on. In every schedule, it
returns 42 (and never deadlocks). -/
theorem handoff_42 :
    ∀ w, Reach call (startOf "conc/handoff") w → w.final call → mainIs (.long 42) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/handoff") 1000) _ (by decide +kernel)

/-- `(transfer-total)`: a future moves 3 from ref `a` to ref `b` in a transaction while the
caller sums both in one. In every schedule, the sum is 10: a transaction reads one snapshot. -/
theorem transfer_total_ten :
    ∀ w, Reach call (startOf "conc/transfer-total") w → w.final call →
      mainIs (.long 10) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/transfer-total") 10000) _ (by decide +kernel)

/-- `(commute-view)` on Clojure 1.12.3's STM: a future increments refs `a` and `b` together;
the caller reads `a`, then `(commute b inc)`, and gives what it read of `a` and `b`. Some
schedule gives `[0 1]`: `b` newer than `a`, which no snapshot holds (S1, REPROS.md). -/
theorem commute_view_not_snapshot :
    ∃ w, Reach call (startOf "conc/commute-view") w ∧ w.final call ∧
      mainIs (.vec [.long 0, .long 1]) w = true :=
  W.endsWith_sound call _
    (W.findEnd call (startOf "conc/commute-view") (mainIs (.vec [.long 0, .long 1])) 10000) _
    (by decide +kernel)

/-- ... and with S1's fix (`doCommute` takes the value at the read point), every schedule gives
`[0 0]` or `[1 1]`, unless a transaction gave up. -/
theorem commute_view_fixed :
    ∀ w, Reach call (startOf "conc/commute-view" (fixCommute := true)) w → w.final call →
      (mainIs (.vec [.long 0, .long 0]) w || mainIs (.vec [.long 1, .long 1]) w || gaveUp w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/commute-view" (fixCommute := true)) 10000)
    (fun w => mainIs (.vec [.long 0, .long 0]) w || mainIs (.vec [.long 1, .long 1]) w || gaveUp w)
    (by decide +kernel)

def b (x : Bool) : Value := .bool x
def l (n : Int) : Value := .long n

/-- `(pingpong)`: a `thread` puts 1 then 2 on an unbuffered channel; the caller takes twice. In
every schedule, `[1 2]`. -/
theorem pingpong_one_two :
    ∀ w, Reach call (startOf "conc/pingpong") w → w.final call →
      mainIs (.vec [l 1, l 2]) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/pingpong") 1000) _ (by decide +kernel)

/-- `(closed-drain)`: two values in a closed channel of 2, then three takes: `[1 2 nil]`. -/
theorem closed_drain :
    ∀ w, Reach call (startOf "conc/closed-drain") w → w.final call →
      mainIs (.vec [l 1, l 2, .nil]) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/closed-drain") 1000) _ (by decide +kernel)

/-- `(alts-closed-put)` on core.async 1.9.865 (A1): some schedule gives `[false false true nil]`:
the future's put of 42 answered `true`, the `alts!!` answered `[false b]`, and 42 is in no
channel. -/
theorem alts_closed_put_loses :
    ∃ w, Reach call (startOf "conc/alts-closed-put") w ∧ w.final call ∧
      mainIs (.vec [b false, b false, b true, .nil]) w = true :=
  W.endsWith_sound call _
    (W.findEnd call (startOf "conc/alts-closed-put") (mainIs (.vec [b false, b false, b true, .nil])) 1000) _
    (by decide +kernel)

/-- ... and with A1's fix, every schedule gives `[42 true true nil]` (the `alts!!` took 42) or
`[false false true 42]` (it put on `b` first; 42 waits in `a`). -/
theorem alts_closed_put_fixed :
    ∀ w, Reach call (startOf "conc/alts-closed-put" (fixAlts := true)) w → w.final call →
      (mainIs (.vec [l 42, b true, b true, .nil]) w ||
        mainIs (.vec [b false, b false, b true, l 42]) w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/alts-closed-put" (fixAlts := true)) 1000)
    (fun w => mainIs (.vec [l 42, b true, b true, .nil]) w ||
      mainIs (.vec [b false, b false, b true, l 42]) w)
    (by decide +kernel)

/-- `(go-pingpong)`: a go block `>!`s 1 then 2 on an unbuffered channel; the caller takes twice:
`[1 2]` in every schedule. -/
theorem go_pingpong_one_two :
    ∀ w, Reach call (startOf "conc/go-pingpong") w → w.final call →
      mainIs (.vec [l 1, l 2]) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/go-pingpong") 1000) _ (by decide +kernel)

/-- `(go-value)`: a go block parks on `<!` for 20 from a thread and gives 21 on its channel. -/
theorem go_value_21 :
    ∀ w, Reach call (startOf "conc/go-value") w → w.final call → mainIs (l 21) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/go-value") 1000) _ (by decide +kernel)

/-- `(go-alts-twice)` on core.async 1.9.865 (A1 in a go block): some schedule runs the code
after `alts!` twice, once with 42 from `a` and once with `false` from the closed `b`. -/
theorem go_alts_runs_twice :
    ∃ w, Reach call (startOf "conc/go-alts-twice") w ∧ w.final call ∧
      mainIs (.vec [l 42, b false]) w = true :=
  W.endsWith_sound call _
    (W.findEnd call (startOf "conc/go-alts-twice") (mainIs (.vec [l 42, b false])) 10000) _
    (by decide +kernel)

/-- ... and with A1's fix it runs once: `[42]` or `[false]` in every schedule. -/
theorem go_alts_once_fixed :
    ∀ w, Reach call (startOf "conc/go-alts-twice" (fixAlts := true)) w → w.final call →
      (mainIs (.vec [l 42]) w || mainIs (.vec [b false]) w) = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/go-alts-twice" (fixAlts := true)) 10000)
    (fun w => mainIs (.vec [l 42]) w || mainIs (.vec [b false]) w) (by decide +kernel)

/-- `(shared-lazy)`: the caller and a future both take the first of one lazy seq whose body
counts its runs. In every schedule the body runs once: `LazySeq` realizes under its lock and
keeps its value (the heap gives it identity). -/
theorem shared_lazy_runs_once :
    ∀ w, Reach call (startOf "conc/shared-lazy") w → w.final call → mainIs (l 1) w = true :=
  W.checkAll_sound call _ (W.space call (startOf "conc/shared-lazy") 10000) _ (by decide +kernel)

end ConcTheorems

#print axioms ConcTheorems.atomic_incs_two
#print axioms ConcTheorems.racy_incs_can_lose
#print axioms ConcTheorems.racy_incs_one_or_two
#print axioms ConcTheorems.handoff_42
#print axioms ConcTheorems.transfer_total_ten
#print axioms ConcTheorems.commute_view_not_snapshot
#print axioms ConcTheorems.commute_view_fixed
#print axioms ConcTheorems.pingpong_one_two
#print axioms ConcTheorems.closed_drain
#print axioms ConcTheorems.alts_closed_put_loses
#print axioms ConcTheorems.alts_closed_put_fixed
#print axioms ConcTheorems.go_pingpong_one_two
#print axioms ConcTheorems.go_value_21
#print axioms ConcTheorems.go_alts_runs_twice
#print axioms ConcTheorems.go_alts_once_fixed
#print axioms ConcTheorems.shared_lazy_runs_once
