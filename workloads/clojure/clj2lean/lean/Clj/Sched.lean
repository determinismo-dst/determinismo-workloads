import Clj.Rt

/-!
# The world translated programs run in: threads, atoms, futures, promises

A translated program (`Prog`) runs until it asks for an effect; the world answers it, and that
thread goes on. Threads take turns at effects in any order: between two effects a thread's pure
computation happens at once, and every effect is one atomic step, as an atom's
`AtomicReference` operation, a future's completion and a promise's delivery are on the JVM. A
thread waiting for a future that has not finished, or a promise not yet delivered, cannot step.

References are values (`Value.jobj`) carrying the world's index:

- an atom: `clojure.lang.Atom` with `id`; the world keeps its value and a version, bumped by every
  write (the version stands for the object `AtomicReference.compareAndSet` compares, so `swap!`'s
  compare-and-set succeeds exactly when no write came since its read);
- a future: `clojure.core$future_call` with `thread`, the thread running it;
- a promise: `clojure.core$promise` with `id`.

`W.outcomes` gives every end of every interleaving; `Reach` is the step relation's closure, for
theorems over every schedule.

Not modeled yet: validators and watches, `future-cancel`, timeouts on `deref`, the executor's
thread limit, refs and the STM (`workloads/clojure/stm`), agents, vars' thread bindings.
-/

namespace Clj

/-- A thread: what is left of its program. -/
abbrev Thread := Prog Value

structure W where
  /-- each atom's value and version -/
  atoms : List (Value × Nat) := []
  promises : List (Option Value) := []
  threads : List Thread

def W.atomRef (n : Nat) : Value := .jobj "clojure.lang.Atom" [("id", .long n)]
def W.futureRef (t : Nat) : Value := .jobj "clojure.core$future_call" [("thread", .long t)]
def W.promiseRef (n : Nat) : Value := .jobj "clojure.core$promise" [("id", .long n)]

/-- The index a reference of class `cls` carries in field `f`. -/
def refIndex (cls f : String) : Value → Option Nat
  | .jobj c fs =>
    if c == cls then
      match ((fs.find? (·.1 == f)).map (·.2) : Option Value) with
      | some (Value.long n) => if n ≥ 0 then some n.toNat else none
      | _ => none
    else none
  | _ => none

def W.thread (w : W) (t : Nat) : Thread := w.threads.getD t (.ok .nil)
def W.setThread (w : W) (t : Nat) (p : Thread) : W := { w with threads := w.threads.set t p }

/-- Thread `t` has finished (a value or an error). -/
def W.done (w : W) (t : Nat) : Bool :=
  match w.thread t with
  | .eff _ _ => false
  | _ => true

/-- The step thread `t` takes: the world's answer to its effect, or `none` if it has finished or
waits. `call` runs a function value (the generated dispatcher), for a new future's thread. -/
def W.step (call : Value → List Value → M Value) (w : W) (t : Nat) : Option W :=
  match w.thread t with
  | .ok _ | .error _ => none
  | .eff e k =>
    let fail (msg : String) : Option W := some (w.setThread t (.error (.type msg)))
    match e with
    | .atomNew v =>
      let n := w.atoms.length
      some ({ w with atoms := w.atoms ++ [(v, 0)] }.setThread t (k (W.atomRef n)))
    | .atomRead a =>
      match refIndex "clojure.lang.Atom" "id" a >>= (w.atoms[·]?) with
      | some (v, ver) => some (w.setThread t (k (.vec [v, .long ver])))
      | none => fail "deref: not an atom"
    | .atomCas a ver nv =>
      match refIndex "clojure.lang.Atom" "id" a with
      | some i =>
        match w.atoms[i]? with
        | some (_, ver') =>
          if ver' == ver then
            some ({ w with atoms := w.atoms.set i (nv, ver + 1) }.setThread t (k (.bool true)))
          else some (w.setThread t (k (.bool false)))
        | none => fail "swap!: not an atom"
      | none => fail "swap!: not an atom"
    | .atomCasValue a old nv =>
      match refIndex "clojure.lang.Atom" "id" a with
      | some i =>
        match w.atoms[i]? with
        | some (v, ver) =>
          if equiv v old then
            some ({ w with atoms := w.atoms.set i (nv, ver + 1) }.setThread t (k (.bool true)))
          else some (w.setThread t (k (.bool false)))
        | none => fail "compare-and-set!: not an atom"
      | none => fail "compare-and-set!: not an atom"
    | .atomSet a v =>
      match refIndex "clojure.lang.Atom" "id" a with
      | some i =>
        match w.atoms[i]? with
        | some (_, ver) => some ({ w with atoms := w.atoms.set i (v, ver + 1) }.setThread t (k v))
        | none => fail "reset!: not an atom"
      | none => fail "reset!: not an atom"
    | .spawn f =>
      let n := w.threads.length
      let w' := { w with threads := w.threads ++ [call f []] }
      some (w'.setThread t (k (W.futureRef n)))
    | .await x =>
      match refIndex "clojure.core$future_call" "thread" x with
      | some u =>
        if u < w.threads.length then
          match w.thread u with
          | .ok v => some (w.setThread t (k v))
          | .error e => some (w.setThread t (.error e))
          | .eff _ _ => none
        else fail "deref: no such future"
      | none =>
        match refIndex "clojure.core$promise" "id" x with
        | some i =>
          match w.promises[i]? with
          | some (some v) => some (w.setThread t (k v))
          | some none => none
          | none => fail "deref: no such promise"
        | none => fail "deref: not a reference"
    | .promiseNew =>
      let n := w.promises.length
      some ({ w with promises := w.promises ++ [none] }.setThread t (k (W.promiseRef n)))
    | .deliver p v =>
      match refIndex "clojure.core$promise" "id" p with
      | some i =>
        match w.promises[i]? with
        | some none => some ({ w with promises := w.promises.set i (some v) }.setThread t (k p))
        | some (some _) => some (w.setThread t (k .nil))
        | none => fail "deliver: no such promise"
      | none => fail "deliver: not a promise"

/-- Every step any thread can take. -/
def W.next (call : Value → List Value → M Value) (w : W) : List W :=
  (List.range w.threads.length).filterMap (w.step call)

/-- `w'` is reachable from `w`. -/
inductive Reach (call : Value → List Value → M Value) : W → W → Prop
  | refl (w : W) : Reach call w w
  | step {w w₁ w₂ : W} (t : Nat) : Reach call w w₁ → w₁.step call t = some w₂ → Reach call w w₂

/-- Every end of every interleaving within `n` steps: a world no thread can step from (all
finished, or the rest waiting: a deadlock), or one cut at the bound (`false`). -/
def W.outcomes (call : Value → List Value → M Value) : Nat → W → List (W × Bool)
  | 0, w => if (w.next call).isEmpty then [(w, true)] else [(w, false)]
  | n + 1, w =>
    match w.next call with
    | [] => [(w, true)]
    | ws => ws.flatMap (W.outcomes call n)

/-- A world whose only thread runs `(f args)`. -/
def W.start (call : Value → List Value → M Value) (f : Value) (args : List Value) : W :=
  { threads := [call f args] }

/-- How the main thread ended: its value, its error, or `waiting` (it never finished: a deadlock
or the step bound). -/
def W.mainResult (w : W) : Except Err Value :=
  match w.thread 0 with
  | .ok v => .ok v
  | .error e => .error e
  | .eff _ _ => .error (.unsupported "waiting")

/-! ## The outcome list is every run's end

`ReachR` is reachability built from the start. `outcomes_sound`: every finished outcome is
reachable; `outcomes_complete`: when no outcome is cut at the bound, every world a run can end
in is one of them. So a property checked on the list holds for every schedule. -/

inductive ReachR (call : Value → List Value → M Value) : W → W → Prop
  | refl (w : W) : ReachR call w w
  | step {w w₁ w₂ : W} (t : Nat) : w.step call t = some w₁ → ReachR call w₁ w₂ → ReachR call w w₂

/-- No thread can step: every thread finished, or the rest wait. -/
def W.final (call : Value → List Value → M Value) (w : W) : Prop := w.next call = []

theorem mem_next {call : Value → List Value → M Value} {w w₁ : W} {t : Nat}
    (h : w.step call t = some w₁) : w₁ ∈ w.next call := by
  have ht : t < w.threads.length := by
    by_cases hlt : t < w.threads.length
    · exact hlt
    · have : w.thread t = .ok .nil := by
        simp [W.thread, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.threads.length ≤ t)]
      simp [W.step, this] at h
  simp only [W.next, List.mem_filterMap, List.mem_range]
  exact ⟨t, ht, h⟩

theorem outcomes_sound (call : Value → List Value → M Value) :
    ∀ (n : Nat) (w : W) (o : W × Bool), o ∈ w.outcomes call n → ReachR call w o.1 := by
  intro n
  induction n with
  | zero =>
    intro w o ho
    simp only [W.outcomes] at ho
    split at ho <;> (simp at ho; subst ho; exact ReachR.refl w)
  | succ n ih =>
    intro w o ho
    simp only [W.outcomes] at ho
    split at ho
    · simp at ho; subst ho; exact ReachR.refl w
    · obtain ⟨w₁, hw₁, ho₁⟩ := List.mem_flatMap.mp ho
      simp only [W.next, List.mem_filterMap, List.mem_range] at hw₁
      obtain ⟨t, _, hs⟩ := hw₁
      exact ReachR.step t hs (ih w₁ o ho₁)

theorem outcomes_complete (call : Value → List Value → M Value) {w w' : W}
    (h : ReachR call w w') (hf : w'.final call) :
    ∀ n, (∀ o ∈ w.outcomes call n, o.2 = true) → (w', true) ∈ w.outcomes call n := by
  induction h with
  | refl w =>
    intro n _
    unfold W.final at hf
    cases n <;> simp [W.outcomes, hf]
  | @step w0 w1 w2 t hs _ ih =>
    intro n hall
    have hm := mem_next hs
    cases n with
    | zero =>
      have hne : (w0.next call).isEmpty = false := by
        cases hn : w0.next call with
        | nil => rw [hn] at hm; simp at hm
        | cons _ _ => rfl
      have := hall (w0, false) (by simp [W.outcomes, hne])
      simp at this
    | succ n =>
      have hsub : ∀ o ∈ w1.outcomes call n, o ∈ w0.outcomes call (n + 1) := by
        intro o ho
        simp only [W.outcomes]
        split
        · next hn => rw [hn] at hm; simp at hm
        · exact List.mem_flatMap.mpr ⟨w1, hm, ho⟩
      exact hsub _ (ih hf n (fun o ho => hall o (hsub o ho)))

theorem outcomes_final (call : Value → List Value → M Value) :
    ∀ (n : Nat) (w w' : W), (w', true) ∈ w.outcomes call n → w'.final call := by
  intro n
  induction n with
  | zero =>
    intro w w' h
    simp only [W.outcomes] at h
    split at h
    · next hn => simp at h; subst h; unfold W.final; simpa using hn
    · simp at h
  | succ n ih =>
    intro w w' h
    simp only [W.outcomes] at h
    split at h
    · next hn => simp at h; subst h; exact hn
    · obtain ⟨w₁, _, h₁⟩ := List.mem_flatMap.mp h
      exact ih w₁ w' h₁

/-- A property of how the main thread ended, for every schedule: checked on the outcome list
(which must have no run cut at the bound). -/
theorem every_schedule (call : Value → List Value → M Value) (w : W) (n : Nat)
    (P : W → Prop) (hall : ∀ o ∈ w.outcomes call n, o.2 = true ∧ P o.1) :
    ∀ w', ReachR call w w' → w'.final call → P w' := by
  intro w' hr hf
  have hm := outcomes_complete call hr hf n (fun o ho => (hall o ho).1)
  exact (hall _ hm).2

end Clj
