import Clj.World
import Clj.ReaderIO
import Clj.RuntimeProofs
import Clj.SemanticProofs

/-! Kernel-checked environment laws: Clojure's dynamic Var bindings are per-thread, the Var root
and namespace table are shared, and a failed read must not advance the PushbackReader.

The thread model is a function `Nat → World`: pushing a binding on thread `t` updates only `t`,
so another thread's lookups and the shared root are untouched. This is the property a
multi-threaded Clojure process relies on; it does not need the process-wide interleaving model
because the runtime's binding operations are per-thread-functional. The reader model adds the
environment failure case: an I/O fault returns the *same* stream, so no partially consumed form
is observed. -/

namespace Clj

abbrev Threads := Nat → World

def updateFun (tw : Threads) (t : Nat) (v : World) : Threads :=
  fun x => if x = t then v else tw x

def pushThread (tw : Threads) (t : Nat) (pairs : List (String × Value)) : Threads :=
  updateFun tw t (pushBindings (tw t) pairs)

def popThread (tw : Threads) (t : Nat) : Threads :=
  updateFun tw t (popBindings (tw t))

/-- A killed thread loses its dynamic bindings; no shared root or namespace is changed. -/
def killThread (tw : Threads) (t : Nat) : Threads :=
  updateFun tw t { tw t with bindings := [], bindingStack := [] }

theorem pushThread_other (tw : Threads) (t u : Nat) (pairs : List (String × Value))
    (h : u ≠ t) :
    pushThread tw t pairs u = tw u := by
  simp [pushThread, updateFun, h]

theorem popThread_pushThread_same (tw : Threads) (t : Nat)
    (pairs : List (String × Value)) :
    (popThread (pushThread tw t pairs) t) t = tw t := by
  simp [popThread, pushThread, updateFun, popBindings_pushBindings]

theorem pushThread_commute (tw : Threads) (t u : Nat)
    (f g : List (String × Value)) (h : t ≠ u) :
    pushThread (pushThread tw t f) u g = pushThread (pushThread tw u g) t f := by
  funext x
  by_cases hx : x = t
  · subst hx
    simp [pushThread, updateFun, h]
  · by_cases hu : x = u
    · subst hu
      simp [pushThread, updateFun, h, hx]
    · simp [pushThread, updateFun, hx, hu]

theorem pushThread_roots (tw : Threads) (t u : Nat) (pairs : List (String × Value)) :
    (pushThread tw t pairs u).roots = (tw u).roots := by
  by_cases h : u = t
  · subst h
    simp [pushThread, updateFun, pushBindings]
  · simp [pushThread, updateFun, h]

theorem killThread_roots (tw : Threads) (t u : Nat) :
    (killThread tw t u).roots = (tw u).roots := by
  by_cases h : u = t
  · subst h
    simp [killThread, updateFun]
  · simp [killThread, updateFun, h]

theorem killThread_other (tw : Threads) (t u : Nat) (h : u ≠ t) :
    killThread tw t u = tw u := by
  simp [killThread, updateFun, h]

theorem killThread_drops_bindings (tw : Threads) (t : Nat) :
    (killThread tw t t).bindings = [] := by
  simp [killThread, updateFun]

theorem varGet_pushThread_same (tw : Threads) (t : Nat) (v : Value) (k : String) (b : Value)
    (pairs : List (String × Value)) (hk : varKey? v = some k)
    (hb : wfind? pairs k = some b) :
    varGet (pushThread tw t pairs t) v = .ok b := by
  simp [pushThread, updateFun]
  exact varGet_pushBindings (tw t) v k b pairs hk hb

theorem varGet_pushThread_other (tw : Threads) (t u : Nat) (v : Value)
    (pairs : List (String × Value)) (h : u ≠ t) :
    varGet (pushThread tw t pairs u) v = varGet (tw u) v := by
  simp [pushThread, updateFun, h]

theorem varGet_killThread_other (tw : Threads) (t u : Nat) (v : Value) (h : u ≠ t) :
    varGet (killThread tw t u) v = varGet (tw u) v := by
  simp [killThread, updateFun, h]

/-! ## Reader I/O faults

`readFault true` models the environment failing the read: the stream is returned unchanged.
`readFault false` consumes exactly one character. -/

def RStream.readFault (st : RStream) (fault : Bool) : RStream × Option Int :=
  if fault then (st, none)
  else
    let (c, st') := st.read
    (st', some c)

theorem readFault_fault_unchanged (st : RStream) : (st.readFault true).1 = st := by
  rfl

theorem readFault_fault_no_char (st : RStream) : (st.readFault true).2 = none := by
  rfl

theorem readFault_success_pos (st : RStream) (c : Char) (rest : List Char)
    (h : st.chars.drop st.pos = c :: rest) :
    (st.readFault false).1.pos = st.pos + 1 := by
  simp [RStream.readFault, RStream.read, h]

theorem readFault_fault_pos (st : RStream) : (st.readFault true).1.pos = st.pos := by
  rfl

#print axioms pushThread_other
#print axioms popThread_pushThread_same
#print axioms pushThread_commute
#print axioms pushThread_roots
#print axioms killThread_roots
#print axioms killThread_other
#print axioms killThread_drops_bindings
#print axioms varGet_pushThread_same
#print axioms varGet_pushThread_other
#print axioms varGet_killThread_other
#print axioms readFault_fault_unchanged
#print axioms readFault_fault_no_char
#print axioms readFault_success_pos
#print axioms readFault_fault_pos

end Clj
