import JGenBifurcan

/-!
# Theorems about bifurcan, from its translated source

bifurcan (lacuna/bifurcan at fd02488) translated whole by java2lean (`JGenBifurcan`), with
`java2lean/tests/bifurcan/BTiny.java`'s static methods run on one thread to their end and checked
by the kernel (`decide +kernel`: no compiled code is trusted). Each statement is about bifurcan's
own Java, translated, run on the modeled JVM (the world's heap, `Clj/Java.lean`, `Clj/Jdk.lean`);
the same runs agree with the JVM (`java2lean/tests/run.sh bifurcan`).

The quantified statements are proved over a range of inputs, one kernel run per input, each its
own declaration (a run takes the kernel a few GB; one at a time keeps that bounded).
-/

set_option Elab.async false

namespace BifurcanTheorems

open Clj

/-- A static method of the translation, run on one thread to its end. -/
def runStatic (cls sig : String) (args : List Value) (fuel : Nat := 100000) : Except Err Value :=
  match JGenBifurcan.methodId cls sig with
  | some id =>
    let call := JGenBifurcan.call fuel
    (Java.runSolo call ({ threads := [] } : W) (call (Value.closure id []) args) fuel).2
  | none => .error (.unsupported s!"no {cls}.{sig}")

def returnsLong (r : Except Err Value) (n : Int) : Bool :=
  match r with
  | .ok (.long m) => m == n
  | _ => false

def returnsBool (r : Except Err Value) (b : Bool) : Bool :=
  match r with
  | .ok (.bool c) => c == b
  | _ => false

/-! ## A key put in a `Map` is found with its value

For keys -2..5, into a map that has 1 and 3 already (with other values). -/

def putGetAt (k : Int) : Bool :=
  returnsLong (runStatic "BTiny" "putGet(long,long)" [.long k, .long 42]) 42

theorem put_get_m2 : putGetAt (-2) = true := by decide +kernel
theorem put_get_m1 : putGetAt (-1) = true := by decide +kernel
theorem put_get_0 : putGetAt (0) = true := by decide +kernel
theorem put_get_1 : putGetAt (1) = true := by decide +kernel
theorem put_get_2 : putGetAt (2) = true := by decide +kernel
theorem put_get_3 : putGetAt (3) = true := by decide +kernel
theorem put_get_4 : putGetAt (4) = true := by decide +kernel
theorem put_get_5 : putGetAt (5) = true := by decide +kernel

theorem put_get (k : Int) (h1 : -2 ≤ k) (h2 : k < 6) :
    returnsLong (runStatic "BTiny" "putGet(long,long)" [.long k, .long 42]) 42 = true := by
  have h : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact put_get_m2
  · exact put_get_m1
  · exact put_get_0
  · exact put_get_1
  · exact put_get_2
  · exact put_get_3
  · exact put_get_4
  · exact put_get_5

/-! ## Removing a key

Of a `Map` with keys 0..4: removing one leaves four entries and not it (`size * 10 + contains`
is 40); removing an absent key (5) leaves all five (50). -/

def removeAt (k : Nat) : Bool := returnsLong (runStatic "BTiny" "removeOne(long)" [.long k]) 40

theorem remove_one_0 : removeAt 0 = true := by decide +kernel
theorem remove_one_1 : removeAt 1 = true := by decide +kernel
theorem remove_one_2 : removeAt 2 = true := by decide +kernel
theorem remove_one_3 : removeAt 3 = true := by decide +kernel
theorem remove_one_4 : removeAt 4 = true := by decide +kernel

theorem remove_one (k : Nat) (h : k < 5) :
    returnsLong (runStatic "BTiny" "removeOne(long)" [.long k]) 40 = true := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact remove_one_0
  · exact remove_one_1
  · exact remove_one_2
  · exact remove_one_3
  · exact remove_one_4

theorem remove_absent : returnsLong (runStatic "BTiny" "removeOne(long)" [.long 5]) 50 = true := by
  decide +kernel

/-! ## A linear map, forked, is the persistent one

`n` puts on a linear (transient) `Map`, then `forked()`, equal the same `n` puts on persistent
maps (bifurcan's `equals`, through its stream-based `Maps.equals`), for n = 0..3. -/

def linearAt (n : Nat) : Bool := returnsBool (runStatic "BTiny" "linearIsPersistent(long)" [.long n]) true

theorem linear_0 : linearAt 0 = true := by decide +kernel
theorem linear_1 : linearAt 1 = true := by decide +kernel
theorem linear_2 : linearAt 2 = true := by decide +kernel
theorem linear_3 : linearAt 3 = true := by decide +kernel

theorem linear_is_persistent (n : Nat) (h : n < 4) :
    returnsBool (runStatic "BTiny" "linearIsPersistent(long)" [.long n]) true = true := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact linear_0
  · exact linear_1
  · exact linear_2
  · exact linear_3

/-! ## Collisions, lists -/

/-- Four keys whose hashes collide two ways (`k % 2`) stay apart: four entries, each its own
value (`size * 1000 + Σ (k + 100)`). -/
theorem collisions : returnsLong (runStatic "BTiny" "collisions()" []) 4406 = true := by
  decide +kernel

/-- `List`: appends at both ends, indexed. -/
theorem list_ends : returnsLong (runStatic "BTiny" "listEnds()" []) 406 = true := by
  decide +kernel

/-! ## A slice `[a, 6)` of a 10-element `List` has `6 - a` elements, for a = 0..3 -/

def sliceAt (a : Nat) : Bool :=
  returnsLong (runStatic "BTiny" "sliceSize(long,long)" [.long a, .long 6]) (6 - (a : Int))

theorem slice_0 : sliceAt 0 = true := by decide +kernel
theorem slice_1 : sliceAt 1 = true := by decide +kernel
theorem slice_2 : sliceAt 2 = true := by decide +kernel
theorem slice_3 : sliceAt 3 = true := by decide +kernel

theorem slice_size (a : Nat) (h : a < 4) :
    returnsLong (runStatic "BTiny" "sliceSize(long,long)" [.long a, .long 6]) (6 - (a : Int)) = true := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3

end BifurcanTheorems
