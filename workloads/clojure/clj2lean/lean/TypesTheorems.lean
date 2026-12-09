import GenTypes

/-!
# Theorems over translated protocol code, for every input

`examples/types.clj`, translated (`GenTypes`): the protocol `Shape` is extended to `Long` and
`nil`, implemented inline by the record `Rect` and the type `Sq`. These hold for every value of
the free variables, not on a list of cases: Lean unfolds the dispatcher, the class chain and the
implementation down to the result.
-/

namespace TypesTheorems

open Clj

def call : Value → List Value → M Value := GenTypes.call 100000

def fnOf (name : String) : Value := .closure ((GenTypes.lookup name).getD 0) []

/-- `(area n)` is `n` for every long: `extend-protocol Shape Long (area [n] n)`. -/
theorem area_long (n : Int) : call (fnOf "types/area") [.long n] = .ok (.long n) := rfl

/-- `(area nil)` is 0 (`extend-protocol Shape nil`). -/
theorem area_nil : call (fnOf "types/area") [.nil] = .ok (.long 0) := rfl

/-- `(scale nil k)` is `nil` for every `k`. -/
theorem scale_nil (k : Value) : call (fnOf "types/scale") [.nil, k] = .ok .nil := rfl

/-- `(area s)` throws `IllegalArgumentException` for every string `s`: no implementation. -/
theorem area_string_no_impl (s : String) :
    ∃ e, call (fnOf "types/area") [.str s] = .error (.thrown e) ∧
      Clj.className e = "java.lang.IllegalArgumentException" := ⟨_, rfl, rfl⟩

/-- `(scale n k)` on longs (`(* n k)`, Numbers.multiply) is the product when it fits in a long,
and an overflow when it is above: for every `n` and `k`. -/
theorem scale_long (n k : Int) :
    call (fnOf "types/scale") [.long n, .long k] = Prog.ofRun (checked "long multiply" (n * k)) := rfl

theorem scale_long_in_range (n k : Int) (lo : longMin ≤ n * k) (hi : n * k ≤ longMax) :
    call (fnOf "types/scale") [.long n, .long k] = .ok (.long (n * k)) := by
  rw [scale_long, checked_in_range lo hi]
  rfl

theorem scale_long_overflow (n k : Int) (hi : longMax < n * k) :
    call (fnOf "types/scale") [.long n, .long k] = .error (.overflow "long multiply") := by
  rw [scale_long]
  unfold checked
  have : (decide (n * k < longMin) || decide (n * k > longMax)) = true := by
    simp [show n * k > longMax from hi]
  simp [this]
  rfl

end TypesTheorems

#print axioms TypesTheorems.area_long
#print axioms TypesTheorems.area_nil
#print axioms TypesTheorems.scale_nil
#print axioms TypesTheorems.area_string_no_impl
#print axioms TypesTheorems.scale_long_in_range
#print axioms TypesTheorems.scale_long_overflow
