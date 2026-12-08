import Clj.Rt

/-! The first kernel theorems: the checked-long path and the hash primitives. These are about
the hand-modelled runtime that the translated Clojure and Java run on; the compiler's own
theorems come after the reader/analyzer are translated. -/
namespace Clj

theorem checked_in_range {what : String} {n : Int}
    (h1 : longMin ≤ n) (h2 : n ≤ longMax) :
    checked what n = .ok (.long n) := by
  unfold checked
  have hb : (decide (n < longMin) || decide (n > longMax)) = false := by
    simp [Int.not_lt]
    omega
  simp [hb]
  rfl

theorem checked_overflow_low {what : String} {n : Int} (h : n < longMin) :
    checked what n = .error (.overflow what) := by
  unfold checked
  have hb : (decide (n < longMin) || decide (n > longMax)) = true := by
    simp
    omega
  simp [hb]

theorem i32_wrap_max : i32 2147483648 = -2147483648 := by
  decide

theorem i32_wrap_min : i32 (-2147483649) = 2147483647 := by
  decide

theorem murmur_zero : murmurHashInt 0 = 0 := by
  rfl

theorem murmur_one : murmurHashInt 1 = -68075478 := by
  decide

theorem string_hash_abc : stringHash "abc" = 96354 := by
  decide

theorem murmur_unencoded_a : murmurHashUnencodedChars "a" = 1867108634 := by
  decide

end Clj

#print axioms Clj.checked_in_range
#print axioms Clj.checked_overflow_low
#print axioms Clj.i32_wrap_max
#print axioms Clj.i32_wrap_min
#print axioms Clj.murmur_zero
#print axioms Clj.murmur_one
#print axioms Clj.string_hash_abc
#print axioms Clj.murmur_unencoded_a
