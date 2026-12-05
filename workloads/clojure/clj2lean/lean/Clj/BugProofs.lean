import Clj.Rt
import Clj.World

/-! Kernel-checked counterexamples that expose model/translation gaps.

Each theorem states what the Lean model actually does. The comment records the JVM/Clojure
behavior it diverges from, so the proof itself is the bug report. -/
namespace Clj

/-- Clojure's `(count "😀")` is 2 (UTF-16 code units); the Lean string model counts code points. -/
theorem countV_emoji_one : countV (.str "😀") = .ok (.long 1) := by
  rfl

/-- Java `String.length` is 2 for this string, but the model has length 1. -/
theorem emoji_length_one : ("😀".length : Nat) = 1 := by
  decide

/-- `String.charAt` throws on out-of-bounds; `stringCharAt` returns -1. -/
theorem stringCharAt_oob : stringCharAt "a" 5 = -1 := by
  decide

/-- The low surrogate of "😀" is at Java index 1; the model sees only one code point. -/
theorem stringCharAt_emoji_low : stringCharAt "😀" 1 = -1 := by
  decide

/-- `(nth "ab" 0)` is the character \a in Clojure; the model returns the code unit 97. -/
theorem nthV_string_returns_code : nthV (.str "ab") (.long 0) = .ok (.long 97) := by
  rfl

/-- `(first "ab")` is the character \a in Clojure; the model returns 97. -/
theorem firstV_string_returns_code : firstV (.str "ab") = .ok (.long 97) := by
  rfl

/-- Thread-binding push/pop is not stack-like: popping clears all bindings instead of restoring
the previous frame. -/
theorem popBindings_clears_previous (w : World) (b : List (String × Value)) :
    (popBindings (pushBindings w b)).bindings = [] := by
  rfl

/-- `first` on "😀" should yield the high surrogate (a UTF-16 code unit); the model yields the
Unicode code point 128512. -/
theorem firstV_emoji_code_point : firstV (.str "😀") = .ok (.long 128512) := by
  rfl

/-- `assoc` on a vector works in Clojure `(assoc [1] 0 2) => [2]`; the native branch only
supports maps. -/
theorem assocV_vec_error :
    assocV (.vec [.long 1]) (.long 0) (.long 2) = .error (.type "assoc") := by
  rfl

/-- `(get '(1 2) 0)` is nil in Clojure; the model errors. -/
theorem getV_list_error :
    getV (.lst [.long 1, .long 2]) (.long 0) = .error (.type "get") := by
  rfl

/-- `(rest "ab")` is a seq of characters in Clojure; the model errors. -/
theorem restV_string_error : restV (.str "ab") = .error (.type "rest") := by
  rfl

/-- `conj` on a map with a real `MapEntry` works in Clojure; the native map branch only
accepts a two-element vector. -/
theorem conjV_mapEntry_error :
    conjV (.mapv []) (.jobj "clojure.lang.MapEntry"
      [("key", Value.str "k"), ("val", Value.long 1)]) =
      .error (.type "conj on a map expects an entry") := by
  rfl

/-- `get` on a translated `PersistentArrayMap` object is unmodeled natively. -/
theorem getV_pam_error :
    getV (.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray [])])
      (Value.str "k") = .error (.type "get") := by
  rfl

/-- `assoc` on a translated `PersistentArrayMap` object is unmodeled natively. -/
theorem assocV_pam_error :
    assocV (.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray [])])
      (Value.str "k") (Value.long 1) = .error (.type "assoc") := by
  rfl

/-- `dissoc` on a translated `PersistentArrayMap` object is unmodeled natively. -/
theorem dissocV_pam_error :
    dissocV (.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray [])])
      (Value.str "k") = .error (.type "dissoc") := by
  rfl

/-- `contains?` on a translated `PersistentArrayMap` object is unmodeled natively. -/
theorem containsV_pam_error :
    containsV (.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray [])])
      (Value.str "k") = .error (.type "contains?") := by
  rfl

/-- `keys` on a translated `PersistentArrayMap` object is unmodeled natively. -/
theorem keysV_pam_error :
    keysV (.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray [])]) =
      .error (.type "keys") := by
  rfl

/-- `count` on a translated `PersistentArrayMap` object is unmodeled natively. -/
theorem countV_pam_error :
    countV (.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray [])]) =
      .error (.type "count") := by
  rfl

/-- `first` on a translated `PersistentArrayMap` object is unmodeled natively. -/
theorem firstV_pam_error :
    firstV (.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray [])]) =
      .error (.type "first") := by
  rfl

#print axioms nthV_string_returns_code
#print axioms firstV_string_returns_code
#print axioms popBindings_clears_previous
#print axioms countV_emoji_one
#print axioms firstV_emoji_code_point
#print axioms assocV_vec_error
#print axioms getV_list_error
#print axioms restV_string_error
#print axioms stringCharAt_oob
#print axioms conjV_mapEntry_error
#print axioms getV_pam_error
#print axioms assocV_pam_error

end Clj
