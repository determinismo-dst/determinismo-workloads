import Clj.Rt
import Clj.World

/-! Kernel-checked laws of the **real Clojure/JVM semantics** after the runtime fixes.

These are the properties the earlier "bug proof" theorems were documenting as divergences. They
now hold in the model and are checked against the JVM by `tests/runtime_diff.py` (35/35). Every
theorem is about observable Clojure behavior, not about an acknowledged model gap. -/

set_option maxRecDepth 100000

namespace Clj

/-! ## Strings: UTF-16 code units and Character values -/

theorem countV_emoji_two : countV (.str "😀") = .ok (.long 2) := by
  rfl

theorem countV_ascii_three : countV (.str "abc") = .ok (.long 3) := by
  rfl

theorem firstV_map_empty : firstV (.mapv []) = .ok .nil := by
  rfl

theorem firstV_map_singleton_mapEntry :
    firstV (.mapv [(.kw "a", .long 1)]) =
      .ok (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)]) := by
  rfl

theorem firstV_string_character :
    firstV (.str "ab") = .ok (.jobj "java.lang.Character" [("value", .long 97)]) := by
  rfl

theorem restV_string_characters :
    restV (.str "ab") = .ok (.lst [.jobj "java.lang.Character" [("value", .long 98)]]) := by
  rfl

theorem nthV_string_character :
    nthV (.str "ab") (.long 1) =
      .ok (.jobj "java.lang.Character" [("value", .long 98)]) := by
  rfl

theorem getV_string_character :
    getV (.str "ab") (.long 0) =
      .ok (.jobj "java.lang.Character" [("value", .long 97)]) := by
  rfl

theorem getV_string_out_of_bounds : getV (.str "ab") (.long 5) = .ok .nil := by
  rfl

theorem stringCharAt_utf16_low_surrogate : stringCharAt "😀" 1 = 0xDE00 := by
  decide

theorem nextV_string_characters :
    nextV (.str "ab") = .ok (.lst [.jobj "java.lang.Character" [("value", .long 98)]]) := by
  rfl

theorem secondV_string_character :
    secondV (.str "ab") = .ok (.jobj "java.lang.Character" [("value", .long 98)]) := by
  rfl

theorem nthV_nil : nthV .nil (.long 0) = .ok .nil := by
  rfl

theorem nthOrV_nil_default :
    nthOrV .nil (.long 0) (.kw "d") = .ok (.kw "d") := by
  rfl

theorem countV_nil : countV .nil = .ok (.long 0) := by
  rfl

theorem seqV_vector :
    seqV (.vec [.long 1, .long 2]) = .ok (.lst [.long 1, .long 2]) := by
  rfl

theorem seqV_list :
    seqV (.lst [.long 1, .long 2]) = .ok (.lst [.long 1, .long 2]) := by
  rfl

/-! ## Vectors, lists, maps -/

theorem getV_vector_index :
    getV (.vec [.long 10, .long 20]) (.long 1) = .ok (.long 20) := by
  rfl

theorem assocV_vector_set :
    assocV (.vec [.long 10, .long 20]) (.long 0) (.long 99) =
      .ok (.vec [.long 99, .long 20]) := by
  rfl

theorem assocV_vector_append :
    assocV (.vec [.long 10, .long 20]) (.long 2) (.long 30) =
      .ok (.vec [.long 10, .long 20, .long 30]) := by
  rfl

theorem getV_list_returns_nil :
    getV (.lst [.long 10, .long 20]) (.long 0) = .ok .nil := by
  rfl

theorem conjV_list_prepends :
    conjV (.lst [.long 1, .long 2]) (.long 0) =
      .ok (.lst [.long 0, .long 1, .long 2]) := by
  rfl

theorem restV_list_tail :
    restV (.lst [.long 1, .long 2]) = .ok (.lst [.long 2]) := by
  rfl

theorem conjV_map_vector_inserts :
    conjV (.mapv [(.kw "a", .long 1)]) (.vec [.kw "b", .long 2]) =
      .ok (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]) := by
  rfl

theorem conjV_map_entry_inserts :
    conjV (.mapv [(.kw "a", .long 1)])
      (.jobj "clojure.lang.MapEntry" [("_key", .kw "b"), ("_val", .long 2)]) =
      .ok (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]) := by
  rfl

theorem conjV_map_replaces :
    conjV (.mapv [(.kw "a", .long 1)]) (.vec [.kw "a", .long 7]) =
      .ok (.mapv [(.kw "a", .long 7)]) := by
  rfl

theorem assocV_map_replaces :
    assocV (.mapv [(.kw "a", .long 1)]) (.kw "a") (.long 2) =
      .ok (.mapv [(.kw "a", .long 2)]) := by
  rfl

theorem keysV_empty_is_nil : keysV (.mapv []) = .ok .nil := by
  rfl

theorem countV_map_entry_two :
    countV (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)]) =
      .ok (.long 2) := by
  rfl

theorem equiv_symbol_sym_jobj :
    equiv (.sym "x") (symbolNew none "x") = true := by
  rfl

theorem equiv_map_entry_vector :
    equiv (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)])
      (.vec [.kw "a", .long 1]) = true := by
  rfl

theorem getV_map_entry_first :
    getV (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)]) (.long 0) =
      .ok (.kw "a") := by
  rfl

/-! ## Translated PersistentArrayMap objects -/

def pamAB : Value :=
  .jobj "clojure.lang.PersistentArrayMap"
    [("array", .jarray [.kw "a", .long 1, .kw "b", .long 2]), ("_meta", .nil)]

theorem countV_pam_two : countV pamAB = .ok (.long 2) := by
  rfl

theorem getV_pam_a : getV pamAB (.kw "a") = .ok (.long 1) := by
  rfl

theorem containsV_pam_b : containsV pamAB (.kw "b") = .ok (.bool true) := by
  rfl

theorem keysV_pam : keysV pamAB = .ok (.lst [.kw "a", .kw "b"]) := by
  rfl

theorem assocV_pam_adds :
    (do let m ← assocV pamAB (.kw "c") (.long 3)
        getV m (.kw "c")) = .ok (.long 3) := by
  rfl

theorem dissocV_pam_removes :
    (do let m ← dissocV pamAB (.kw "a")
        countV m) = .ok (.long 1) := by
  rfl

theorem equiv_pam_map :
    equiv pamAB (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]) = true := by
  rfl

/-! ## `hash` (Util.hasheq): exact JVM values -/

theorem hashV_long : hashV (.long 42) = .long 1871679806 := by
  rfl

theorem hashV_string : hashV (.str "abc") = .long 74834163 := by
  rfl

theorem hashV_keyword : hashV (.kw "a") = .long (-2123407586) := by
  rfl

theorem hashV_symbol : hashV (.sym "a") = .long (-482876059) := by
  rfl

theorem hashV_vector : hashV (.vec [.long 1, .long 2]) = .long 156247261 := by
  rfl

theorem hashV_list : hashV (.lst [.long 1, .long 2]) = .long 156247261 := by
  rfl

theorem hashV_map : hashV (.mapv [(.kw "a", .long 1)]) = .long 1772842048 := by
  rfl

theorem hashV_set : hashV (.setv [.long 1, .long 2]) = .long 460223544 := by
  rfl

theorem hashV_double : hashV (.double 1.5) = .long 1073217536 := by
  rfl

/-! ## Dynamic bindings: push/pop is a stack -/

theorem popBindings_pushBindings (w : World) (pairs : List (String × Value)) :
    popBindings (pushBindings w pairs) = w := by
  cases w
  simp [pushBindings, popBindings]

theorem world_push_bindings_lookup (w : World) (k : String) (b : Value)
    (pairs : List (String × Value)) (h : wfind? pairs k = some b) :
    wfind? (pushBindings w pairs).bindings k = some b := by
  simp [pushBindings, h]

#print axioms countV_emoji_two
#print axioms countV_ascii_three
#print axioms firstV_string_character
#print axioms restV_string_characters
#print axioms nthV_string_character
#print axioms getV_string_character
#print axioms getV_string_out_of_bounds
#print axioms stringCharAt_utf16_low_surrogate
#print axioms getV_vector_index
#print axioms assocV_vector_set
#print axioms assocV_vector_append
#print axioms getV_list_returns_nil
#print axioms conjV_list_prepends
#print axioms restV_list_tail
#print axioms conjV_map_vector_inserts
#print axioms conjV_map_entry_inserts
#print axioms conjV_map_replaces
#print axioms assocV_map_replaces
#print axioms keysV_empty_is_nil
#print axioms countV_map_entry_two
#print axioms equiv_symbol_sym_jobj
#print axioms equiv_map_entry_vector
#print axioms getV_map_entry_first
#print axioms countV_pam_two
#print axioms getV_pam_a
#print axioms containsV_pam_b
#print axioms keysV_pam
#print axioms assocV_pam_adds
#print axioms dissocV_pam_removes
#print axioms equiv_pam_map
#print axioms popBindings_pushBindings
#print axioms world_push_bindings_lookup

#print axioms nextV_string_characters
#print axioms secondV_string_character
#print axioms nthV_nil
#print axioms nthOrV_nil_default
#print axioms seqV_vector
#print axioms seqV_list
#print axioms countV_nil

#print axioms hashV_long
#print axioms hashV_string
#print axioms hashV_keyword
#print axioms hashV_symbol
#print axioms hashV_vector
#print axioms hashV_list
#print axioms hashV_map
#print axioms hashV_set
#print axioms hashV_double

#print axioms firstV_map_empty
#print axioms firstV_map_singleton_mapEntry

end Clj
