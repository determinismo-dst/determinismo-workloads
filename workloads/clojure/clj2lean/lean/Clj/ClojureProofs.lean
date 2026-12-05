import JavaGen
import ListGen

/-! Kernel-checked laws of mechanically translated **original Clojure** methods.

These are not statements about the hand-written native model. `MapEntry_create`, `MapEntry_key`,
`MapEntry_val` and `PersistentList_count` are generated from `clojure.lang.MapEntry` and
`clojure.lang.PersistentList` in the pinned Clojure source, so these theorems are about the
translated implementation itself. -/
namespace Clj

theorem mapEntry_key_create (call : Value → String → List Value → Run Value) (k v : Value) :
    (do let e ← JavaGen.MapEntry_create call [k, v]
        JavaGen.MapEntry_key call e []) = .ok k := by
  rfl

theorem mapEntry_val_create (call : Value → String → List Value → Run Value) (k v : Value) :
    (do let e ← JavaGen.MapEntry_create call [k, v]
        JavaGen.MapEntry_val call e []) = .ok v := by
  rfl

theorem mapEntry_key_field (call : Value → String → List Value → Run Value) (k v : Value) :
    JavaGen.MapEntry_key call
      (.jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]) [] = .ok k := by
  rfl

theorem mapEntry_val_field (call : Value → String → List Value → Run Value) (k v : Value) :
    JavaGen.MapEntry_val call
      (.jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]) [] = .ok v := by
  rfl

theorem mapEntry_create_arity (call : Value → String → List Value → Run Value) (k : Value) :
    JavaGen.MapEntry_create call [k] =
      .error (.arity "clojure.lang.MapEntry/create" 1) := by
  rfl

theorem persistentList_count_field
    (call : Value → String → List Value → Run Value) (this : Value) :
    ListGen.PersistentList_count call this [] = Clj.jfield this "_count" := by
  rfl

theorem persistentList_count_three
    (call : Value → String → List Value → Run Value) :
    ListGen.PersistentList_count call
      (.jobj "clojure.lang.PersistentList" [("_count", .long 3)]) [] = .ok (.long 3) := by
  rfl

#print axioms mapEntry_key_create
#print axioms mapEntry_val_create
#print axioms mapEntry_key_field
#print axioms mapEntry_val_field
#print axioms mapEntry_create_arity
#print axioms persistentList_count_field
#print axioms persistentList_count_three

end Clj
