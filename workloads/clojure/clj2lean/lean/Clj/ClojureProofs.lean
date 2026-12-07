import JavaGen
import ListGen
import MapGen
import CompilerAnalyzeGen
import VectorGen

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

/-- A concrete two-entry map, with the same shape `PersistentArrayMap` stores. -/
def pamTest : Value :=
  .jobj "clojure.lang.PersistentArrayMap"
    [("array", .jarray [.str "a", .long 1, .str "b", .long 2]), ("_meta", .nil)]

/-- Faithful dispatch for the `indexOf` virtual call used by `valAt`/`containsKey`. -/
def pamIndexCall (this : Value) : Value → String → List Value → Run Value
  | _, "indexOf", [k] => Clj.pamIndexOf this k
  | _, _, _ => .error (.external "test dispatch")

/-- Faithful dispatch for `valAt`: the one-argument overload delegates to the two-argument
translated method, whose `indexOf` call uses `pamIndexCall`. -/
def pamValAtCall (this : Value) : Value → String → List Value → Run Value
  | _, "indexOf", [k] => Clj.pamIndexOf this k
  | _, "valAt", [k, nf] => MapGen.PersistentArrayMap_valAt_2 (pamIndexCall this) this [k, nf]
  | _, _, _ => .error (.external "test dispatch")

theorem pamIndexOf_a : Clj.pamIndexOf pamTest (.str "a") = .ok (.long 0) := by
  rfl

theorem pamIndexOf_b : Clj.pamIndexOf pamTest (.str "b") = .ok (.long 2) := by
  rfl

theorem pamIndexOf_missing : Clj.pamIndexOf pamTest (.str "z") = .ok (.long (-1)) := by
  rfl

theorem persistentArrayMap_count_two :
    MapGen.PersistentArrayMap_count (pamIndexCall pamTest) pamTest [] = .ok (.long 2) := by
  rfl

theorem persistentArrayMap_valAt_hit :
    MapGen.PersistentArrayMap_valAt_1 (pamValAtCall pamTest) pamTest [.str "a"] =
      .ok (.long 1) := by
  rfl

theorem persistentArrayMap_valAt_second :
    MapGen.PersistentArrayMap_valAt_2 (pamIndexCall pamTest) pamTest [.str "b", .long 99] =
      .ok (.long 2) := by
  rfl

theorem persistentArrayMap_valAt_miss :
    MapGen.PersistentArrayMap_valAt_2 (pamIndexCall pamTest) pamTest [.str "z", .long 99] =
      .ok (.long 99) := by
  rfl

theorem persistentArrayMap_contains_hit :
    MapGen.PersistentArrayMap_containsKey (pamIndexCall pamTest) pamTest [.str "b"] =
      .ok (.bool true) := by
  rfl

theorem persistentArrayMap_contains_miss :
    MapGen.PersistentArrayMap_containsKey (pamIndexCall pamTest) pamTest [.str "z"] =
      .ok (.bool false) := by
  rfl

def vectorTest : Value :=
  .jobj "clojure.lang.PersistentVector"
    [("cnt", Value.long 3), ("shift", Value.long 5),
     ("root", .jobj "clojure.lang.PersistentVector.Node"
       [("edit", .nil), ("array", Value.jarray (List.replicate 32 Value.nil))]),
     ("tail", Value.jarray [Value.long 1, Value.long 2, Value.long 3]), ("_meta", .nil)]

def vectorIndexCall : Value → String → List Value → Run Value
  | _, "arrayFor", [_] => pure (Value.jarray [Value.long 1, Value.long 2, Value.long 3])
  | _, _, _ => .error (.external "vector test dispatch")

def vectorOpCall : Value → String → List Value → Run Value
  | _, "arrayFor", [_] => pure (Value.jarray [Value.long 1, Value.long 2, Value.long 3])
  | _, "meta", [] => pure .nil
  | _, "tailoff", [] => pure (.long 0)
  | _, "count", [] => pure (.long 3)
  | _, _, _ => .error (.external "vector op test dispatch")

def vectorLarge : Value :=
  .jobj "clojure.lang.PersistentVector"
    [("cnt", Value.long 40), ("shift", Value.long 5),
     ("root", .jobj "clojure.lang.PersistentVector.Node"
       [("edit", .nil), ("array", Value.jarray (List.replicate 32 Value.nil))]),
     ("tail", Value.jarray (List.replicate 8 Value.nil)), ("_meta", .nil)]

theorem persistentVector_tailoff_large :
    VectorGen.PersistentVector_tailoff (VectorGen.javaCall 100) vectorLarge [] =
      .ok (.long 32) := by
  rfl

theorem persistentVector_assocN_tail :
    (VectorGen.PersistentVector_assocN vectorOpCall vectorTest
      [Value.long 0, Value.long 9] >>= fun v => Clj.jfield v "tail") =
      .ok (.jarray [Value.long 9, Value.long 2, Value.long 3]) := by
  rfl

theorem persistentVector_cons_count :
    (VectorGen.PersistentVector_cons vectorOpCall vectorTest [Value.long 4] >>=
      fun v => Clj.jfield v "cnt") = .ok (.long 4) := by
  rfl

theorem persistentVector_pop_count :
    (VectorGen.PersistentVector_pop vectorOpCall vectorTest [] >>=
      fun v => Clj.jfield v "cnt") = .ok (.long 2) := by
  rfl

theorem persistentVector_nth_translated :
    VectorGen.PersistentVector_nth_1 vectorIndexCall vectorTest [Value.long 1] =
      .ok (.long 2) := by
  rfl

theorem persistentVector_count_translated :
    VectorGen.PersistentVector_count vectorIndexCall vectorTest [] = .ok (.long 3) := by
  rfl

def nsTestSym : Value :=
  .jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str "user")]

def nsTest : Value :=
  .jobj "clojure.lang.Namespace"
    [("name", nsTestSym),
     ("mappings", .jobj "java.util.concurrent.atomic.AtomicReference"
       [("value", .mapv [(nsTestSym, Value.long 7)])]),
     ("aliases", .mapv [])]

theorem namespace_getMapping_hit :
    VarGen.Namespace_getMapping (VarGen.javaCall 100) nsTest [nsTestSym] = .ok (.long 7) := by
  rfl

theorem namespace_getMapping_miss :
    VarGen.Namespace_getMapping (VarGen.javaCall 100) nsTest [Value.sym "missing"] =
      .ok .nil := by
  rfl

theorem recurExpr_new_args (call : Value → String → List Value → ARun Value)
    (ll args line col src : Value) :
    ARun.run (do
      let e ← CompilerAnalyzeGen.RecurExpr_new call 100000 [ll, args, line, col, src]
      Clj.jfield e "args") = .ok args := by
  rfl

theorem recurExpr_new_loopLocals (call : Value → String → List Value → ARun Value)
    (ll args line col src : Value) :
    ARun.run (do
      let e ← CompilerAnalyzeGen.RecurExpr_new call 100000 [ll, args, line, col, src]
      Clj.jfield e "loopLocals") = .ok ll := by
  rfl

theorem theVarExpr_new_var (call : Value → String → List Value → ARun Value) (v : Value) :
    ARun.run (do
      let e ← CompilerAnalyzeGen.TheVarExpr_new call 100000 [v]
      Clj.jfield e "var") = .ok v := by
  rfl

theorem defExpr_init_provided (call : Value → String → List Value → ARun Value)
    (src l c v init m dyn : Value) :
    ARun.run (do
      let e ← CompilerAnalyzeGen.DefExpr_new call 100000
        [src, l, c, v, init, m, Value.bool true, dyn]
      Clj.jfield e "initProvided") = .ok (.bool true) := by
  rfl

theorem defExpr_init_absent (call : Value → String → List Value → ARun Value)
    (src l c v init m dyn : Value) :
    ARun.run (do
      let e ← CompilerAnalyzeGen.DefExpr_new call 100000
        [src, l, c, v, init, m, Value.bool false, dyn]
      Clj.jfield e "initProvided") = .ok (.bool false) := by
  rfl

theorem newInstanceMethod_msig_empty
    (call : Value → String → List Value → ARun Value) :
    ARun.run (CompilerAnalyzeGen.NewInstanceMethod_msig call 100000
      [Value.str "m", Value.jarray []]) =
      .ok (Value.vec [Value.str "m", Value.nil]) := by
  rfl

#print axioms newInstanceMethod_msig_empty
#print axioms mapEntry_key_create
#print axioms mapEntry_val_create
#print axioms mapEntry_key_field
#print axioms mapEntry_val_field
#print axioms mapEntry_create_arity
#print axioms persistentList_count_field
#print axioms persistentList_count_three
#print axioms pamIndexOf_a
#print axioms pamIndexOf_b
#print axioms pamIndexOf_missing
#print axioms persistentArrayMap_count_two
#print axioms persistentArrayMap_valAt_hit
#print axioms persistentArrayMap_valAt_second
#print axioms persistentArrayMap_valAt_miss
#print axioms persistentArrayMap_contains_hit
#print axioms persistentArrayMap_contains_miss
#print axioms persistentVector_tailoff_large
#print axioms persistentVector_assocN_tail
#print axioms persistentVector_cons_count
#print axioms persistentVector_pop_count
#print axioms persistentVector_nth_translated
#print axioms persistentVector_count_translated
#print axioms namespace_getMapping_hit
#print axioms namespace_getMapping_miss
#print axioms recurExpr_new_args
#print axioms recurExpr_new_loopLocals
#print axioms theVarExpr_new_var
#print axioms defExpr_init_provided
#print axioms defExpr_init_absent

end Clj
