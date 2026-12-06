import Clj.Rt
import Clj.World
import Clj.CompilerState
import Clj.ExprEval

/-! Kernel-checked properties of the translated language slices: explicit local-frame
environments, parameter ordering, World-backed bindings, and primitive runtime operations. -/
namespace Clj

/-! ## Local frames -/

theorem lxLookup_extend_same (env : LocalEnv) (idx : Nat) (v : Value) :
    lxLookup (lxExtend env idx v) idx = some v := by
  simp [lxLookup, lxExtend]

theorem lxLookup_extend_other (env : LocalEnv) (idx other : Nat) (v : Value)
    (h : idx ≠ other) :
    lxLookup (lxExtend env idx v) other = lxLookup env other := by
  simp [lxLookup, lxExtend, h]

theorem sortParams_two (p q : Value) (h : paramIdx p ≤ paramIdx q) :
    sortParams [p, q] = [p, q] := by
  simp [sortParams, insertParam, h]

theorem sortParams_two_swap (p q : Value) (h : paramIdx q < paramIdx p) :
    sortParams [p, q] = [q, p] := by
  have hp : ¬ paramIdx p ≤ paramIdx q := by omega
  simp [sortParams, insertParam, hp]

theorem register_nextLocal (st : CState) (sym : String) (isArg : Bool) :
    (st.registerLocal sym isArg).2.nextLocal = st.nextLocal + 1 := by
  rfl

theorem lookup_register_other (st : CState) (sym other : String) (isArg : Bool)
    (h : sym ≠ other) :
    (st.registerLocal sym isArg).2.lookup other = st.lookup other := by
  simp [CState.registerLocal, CState.lookup, h]

/-! ## World bindings -/

theorem wfind_cons_same (xs : List (String × Value)) (k : String) (v : Value) :
    wfind? ((k, v) :: xs) k = some v := by
  simp [wfind?]

theorem wfind_wassoc_empty (k : String) (v : Value) :
    wfind? (wassoc [] k v) k = some v := by
  simp [wassoc, wfind?]

/-! ## Runtime primitives -/

theorem countV_nil : countV .nil = .ok (.long 0) := rfl

theorem countV_vec (xs : List Value) : countV (.vec xs) = .ok (.long xs.length) := rfl

theorem countV_lst (xs : List Value) : countV (.lst xs) = .ok (.long xs.length) := rfl

theorem countV_map (xs : List (Value × Value)) :
    countV (.mapv xs) = .ok (.long xs.length) := rfl

theorem truthy_nil : truthy .nil = false := rfl

theorem truthy_false : truthy (.bool false) = false := rfl

theorem truthy_zero : truthy (.long 0) = true := rfl

theorem stringCharAt_b : stringCharAt "abc" 1 = 98 := by decide

theorem stringIndexOf_dot : stringIndexOfChar "a.b" 46 = 1 := by decide

theorem stringLastIndexOf_dot : stringLastIndexOf "a.b.c" 46 = 3 := by decide

#print axioms lxLookup_extend_same
#print axioms lxLookup_extend_other
#print axioms sortParams_two
#print axioms sortParams_two_swap
#print axioms register_nextLocal
#print axioms lookup_register_other
#print axioms wfind_cons_same
#print axioms wfind_wassoc_empty
#print axioms countV_nil
#print axioms countV_vec
#print axioms countV_lst
#print axioms countV_map
theorem isPosDigitV_one : isPosDigitV (.str "1") = .bool true := by rfl

theorem isPosDigitV_zero : isPosDigitV (.str "0") = .bool false := by rfl

theorem classNameV_class :
    classNameV (.jobj "java.lang.Class" [("name", .str "java.lang.String")]) =
      .str "java.lang.String" := by rfl

theorem withValueContext_ok (label : String) (v x : Value) (st : CState) :
    ARun.withValueContext label v (pure x) st = .ok (x, st) := by rfl

theorem maybeArrayClassV_String :
    ARun.run (ARun.maybeArrayClassV
      (.jobj "clojure.lang.Symbol" [("ns", .str "String"), ("name", .str "1")])) =
      .ok (.jobj "java.lang.Class" [("name", .str "[String")]) := by rfl

theorem mapEntrySetV_single :
    Clj.mapEntrySetV (.mapv [(.kw "a", .long 1)]) =
      .ok (.lst [.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)]]) := by
  rfl

theorem setLoopLocals_get :
    ARun.run (do
      let _ ← ARun.setLoopLocals (.vec [.long 1])
      ARun.getLoopLocals) = .ok (.vec [.long 1]) := by
  rfl

theorem popBindingsV_empty :
    ARun.run ARun.popBindingsV = .ok .nil := by
  rfl

#print axioms mapEntrySetV_single
theorem recurLoopLocalsFor_current :
    ARun.run (do
      let _ ← ARun.setLoopLocals (.vec [.long 1])
      ARun.recurLoopLocalsFor 1) = .ok (.vec [.long 1]) := by
  rfl

theorem recurLoopLocalsFor_fallback :
    ARun.run (do
      let _ ← ARun.setLoopLocals (.vec [.long 1])
      ARun.recurLoopLocalsFor 3) = .ok (.vec [.long 1]) := by
  rfl

theorem recurLoopLocalsFor_stack :
    ARun.run (ARun.recurLoopLocalsFor 2)
      { loopLocals := .vec [.long 1],
        loopLocalsStack := [.vec [.long 2, .long 3]] } =
      .ok (.vec [.long 2, .long 3]) := by
  rfl

theorem pushLoop_pop :
    ARun.run (do
      let _ ← ARun.setLoopLocals (Value.vec [.long 0])
      let _ ← ARun.pushBindingsV (.mapv [(.kw "LOOP_LOCALS", Value.vec [.long 1])])
      let mid ← ARun.getLoopLocals
      let _ ← ARun.popBindingsV
      let after ← ARun.getLoopLocals
      pure (Value.vec [mid, after])) =
      .ok (Value.vec [Value.vec [.long 1], Value.vec [.long 0]]) := by
  rfl

theorem findMethodsV_empty :
    ARun.run (ARun.findMethodsV (.str "m") (.long 0) (.mapv [])) =
      .ok (.mapv []) := by
  rfl

theorem subvecV_slice :
    Clj.subvecV (.vec [.long 0, .long 1, .long 2]) (.long 1) (.long 3) =
      .ok (.vec [.long 1, .long 2]) := by
  rfl

theorem findMethodsV_single :
    ARun.run (ARun.findMethodsV (.str "deref") (.long 0)
      (.mapv [(.vec [.sym "deref"],
        .jobj "java.lang.reflect.Method"
          [("name", .sym "deref"), ("parameterTypes", .jarray []),
           ("returnType", .jobj "java.lang.Class" [("name", .str "java.lang.Object")]),
           ("exceptionTypes", .jarray [])])])) =
      .ok (.mapv [(.vec [.sym "deref"],
        .jobj "java.lang.reflect.Method"
          [("name", .sym "deref"), ("parameterTypes", .jarray []),
           ("returnType", .jobj "java.lang.Class" [("name", .str "java.lang.Object")]),
           ("exceptionTypes", .jarray [])])]) := by
  rfl

#print axioms findMethodsV_single
#print axioms findMethodsV_empty
#print axioms subvecV_slice
#print axioms pushLoop_pop
#print axioms recurLoopLocalsFor_stack
#print axioms recurLoopLocalsFor_current
#print axioms recurLoopLocalsFor_fallback
#print axioms setLoopLocals_get
#print axioms popBindingsV_empty
#print axioms maybeArrayClassV_String
#print axioms isPosDigitV_one
#print axioms isPosDigitV_zero
#print axioms classNameV_class
#print axioms withValueContext_ok
#print axioms truthy_nil
#print axioms truthy_false
#print axioms truthy_zero
#print axioms stringCharAt_b
#print axioms stringIndexOf_dot
#print axioms stringLastIndexOf_dot

end Clj
