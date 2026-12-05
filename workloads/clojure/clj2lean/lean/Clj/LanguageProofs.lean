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

end Clj
