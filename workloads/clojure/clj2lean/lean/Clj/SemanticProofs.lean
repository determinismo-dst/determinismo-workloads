import Clj.LanguageProofs
import Clj.Reader

/-! Kernel-checked semantic properties of the translated Clojure slices.  This module goes
beyond the smoke-test lemmas in `Clj.LanguageProofs`: the local-frame encoding round-trips,
parameter sorting is a sorted permutation, World assoc/namespace/Var operations agree with the
lookup they are observed through, and several total runtime primitives have their expected
laws.  Everything here is proved from total definitions; no placeholders or extra axioms. -/
namespace Clj

/-! ## Local frames: encoding round-trip -/

theorem lxEnvFromValue_lxEnvToValue (env : LocalEnv) :
    lxEnvFromValue (lxEnvToValue env) = env := by
  induction env with
  | nil => rfl
  | cons pair rest ih =>
      obtain ⟨i, v⟩ := pair
      simp only [lxEnvToValue, lxEnvFromValue, asVec, List.map_cons, List.filterMap_cons,
        Int.toNat_natCast]
      change (i, v) :: lxEnvFromValue (lxEnvToValue rest) = (i, v) :: rest
      rw [ih]

theorem lxLookup_envToValue (env : LocalEnv) (idx : Nat) :
    lxLookup (lxEnvFromValue (lxEnvToValue env)) idx = lxLookup env idx := by
  rw [lxEnvFromValue_lxEnvToValue]

theorem lxLookup_nested_shadow (env : LocalEnv) (i j : Nat) (a b : Value) (h : i ≠ j) :
    lxLookup (lxExtend (lxExtend env i a) j b) i = some a := by
  rw [lxLookup_extend_other (env := lxExtend env i a) (idx := j) (other := i) b (Ne.symm h)]
  exact lxLookup_extend_same env i a

theorem lxLookup_nested_same (env : LocalEnv) (i : Nat) (a b : Value) :
    lxLookup (lxExtend (lxExtend env i a) i b) i = some b := by
  exact lxLookup_extend_same (lxExtend env i a) i b

/-! ## Local frames: parameter sorting -/

/-- A parameter list is sorted when consecutive (in the `Pairwise` sense) parameters have
non-decreasing slot indices. -/
def ParamSorted (xs : List Value) : Prop :=
  List.Pairwise (fun a b => paramIdx a ≤ paramIdx b) xs

theorem mem_insertParam {p x : Value} {qs : List Value} :
    x ∈ insertParam p qs ↔ x = p ∨ x ∈ qs := by
  induction qs with
  | nil => simp [insertParam]
  | cons q qs ih =>
      unfold insertParam
      split
      · simp
      · simp only [List.mem_cons, ih]
        constructor
        · intro hx
          rcases hx with hxq | hx
          · rw [hxq]; simp
          · rcases hx with hxp | hxmem
            · rw [hxp]; simp
            · exact Or.inr (Or.inr hxmem)
        · intro hx
          rcases hx with hxp | hx
          · rw [hxp]; simp
          · rcases hx with hxq | hxmem
            · rw [hxq]; simp
            · exact Or.inr (Or.inr hxmem)

theorem insertParam_perm (p : Value) (qs : List Value) :
    (insertParam p qs).Perm (p :: qs) := by
  induction qs with
  | nil => simp [insertParam]
  | cons q qs ih =>
      unfold insertParam
      split
      · exact List.Perm.refl _
      · exact (List.Perm.cons q ih).trans (List.Perm.swap p q qs)

theorem insertParam_pairwise (p : Value) (qs : List Value) (h : ParamSorted qs) :
    ParamSorted (insertParam p qs) := by
  induction qs with
  | nil => simp [insertParam, ParamSorted]
  | cons q qs ih =>
      have hpair : List.Pairwise (fun a b => paramIdx a ≤ paramIdx b) (q :: qs) := h
      have htail : ParamSorted qs := (List.pairwise_cons.mp hpair).2
      unfold insertParam
      split
      · rename_i hle
        rw [ParamSorted, List.pairwise_cons]
        constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hle
          · exact Nat.le_trans hle (List.rel_of_pairwise_cons hpair ha)
        · exact hpair
      · rename_i hgt
        rw [ParamSorted, List.pairwise_cons]
        constructor
        · intro a ha
          rcases mem_insertParam.mp ha with rfl | ha
          · omega
          · exact List.rel_of_pairwise_cons hpair ha
        · exact ih htail

theorem sortParams_perm (ps : List Value) : (sortParams ps).Perm ps := by
  induction ps with
  | nil => simp [sortParams]
  | cons p ps ih =>
      have h : (sortParams (p :: ps)).Perm (p :: sortParams ps) := by
        simpa [sortParams] using insertParam_perm p (sortParams ps)
      exact h.trans (List.Perm.cons p ih)

theorem sortParams_pairwise (ps : List Value) : ParamSorted (sortParams ps) := by
  induction ps with
  | nil => simp [sortParams, ParamSorted]
  | cons p ps ih =>
      simpa [sortParams] using insertParam_pairwise p (sortParams ps) ih

theorem sortParams_three (p q r : Value)
    (h1 : paramIdx p < paramIdx q) (h2 : paramIdx q < paramIdx r) :
    sortParams [r, p, q] = [p, q, r] := by
  have hpq : paramIdx p ≤ paramIdx q := Nat.le_of_lt h1
  have hrp : ¬ paramIdx r ≤ paramIdx p := by omega
  have hrq : ¬ paramIdx r ≤ paramIdx q := by omega
  simp [sortParams, insertParam, hpq, hrp, hrq]

/-! ## World: assoc and lookup -/

theorem find?_take_of_findIdx?_eq_some {α : Type} {p : α → Bool} {xs : List α} {i : Nat}
    (h : xs.findIdx? p = some i) : (xs.take i).find? p = none := by
  apply List.find?_eq_none.mpr
  intro x hx
  have htake : (xs.take i).findIdx? p = none := by
    rw [List.findIdx?_take, h]
    simp
  simpa using (List.findIdx?_eq_none_iff.mp htake) x hx

theorem findIdx?_eq_none_of_find?_eq_none {α : Type} {p : α → Bool} {xs : List α}
    (h : xs.find? p = none) : xs.findIdx? p = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  have hf := (List.find?_eq_none.mp h) x hx
  simpa using hf

theorem wfind?_wassoc_same (xs : List (String × Value)) (k : String) (v : Value) :
    wfind? (wassoc xs k v) k = some v := by
  unfold wassoc
  split
  · rename_i i hi
    unfold wfind?
    have hlt : i < xs.length := (List.findIdx?_eq_some_iff_getElem.mp hi).1
    have hset : xs.set i (k, v) = xs.take i ++ (k, v) :: xs.drop (i + 1) := by
      rw [List.set_eq_take_append_cons_drop, ite_eq_left hlt]
    have htake : (xs.take i).find? (fun (k', _) => k' == k) = none :=
      find?_take_of_findIdx?_eq_some hi
    have hfind :
        (xs.take i ++ (k, v) :: xs.drop (i + 1)).find?
          (fun (k', _) => k' == k) = some (k, v) := by
      rw [List.find?_append, htake]
      simp
    rw [hset, hfind]
    rfl
  · rename_i hi
    unfold wfind?
    have hnone : xs.find? (fun (k', _) => k' == k) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      simpa using (List.findIdx?_eq_none_iff.mp hi) x hx
    rw [List.find?_append, hnone]
    simp

theorem wfind?_wassoc_fresh_other (xs : List (String × Value)) (k k' : String) (v : Value)
    (hk : wfind? xs k = none) (hne : k' ≠ k) :
    wfind? (wassoc xs k v) k' = wfind? xs k' := by
  have hk' : xs.find? (fun (k'', _) => k'' == k) = none := by
    simpa [wfind?] using hk
  have hnoneIdx : xs.findIdx? (fun (k'', _) => k'' == k) = none :=
    findIdx?_eq_none_of_find?_eq_none hk'
  unfold wassoc
  rw [hnoneIdx]
  unfold wfind?
  rw [List.find?_append]
  have hnk : (k == k') = false := by
    have : k ≠ k' := fun h => hne h.symm
    simp [this]
  simp [hnk]

theorem wfind?_append_same_of_absent (xs : List (String × Value)) (k : String) (v : Value)
    (h : wfind? xs k = none) :
    wfind? (xs ++ [(k, v)]) k = some v := by
  have hk' : xs.find? (fun (k'', _) => k'' == k) = none := by
    simpa [wfind?] using h
  unfold wfind?
  rw [List.find?_append, hk']
  simp

theorem namespaceFindOrCreate_existing (w : World) (name : Value) (key : String) (ns : Value)
    (hkey : symKey? name = some key) (h : wfind? w.namespaces key = some ns) :
    namespaceFindOrCreate w name = .ok (ns, w) := by
  unfold namespaceFindOrCreate
  simp [hkey, h]
  rfl

theorem namespaceFindOrCreate_fresh (w : World) (name : Value) (key : String)
    (hkey : symKey? name = some key) (h : wfind? w.namespaces key = none) :
    namespaceFindOrCreate w name =
      .ok (namespaceNew name, { w with namespaces := w.namespaces ++ [(key, namespaceNew name)] }) := by
  unfold namespaceFindOrCreate
  simp [hkey, h]
  rfl

theorem namespaceIntern_existing (w : World) (ns sym : Value) (nsk symk : String) (v : Value)
    (hns : nsKey? ns = some nsk) (hsym : symKey? sym = some symk)
    (hv : wfind? w.vars (nsk ++ "/" ++ symk) = some v) :
    namespaceIntern w ns sym = .ok (v, w) := by
  unfold namespaceIntern
  simp [hns, hsym, hv]
  rfl

theorem namespaceIntern_fresh (w : World) (ns sym : Value) (nsk symk : String)
    (hns : nsKey? ns = some nsk) (hsym : symKey? sym = some symk)
    (hv : wfind? w.vars (nsk ++ "/" ++ symk) = none) :
    namespaceIntern w ns sym =
      .ok (varNew ns sym,
        { w with vars := w.vars ++ [(nsk ++ "/" ++ symk, varNew ns sym)] }) := by
  unfold namespaceIntern
  simp [hns, hsym, hv]
  rfl

theorem namespaceIntern_fresh_lookup (w : World) (ns sym : Value) (nsk symk : String)
    (hns : nsKey? ns = some nsk) (hsym : symKey? sym = some symk)
    (hv : wfind? w.vars (nsk ++ "/" ++ symk) = none) :
    (namespaceIntern w ns sym).bind
      (fun (p : Value × World) => .ok (wfind? p.2.vars (nsk ++ "/" ++ symk))) =
      .ok (some (varNew ns sym)) := by
  rw [namespaceIntern_fresh w ns sym nsk symk hns hsym hv]
  change Except.ok (wfind? (w.vars ++ [(nsk ++ "/" ++ symk, varNew ns sym)])
      (nsk ++ "/" ++ symk)) = Except.ok (some (varNew ns sym))
  rw [wfind?_append_same_of_absent w.vars (nsk ++ "/" ++ symk) (varNew ns sym) hv]

/-! ## World: Var roots and dynamic bindings -/

theorem varGetRoot_after_wassoc (w : World) (v : Value) (k : String) (root : Value)
    (hk : varKey? v = some k) :
    varGetRoot { w with roots := wassoc w.roots k root } v = .ok root := by
  unfold varGetRoot
  simp [hk, wfind?_wassoc_same]
  rfl

theorem varGet_binding_shadows_root (w : World) (v : Value) (k : String) (b : Value)
    (hk : varKey? v = some k) :
    varGet { w with bindings := wassoc w.bindings k b } v = .ok b := by
  unfold varGet
  simp [hk, wfind?_wassoc_same]
  rfl

theorem varGet_pushBindings (w : World) (v : Value) (k : String) (b : Value)
    (pairs : List (String × Value)) (hk : varKey? v = some k) (hb : wfind? pairs k = some b) :
    varGet (pushBindings w pairs) v = .ok b := by
  unfold varGet pushBindings
  simp [hk, hb]
  rfl

theorem varGetRoot_bindings_irrelevant (w : World) (v : Value) (pairs : List (String × Value)) :
    varGetRoot { w with bindings := pairs } v = varGetRoot w v := rfl

/-- Popping a frame pushed on top of `w` restores exactly `w`, so Var reads see the previous
bindings again (and the root when `w` had none). -/
theorem varGet_popBindings (w : World) (pairs : List (String × Value)) (v : Value) :
    varGet (popBindings (pushBindings w pairs)) v = varGet w v := by
  have h : popBindings (pushBindings w pairs) = w := by
    simp [pushBindings, popBindings]
  rw [h]

/-- A successful compiler-side `Var` store publishes the Var in the world mapping under its
own key, independently of whether the namespace map update succeeded. -/
theorem storeVar_world_lookup (v : Value) (k : String) (st st' : CState)
    (hk : varKey? v = some k)
    (h : StateT.run (ARun.storeVar v) st = .ok (v, st')) :
    wfind? st'.world.vars k = some v := by
  unfold ARun.storeVar at h
  simp only [hk] at h
  simp [StateT.run_bind, StateT.run_get, StateT.run_set] at h
  cases ha : Clj.assocV ((wfind? st.nsMappings ((k.splitOn "/").head?.getD "")).getD (Value.mapv []))
      (Value.jobj "clojure.lang.Symbol"
        [("ns", Value.nil), ("name", Value.str ((k.splitOn "/").getLast?.getD k))]) v with
  | error e =>
      rw [ha] at h
      cases h
  | ok a =>
      rw [ha] at h
      cases h
      simp [wfind?_wassoc_same]

#print axioms storeVar_world_lookup

/-! ## Analyzer local-frame invariants -/

/-- Restoring the top-level analysis frame leaves the caller's local slots and next-slot
counter exactly as they were, regardless of what the analyzed form did. -/
theorem withSavedLocals_run (m : ARun α) (st : CState) (a : α) (st' : CState)
    (h : StateT.run (ARun.withSavedLocals m) st = .ok (a, st')) :
    st'.locals = st.locals ∧ st'.nextLocal = st.nextLocal := by
  unfold ARun.withSavedLocals at h
  dsimp only [StateT.run] at h
  cases hm : m st with
  | error e =>
      rw [hm] at h
      cases h
  | ok p =>
      rw [hm] at h
      cases h
      simp

/-- `LocalBinding.toValue` round-trips through the evaluator's decoder for non-primitive
bindings, which is the shape `LOCAL_ENV` carries. -/
theorem ofValue_toValue (lb : LocalBinding) (h : lb.primitive = none) :
    LocalBinding.ofValue lb.toValue = some lb := by
  cases lb with
  | mk sym idx isArg isUsed tag primitive init =>
      cases primitive with
      | none =>
          cases tag <;> simp [LocalBinding.toValue, LocalBinding.ofValue, symNameV]
      | some p => simp at h

/-- The `LOCAL_ENV` map reconstructed by `getLocalEnv` decodes back to the same local list. -/
theorem localsOfMap_toValue (ls : List LocalBinding)
    (h : ls.all (fun lb => lb.primitive = none)) :
    localsOfMap (Value.mapv (ls.map (fun lb => (Value.sym lb.sym, lb.toValue)))) = ls := by
  unfold localsOfMap
  induction ls with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have h1' : x.primitive = none := of_decide_eq_true h1
      simp [ofValue_toValue x h1', ih h2]

/-- Pushing a `LOCAL_ENV` binding installs exactly the decoded locals. -/
theorem pushBindingsV_local_env (v : Value) (st : CState) (a : Value) (st' : CState)
    (hne : localsOfMap v ≠ [])
    (h : StateT.run (ARun.pushBindingsV (Value.mapv [(Value.kw "LOCAL_ENV", v)])) st = .ok (a, st')) :
    st'.locals = localsOfMap v := by
  unfold ARun.pushBindingsV at h
  simp [bindingKey, hne] at h
  cases h
  rfl

/-- Pushing a `LOCAL_ENV` frame and popping it restores the caller's local slots and
next-slot counter. -/
theorem push_pop_local_env (v : Value) (st : CState) (a : Value) (st' : CState)
    (hne : localsOfMap v ≠ [])
    (h : StateT.run (ARun.pushBindingsV (Value.mapv [(Value.kw "LOCAL_ENV", v)]) >>= fun _ => ARun.popBindingsV) st = .ok (a, st')) :
    st'.locals = st.locals ∧ st'.nextLocal = st.nextLocal := by
  unfold ARun.pushBindingsV ARun.popBindingsV at h
  simp [bindingKey, hne] at h
  cases hs : st.loopLocalsStack with
  | nil =>
      simp [hs] at h
      cases h
      simp
  | cons prev rest =>
      simp [hs] at h
      cases h
      simp

#print axioms pushBindingsV_local_env
#print axioms push_pop_local_env
#print axioms withSavedLocals_run
#print axioms ofValue_toValue
#print axioms localsOfMap_toValue

/-- Clojure symbols compare by namespace and name; metadata must not affect equality. -/
def symWithMeta (md : Value) : Value :=
  .jobj "clojure.lang.Symbol"
    [("ns", .nil), ("name", .str "x"), ("_meta", md), ("_hasheq", .long 0), ("_str", .nil)]

theorem equiv_symbol_meta_irrelevant :
    equiv (symWithMeta .nil) (symWithMeta (.mapv [(.kw "a", .long 1)])) = true := by
  rfl

#print axioms equiv_symbol_meta_irrelevant

/-! ## Runtime primitives -/

theorem jarrayGet_in_bounds (xs : List Value) (i : Int)
    (h0 : 0 ≤ i) (h1 : i < (xs.length : Int)) :
    jarrayGet (.jarray xs) (.long i) = .ok (xs.getD i.toNat .nil) := by
  unfold jarrayGet
  have hlt : ¬ i < 0 := by omega
  have hge : ¬ i ≥ (xs.length : Int) := by omega
  simp [hlt, hge]
  rfl

theorem jarrayLength_jarray (xs : List Value) :
    jarrayLength (.jarray xs) = .ok (.long xs.length) := rfl

theorem jarrayNew_length (n : Nat) : jarrayLength (jarrayNew n) = .ok (.long n) := by
  simp [jarrayNew, jarrayLength]
  rfl

theorem jarraySet_get (xs : List Value) (i : Int) (v : Value)
    (h0 : 0 ≤ i) (h1 : i < (xs.length : Int)) :
    (jarraySet (.jarray xs) (.long i) v).bind (fun a => jarrayGet a (.long i)) = .ok v := by
  have hlt : ¬ i < 0 := by omega
  have hge : ¬ i ≥ (xs.length : Int) := by omega
  have hset : jarraySet (.jarray xs) (.long i) v = .ok (.jarray (xs.set i.toNat v)) := by
    unfold jarraySet
    simp [hlt, hge]
    rfl
  rw [hset]
  change jarrayGet (.jarray (xs.set i.toNat v)) (.long i) = .ok v
  unfold jarrayGet
  have hge' : ¬ ((xs.length : Int) ≤ i) := by omega
  simp [hlt, hge']
  change Except.ok ((xs.set i.toNat v).getD i.toNat .nil) = Except.ok v
  have hlen : i.toNat < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlen]
  rfl

theorem conjV_list_first (xs : List Value) (x : Value) :
    (conjV (.lst xs) x).bind firstV = .ok x := rfl

theorem countV_conjV_vec (xs : List Value) (x : Value) :
    (conjV (.vec xs) x).bind countV = .ok (.long (xs.length + 1)) := by
  show countV (.vec (xs ++ [x])) = .ok (.long (xs.length + 1))
  simp [countV, List.length_append]
  rfl

theorem asIdx_long_ofNat (n : Nat) : asIdx (.long (Int.ofNat n)) = n := by
  simp [asIdx, Int.toNat_natCast]

theorem asIdx_nonLong (v : Value) (h : ∀ n : Int, v ≠ .long n) : asIdx v = 0 := by
  unfold asIdx
  split
  · rename_i n
    exact absurd rfl (h n)
  · rfl

theorem jgetD_head (cls name : String) (v : Value) (fs : List (String × Value)) :
    jgetD (.jobj cls ((name, v) :: fs)) name = v := by
  simp [jgetD]

theorem jgetD_other (cls name other : String) (v : Value) (fs : List (String × Value))
    (h : name ≠ other) :
    jgetD (.jobj cls ((name, v) :: fs)) other = jgetD (.jobj cls fs) other := by
  simp [jgetD, h]

/-! ## Reader token helpers -/

theorem hexDigit_f : hexDigit 'f' = some 15 := by decide

theorem hexDigit_zero : hexDigit '0' = some 0 := by decide

theorem hexDigit_g : hexDigit 'g' = none := by decide

theorem hexDigit_bound (c : Char) (d : Nat) (h : hexDigit c = some d) : d < 16 := by
  unfold hexDigit at h
  dsimp only at h
  split at h
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    injection h with hd
    omega
  · split at h
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      injection h with hd
      omega
    · split at h
      · rename_i hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        injection h with hd
        omega
      · contradiction

theorem parseHex_singleton_of_hexDigit (c : Char) (d : Nat) (h : hexDigit c = some d) :
    parseHex (String.singleton c) = some d := by
  unfold parseHex
  simp [h]

theorem parseHex_ff : parseHex "ff" = some 255 := by decide

theorem parseHex_10 : parseHex "10" = some 16 := by decide

theorem parseHex_empty : parseHex "" = some 0 := rfl

theorem charValue_newline : charValue 10 = .jobj "java.lang.Character" [("value", .long 10)] := rfl

theorem parseRatio_sign_normalization (a b : String) (n d : Int)
    (hsplit : (a ++ "/" ++ b).splitOn "/" = [a, b])
    (ha : String.toInt? a = some n) (hb : String.toInt? b = some d)
    (hd : d ≠ 0) (hneg : d < 0) :
    parseRatio? (a ++ "/" ++ b) =
      some (.jobj "clojure.lang.Ratio" [("n", .long (-n)), ("d", .long (-d))]) := by
  unfold parseRatio?
  rw [hsplit]
  simp [ha, hb, hd, hneg]

end Clj

#print axioms Clj.lxEnvFromValue_lxEnvToValue
#print axioms Clj.lxLookup_envToValue
#print axioms Clj.lxLookup_nested_shadow
#print axioms Clj.lxLookup_nested_same
#print axioms Clj.mem_insertParam
#print axioms Clj.insertParam_perm
#print axioms Clj.insertParam_pairwise
#print axioms Clj.sortParams_perm
#print axioms Clj.sortParams_pairwise
#print axioms Clj.sortParams_three
#print axioms Clj.find?_take_of_findIdx?_eq_some
#print axioms Clj.findIdx?_eq_none_of_find?_eq_none
#print axioms Clj.wfind?_wassoc_same
#print axioms Clj.wfind?_wassoc_fresh_other
#print axioms Clj.wfind?_append_same_of_absent
#print axioms Clj.namespaceFindOrCreate_existing
#print axioms Clj.namespaceFindOrCreate_fresh
#print axioms Clj.namespaceIntern_existing
#print axioms Clj.namespaceIntern_fresh
#print axioms Clj.namespaceIntern_fresh_lookup
#print axioms Clj.varGetRoot_bindings_irrelevant
#print axioms Clj.varGetRoot_after_wassoc
#print axioms Clj.varGet_binding_shadows_root
#print axioms Clj.varGet_pushBindings
#print axioms Clj.varGet_popBindings
#print axioms Clj.jarrayGet_in_bounds
#print axioms Clj.jarrayLength_jarray
#print axioms Clj.jarrayNew_length
#print axioms Clj.jarraySet_get
#print axioms Clj.conjV_list_first
#print axioms Clj.countV_conjV_vec
#print axioms Clj.asIdx_long_ofNat
#print axioms Clj.asIdx_nonLong
#print axioms Clj.jgetD_head
#print axioms Clj.jgetD_other
#print axioms Clj.hexDigit_f
#print axioms Clj.hexDigit_zero
#print axioms Clj.hexDigit_g
#print axioms Clj.hexDigit_bound
#print axioms Clj.parseHex_singleton_of_hexDigit
#print axioms Clj.parseHex_ff
#print axioms Clj.parseHex_10
#print axioms Clj.parseHex_empty
#print axioms Clj.charValue_newline
#print axioms Clj.parseRatio_sign_normalization
