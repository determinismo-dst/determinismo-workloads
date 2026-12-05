import Clj.SemanticProofs

/-! Kernel-checked laws of the **real Clojure/JVM semantics** of the runtime model.

Unlike the earlier bug catalogue, every theorem here states the behavior Clojure and the JVM
actually have.  The runtime model was repaired (UTF-16 strings/Character values, vector assoc,
list get, total map equality, PAM/MapEntry support, stack-shaped dynamic bindings), and these
proofs check the repaired behavior. -/

namespace Clj

/-! ## Strings: UTF-16 code units and Character values -/

theorem utf16Units_emoji : utf16Units "😀" = [0xD83D, 0xDE00] := by decide

theorem utf16Units_ascii_ab : utf16Units "ab" = [97, 98] := by decide

theorem countV_str_utf16 (s : String) :
    countV (.str s) = .ok (.long (utf16Units s).length) := rfl

theorem countV_str_emoji : countV (.str "😀") = .ok (.long 2) := rfl

theorem countV_str_ascii_ab : countV (.str "ab") = .ok (.long 2) := rfl

theorem stringCharAt_emoji_high : stringCharAt "😀" 0 = 0xD83D := by decide

theorem stringCharAt_emoji_low : stringCharAt "😀" 1 = 0xDE00 := by decide

theorem stringCharAt_emoji_oob : stringCharAt "😀" 2 = -1 := by decide

theorem stringCharAt_in_bounds (s : String) (i : Int)
    (h0 : 0 ≤ i) (h1 : i < ((utf16Units s).length : Int)) :
    stringCharAt s i = ((utf16Units s).getD i.toNat 0 : Nat) := by
  unfold stringCharAt
  have hlt : ¬ i < 0 := by omega
  have hge : ¬ i ≥ ((utf16Units s).length : Int) := by omega
  simp [hlt, hge]

theorem seqList_str_utf16 (s : String) :
    seqList (.str s) = .ok ((utf16Units s).map (fun u => charValue' u)) := rfl

theorem seqList_str_emoji :
    seqList (.str "😀") = .ok [charValue' 0xD83D, charValue' 0xDE00] := rfl

theorem firstV_str_utf16 (s : String) :
    firstV (.str s) =
      (match utf16Units s with
       | [] => .ok .nil
       | u :: _ => .ok (charValue' u)) := rfl

theorem restV_str_utf16 (s : String) :
    restV (.str s) =
      (match utf16Units s with
       | [] => .ok (.lst [])
       | _ :: xs => .ok (.lst (xs.map (fun u => charValue' u)))) := rfl

theorem firstV_str_emoji : firstV (.str "😀") = .ok (charValue' 0xD83D) := rfl

theorem restV_str_emoji : restV (.str "😀") = .ok (.lst [charValue' 0xDE00]) := rfl

theorem nthV_str_emoji_1 : nthV (.str "😀") (.long 1) = .ok (charValue' 0xDE00) := rfl

theorem getV_str_emoji_1 : getV (.str "😀") (.long 1) = .ok (charValue' 0xDE00) := rfl

theorem firstV_str_empty : firstV (.str "") = .ok .nil := rfl

theorem restV_str_empty : restV (.str "") = .ok (.lst []) := rfl

theorem getV_str_in_bounds (s : String) (i : Int)
    (h0 : 0 ≤ i) (h1 : i < ((utf16Units s).length : Int)) :
    getV (.str s) (.long i) = .ok (charValue' ((utf16Units s).getD i.toNat 0)) := by
  unfold getV
  have hcond : 0 ≤ i ∧ i < ((utf16Units s).length : Int) := ⟨h0, h1⟩
  simp [hcond]
  rfl

theorem getV_str_out_of_bounds (s : String) (i : Int)
    (h : ¬ (0 ≤ i ∧ i < ((utf16Units s).length : Int))) :
    getV (.str s) (.long i) = .ok .nil := by
  unfold getV
  have hcond : (i >= 0 && i < ((utf16Units s).length : Int)) = false := by
    by_cases h0 : 0 ≤ i
    · have hge : ¬ i < ((utf16Units s).length : Int) := by
        intro hi
        exact h ⟨h0, hi⟩
      simp [h0, hge]
    · have hlt : ¬ i >= 0 := by omega
      simp [hlt]
  simp [hcond]
  rfl

theorem nthV_str_in_bounds (s : String) (i : Nat)
    (h : i < (utf16Units s).length) :
    nthV (.str s) (.long (i : Int)) =
      .ok (charValue' ((utf16Units s).getD i 0)) := by
  unfold nthV seqList asLong
  have hlt : ¬ (i : Int) < 0 := by omega
  have hge : ¬ (i : Int) ≥ ((utf16Units s).length : Int) := by omega
  simp [hlt, hge]
  rw [List.getElem?_eq_getElem h]
  rfl

theorem stringIndexOf_emoji_low : stringIndexOfChar "😀" 0xDE00 = 1 := by decide

theorem stringLastIndexOf_emoji_low : stringLastIndexOf "😀" 0xDE00 = 1 := by decide

theorem stringIndexOf_ascii_b : stringIndexOfChar "abc" 98 = 1 := by decide

theorem stringLastIndexOf_ascii_b : stringLastIndexOf "abc" 98 = 1 := by decide

/-! ## MapEntry and map sequence basics -/

theorem countV_mapEntry (k v : Value) :
    countV (.jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]) = .ok (.long 2) := rfl

theorem firstV_mapEntry (k v : Value) :
    firstV (.jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]) = .ok k := rfl

theorem restV_mapEntry (k v : Value) :
    restV (.jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]) = .ok (.lst [v]) := rfl

theorem getV_mapEntry_zero (k v : Value) :
    getV (.jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]) (.long 0) = .ok k := rfl

theorem getV_mapEntry_one (k v : Value) :
    getV (.jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]) (.long 1) = .ok v := rfl

theorem seqList_mapEntry (k v : Value) :
    seqList (.jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]) = .ok [k, v] := rfl

theorem countV_first_mapv_singleton (k v : Value) :
    (firstV (.mapv [(k, v)])).bind countV = .ok (.long 2) := rfl

theorem nextV_mapv_empty : nextV (.mapv []) = .ok .nil := rfl

theorem nextV_mapv_singleton (k v : Value) : nextV (.mapv [(k, v)]) = .ok .nil := rfl

theorem restV_mapv_empty : restV (.mapv []) = .ok (.lst []) := rfl

theorem restV_mapv_singleton (k v : Value) : restV (.mapv [(k, v)]) = .ok (.lst []) := rfl

theorem seqV_mapv_empty : seqV (.mapv []) = .ok .nil := rfl

theorem seqV_mapv_singleton (k v : Value) :
    seqV (.mapv [(k, v)]) = .ok (.lst [mapEntryValue k v]) := rfl

theorem countV_mapv_two (k v k2 v2 : Value) :
    countV (.mapv [(k, v), (k2, v2)]) = .ok (.long 2) := rfl

/-! ## Vectors: get/assoc/nth -/

theorem getV_vec_in_bounds (xs : List Value) (i : Int)
    (h0 : 0 ≤ i) (h1 : i < (xs.length : Int)) :
    getV (.vec xs) (.long i) = .ok (xs.getD i.toNat .nil) := by
  unfold getV
  have hcond : 0 ≤ i ∧ i < (xs.length : Int) := ⟨h0, h1⟩
  simp [hcond]
  rfl

theorem getV_vec_out_of_bounds (xs : List Value) (i : Int)
    (h : ¬ (0 ≤ i ∧ i < (xs.length : Int))) :
    getV (.vec xs) (.long i) = .ok .nil := by
  unfold getV
  have hcond : (i >= 0 && i < (xs.length : Int)) = false := by
    by_cases h0 : 0 ≤ i
    · have hge : ¬ i < (xs.length : Int) := by
        intro hi
        exact h ⟨h0, hi⟩
      simp [h0, hge]
    · have hlt : ¬ i >= 0 := by omega
      simp [hlt]
  simp [hcond]
  rfl

theorem assocV_vec_update (xs : List Value) (i : Int) (v : Value)
    (h0 : 0 ≤ i) (h1 : i < (xs.length : Int)) :
    assocV (.vec xs) (.long i) v = .ok (.vec (xs.set i.toNat v)) := by
  unfold assocV
  have hlt : ¬ i < 0 := by omega
  have hltlen : i < (xs.length : Int) := h1
  simp [hlt, hltlen]
  rfl

theorem assocV_vec_append (xs : List Value) (v : Value) :
    assocV (.vec xs) (.long (xs.length : Int)) v = .ok (.vec (xs ++ [v])) := by
  unfold assocV
  have hlen : ¬ (xs.length : Int) < (xs.length : Int) := by omega
  have hnonneg : ¬ (xs.length : Int) < 0 := by omega
  have heq : ((xs.length : Int) == (xs.length : Int)) = true := by simp
  simp [hlen, hnonneg]
  rfl

theorem assocV_vec_negative (xs : List Value) (i : Int) (v : Value) (h : i < 0) :
    assocV (.vec xs) (.long i) v = .error (.bounds "assoc") := by
  unfold assocV
  simp [h]

theorem assocV_vec_too_large (xs : List Value) (i : Int) (v : Value)
    (h : (xs.length : Int) < i) :
    assocV (.vec xs) (.long i) v = .error (.bounds "assoc") := by
  unfold assocV
  have hneg : ¬ i < 0 := by omega
  have hlen : ¬ i < (xs.length : Int) := by omega
  have hne : (i == (xs.length : Int)) = false := by
    have hne' : i ≠ (xs.length : Int) := by omega
    simp [hne']
  simp [hneg, hlen, hne]

theorem nthV_vec_in_bounds (xs : List Value) (i : Nat) (h : i < xs.length) :
    nthV (.vec xs) (.long (i : Int)) = .ok (xs.getD i .nil) := by
  unfold nthV seqList asLong
  have hlt : ¬ (i : Int) < 0 := by omega
  have hge : ¬ (i : Int) ≥ (xs.length : Int) := by omega
  simp [hlt, hge]
  rfl

theorem nthV_lst_in_bounds (xs : List Value) (i : Nat) (h : i < xs.length) :
    nthV (.lst xs) (.long (i : Int)) = .ok (xs.getD i .nil) := by
  unfold nthV seqList asLong
  have hlt : ¬ (i : Int) < 0 := by omega
  have hge : ¬ (i : Int) ≥ (xs.length : Int) := by omega
  simp [hlt, hge]
  rfl

theorem containsV_vec (xs : List Value) (i : Int) :
    containsV (.vec xs) (.long i) = .ok (.bool (i >= 0 && i < (xs.length : Int))) := rfl

/-! ## Lists -/

theorem getV_lst (xs : List Value) (k : Value) : getV (.lst xs) k = .ok .nil := rfl

theorem conjV_lst (xs : List Value) (x : Value) :
    conjV (.lst xs) x = .ok (.lst (x :: xs)) := rfl

theorem conjV_vec (xs : List Value) (x : Value) :
    conjV (.vec xs) x = .ok (.vec (xs ++ [x])) := rfl

theorem firstV_lst_cons (x : Value) (xs : List Value) :
    firstV (.lst (x :: xs)) = .ok x := rfl

theorem restV_lst_cons (x : Value) (xs : List Value) :
    restV (.lst (x :: xs)) = .ok (.lst xs) := rfl

theorem countV_conjV_lst (xs : List Value) (x : Value) :
    (conjV (.lst xs) x).bind countV = .ok (.long (xs.length + 1)) := by
  show countV (.lst (x :: xs)) = .ok (.long (xs.length + 1))
  simp [countV]
  rfl

theorem conjV_nil (x : Value) : conjV .nil x = .ok (.lst [x]) := rfl

theorem conjV_empty_set (x : Value) : conjV (.setv []) x = .ok (.setv [x]) := rfl

/-! ## Maps: get/assoc/conj/keys/vals (total equality now) -/

theorem getV_mapv_existing :
    getV (.mapv [(.kw "a", .long 1)]) (.kw "a") = .ok (.long 1) := rfl

theorem getV_mapv_missing :
    getV (.mapv [(.kw "a", .long 1)]) (.kw "b") = .ok .nil := rfl

theorem assocV_mapv_inserts :
    assocV (.mapv [(.kw "a", .long 1)]) (.kw "b") (.long 2) =
      .ok (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]) := rfl

theorem assocV_mapv_replaces_value :
    assocV (.mapv [(.kw "a", .long 1)]) (.kw "a") (.long 2) =
      .ok (.mapv [(.kw "a", .long 2)]) := rfl

theorem assocV_mapv_empty_insert :
    assocV (.mapv []) (.kw "a") (.long 1) = .ok (.mapv [(.kw "a", .long 1)]) := rfl

theorem getV_after_assocV_mapv_new :
    (do let m ← assocV (.mapv [(.kw "a", .long 1)]) (.kw "b") (.long 2)
        getV m (.kw "b")) = .ok (.long 2) := by rfl

theorem dissocV_mapv_removes :
    dissocV (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]) (.kw "a") =
      .ok (.mapv [(.kw "b", .long 2)]) := rfl

theorem dissocV_mapv_absent :
    dissocV (.mapv [(.kw "a", .long 1)]) (.kw "b") =
      .ok (.mapv [(.kw "a", .long 1)]) := rfl

theorem dissocV_mapv_empty :
    dissocV (.mapv []) (.kw "a") = .ok (.mapv []) := rfl

theorem conjV_mapv_nil_entry :
    conjV (.mapv []) (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)]) =
      .ok (.mapv [(.kw "a", .long 1)]) := rfl

theorem keysV_mapv_cons (k v : Value) (xs : List (Value × Value)) :
    keysV (.mapv ((k, v) :: xs)) = .ok (.lst (k :: xs.map Prod.fst)) := rfl

theorem valsV_mapv_cons (k v : Value) (xs : List (Value × Value)) :
    valsV (.mapv ((k, v) :: xs)) = .ok (.lst (v :: xs.map Prod.snd)) := rfl

theorem keysV_mapv_empty : keysV (.mapv []) = .ok .nil := rfl

theorem valsV_mapv_empty : valsV (.mapv []) = .ok .nil := rfl

theorem assocV_nil (k v : Value) : assocV .nil k v = .ok (.mapv [(k, v)]) := rfl

theorem getV_nil (k : Value) : getV .nil k = .ok .nil := rfl

theorem dissocV_nil (k : Value) : dissocV .nil k = .ok .nil := rfl

theorem keysV_nil : keysV .nil = .ok .nil := rfl

theorem valsV_nil : valsV .nil = .ok .nil := rfl

/-! ## Translated PersistentArrayMap objects -/

theorem pamPairsFs_single_pair (k v : Value) :
    pamPairsFs [("array", .jarray [k, v])] = some [(k, v)] := rfl

theorem countV_pam_single_pair (k v : Value) :
    countV (.jobj "clojure.lang.PersistentArrayMap" [("array", .jarray [k, v])]) =
      .ok (.long 1) := rfl

theorem firstV_pam_single_pair (k v : Value) :
    firstV (.jobj "clojure.lang.PersistentArrayMap" [("array", .jarray [k, v])]) =
      .ok (mapEntryValue k v) := rfl

theorem firstV_pam_empty :
    firstV (.jobj "clojure.lang.PersistentArrayMap" [("array", .jarray [])]) = .ok .nil := rfl

theorem keysV_pam_single_pair (k v : Value) :
    keysV (.jobj "clojure.lang.PersistentArrayMap" [("array", .jarray [k, v])]) =
      .ok (.lst [k]) := rfl

theorem valsV_pam_single_pair (k v : Value) :
    valsV (.jobj "clojure.lang.PersistentArrayMap" [("array", .jarray [k, v])]) =
      .ok (.lst [v]) := rfl

theorem keysV_pam_two_pairs (k v k2 v2 : Value) :
    keysV (.jobj "clojure.lang.PersistentArrayMap"
      [("array", .jarray [k, v, k2, v2])]) = .ok (.lst [k, k2]) := rfl

theorem valsV_pam_two_pairs (k v k2 v2 : Value) :
    valsV (.jobj "clojure.lang.PersistentArrayMap"
      [("array", .jarray [k, v, k2, v2])]) = .ok (.lst [v, v2]) := rfl

theorem seqList_pam_single_pair (k v : Value) :
    seqList (.jobj "clojure.lang.PersistentArrayMap" [("array", .jarray [k, v])]) =
      .ok [mapEntryValue k v] := rfl

theorem seqList_pam_two_pairs (k v k2 v2 : Value) :
    seqList (.jobj "clojure.lang.PersistentArrayMap"
      [("array", .jarray [k, v, k2, v2])]) =
      .ok [mapEntryValue k v, mapEntryValue k2 v2] := rfl

theorem restV_pam_single_pair (k v : Value) :
    restV (.jobj "clojure.lang.PersistentArrayMap" [("array", .jarray [k, v])]) =
      .ok (.lst []) := rfl

theorem restV_pam_two_pairs (k v k2 v2 : Value) :
    restV (.jobj "clojure.lang.PersistentArrayMap"
      [("array", .jarray [k, v, k2, v2])]) = .ok (.lst [mapEntryValue k2 v2]) := rfl

theorem nextV_pam_single_pair (k v : Value) :
    nextV (.jobj "clojure.lang.PersistentArrayMap" [("array", .jarray [k, v])]) =
      .ok .nil := rfl

theorem nextV_pam_two_pairs (k v k2 v2 : Value) :
    nextV (.jobj "clojure.lang.PersistentArrayMap"
      [("array", .jarray [k, v, k2, v2])]) = .ok (.lst [mapEntryValue k2 v2]) := rfl

/-! ## MapEntry equality with the two-element sequential views -/

theorem equiv_mapEntry_vec_concrete :
    equiv (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)])
      (.vec [.kw "a", .long 1]) = true := rfl

theorem equiv_vec_mapEntry_concrete :
    equiv (.vec [.kw "a", .long 1])
      (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)]) = true := rfl

theorem equiv_mapEntry_lst_concrete :
    equiv (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)])
      (.lst [.kw "a", .long 1]) = true := rfl

theorem equiv_lst_mapEntry_concrete :
    equiv (.lst [.kw "a", .long 1])
      (.jobj "clojure.lang.MapEntry" [("_key", .kw "a"), ("_val", .long 1)]) = true := rfl

/-! ## Arrays -/

theorem jarraySet_in_bounds (xs : List Value) (i : Int) (v : Value)
    (h0 : 0 ≤ i) (h1 : i < (xs.length : Int)) :
    jarraySet (.jarray xs) (.long i) v = .ok (.jarray (xs.set i.toNat v)) := by
  unfold jarraySet
  have hlt : ¬ i < 0 := by omega
  have hge : ¬ i ≥ (xs.length : Int) := by omega
  simp [hlt, hge]
  rfl

theorem jarrayClone_jarray (xs : List Value) :
    jarrayClone (.jarray xs) = .ok (.jarray xs) := rfl

theorem jarrayFrom_length (xs : List Value) :
    jarrayLength (jarrayFrom xs) = .ok (.long xs.length) := rfl

/-! ## Dynamic bindings: push/pop is a stack -/

theorem popBindings_pushBindings_eq (w : World) (pairs : List (String × Value)) :
    popBindings (pushBindings w pairs) = w := by
  cases w
  simp [pushBindings, popBindings]

theorem popBindings_empty_eq (w : World) (h : w.bindingStack = []) : popBindings w = w := by
  simp [popBindings, h]

theorem pushBindings_bindings (w : World) (pairs : List (String × Value)) :
    (pushBindings w pairs).bindings = pairs := rfl

theorem pushBindings_stack (w : World) (pairs : List (String × Value)) :
    (pushBindings w pairs).bindingStack = w.bindings :: w.bindingStack := rfl

theorem popBindings_push_stack (w : World) (pairs : List (String × Value)) :
    (popBindings (pushBindings w pairs)).bindingStack = w.bindingStack := rfl

theorem varGet_pop_push (w : World) (pairs : List (String × Value)) (v : Value) :
    varGet (popBindings (pushBindings w pairs)) v = varGet w v := by
  rw [popBindings_pushBindings_eq]

theorem varGet_binding_fallback (w : World) (v : Value) (k : String)
    (hk : varKey? v = some k) (hb : wfind? w.bindings k = none) :
    varGet w v = varGetRoot w v := by
  unfold varGet
  simp [hk, hb]

/-! ## World: assoc length and namespace intern idempotence -/

theorem wassoc_length_fresh (xs : List (String × Value)) (k : String) (v : Value)
    (h : wfind? xs k = none) :
    (wassoc xs k v).length = xs.length + 1 := by
  have hk' : xs.find? (fun (k', _) => k' == k) = none := by
    simpa [wfind?] using h
  have hnoneIdx : xs.findIdx? (fun (k', _) => k' == k) = none :=
    findIdx?_eq_none_of_find?_eq_none hk'
  unfold wassoc
  rw [hnoneIdx]
  simp [List.length_append]

theorem wassoc_length_update (xs : List (String × Value)) (k : String) (v old : Value)
    (h : wfind? xs k = some old) :
    (wassoc xs k v).length = xs.length := by
  have hmap : (xs.find? (fun (k', _) => k' == k)).map
      (fun p : String × Value => p.2) = some old := by
    simpa only [wfind?] using h
  obtain ⟨pair, hpair, _⟩ := Option.map_eq_some_iff.mp hmap
  obtain ⟨hp, as, bs, hxs, _⟩ := List.find?_eq_some_iff_append.mp hpair
  have hmem : pair ∈ xs := by
    rw [hxs]
    simp
  have hsomeIdx : xs.findIdx? (fun (k', _) => k' == k) =
      some (xs.findIdx (fun (k', _) => k' == k)) :=
    List.findIdx?_eq_some_of_exists ⟨pair, hmem, hp⟩
  unfold wassoc
  rw [hsomeIdx]
  simp [List.length_set]

theorem namespaceFindOrCreate_second_same_existing (w : World) (name : Value) (key : String)
    (ns : Value) (hkey : symKey? name = some key)
    (h : wfind? w.namespaces key = some ns) :
    (namespaceFindOrCreate w name).bind (fun p : Value × World => namespaceFindOrCreate p.2 name) =
      .ok (ns, w) := by
  rw [namespaceFindOrCreate_existing w name key ns hkey h]
  change namespaceFindOrCreate w name = .ok (ns, w)
  rw [namespaceFindOrCreate_existing w name key ns hkey h]

theorem namespaceFindOrCreate_second_same_fresh (w : World) (name : Value) (key : String)
    (hkey : symKey? name = some key) (h : wfind? w.namespaces key = none) :
    (namespaceFindOrCreate w name).bind (fun p : Value × World => namespaceFindOrCreate p.2 name) =
      .ok (namespaceNew name,
        { w with namespaces := w.namespaces ++ [(key, namespaceNew name)] }) := by
  rw [namespaceFindOrCreate_fresh w name key hkey h]
  change namespaceFindOrCreate
      { w with namespaces := w.namespaces ++ [(key, namespaceNew name)] } name =
    .ok (namespaceNew name,
      { w with namespaces := w.namespaces ++ [(key, namespaceNew name)] })
  rw [namespaceFindOrCreate_existing
    { w with namespaces := w.namespaces ++ [(key, namespaceNew name)] }
    name key (namespaceNew name) hkey
    (wfind?_append_same_of_absent w.namespaces key (namespaceNew name) h)]

theorem namespaceIntern_second_same_existing (w : World) (ns sym : Value)
    (nsk symk : String) (v : Value)
    (hns : nsKey? ns = some nsk) (hsym : symKey? sym = some symk)
    (hv : wfind? w.vars (nsk ++ "/" ++ symk) = some v) :
    (namespaceIntern w ns sym).bind (fun p : Value × World => namespaceIntern p.2 ns sym) =
      .ok (v, w) := by
  rw [namespaceIntern_existing w ns sym nsk symk v hns hsym hv]
  change namespaceIntern w ns sym = .ok (v, w)
  rw [namespaceIntern_existing w ns sym nsk symk v hns hsym hv]

theorem namespaceIntern_second_same_fresh (w : World) (ns sym : Value)
    (nsk symk : String)
    (hns : nsKey? ns = some nsk) (hsym : symKey? sym = some symk)
    (hv : wfind? w.vars (nsk ++ "/" ++ symk) = none) :
    (namespaceIntern w ns sym).bind (fun p : Value × World => namespaceIntern p.2 ns sym) =
      .ok (varNew ns sym,
        { w with vars := w.vars ++ [(nsk ++ "/" ++ symk, varNew ns sym)] }) := by
  rw [namespaceIntern_fresh w ns sym nsk symk hns hsym hv]
  change namespaceIntern
      { w with vars := w.vars ++ [(nsk ++ "/" ++ symk, varNew ns sym)] } ns sym =
    .ok (varNew ns sym,
      { w with vars := w.vars ++ [(nsk ++ "/" ++ symk, varNew ns sym)] })
  rw [namespaceIntern_existing
    { w with vars := w.vars ++ [(nsk ++ "/" ++ symk, varNew ns sym)] }
    ns sym nsk symk (varNew ns sym) hns hsym
    (wfind?_append_same_of_absent w.vars (nsk ++ "/" ++ symk) (varNew ns sym) hv)]

/-! ## Parameter sorting: sorted fixed points and idempotence -/

theorem insertParam_eq_cons_of_forall_le (p q : Value) (qs : List Value)
    (h : ∀ x ∈ q :: qs, paramIdx p ≤ paramIdx x) :
    insertParam p (q :: qs) = p :: q :: qs := by
  unfold insertParam
  have hq : paramIdx p ≤ paramIdx q := h q (List.mem_cons_self ..)
  simp [hq]

theorem insertParam_eq_self_of_forall_le (p : Value) (qs : List Value)
    (h : ∀ x ∈ qs, paramIdx p ≤ paramIdx x) :
    insertParam p qs = p :: qs := by
  cases qs with
  | nil => rfl
  | cons q qs => exact insertParam_eq_cons_of_forall_le p q qs h

theorem sortParams_eq_self_of_sorted (ps : List Value) (h : ParamSorted ps) :
    sortParams ps = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      have hpair : List.Pairwise (fun a b => paramIdx a ≤ paramIdx b) (p :: ps) := h
      have hp : ∀ x ∈ ps, paramIdx p ≤ paramIdx x := by
        intro x hx
        exact List.rel_of_pairwise_cons hpair hx
      have htail : ParamSorted ps := (List.pairwise_cons.mp hpair).2
      calc
        sortParams (p :: ps) = insertParam p (sortParams ps) := rfl
        _ = insertParam p ps := by rw [ih htail]
        _ = p :: ps := insertParam_eq_self_of_forall_le p ps hp

theorem sortParams_idempotent (ps : List Value) :
    sortParams (sortParams ps) = sortParams ps :=
  sortParams_eq_self_of_sorted (sortParams ps) (sortParams_pairwise ps)

theorem sortParams_length (ps : List Value) : (sortParams ps).length = ps.length :=
  (sortParams_perm ps).length_eq

theorem sortParams_two_equal_idx (p q : Value) (h : paramIdx p = paramIdx q) :
    sortParams [p, q] = [p, q] := by
  apply sortParams_eq_self_of_sorted
  rw [ParamSorted, List.pairwise_cons]
  constructor
  · intro a ha
    simp at ha
    subst ha
    omega
  · simp

/-! ## Reader hex helpers -/

theorem parseHex_ofList_singleton (c : Char) :
    parseHex (String.ofList [c]) = hexDigit c := by
  unfold parseHex
  rw [String.toList_ofList]
  simp only [List.foldl]
  cases h : hexDigit c with
  | none => simp
  | some d => simp

end Clj

#print axioms Clj.utf16Units_emoji
#print axioms Clj.utf16Units_ascii_ab
#print axioms Clj.countV_str_utf16
#print axioms Clj.countV_str_emoji
#print axioms Clj.countV_str_ascii_ab
#print axioms Clj.stringCharAt_emoji_high
#print axioms Clj.stringCharAt_emoji_low
#print axioms Clj.stringCharAt_emoji_oob
#print axioms Clj.stringCharAt_in_bounds
#print axioms Clj.seqList_str_utf16
#print axioms Clj.seqList_str_emoji
#print axioms Clj.firstV_str_utf16
#print axioms Clj.restV_str_utf16
#print axioms Clj.firstV_str_emoji
#print axioms Clj.restV_str_emoji
#print axioms Clj.nthV_str_emoji_1
#print axioms Clj.getV_str_emoji_1
#print axioms Clj.firstV_str_empty
#print axioms Clj.restV_str_empty
#print axioms Clj.getV_str_in_bounds
#print axioms Clj.getV_str_out_of_bounds
#print axioms Clj.nthV_str_in_bounds
#print axioms Clj.stringIndexOf_emoji_low
#print axioms Clj.stringLastIndexOf_emoji_low
#print axioms Clj.stringIndexOf_ascii_b
#print axioms Clj.stringLastIndexOf_ascii_b
#print axioms Clj.countV_mapEntry
#print axioms Clj.firstV_mapEntry
#print axioms Clj.restV_mapEntry
#print axioms Clj.getV_mapEntry_zero
#print axioms Clj.getV_mapEntry_one
#print axioms Clj.seqList_mapEntry
#print axioms Clj.countV_first_mapv_singleton
#print axioms Clj.nextV_mapv_empty
#print axioms Clj.nextV_mapv_singleton
#print axioms Clj.restV_mapv_empty
#print axioms Clj.restV_mapv_singleton
#print axioms Clj.seqV_mapv_empty
#print axioms Clj.seqV_mapv_singleton
#print axioms Clj.countV_mapv_two
#print axioms Clj.getV_vec_in_bounds
#print axioms Clj.getV_vec_out_of_bounds
#print axioms Clj.assocV_vec_update
#print axioms Clj.assocV_vec_append
#print axioms Clj.assocV_vec_negative
#print axioms Clj.assocV_vec_too_large
#print axioms Clj.nthV_vec_in_bounds
#print axioms Clj.nthV_lst_in_bounds
#print axioms Clj.containsV_vec
#print axioms Clj.getV_lst
#print axioms Clj.conjV_lst
#print axioms Clj.conjV_vec
#print axioms Clj.firstV_lst_cons
#print axioms Clj.restV_lst_cons
#print axioms Clj.countV_conjV_lst
#print axioms Clj.conjV_nil
#print axioms Clj.conjV_empty_set
#print axioms Clj.getV_mapv_existing
#print axioms Clj.getV_mapv_missing
#print axioms Clj.assocV_mapv_inserts
#print axioms Clj.assocV_mapv_replaces_value
#print axioms Clj.assocV_mapv_empty_insert
#print axioms Clj.getV_after_assocV_mapv_new
#print axioms Clj.dissocV_mapv_removes
#print axioms Clj.dissocV_mapv_absent
#print axioms Clj.dissocV_mapv_empty
#print axioms Clj.conjV_mapv_nil_entry
#print axioms Clj.keysV_mapv_cons
#print axioms Clj.valsV_mapv_cons
#print axioms Clj.keysV_mapv_empty
#print axioms Clj.valsV_mapv_empty
#print axioms Clj.assocV_nil
#print axioms Clj.getV_nil
#print axioms Clj.dissocV_nil
#print axioms Clj.keysV_nil
#print axioms Clj.valsV_nil
#print axioms Clj.pamPairsFs_single_pair
#print axioms Clj.countV_pam_single_pair
#print axioms Clj.firstV_pam_single_pair
#print axioms Clj.firstV_pam_empty
#print axioms Clj.keysV_pam_single_pair
#print axioms Clj.valsV_pam_single_pair
#print axioms Clj.keysV_pam_two_pairs
#print axioms Clj.valsV_pam_two_pairs
#print axioms Clj.seqList_pam_single_pair
#print axioms Clj.seqList_pam_two_pairs
#print axioms Clj.restV_pam_single_pair
#print axioms Clj.restV_pam_two_pairs
#print axioms Clj.nextV_pam_single_pair
#print axioms Clj.nextV_pam_two_pairs
#print axioms Clj.equiv_mapEntry_vec_concrete
#print axioms Clj.equiv_vec_mapEntry_concrete
#print axioms Clj.equiv_mapEntry_lst_concrete
#print axioms Clj.equiv_lst_mapEntry_concrete
#print axioms Clj.jarraySet_in_bounds
#print axioms Clj.jarrayClone_jarray
#print axioms Clj.jarrayFrom_length
#print axioms Clj.popBindings_pushBindings_eq
#print axioms Clj.popBindings_empty_eq
#print axioms Clj.pushBindings_bindings
#print axioms Clj.pushBindings_stack
#print axioms Clj.popBindings_push_stack
#print axioms Clj.varGet_pop_push
#print axioms Clj.varGet_binding_fallback
#print axioms Clj.wassoc_length_fresh
#print axioms Clj.wassoc_length_update
#print axioms Clj.namespaceFindOrCreate_second_same_existing
#print axioms Clj.namespaceFindOrCreate_second_same_fresh
#print axioms Clj.namespaceIntern_second_same_existing
#print axioms Clj.namespaceIntern_second_same_fresh
#print axioms Clj.insertParam_eq_cons_of_forall_le
#print axioms Clj.insertParam_eq_self_of_forall_le
#print axioms Clj.sortParams_eq_self_of_sorted
#print axioms Clj.sortParams_idempotent
#print axioms Clj.sortParams_length
#print axioms Clj.sortParams_two_equal_idx
#print axioms Clj.parseHex_ofList_singleton
