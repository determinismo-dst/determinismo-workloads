import Elle.R5.RRCycle

/-!
# Round 5: rw-register's sequential-keys and linearizable-keys sources

With `:sequential-keys?` and `:linearizable-keys?`, Elle infers version orders from a transaction
graph: the process graph, or the real-time graph. `transaction-graph->version-graphs`
(rw_register.clj:464) builds the *external key graph* (rw_register.clj:278-462): for each op and
key, the nearest ops downstream that touch the key. Then it links the version the op left the key
at to the version each of those ops first saw (`vgOfEntry`).

Those edges hold in an interpretation only if the database keeps each key's versions in the order
of the graph's paths: Elle's assumption for these options, stated as `KeysFollow`.

- `kgOf_inv`: every downstream op of an entry of the external key graph is reachable from the
  entry's op, and touches the key. That is all soundness needs of the graph search, so the
  shadowing and condensing need not be proved minimal.
- `vgOfEntry_edge`: what an edge of one entry is.
- `entry_edge_sound`, `txnGraphVG_sound`: under `KeysFollow`, the source is sound.
- `sources_sound_keys`, `rr_analyze_cycle_clean_keys`: Theorem 1 with every source but the
  transaction order.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister RInterp

variable {h : History} {I : RInterp}

/-! ## The assumption -/

/-- `b` follows `a` along a path of `g`. -/
def Reach (g : Graph) (a b : Nat) : Prop := Plus (fun x y => g.HasPair x y) a b

/-- The version transaction `a` left key `k` at: the one it installed, else the one it read. -/
def LastVer (h : History) (I : RInterp) (a k i : Nat) : Prop :=
  (∃ p : Nat, (I.ord k)[p]? = some a ∧ i = p + 1) ∨ ((∀ p : Nat, (I.ord k)[p]? ≠ some a) ∧ ExtRead h I a k i)

/-- A version of key `k` transaction `b` read or installed. -/
def SomeVer (h : History) (I : RInterp) (b k j : Nat) : Prop :=
  ExtRead h I b k j ∨ ∃ p : Nat, (I.ord k)[p]? = some b ∧ j = p + 1

/-- Each key's versions follow `g`'s paths (Elle's `:sequential-keys?` for the process graph,
`:linearizable-keys?` for the real-time graph; an assumption about the database): what a
transaction leaves a key at is no later than what any transaction after it reads or installs. -/
def KeysFollow (h : History) (I : RInterp) (g : Graph) : Prop :=
  ∀ a b k i j, Reach g a b → LastVer h I a k i → SomeVer h I b k j → i ≤ j

/-! ## The external key graph -/

/-- The keys an op touches, as `transaction-graph->version-graphs` reads them. -/
def keysOfH (h : History) (i : Nat) : List Nat := ((h[i]?).map extKeys).getD []

/-- What the external key graph holds: downstream ops reachable from their op, touching their key. -/
def KGInv (g : Graph) (keysOf : Nat → List Nat) (kg : KG) : Prop :=
  ∀ op m, (op, m) ∈ kg → ∀ k st, (k, st) ∈ m → ∀ b ∈ st, Reach g op b ∧ k ∈ keysOf b

theorem setUnion_mem {a b : List Nat} {x : Nat} (hx : x ∈ setUnion a b) : x ∈ a ∨ x ∈ b := by
  unfold setUnion at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (List.mem_filter.mp hx).1

theorem setDiff_mem {a b : List Nat} {x : Nat} (hx : x ∈ setDiff a b) : x ∈ a := (List.mem_filter.mp hx).1

theorem foldl_amPut_mem {β : Type} (v : β) : ∀ (ks : List Nat) (m0 : List (Nat × β)) {x : Nat × β},
    x ∈ ks.foldl (fun m k => amPut m k v) m0 → x ∈ m0 ∨ (x.1 ∈ ks ∧ x.2 = v)
  | [], _, _, hx => Or.inl hx
  | k :: ks, m0, x, hx => by
    simp only [List.foldl_cons] at hx
    rcases foldl_amPut_mem v ks _ hx with hx | ⟨h1, h2⟩
    · rcases amPut_mem hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr ⟨List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- `ext-key-graph-search-op` keeps the invariant: its new entry lists, per key, direct successors
touching the key and the downstream ops of successors, each reachable. -/
theorem searchOp_inv {g : Graph} {o : Order} (hO : OrderOK o) {keysOf : Nat → List Nat} {kg : KG}
    (hkg : KGInv g keysOf kg) (op : Nat) : KGInv g keysOf (searchOp g o keysOf kg op) := by
  unfold searchOp
  simp only [Id.run, bind, pure]
  let R : List (Nat × List Nat) → Prop := fun reach => ∀ k st, (k, st) ∈ reach → ∀ b ∈ st, Reach g op b ∧ k ∈ keysOf b
  generalize hS1 : forIn (m := Id) (g.out o op) _ _ = S1
  have h1 : R S1.2 := by
    rw [← hS1]
    refine forIn_list_inv (g.out o op) (([] : List (Nat × List Nat)), ([] : List (Nat × List Nat))) _
      (fun st => R st.2) (fun k st h => by cases h) ?_
    intro op2 hop2 st hst
    have hedge : g.HasPair op op2 := Elle.R5.out_pair hO hop2
    refine forIn_list_inv _ st.2 _ R hst ?_
    intro ⟨k, s⟩ hks r hr k' st' hm b hb
    have hm : (k', st') ∈ amUpdate r k [] (fun x => setUnion x s) := hm
    rcases amUpdate_mem hm with hm | hm
    · exact hr k' st' hm b hb
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rcases setUnion_mem hb with hb | hb
      · obtain ⟨l, hl, hbl⟩ := mem_lookup_getD hb
        exact hr _ _ hl b hbl
      · rcases foldl_amPut_mem [op2] _ _ hks with hks | ⟨hk, hs⟩
        · obtain ⟨m, hm, hkm⟩ := mem_lookup_getD (m := kg) (k := op2) (x := (k', s)) hks
          obtain ⟨hreach, hkb⟩ := hkg op2 m hm k' s hkm b hb
          exact ⟨Plus.cons hedge hreach, hkb⟩
        · simp only at hs hk
          subst hs
          simp only [List.mem_singleton] at hb
          subst hb
          exact ⟨Plus.one hedge, hk⟩
  generalize hS2 : forIn (m := Id) S1.1 S1.2 _ = S2
  have h2 : R S2 := by
    rw [← hS2]
    refine forIn_list_inv _ S1.2 _ R h1 ?_
    intro ⟨k, sh⟩ _ r hr
    dsimp only
    split
    · rename_i st hst
      intro k' st' hm b hb
      rcases amPut_mem hm with hm | hm
      · exact hr k' st' hm b hb
      · simp only [Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hr _ _ (lookup_mem hst) b (setDiff_mem hb)
    · exact hr
  intro op' m hm k st hst b hb
  rcases amPut_mem hm with hm | hm
  · exact hkg op' m hm k st hst b hb
  · simp only [Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact h2 k st hst b hb

/-- `ext-key-graph-condense` only filters an entry. -/
theorem condense_inv {g : Graph} {keysOf : Nat → List Nat} {kg : KG} (hkg : KGInv g keysOf kg) (op : Nat) :
    KGInv g keysOf (condense g keysOf kg op) := by
  unfold condense
  split
  · split
    · rename_i m hm
      intro op' m' hm' k st hst b hb
      rcases amPut_mem hm' with hm' | hm'
      · exact hkg op' m' hm' k st hst b hb
      · simp only [Prod.mk.injEq] at hm'
        obtain ⟨rfl, rfl⟩ := hm'
        exact hkg _ m (lookup_mem hm) k st (List.mem_filter.mp hst).1 b hb
    · exact hkg
  · exact hkg

/-- `ext-key-graph-search` keeps the invariant: it only runs `searchOp` and `condense`. -/
theorem kgSearch_inv {g : Graph} {o : Order} (hO : OrderOK o) {keysOf : Nat → List Nat} {kg0 : KG}
    (hkg : KGInv g keysOf kg0) (pending0 : List Nat) : KGInv g keysOf (kgSearch g o keysOf kg0 pending0) := by
  unfold kgSearch
  simp only [Id.run, bind, pure]
  let Q : Option KG × KG × List Nat × Nat → Prop := fun st => KGInv g keysOf st.2.1 ∧ ∀ r, st.1 = some r → KGInv g keysOf r
  generalize hS : forIn (m := Id) Lean.Loop.mk _ _ = S
  have key : Q S := by
    rw [← hS]
    apply loop_inv _ (fun st => st.2.2.2) (fun st => st.1 = none ∧ KGInv g keysOf st.2.1) Q
    · intro st ⟨_, hst⟩
      obtain ⟨r0, kg, pending, fuel⟩ := st
      simp only at hst ⊢
      by_cases hf : fuel > 0
      · simp only [hf, ↓reduceIte, Id.run]
        cases hl : pending.getLast? with
        | none =>
          simp only []
          exact ⟨hst, fun r hr => by simp only [Option.some.injEq] at hr; subst hr; exact hst⟩
        | some op =>
          simp only []
          by_cases hs : (List.lookup op kg).isSome = true
          · simp only [hs, ↓reduceIte]
            exact ⟨⟨trivial, hst⟩, by omega⟩
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i b' heq
              split at heq <;> cases heq
            · rename_i b' heq
              split at heq
              · cases heq
                refine ⟨⟨rfl, ?_⟩, by simp only; omega⟩
                exact foldl_inv _ _ _ (KGInv g keysOf) (searchOp_inv hO hst op) fun op' _ kg' hkg' => condense_inv hkg' op'
              · cases heq
                exact ⟨⟨rfl, hst⟩, by simp only; omega⟩
      · simp only [hf, ↓reduceIte, Id.run]
        exact ⟨hst, fun r hr => by cases hr⟩
    · exact ⟨rfl, hkg⟩
  cases hS1 : S.1 with
  | none => simp only []; exact key.1
  | some r => simp only []; exact key.2 r hS1

/-- **The external key graph's downstream ops are reachable and touch their key.** -/
theorem kgOf_inv {g : Graph} {o : Order} (hO : OrderOK o) : KGInv g (keysOfH h) (kgOf h g o) := by
  unfold kgOf extKeyGraph
  refine foldl_inv _ _ _ (KGInv g _) (fun op m hm => by cases hm) ?_
  intro op _ kg hkg
  exact condense_inv (kgSearch_inv hO hkg [op]) op

/-! ## One entry's edges -/

/-- The value `vgOfEntry` takes for the op an edge leaves: an `:ok` op's external write, else its
external read, else `nil`; an `:info` op's external write. -/
def lastVal (oa : Op) (k : Nat) : Option Val :=
  if oa.isOk = true then
    some ((List.lookup k (extWrites oa.value)).getD ((List.lookup k (extReads oa.value)).getD Val.nil))
  else if oa.isInfo = true then List.lookup k (extWrites oa.value) else none

/-- The value `vgOfEntry` takes for the op an edge enters: an `:ok` op's external read when an
integer, else its external write, else `nil`; an `:info` op's external write. -/
def firstVal (ob : Op) (k : Nat) : Option Val :=
  if ob.isOk = true then
    some (match List.lookup k (extReads ob.value) with
      | some (Val.int i) => Val.int i
      | _ => (List.lookup k (extWrites ob.value)).getD Val.nil)
  else if ob.isInfo = true then List.lookup k (extWrites ob.value) else none

/-- **What an edge of one entry is**: from the value the entry's op left the key at to the
(different) value a downstream op first saw. -/
theorem vgOfEntry_edge {e : Nat × List (Nat × List Nat)} {k : Nat} {x y : Val}
    (he : VGEdge (vgOfEntry h e) k x y) :
    ∃ oa, h[e.1]? = some oa ∧ ∃ bs, (k, bs) ∈ e.2 ∧ ∃ b ∈ bs, ∃ ob, h[b]? = some ob ∧
      lastVal oa k = some x ∧ firstVal ob k = some y ∧ y ≠ x := by
  unfold vgOfEntry at he
  simp only [Id.run, bind, pure] at he
  split at he
  · rename_i oa hoa
    let P : VGraphs → Prop := fun vgs => ∀ k x y, VGEdge vgs k x y →
      ∃ bs, (k, bs) ∈ e.2 ∧ ∃ b ∈ bs, ∃ ob, h[b]? = some ob ∧ lastVal oa k = some x ∧ firstVal ob k = some y ∧ y ≠ x
    generalize hS : forIn (m := Id) e.2 _ _ = S at he
    have key : P S := by
      rw [← hS]
      refine forIn_list_inv _ [] _ P (fun k x y h => by obtain ⟨es, hes, _⟩ := h; cases hes) ?_
      intro ⟨k0, bs⟩ hkbs vgs hvgs
      dsimp only
      split
      · rename_i v1 hv1
        refine forIn_list_inv _ vgs _ P hvgs ?_
        intro b hb acc hacc
        split
        · rename_i ob hob
          split
          · rename_i v hv
            split
            · rename_i hne
              intro k x y hed
              rcases vgLink_edge hed with hed | ⟨rfl, rfl, rfl⟩
              · exact hacc k x y hed
              · exact ⟨bs, hkbs, b, hb, ob, hob, hv1, hv, by simpa using hne⟩
            · exact hacc
          · exact hacc
        · exact hacc
      · exact hvgs
    obtain ⟨bs, hbs, b, hb, ob, hob, hx, hy, hne⟩ := key k x y he
    exact ⟨oa, hoa, bs, hbs, b, hb, ob, hob, hx, hy, hne⟩
  · obtain ⟨es, hes, _⟩ := he; cases hes

/-! ## Soundness under `KeysFollow` -/

theorem ver_val (hw : WFR h) (hI : I.Clean h) {k i : Nat} (hi : i ≤ (I.ord k).length) :
    ver h I k i = .nil ∨ ∃ n, ver h I k i = .int n := by
  rcases i with _ | i
  · exact Or.inl rfl
  · obtain ⟨w, hiw⟩ : ∃ w, (I.ord k)[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨-, v, hv, hver⟩ := ver_succ hI hiw
    obtain ⟨n, rfl⟩ := fw_int hw hv
    exact Or.inr ⟨n, hver⟩

/-- A written value names its writer's position: if version `i` is what `a` (not an invocation)
writes to `k`, `a` is the order's `(i - 1)`-th writer. -/
theorem pos_of_ver (hw : WFR h) (hI : I.Clean h) {a k i : Nat} {oa : Op} {v : Val} (hoa : h[a]? = some oa)
    (hni : oa.type ≠ .invoke) (hf : fw h a k = some v) (hi : i ≤ (I.ord k).length) (hvi : ver h I k i = v) :
    ∃ p, (I.ord k)[p]? = some a ∧ i = p + 1 := by
  rcases i with _ | p
  · exact absurd hvi.symm (fw_ne_nil hw hf)
  · obtain ⟨c, hpc⟩ : ∃ c, (I.ord k)[p]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hcc, v', hv', hver⟩ := ver_succ hI hpc
    rw [hver] at hvi; subst hvi
    obtain ⟨o, ho, hm⟩ := mem_of_fw hf
    rw [hoa] at ho; cases ho
    obtain ⟨oc, hoc, hmc⟩ := mem_of_fw hv'
    obtain ⟨j, m, hj, hfr, hk, hv⟩ := extWrites_write hm
    obtain ⟨j', m', hj', hfr', hk', hv''⟩ := extWrites_write hmc
    have hw1 : m.f = .w := (hw.rw oa (op_mem h hoa) m (List.mem_of_getElem? hj)).resolve_left hfr
    have hw2 : m'.f = .w := (hw.rw oc (op_mem h hoc) m' (List.mem_of_getElem? hj')).resolve_left hfr'
    have := (hw.wf.uniqW a c j j' oa oc m m' hoa hoc hni (com_ne_invoke hI hcc hoc)
      hj hj' hw1 hw2 (hk.trans hk'.symm) (hv.trans hv''.symm)).1
    subst this
    exact ⟨p, hpc, rfl⟩

theorem lookup_some_of_key {l : List (Nat × Val)} {k : Nat} (hk : k ∈ l.map (·.1)) : ∃ v, l.lookup k = some v := by
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    by_cases hka : k = a
    · subst hka; exact ⟨b, by simp [List.lookup]⟩
    · simp only [List.map_cons, List.mem_cons] at hk
      rcases hk with hk | hk
      · exact absurd hk hka
      · obtain ⟨v, hv⟩ := ih hk
        exact ⟨v, by simp only [List.lookup, show (k == a) = false by simpa using hka]; exact hv⟩

/-- The value an edge leaves is `nil`, or names the version the op left the key at. -/
theorem lastVer_of (hw : WFR h) (hI : I.Clean h) {a k i : Nat} {oa : Op} {x : Val} (hoa : h[a]? = some oa)
    (hx : lastVal oa k = some x) (hi : i ≤ (I.ord k).length) (hvi : ver h I k i = x) :
    x = .nil ∨ LastVer h I a k i := by
  unfold lastVal at hx
  split at hx
  · rename_i hok
    have hokt : oa.type = .ok := by simpa [Op.isOk] using hok
    simp only [Option.some.injEq] at hx
    cases hW : (extWrites oa.value).lookup k with
    | some w =>
      rw [hW] at hx; simp only [Option.getD_some] at hx; subst hx
      have hf : fw h a k = some w := by unfold fw; rw [hoa]; exact hW
      exact Or.inr (Or.inl (pos_of_ver hw hI hoa (by rw [hokt]; decide) hf hi hvi))
    | none =>
      rw [hW] at hx; simp only [Option.getD_none] at hx
      cases hR : (extReads oa.value).lookup k with
      | none => rw [hR] at hx; exact Or.inl hx.symm
      | some r =>
        rw [hR] at hx; simp only [Option.getD_some] at hx; subst hx
        obtain ⟨i0, hi0, hext, hv0, -⟩ := extRead_of hI hoa hokt (extReads_first (lookup_mem hR)).extReadAt
        have := ver_inj hw hI hi hi0 (hvi.trans hv0.symm); subst this
        refine Or.inr (Or.inr ⟨fun p hp => ?_, hext⟩)
        have hm := (hI.ordMem k a).mp (List.mem_of_getElem? hp)
        have : fw h a k = none := by unfold fw; rw [hoa]; exact hW
        rw [this] at hm; simp at hm
  · split at hx
    · rename_i hok hinfo
      have hf : fw h a k = some x := by unfold fw; rw [hoa]; exact hx
      have hni : oa.type ≠ .invoke := by
        intro e; simp [Op.isInfo, e] at hinfo
      exact Or.inr (Or.inl (pos_of_ver hw hI hoa hni hf hi hvi))
    · cases hx

/-- The value an edge enters names a version the op read or installed, or is a `nil` read. -/
theorem someVer_of (hw : WFR h) (hI : I.Clean h) {b k j : Nat} {ob : Op} {y : Val} (hob : h[b]? = some ob)
    (hk : k ∈ extKeys ob) (hy : firstVal ob k = some y) (hj : j ≤ (I.ord k).length) (hvj : ver h I k j = y) :
    (y = .nil ∧ ExtRead h I b k 0) ∨ SomeVer h I b k j := by
  unfold firstVal at hy
  split at hy
  · rename_i hok
    have hokt : ob.type = .ok := by simpa [Op.isOk] using hok
    simp only [Option.some.injEq] at hy
    split at hy
    · rename_i n hR
      subst hy
      obtain ⟨j0, hj0, hext, hv0, -⟩ := extRead_of hI hob hokt (extReads_first (lookup_mem hR)).extReadAt
      have := ver_inj hw hI hj hj0 (hvj.trans hv0.symm); subst this
      exact Or.inr (Or.inl hext)
    · rename_i hnint
      cases hW : (extWrites ob.value).lookup k with
      | some w =>
        rw [hW] at hy; simp only [Option.getD_some] at hy; subst hy
        have hf : fw h b k = some w := by unfold fw; rw [hob]; exact hW
        exact Or.inr (Or.inr (pos_of_ver hw hI hob (by rw [hokt]; decide) hf hj hvj))
      | none =>
        rw [hW] at hy; simp only [Option.getD_none] at hy; subst hy
        have hkr : k ∈ (extReads ob.value).map (·.1) := by
          unfold extKeys at hk
          simp only [hok, Bool.true_or, ↓reduceIte, mem_dedup, List.mem_append] at hk
          rcases hk with hk | hk
          · exact hk
          · obtain ⟨v, hv⟩ := lookup_some_of_key hk
            rw [hW] at hv; cases hv
        obtain ⟨r, hR⟩ := lookup_some_of_key hkr
        obtain ⟨j0, hj0, hext, hv0, -⟩ := extRead_of hI hob hokt (extReads_first (lookup_mem hR)).extReadAt
        rcases ver_val hw hI hj0 with h0 | ⟨n, hn⟩
        · have := ver_eq_nil hw hI hj0 h0; subst this
          exact Or.inl ⟨rfl, hext⟩
        · rw [hn] at hv0; subst hv0
          exact absurd hR (hnint n)
  · split at hy
    · rename_i hok hinfo
      have hf : fw h b k = some y := by unfold fw; rw [hob]; exact hy
      have hni : ob.type ≠ .invoke := by
        intro e; simp [Op.isInfo, e] at hinfo
      exact Or.inr (Or.inr (pos_of_ver hw hI hob hni hf hj hvj))
    · cases hy

/-- **An edge of one entry is sound** where each key's versions follow the graph's paths. -/
theorem entry_edge_sound (hw : WFR h) (hI : I.Clean h) {g : Graph} (hK : KeysFollow h I g) {a b k : Nat}
    {oa ob : Op} {x y : Val} (hoa : h[a]? = some oa) (hob : h[b]? = some ob) (hr : Reach g a b)
    (hk : k ∈ extKeys ob) (hx : lastVal oa k = some x) (hy : firstVal ob k = some y) (hne : y ≠ x)
    {i j : Nat} (hi : i ≤ (I.ord k).length) (hj : j ≤ (I.ord k).length) (hvi : ver h I k i = x)
    (hvj : ver h I k j = y) : i < j := by
  rcases lastVer_of hw hI hoa hx hi hvi with hxn | hl
  · subst hxn
    have := ver_eq_nil hw hI hi hvi; subst this
    rcases j with _ | j
    · exact absurd hvj.symm hne
    · omega
  · rcases someVer_of hw hI hob hk hy hj hvj with ⟨hyn, hext0⟩ | hs
    · have := hK a b k i 0 hr hl (Or.inl hext0)
      have hi0 : i = 0 := by omega
      subst hi0
      exact absurd (hyn.trans hvi) hne
    · have hle := hK a b k i j hr hl hs
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · subst heq; exact absurd (hvj.symm.trans hvi) hne

/-- **`transaction-graph->version-graphs` is sound** where each key's versions follow the graph's
paths. -/
theorem txnGraphVG_sound (hw : WFR h) (hI : I.Clean h) {g : Graph} {o : Order} (hO : OrderOK o)
    (hK : KeysFollow h I g) : VGSound h I (txnGraphToVersionGraphs h g o) := by
  intro k x y hed
  unfold txnGraphToVersionGraphs at hed
  have hinv := kgOf_inv (h := h) (g := g) hO
  let P : VGraphs → Prop := fun vgs => ∀ k x y, VGEdge vgs k x y →
    ∃ e ∈ kgOf h g o, VGEdge (vgOfEntry h e) k x y
  have key : P ((kgOf h g o).foldl (fun vgs e => mergeVG vgs (vgOfEntry h e)) []) := by
    refine foldl_inv _ _ [] P (fun k x y h => by obtain ⟨es, hes, _⟩ := h; cases hes) ?_
    intro e he acc hacc k x y hed
    rcases mergeVG_edge hed with hed | hed
    · exact hacc k x y hed
    · exact ⟨e, he, hed⟩
  obtain ⟨⟨a, ds⟩, he, hed⟩ := key k x y hed
  obtain ⟨oa, hoa, bs, hbs, b, hb, ob, hob, hx, hy, hne⟩ := vgOfEntry_edge hed
  obtain ⟨hr, hkb⟩ := hinv a ds he k bs hbs b hb
  have hk : k ∈ extKeys ob := by simpa [keysOfH, hob] using hkb
  exact fun i j hi hj hvi hvj => entry_edge_sound hw hI hK hoa hob hr hk hx hy hne hi hj hvi hvj

/-! ## Every source but the transaction order -/

/-- **The sources are sound** where the database keeps what each option assumes: writes after
reads for `:wfr-keys?`, each key's versions in process order for `:sequential-keys?`, in real-time
order for `:linearizable-keys?`. -/
theorem sources_sound_keys (hw : WFR h) (hI : I.Clean h) {opts : Opts} (hord : opts.txnOrder = none)
    (hwfr : opts.wfrKeys = true → WfrKeys h I)
    (hseq : opts.sequentialKeys = true → KeysFollow h I (processGraph h).graph)
    (hlin : opts.linearizableKeys = true → KeysFollow h I (realtimeFor opts h)) :
    ∀ src ∈ sources opts h, VGSound h I src.2 := by
  intro src hsrc
  unfold sources at hsrc
  simp only [hord, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hsrc
  rcases hsrc with rfl | hsrc
  · exact initialState_sound hw hI _
  rcases hsrc with (hsrc | hsrc) | hsrc
  · split at hsrc
    · rename_i hk; simp only [List.mem_singleton] at hsrc; subst hsrc; exact wfr_sound hw hI (hwfr hk)
    · cases hsrc
  · split at hsrc
    · rename_i hk; simp only [List.mem_singleton] at hsrc; subst hsrc
      exact txnGraphVG_sound hw hI Elle.R5.default_orderOK (hseq hk)
    · cases hsrc
  · split at hsrc
    · rename_i hk; simp only [List.mem_singleton] at hsrc; subst hsrc
      exact txnGraphVG_sound hw hI Elle.R5.default_orderOK (hlin hk)
    · cases hsrc

/-- **Theorem 1 for rw-register, every source but the transaction order.** Every cycle case the
check reports shows, in every clean interpretation in which the database keeps what the options
assume, what `classify` names it, or a G-single through one of D1's unread steps. -/
theorem rr_analyze_cycle_clean_keys {opts : Opts} {extra : Extra} (hw : WFR h) (he : ExtraOK extra)
    {o : Order} (hO : OrderOK o) (h13 : opts.fixD13 = false) (hord : opts.txnOrder = none) (hI : I.Clean h)
    (hwfr : opts.wfrKeys = true → WfrKeys h I)
    (hseq : opts.sequentialKeys = true → KeysFollow h I (processGraph h).graph)
    (hlin : opts.linearizableKeys = true → KeysFollow h I (realtimeFor opts h)) {m : Anomalies}
    (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat}
    {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : RRClean h I steps :=
  rr_analyze_cycle_clean hw he hO h13 hI (sources_sound_keys hw hI hord hwfr hseq hlin) ha hk hcs

end Elle.R5.RR
