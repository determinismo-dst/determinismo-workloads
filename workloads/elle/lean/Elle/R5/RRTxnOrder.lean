import Elle.R5.RRKeys
import Elle.R5.RRNoThrow
import Elle.R5.RRWitness

/-!
# Round 5: rw-register's transaction-order source

With `:transaction-order`, the caller hands Elle a place for each transaction (a map from op index
to an integer). `key-writes-version-sorted` (rw_register.clj:210) collects each key's external
writes of `:ok` and `:info` ops with their writers' places, newest first, and sorts them stably by
place (`nil`, no place, before every number). `transaction-order-graphs` (rw_register.clj:234)
links successive values.

The edges hold where the database's version orders follow the places: `TxnOrderKeys`, along each
key's version order, writers' places strictly increase. That is the option's assumption. It says
nothing of ties: two committed writers of a key with the same place, or one with none, contradict
it, since Elle's stable sort orders them by history (newest first), which the database need not
have done.

- `kw_inner`, `kw_outer`, `kw_entry`: each key's list holds distinct values, each written last by
  an op that is not an invocation, with that op's place.
- `txnOrder_edge`: an edge joins two successive values of a key's sorted list.
- **`txnOrder_sound`**: under `TxnOrderKeys`, the source is sound. The two values are distinct;
  each names its writer's position (`pos_of_ver`); were the second's writer first, its place would
  be smaller, against the sort.
- **`sources_sound_all`**, **`rr_analyze_cycle_clean_all`**: Theorem 1 for rw-register with every
  version-graph source, where the database keeps what each option assumes.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister RInterp

variable {h : History} {I : RInterp}

/-- `:transaction-order`'s assumption, about the database: along each key's version order, the
writers' places strictly increase (so each such writer has one). -/
def TxnOrderKeys (I : RInterp) (ord : List (Nat × Int)) : Prop :=
  ∀ (k p q w w' : Nat), (I.ord k)[p]? = some w → (I.ord k)[q]? = some w' → p < q →
    ∃ n n', ord.lookup w = some n ∧ ord.lookup w' = some n' ∧ n < n'

theorem cmpVersion_trans (a b c : Option Int) : cmpVersion a b = true → cmpVersion b c = true →
    cmpVersion a c = true := by
  cases a <;> cases b <;> cases c <;> simp [cmpVersion] <;> omega

theorem cmpVersion_total (a b : Option Int) : (cmpVersion a b || cmpVersion b a) = true := by
  cases a <;> cases b <;> simp [cmpVersion] <;> omega

/-! ## Each key's list -/

/-- An entry `(v, place)` of key `k`'s list: `o` (not an invocation) wrote `v` last to `k`, and
`place` is `o`'s. -/
def KWEntry (h : History) (ord : List (Nat × Int)) (k : Nat) (p : Val × Option Int) (o : Op) : Prop :=
  o ∈ h.toList ∧ o.type ≠ .invoke ∧ (k, p.1) ∈ extWrites o.value ∧ p.2 = ord.lookup o.index

/-- Each key's list: distinct values, each an entry of an op with `Q`. -/
def KWInv (h : History) (ord : List (Nat × Int)) (Q : Op → Prop) (m : List (Nat × List (Val × Option Int))) :
    Prop :=
  ∀ k vs, (k, vs) ∈ m → (vs.map (·.1)).Nodup ∧ ∀ p ∈ vs, ∃ o, KWEntry h ord k p o ∧ Q o

/-- One op's pass: its entries are added once per key (its keys are distinct), and a value already
in the key's list came from an earlier op, which can't write the same value. -/
theorem kw_inner (hw : WFR h) {ord : List (Nat × Int)} {o : Op} (ho : o ∈ h.toList) (hni : o.type ≠ .invoke)
    (Q : Op → Prop) (hQ : Q o)
    (F : List (Nat × List (Val × Option Int)) → Nat × Val → List (Nat × List (Val × Option Int)))
    (hF : ∀ m kv, F m kv = amUpdate m kv.1 [] ((kv.2, ord.lookup o.index) :: ·)) :
    ∀ L : List (Nat × Val), (L.map (·.1)).Nodup → (∀ kv ∈ L, kv ∈ extWrites o.value) → ∀ m,
      (∀ k vs, (k, vs) ∈ m → (vs.map (·.1)).Nodup ∧ ∀ p ∈ vs, ∃ o', KWEntry h ord k p o' ∧ Q o' ∧
        (o'.index < o.index ∨ (o' = o ∧ k ∉ L.map (·.1)))) →
      KWInv h ord (fun o' => Q o' ∧ (o'.index < o.index ∨ o' = o)) (L.foldl F m) := by
  intro L
  induction L with
  | nil =>
    intro _ _ m hm k vs hkvs
    obtain ⟨hn, he⟩ := hm k vs hkvs
    refine ⟨hn, fun p hp => ?_⟩
    obtain ⟨o', he', hq, hlt | ⟨rfl, -⟩⟩ := he p hp
    · exact ⟨o', he', hq, Or.inl hlt⟩
    · exact ⟨_, he', hq, Or.inr rfl⟩
  | cons kv L ih =>
    obtain ⟨k0, v0⟩ := kv
    intro hn hsub m hm
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.foldl_cons, hF]
    have hmem : (k0, v0) ∈ extWrites o.value := hsub _ List.mem_cons_self
    refine ih hn.2 (fun kv h => hsub kv (List.mem_cons_of_mem _ h)) _ ?_
    intro k vs hkvs
    rcases amUpdate_mem hkvs with hkvs | hkvs
    · obtain ⟨hn', he⟩ := hm k vs hkvs
      refine ⟨hn', fun p hp => ?_⟩
      obtain ⟨o', he', hq, hlt | ⟨rfl, hk⟩⟩ := he p hp
      · exact ⟨o', he', hq, Or.inl hlt⟩
      · exact ⟨_, he', hq, Or.inr ⟨rfl, fun h => hk (List.mem_cons_of_mem _ h)⟩⟩
    · simp only [Prod.mk.injEq] at hkvs
      obtain ⟨rfl, rfl⟩ := hkvs
      -- the old entries of `k0` came from earlier ops
      have hold : ∀ p ∈ (m.lookup k).getD [], ∃ o', KWEntry h ord k p o' ∧ Q o' ∧ o'.index < o.index := by
        intro p hp
        obtain ⟨l, hl, hpl⟩ := mem_lookup_getD hp
        obtain ⟨o', he', hq, hlt | ⟨-, hk⟩⟩ := (hm k l hl).2 p hpl
        · exact ⟨o', he', hq, hlt⟩
        · exact (hk (by simp)).elim
      have holdn : (((m.lookup k).getD []).map (·.1)).Nodup := by
        cases hl : m.lookup k with
        | none => simp
        | some l => simpa using (hm k l (lookup_mem hl)).1
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hv => ?_, holdn⟩
        obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hv
        obtain ⟨o', ⟨ho', hni', hm', -⟩, -, hlt⟩ := hold p hp
        rw [hpv] at hm'
        have := writer_unique hw (op_at_ix hw.idx ho') (op_at_ix hw.idx ho) hni' hni hm' hmem
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨o, ⟨ho, hni, hmem, rfl⟩, hQ, Or.inr ⟨rfl, hn.1⟩⟩
        · obtain ⟨o', he', hq, hlt⟩ := hold p hp
          exact ⟨o', he', hq, Or.inl hlt⟩

/-- The pass over the history, in index order: each list keeps distinct values, each entry an
op's. -/
theorem kw_outer (hw : WFR h) {ord : List (Nat × Int)}
    (S : List (Nat × List (Val × Option Int)) → Op → List (Nat × List (Val × Option Int)))
    (F : Op → List (Nat × List (Val × Option Int)) → Nat × Val → List (Nat × List (Val × Option Int)))
    (hS : ∀ m o, S m o = if (o.isInvoke || o.isFail) = true then m else (extWrites o.value).foldl (F o) m)
    (hF : ∀ o m kv, F o m kv = amUpdate m kv.1 [] ((kv.2, ord.lookup o.index) :: ·)) :
    ∀ O : List Op, (∀ o ∈ O, o ∈ h.toList) → O.Pairwise (fun a b => a.index < b.index) → ∀ m,
      KWInv h ord (fun o' => ∀ o'' ∈ O, o'.index < o''.index) m → KWInv h ord (fun _ => True) (O.foldl S m) := by
  intro O
  induction O with
  | nil =>
    intro _ _ m hm k vs hkvs
    obtain ⟨hn, he⟩ := hm k vs hkvs
    exact ⟨hn, fun p hp => by obtain ⟨o, he', -⟩ := he p hp; exact ⟨o, he', trivial⟩⟩
  | cons o O ih =>
    intro hsub hp m hm
    rw [List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    apply ih (fun o' h => hsub o' (List.mem_cons_of_mem _ h)) hp.2
    rw [hS]
    split
    · intro k vs hkvs
      obtain ⟨hn, he⟩ := hm k vs hkvs
      exact ⟨hn, fun p hp' => by
        obtain ⟨o', he', hq⟩ := he p hp'
        exact ⟨o', he', fun o'' h => hq o'' (List.mem_cons_of_mem _ h)⟩⟩
    · rename_i hc
      have hni : o.type ≠ .invoke := by
        intro e; apply hc; simp [Op.isInvoke, e]
      have key := kw_inner hw (hsub o List.mem_cons_self) hni (fun o' => ∀ o'' ∈ O, o'.index < o''.index)
        hp.1 (F o) (hF o) (extWrites o.value) (extWrites_keys _) (fun _ h => h) m (by
          intro k vs hkvs
          obtain ⟨hn, he⟩ := hm k vs hkvs
          refine ⟨hn, fun p hp' => ?_⟩
          obtain ⟨o', he', hq⟩ := he p hp'
          exact ⟨o', he', fun o'' h => hq o'' (List.mem_cons_of_mem _ h),
            Or.inl (hq o List.mem_cons_self)⟩)
      intro k vs hkvs
      obtain ⟨hn, he⟩ := key k vs hkvs
      refine ⟨hn, fun p hp' => ?_⟩
      obtain ⟨o', he', hq, hlt | rfl⟩ := he p hp'
      · exact ⟨o', he', hq⟩
      · exact ⟨_, he', hp.1⟩

/-- **What `key-writes-version-sorted` lists for a key**: its list sorted by place, of distinct
values, each an op's entry. -/
theorem kw_entry (hw : WFR h) {ord : List (Nat × Int)} {k : Nat} {vs' : List Val}
    (hm : (k, vs') ∈ keyWritesVersionSorted h.toList ord) :
    ∃ vs : List (Val × Option Int), (vs.map (·.1)).Nodup ∧ (∀ p ∈ vs, ∃ o, KWEntry h ord k p o) ∧
      vs' = (vs.mergeSort fun a b => cmpVersion a.2 b.2).map (·.1) := by
  unfold keyWritesVersionSorted at hm
  obtain ⟨⟨k', vs⟩, hkvs, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hn, he⟩ := kw_outer hw (ord := ord) _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) h.toList (fun _ h => h)
    (history_sorted hw.idx) [] (fun k vs h => by cases h) k' vs hkvs
  exact ⟨vs, hn, fun p hp => by obtain ⟨o, he', -⟩ := he p hp; exact ⟨o, he'⟩, rfl⟩

/-! ## The source's edges -/

theorem zip_drop_mem {α : Type} {l : List α} {a b : α} (hm : (a, b) ∈ l.zip (l.drop 1)) :
    ∃ i, l[i]? = some a ∧ l[i + 1]? = some b := by
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp hm
  simp only [List.length_zip, List.length_drop] at hn
  have h1 : n < l.length := by omega
  have h2 : n + 1 < l.length := by omega
  simp only [List.getElem_zip, List.getElem_drop, Nat.add_comm 1 n, Prod.mk.injEq] at he
  exact ⟨n, List.getElem?_eq_some_iff.mpr ⟨h1, he.1⟩, List.getElem?_eq_some_iff.mpr ⟨h2, he.2⟩⟩

/-- **An edge of `transaction-order-graphs` joins two successive values of a key's list.** -/
theorem txnOrder_edge {hl : List Op} {ord : List (Nat × Int)} {k : Nat} {x y : Val}
    (he : VGEdge (transactionOrderGraphs hl ord) k x y) :
    ∃ vs, (k, vs) ∈ keyWritesVersionSorted hl ord ∧ ∃ i, vs[i]? = some x ∧ vs[i + 1]? = some y := by
  unfold transactionOrderGraphs at he
  let P : VGraphs → Prop := fun vgs => ∀ k x y, VGEdge vgs k x y →
    ∃ vs, (k, vs) ∈ keyWritesVersionSorted hl ord ∧ ∃ i, vs[i]? = some x ∧ vs[i + 1]? = some y
  refine foldl_inv _ _ [] P (fun k x y h => by obtain ⟨es, hes, _⟩ := h; cases hes) ?_ k x y he
  intro ⟨k0, vs⟩ hkvs vgs hvgs
  refine foldl_inv _ _ _ P ?_ ?_
  · intro k x y he
    obtain ⟨es, hes, hxy⟩ := he
    rcases amUpdate_mem hes with hes | hes
    · exact hvgs k x y ⟨es, hes, hxy⟩
    · simp only [Prod.mk.injEq] at hes
      obtain ⟨rfl, rfl⟩ := hes
      exact hvgs k x y (edge_of_lookup hxy)
  · intro ⟨a, b⟩ hab acc hacc k x y he
    rcases vgLink_edge he with he | ⟨rfl, rfl, rfl⟩
    · exact hacc k x y he
    · exact ⟨vs, hkvs, zip_drop_mem hab⟩

/-- **The transaction-order source is sound** where each key's versions follow the places. -/
theorem txnOrder_sound (hw : WFR h) (hI : I.Clean h) {ord : List (Nat × Int)} (hT : TxnOrderKeys I ord) :
    VGSound h I (transactionOrderGraphs h.toList ord) := by
  intro k x y he i j hi hj hvi hvj
  obtain ⟨vs', hkvs, n, hx, hy⟩ := txnOrder_edge he
  obtain ⟨vs, hnd, hent, rfl⟩ := kw_entry hw hkvs
  let L := vs.mergeSort fun a b => cmpVersion a.2 b.2
  have hsorted : L.Pairwise (fun a b => cmpVersion a.2 b.2) :=
    List.pairwise_mergeSort (fun a b c => cmpVersion_trans a.2 b.2 c.2) (fun a b => cmpVersion_total a.2 b.2) vs
  have hperm : L.Perm vs := List.mergeSort_perm vs _
  have hndL : (L.map (·.1)).Nodup := (hperm.map _).nodup_iff.mpr hnd
  have hxy : x ≠ y := by
    obtain ⟨h1', e1⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨h2', e2⟩ := List.getElem?_eq_some_iff.mp hy
    have := List.pairwise_iff_getElem.mp hndL n (n + 1) h1' h2' (by omega)
    rw [e1, e2] at this; exact this
  rw [List.getElem?_map] at hx hy
  obtain ⟨⟨x', px⟩, hLx, hx'⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨⟨y', py⟩, hLy, hy'⟩ := Option.map_eq_some_iff.mp hy
  simp only at hx' hy'
  subst hx' hy'
  obtain ⟨hn1, hLx'⟩ := List.getElem?_eq_some_iff.mp hLx
  obtain ⟨hn2, hLy'⟩ := List.getElem?_eq_some_iff.mp hLy
  have hcmp : cmpVersion px py = true := by
    have := List.pairwise_iff_getElem.mp hsorted n (n + 1) hn1 hn2 (by omega)
    rw [hLx', hLy'] at this; exact this
  obtain ⟨ox, ⟨hox, hnix, hmx, hpx⟩⟩ := hent _ (hperm.mem_iff.mp (List.mem_of_getElem? hLx))
  obtain ⟨oy, ⟨hoy, hniy, hmy, hpy⟩⟩ := hent _ (hperm.mem_iff.mp (List.mem_of_getElem? hLy))
  simp only at hpx hpy hmx hmy
  have hfx := fw_of_mem (op_at_ix hw.idx hox) hmx
  have hfy := fw_of_mem (op_at_ix hw.idx hoy) hmy
  obtain ⟨pa, hpa, rfl⟩ := pos_of_ver hw hI (op_at_ix hw.idx hox) hnix hfx hi hvi
  obtain ⟨pb, hpb, rfl⟩ := pos_of_ver hw hI (op_at_ix hw.idx hoy) hniy hfy hj hvj
  rcases Nat.lt_trichotomy pa pb with hlt | heq | hgt
  · omega
  · subst heq
    rw [hpa] at hpb
    have e := Option.some.inj hpb
    rw [← e, hfx] at hfy
    exact (hxy (Option.some.inj hfy)).elim
  · obtain ⟨n1, n2, hl1, hl2, hlt⟩ := hT k pb pa oy.index ox.index hpb hpa hgt
    rw [hpx, hl2, hpy, hl1] at hcmp
    simp only [cmpVersion, decide_eq_true_eq] at hcmp
    omega

/-! ## Every source -/

/-- **Every version-graph source is sound** where the database keeps what each option assumes:
places followed (`:transaction-order`), writes after reads (`:wfr-keys?`), each key's versions in
process order (`:sequential-keys?`) or real-time order (`:linearizable-keys?`). -/
theorem sources_sound_all (hw : WFR h) (hI : I.Clean h) {opts : Opts}
    (hord : ∀ ord, opts.txnOrder = some ord → TxnOrderKeys I ord)
    (hwfr : opts.wfrKeys = true → WfrKeys h I)
    (hseq : opts.sequentialKeys = true → KeysFollow h I (processGraph h).graph)
    (hlin : opts.linearizableKeys = true → KeysFollow h I (realtimeFor opts h)) :
    ∀ src ∈ sources opts h, VGSound h I src.2 := by
  cases ho : opts.txnOrder with
  | none => exact sources_sound_keys hw hI ho hwfr hseq hlin
  | some ord =>
    intro src hsrc
    have hrest := sources_sound_keys (opts := { opts with txnOrder := none }) hw hI rfl hwfr hseq hlin
    unfold sources at hsrc hrest
    simp only [ho, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hsrc
    rcases hsrc with rfl | rfl | hsrc
    · exact initialState_sound hw hI _
    · exact txnOrder_sound hw hI (hord ord ho)
    · exact hrest src (by simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
        List.mem_append]; exact Or.inr hsrc)

/-- **Theorem 1 for rw-register, every version-graph source.** Without D13's fix, with or
without D6's and D1's: every cycle case the check reports shows, in every clean interpretation in
which the database keeps what the options assume, what `classify` names it, or a G-single through
one of D1's unread steps. -/
theorem rr_analyze_cycle_clean_all {opts : Opts} {extra : Extra} (hw : WFR h) (he : ExtraOK extra)
    {o : Order} (hO : OrderOK o) (h13 : opts.fixD13 = false) (hI : I.Clean h)
    (hord : ∀ ord, opts.txnOrder = some ord → TxnOrderKeys I ord)
    (hwfr : opts.wfrKeys = true → WfrKeys h I)
    (hseq : opts.sequentialKeys = true → KeysFollow h I (processGraph h).graph)
    (hlin : opts.linearizableKeys = true → KeysFollow h I (realtimeFor opts h)) {m : Anomalies}
    (ha : analyze opts h extra o = .ok m) {k : String} {cs : List Case} (hk : (k, cs) ∈ m) {c : List Nat}
    {steps : List Step} (hcs : Case.cycle c steps ∈ cs) : RRClean h I steps :=
  rr_analyze_cycle_clean hw he hO h13 hI (sources_sound_all hw hI hord hwfr hseq hlin) ha hk hcs

/-- The witness keeps a transaction order too: each key has one committed writer, so places can't
disagree with its version order. -/
theorem skew_txnOrder : TxnOrderKeys Witness.skewI [(1, 0), (3, 1)] := by
  intro k p q w w' _ hq hlt
  have hlen : (Witness.skewI.ord k).length ≤ 1 := by
    simp only [Witness.skewI]; split <;> simp
  have := (List.getElem?_eq_some_iff.mp hq).1
  omega

/-- **The hypotheses hold together with a transaction order.** -/
theorem rr_hypotheses_satisfiable_txn :
    ∃ h I ord, WFR h ∧ RInterp.Clean h I ∧ TxnOrderKeys I ord ∧
      ∀ src ∈ sources { txnOrder := some ord } h, VGSound h I src.2 :=
  ⟨Witness.skew, Witness.skewI, _, Witness.skew_wfr, Witness.skew_clean, skew_txnOrder,
    sources_sound_all Witness.skew_wfr Witness.skew_clean (fun _ e => by cases e; exact skew_txnOrder)
      (fun e => by cases e) (fun e => by cases e) (fun e => by cases e)⟩

end Elle.R5.RR
