import Elle.R5.RRModel

/-!
# Round 5: what rw-register's graphs and explainers hold

The analysis `graph` (rw_register.clj:879) builds, for a history whose operations sit at their
index, with or without D6's fix (`rdOf`: `ext-reads`, or every external read) and D13's (`:info`
writers indexed too, versions only they wrote stepped over: `vgsOf`), in either of D1's passes:

- `extIndex_inv`, `idxGet_op13`: `ext-index` lists, under a key and a value, `:ok` ops (with D13's
  fix, `:info` ones too) whose external reads (or writes) have that pair.
- `wrGraph_pair`: each `wr` edge runs from a writer of a value (`:ok`, or with D13's fix `:info`)
  to an `:ok` external reader of it.
- `txnGraph_pair`: each edge of `version-graphs->transaction-graph` joins two different ops,
  along an edge `v1 -> v2` of a key's version graph: out of an `:ok` writer or external reader of
  `v1` (with D13's fix, or an `:info` writer an `:ok` read observed, for models prohibiting G1a),
  into a writer of `v2`.
- `explainWr_some`, `explainWwRw_some`: what the two explainers' steps say.
- `graphWith_ok`, `graphWith_unread_ok`: the analysis is those two, then D1's unread steps, then the
  extra graph's.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister

variable {h : History}

/-! ## Loops in `Option` -/

theorem forIn_option_inv {α σ : Type} (l : List α) (P : σ → Prop) (f : α → σ → Option (ForInStep σ))
    (hf : ∀ a ∈ l, ∀ b, P b → ∀ b', (f a b = some (.yield b') ∨ f a b = some (.done b')) → P b') :
    ∀ (s s' : σ), P s → forIn l s f = some s' → P s' := by
  induction l with
  | nil => intro s s' h e; simp [pure] at e; subst e; exact h
  | cons x xs ih =>
    intro s s' h e
    rw [List.forIn_cons] at e
    cases hfx : f x s with
    | none => rw [hfx] at e; cases e
    | some st =>
      rw [hfx] at e
      cases st with
      | done b => simp [bind, pure] at e; subst e
                  exact hf x List.mem_cons_self s h b (Or.inr hfx)
      | yield b =>
        exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b s'
          (hf x List.mem_cons_self s h b (Or.inl hfx)) e

/-! ## `ext-index` (rw_register.clj:164) -/

theorem amUpdate_mem {α β : Type} [BEq α] [LawfulBEq α] {m : List (α × β)} {k : α} {d : β} {f : β → β}
    {x : α × β} (hx : x ∈ amUpdate m k d f) : x ∈ m ∨ x = (k, f ((m.lookup k).getD d)) :=
  amPut_mem hx

theorem mem_lookup_getD {α β : Type} [BEq α] [LawfulBEq α] {m : List (α × List β)} {k : α} {x : β}
    (hx : x ∈ (m.lookup k).getD []) : ∃ l, (k, l) ∈ m ∧ x ∈ l := by
  cases hl : m.lookup k with
  | none => rw [hl] at hx; cases hx
  | some l => rw [hl] at hx; exact ⟨l, lookup_mem hl, hx⟩

/-- What an index holds: under each key and value, `:ok` ops whose `ext` lists that pair. -/
def IdxInv (ext : List Mop → List (Nat × Val)) (hl : List Op) (idx : List (Nat × List (Val × List Nat))) : Prop :=
  ∀ k vr, (k, vr) ∈ idx → ∀ v rs, (v, rs) ∈ vr → ∀ r ∈ rs, ∃ o ∈ hl, o.isOk = true ∧ o.index = r ∧ (k, v) ∈ ext o.value

theorem extIndex_inv (ext : List Mop → List (Nat × Val)) (hl : List Op) : IdxInv ext hl (extIndex ext hl) := by
  unfold extIndex
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine foldl_inv _ _ _ _ (fun k vr h => by cases h) ?_
  intro o ho idx hidx
  have hok := (List.mem_filter.mp ho)
  refine foldl_inv _ _ _ _ hidx ?_
  intro ⟨k, v⟩ hkv idx hidx
  intro k' vr' hkvr v' rs' hvrs r hr
  rcases amUpdate_mem hkvr with hkvr | hkvr
  · exact hidx k' vr' hkvr v' rs' hvrs r hr
  · simp only [Prod.mk.injEq] at hkvr
    obtain ⟨rfl, rfl⟩ := hkvr
    rcases amUpdate_mem hvrs with hvrs | hvrs
    · obtain ⟨vr, hvr, hm⟩ := mem_lookup_getD (m := idx) (k := k') (x := (v', rs')) hvrs
      exact hidx k' vr hvr v' rs' hm r hr
    · simp only [Prod.mk.injEq] at hvrs
      obtain ⟨rfl, rfl⟩ := hvrs
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨vr, hvr, hm⟩ := mem_lookup_getD hr
        obtain ⟨vr0, hvr0, hm0⟩ := mem_lookup_getD (m := idx) (k := k') (x := (v', vr)) hvr
        exact hidx k' vr0 hvr0 v' vr hm0 r hm
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨o, hok.1, hok.2, rfl, hkv⟩

theorem idxGet_inv {ext : List Mop → List (Nat × Val)} {hl : List Op} {idx : List (Nat × List (Val × List Nat))}
    (hinv : IdxInv ext hl idx) {k : Nat} {v : Val} {r : Nat} (hr : r ∈ idxGet idx k v) :
    ∃ o ∈ hl, o.isOk = true ∧ o.index = r ∧ (k, v) ∈ ext o.value := by
  unfold idxGet at hr
  cases hk : idx.lookup k with
  | none => rw [hk] at hr; cases hr
  | some vr =>
    rw [hk] at hr
    simp only [Option.bind_some] at hr
    obtain ⟨rs, hrs, hm⟩ := mem_lookup_getD hr
    exact hinv k vr (lookup_mem hk) v rs hrs r hm

/-- With D13's fix, `ext-index` lists `:info` ops too. -/
def IdxInvI (ext : List Mop → List (Nat × Val)) (hl : List Op) (idx : List (Nat × List (Val × List Nat))) : Prop :=
  ∀ k vr, (k, vr) ∈ idx → ∀ v rs, (v, rs) ∈ vr → ∀ r ∈ rs,
    ∃ o ∈ hl, (o.isOk = true ∨ o.isInfo = true) ∧ o.index = r ∧ (k, v) ∈ ext o.value

theorem extIndex_inv_info (ext : List Mop → List (Nat × Val)) (hl : List Op) :
    IdxInvI ext hl (extIndex ext hl true) := by
  unfold extIndex
  simp only [↓reduceIte]
  refine foldl_inv _ _ _ _ (fun k vr h => by cases h) ?_
  intro o ho idx hidx
  have hok := (List.mem_filter.mp ho)
  refine foldl_inv _ _ _ _ hidx ?_
  intro ⟨k, v⟩ hkv idx hidx
  intro k' vr' hkvr v' rs' hvrs r hr
  rcases amUpdate_mem hkvr with hkvr | hkvr
  · exact hidx k' vr' hkvr v' rs' hvrs r hr
  · simp only [Prod.mk.injEq] at hkvr
    obtain ⟨rfl, rfl⟩ := hkvr
    rcases amUpdate_mem hvrs with hvrs | hvrs
    · obtain ⟨vr, hvr, hm⟩ := mem_lookup_getD (m := idx) (k := k') (x := (v', rs')) hvrs
      exact hidx k' vr hvr v' rs' hm r hr
    · simp only [Prod.mk.injEq] at hvrs
      obtain ⟨rfl, rfl⟩ := hvrs
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨vr, hvr, hm⟩ := mem_lookup_getD hr
        obtain ⟨vr0, hvr0, hm0⟩ := mem_lookup_getD (m := idx) (k := k') (x := (v', vr)) hvr
        exact hidx k' vr0 hvr0 v' vr hm0 r hm
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨o, hok.1, by simpa using hok.2, rfl, hkv⟩

theorem idxGet_inv' {ext : List Mop → List (Nat × Val)} {hl : List Op} {idx : List (Nat × List (Val × List Nat))}
    (hinv : IdxInvI ext hl idx) {k : Nat} {v : Val} {r : Nat} (hr : r ∈ idxGet idx k v) :
    ∃ o ∈ hl, (o.isOk = true ∨ o.isInfo = true) ∧ o.index = r ∧ (k, v) ∈ ext o.value := by
  unfold idxGet at hr
  cases hk : idx.lookup k with
  | none => rw [hk] at hr; cases hr
  | some vr =>
    rw [hk] at hr
    simp only [Option.bind_some] at hr
    obtain ⟨rs, hrs, hm⟩ := mem_lookup_getD hr
    exact hinv k vr (lookup_mem hk) v rs hrs r hm

/-- An op an index of the history lists: `:ok`, at its index, with the pair. -/
theorem idx_op (hix : IdxOK h) {o : Op} (ho : o ∈ h.toList) (hok : o.isOk = true) :
    h[o.index]? = some o ∧ o.type = .ok :=
  ⟨op_at_ix hix ho, by simpa [Op.isOk] using hok⟩

theorem idxGet_op (hix : IdxOK h) {ext : List Mop → List (Nat × Val)} {k : Nat} {v : Val} {r : Nat}
    (hr : r ∈ idxGet (extIndex ext h.toList) k v) :
    ∃ o, h[r]? = some o ∧ o.type = .ok ∧ (k, v) ∈ ext o.value := by
  obtain ⟨o, ho, hok, rfl, hm⟩ := idxGet_inv (extIndex_inv ext h.toList) hr
  exact ⟨o, (idx_op hix ho hok).1, (idx_op hix ho hok).2, hm⟩

/-- An op the index lists, with or without D13's fix: `:ok`, or with the fix `:info`. -/
theorem idxGet_op13 (hix : IdxOK h) {ext : List Mop → List (Nat × Val)} {d13 : Bool} {k : Nat} {v : Val} {r : Nat}
    (hr : r ∈ idxGet (extIndex ext h.toList d13) k v) :
    ∃ o, h[r]? = some o ∧ (o.type = .ok ∨ (d13 = true ∧ o.type = .info)) ∧ (k, v) ∈ ext o.value := by
  cases d13
  · obtain ⟨o, ho, hok, hm⟩ := idxGet_op hix hr
    exact ⟨o, ho, Or.inl hok, hm⟩
  · obtain ⟨o, ho, hok, rfl, hm⟩ := idxGet_inv' (extIndex_inv_info ext h.toList) hr
    refine ⟨o, op_at_ix hix ho, ?_, hm⟩
    rcases hok with hok | hok
    · exact Or.inl (by simpa [Op.isOk] using hok)
    · exact Or.inr ⟨rfl, by simpa [Op.isInfo] using hok⟩

/-! ## The `wr` graph (rw_register.clj:833) -/

/-- **Each `wr` edge runs from an `:ok` writer of a value to an `:ok` external reader of it.** -/
theorem wrGraph_pair (hix : IdxOK h) {d13 d6 : Bool} {g : Graph} (hg : wrGraph h.toList d13 d6 = some g) {x y : Nat}
    (hxy : g.HasPair x y) :
    ∃ k v ox oy, h[x]? = some ox ∧ (ox.type = .ok ∨ (d13 = true ∧ ox.type = .info)) ∧ (k, v) ∈ extWrites ox.value ∧
      h[y]? = some oy ∧ oy.type = .ok ∧ (k, v) ∈ rdOf d6 oy.value := by
  unfold wrGraph at hg
  simp only [bind, pure] at hg
  obtain ⟨g', hg', he⟩ := Option.bind_eq_some_iff.mp hg
  have he' : g' = g := Option.some.inj he
  subst he'
  let Q : Nat → Nat → Prop := fun x y => ∃ k v ox oy, h[x]? = some ox ∧ (ox.type = .ok ∨ (d13 = true ∧ ox.type = .info)) ∧
      (k, v) ∈ extWrites ox.value ∧ h[y]? = some oy ∧ oy.type = .ok ∧ (k, v) ∈ rdOf d6 oy.value
  let P : Graph → Prop := fun g => ∀ x y, g.HasPair x y → Q x y
  have key := forIn_option_inv (σ := Graph) _ P _ ?_ {} g' (fun x y hp => by obtain ⟨r, hr⟩ := hp; cases hr) hg'
  · exact key x y hxy
  intro ⟨k, vr⟩ hkvr b hb b' hf
  rcases hf with hf | hf
  rotate_left
  · obtain ⟨s, hs, he⟩ := Option.bind_eq_some_iff.mp hf; simp at he
  obtain ⟨s, hs, he⟩ := Option.bind_eq_some_iff.mp hf
  simp only [Option.some.injEq, ForInStep.yield.injEq] at he
  subst he
  refine forIn_option_inv _ P _ ?_ b s hb hs
  intro ⟨v, readers⟩ hvr c hc c' hfc
  simp only at hfc
  split at hfc
  · rcases hfc with hfc | hfc <;> simp only [Option.some.injEq, ForInStep.yield.injEq, reduceCtorEq] at hfc
    subst hfc; exact hc
  · rename_i w hw
    rcases hfc with hfc | hfc <;> simp only [Option.some.injEq, ForInStep.yield.injEq, reduceCtorEq] at hfc
    subst hfc
    intro x y hxy
    rcases foldl_link_pair readers c (fun _ => w) id (fun _ => Rels.WR) hxy with h1 | ⟨r, hr, rfl, rfl⟩
    · exact hc x y h1
    · obtain ⟨ox, hox, hokx, hmx⟩ := idxGet_op13 hix (show w ∈ idxGet (extIndex extWrites h.toList d13) k v by
        rw [hw]; exact List.mem_singleton_self _)
      obtain ⟨oy, hoy, hoky, rfl, hmy⟩ := extIndex_inv (rdOf d6) h.toList k vr hkvr v readers hvr r hr
      exact ⟨k, v, ox, oy, hox, hokx, hmx, (idx_op hix hoy hoky).1, (idx_op hix hoy hoky).2, hmy⟩
  · rcases hfc with hfc | hfc <;> simp at hfc

/-! ## The `ww`/`rw` graph (rw_register.clj:704) -/

theorem linkAllToAll_pair {g : Graph} {xs ys : List Nat} {r : Rels} {x y : Nat}
    (hxy : (g.linkAllToAll xs ys r).HasPair x y) : g.HasPair x y ∨ (x ∈ xs ∧ y ∈ ys) := by
  unfold Graph.linkAllToAll at hxy
  induction xs generalizing g with
  | nil => exact Or.inl hxy
  | cons a as ih =>
    simp only [List.foldl_cons] at hxy
    rcases ih hxy with h1 | ⟨hx, hy⟩
    · rcases foldl_link_pair ys g (fun _ => a) id (fun _ => r) h1 with h2 | ⟨y', hy', rfl, rfl⟩
      · exact Or.inl h2
      · exact Or.inr ⟨List.mem_cons_self, hy'⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ hx, hy⟩

theorem unlink_pair {g : Graph} {a b x y : Nat} (h : (g.unlink a b).HasPair x y) :
    g.HasPair x y ∧ ¬ (x = a ∧ y = b) := by
  obtain ⟨r, hr⟩ := h
  unfold Graph.unlink at hr
  obtain ⟨hr, hn⟩ := List.mem_filter.mp hr
  refine ⟨⟨r, hr⟩, fun ⟨e1, e2⟩ => ?_⟩
  subst e1; subst e2; simp at hn

theorem removeSelfEdges_pair {g : Graph} {ns : List Nat} {x y : Nat} (h : (g.removeSelfEdges ns).HasPair x y) :
    g.HasPair x y ∧ (x = y → x ∉ ns) := by
  unfold Graph.removeSelfEdges at h
  induction ns generalizing g with
  | nil => exact ⟨h, fun _ h => by cases h⟩
  | cons n ns ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih h
    obtain ⟨h3, h4⟩ := unlink_pair h1
    refine ⟨h3, fun e hm => ?_⟩
    rcases List.mem_cons.mp hm with hm | hm
    · exact h4 ⟨hm, e ▸ hm⟩
    · exact h2 e hm

theorem condLink_pair {g : Graph} {rs ws : List Nat} {c : Nat → Nat → Bool} {x y : Nat}
    (hxy : (rs.foldl (fun g r => ws.foldl (fun g w => if c r w then g else g.link r w Rels.RW) g) g).HasPair x y) :
    g.HasPair x y ∨ (x ∈ rs ∧ y ∈ ws ∧ c x y = false) := by
  induction rs generalizing g with
  | nil => exact Or.inl hxy
  | cons r rs ih =>
    simp only [List.foldl_cons] at hxy
    rcases ih hxy with h1 | ⟨hx, hy, hc⟩
    · have : ∀ (ws' : List Nat) (g' : Graph), (ws'.foldl (fun g w => if c r w then g else g.link r w Rels.RW) g').HasPair x y →
          g'.HasPair x y ∨ (x = r ∧ y ∈ ws' ∧ c x y = false) := by
        intro ws'
        induction ws' with
        | nil => intro g' h; exact Or.inl h
        | cons w ws' ih' =>
          intro g' h
          simp only [List.foldl_cons] at h
          rcases ih' _ h with h2 | ⟨hx, hy, hc⟩
          · split at h2
            · exact Or.inl h2
            · rename_i hcw
              rcases link_pair h2 with ⟨rfl, rfl⟩ | h3
              · exact Or.inr ⟨rfl, List.mem_cons_self, by simpa using hcw⟩
              · exact Or.inl h3
          · exact Or.inr ⟨hx, List.mem_cons_of_mem _ hy, hc⟩
      rcases this ws g h1 with h2 | ⟨rfl, hy, hc⟩
      · exact Or.inl h2
      · exact Or.inr ⟨List.mem_cons_self, hy, hc⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ hx, hy, hc⟩

/-- D13's `observed`: an op some `:ok` op read a value of. -/
def Observed (h : History) (o : Op) : Prop :=
  ∃ k v, (k, v) ∈ extWrites o.value ∧ ∃ r ∈ oks h.toList, ∃ m ∈ r.value, m.f = .r ∧ m.k = k ∧ m.v = v

/-- What an edge of the `ww`/`rw` graph joins. -/
def TgPair (h : History) (vgs : VGraphs) (d13 g1a d6 : Bool) (u : List (Nat × Nat × Nat)) (x y : Nat) : Prop :=
  x ≠ y ∧ ∃ k v1 v2, VGEdge vgs k v1 v2 ∧
    (∃ oy, h[y]? = some oy ∧ (oy.type = .ok ∨ (d13 = true ∧ oy.type = .info)) ∧ (k, v2) ∈ extWrites oy.value) ∧
    ∃ ox, h[x]? = some ox ∧
      (((ox.type = .ok ∨ (d13 = true ∧ g1a = true ∧ ox.type = .info ∧ Observed h ox)) ∧
          (k, v1) ∈ extWrites ox.value) ∨
        (ox.type = .ok ∧ (k, v1) ∈ rdOf d6 ox.value ∧ u.contains (x, y, k) = false))

/-- **Each edge of `version-graphs->transaction-graph` joins two different ops** along an edge
`v1 -> v2` of a key's version graph: out of an `:ok` writer of `v1` (with D13's fix, or an `:info`
one an `:ok` read observed, for models prohibiting G1a) or an `:ok` external reader of `v1` (then
not an unread pair), into a writer of `v2` (`:ok`, or with D13's fix `:info`). `remove-self-edges`
drops the loops. -/
theorem txnGraph_pair (hix : IdxOK h) {vgs : VGraphs} {d13 g1a d6 : Bool} {u : List (Nat × Nat × Nat)} {x y : Nat}
    (hxy : (versionGraphsToTxnGraph h.toList vgs d13 g1a d6 u).HasPair x y) : TgPair h vgs d13 g1a d6 u x y := by
  unfold versionGraphsToTxnGraph at hxy
  simp only [Id.run, bind, pure] at hxy
  let P : Graph → Prop := fun g => ∀ x y, g.HasPair x y → TgPair h vgs d13 g1a d6 u x y
  generalize hS : forIn (m := Id) vgs _ _ = S at hxy
  have key : P S := by
    rw [← hS]
    refine forIn_list_inv vgs {} _ P (fun x y hp => by obtain ⟨r, hr⟩ := hp; cases hr) ?_
    intro ⟨k, es⟩ hkes b hb
    refine forIn_list_inv es b _ P hb ?_
    intro ⟨v1, v2⟩ hv c hc
    intro x y hxy
    obtain ⟨hp, hns⟩ := removeSelfEdges_pair hxy
    have hne : y ∈ idxGet (extIndex extWrites h.toList d13) k v2 → x ≠ y := by
      intro hy e
      apply hns e
      rw [mem_dedup]
      exact List.mem_append_right _ (e ▸ hy)
    have hedge : VGEdge vgs k v1 v2 := ⟨es, hkes, hv⟩
    have hrw : ∀ {g : Graph}, (if u.isEmpty = true then g.linkAllToAll (idxGet (extIndex (rdOf d6) h.toList) k v1)
        (idxGet (extIndex extWrites h.toList d13) k v2) Rels.RW else (idxGet (extIndex (rdOf d6) h.toList) k v1).foldl
        (fun g r => (idxGet (extIndex extWrites h.toList d13) k v2).foldl
          (fun g w => if u.contains (r, w, k) = true then g else g.link r w Rels.RW) g) g).HasPair x y →
        g.HasPair x y ∨ (x ∈ idxGet (extIndex (rdOf d6) h.toList) k v1 ∧
          y ∈ idxGet (extIndex extWrites h.toList d13) k v2 ∧ u.contains (x, y, k) = false) := by
      intro g hg
      split at hg
      · rename_i he
        rcases linkAllToAll_pair hg with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · refine Or.inr ⟨h1, h2, ?_⟩
          cases u with
          | nil => rfl
          | cons _ _ => simp at he
      · exact condLink_pair (c := fun r w => u.contains (r, w, k)) hg
    rcases hrw hp with hp | ⟨hx, hy, hnu⟩
    · rcases linkAllToAll_pair hp with hp | ⟨hx, hy⟩
      · exact hc x y hp
      · obtain ⟨hx', hsel⟩ := List.mem_filter.mp hx
        obtain ⟨ox, hox, hokx, hmx⟩ := idxGet_op13 hix hx'
        obtain ⟨oy, hoy, hoky, hmy⟩ := idxGet_op13 hix hy
        refine ⟨hne hy, k, v1, v2, hedge, ⟨oy, hoy, hoky, hmy⟩, ox, hox, Or.inl ⟨?_, hmx⟩⟩
        rcases hokx with hokx | ⟨h13, hinfo⟩
        · exact Or.inl hokx
        · refine Or.inr ⟨h13, ?_⟩
          obtain ⟨o, ho, hsel⟩ := List.any_eq_true.mp hsel
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hsel
          obtain ⟨hoi, hsel⟩ := hsel
          have : o = ox := by
            have := op_at_ix hix ho
            rw [hoi, hox] at this; cases this; rfl
          subst this
          rcases hsel with hok | ⟨hg1a, hobs⟩
          · simp [Op.isOk, hinfo] at hok
          · refine ⟨hg1a, hinfo, ?_⟩
            obtain ⟨-, hobs⟩ := hobs
            obtain ⟨⟨k', v'⟩, hkv, hany⟩ := List.any_eq_true.mp hobs
            obtain ⟨⟨k'', v''⟩, hrv, he⟩ := List.any_eq_true.mp hany
            simp only [Bool.and_eq_true, beq_iff_eq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨r, hr, hrv⟩ := List.mem_flatMap.mp hrv
            obtain ⟨m, hm, hme⟩ := List.mem_map.mp hrv
            obtain ⟨hm, hmf⟩ := List.mem_filter.mp hm
            simp only [Prod.mk.injEq] at hme
            obtain ⟨rfl, rfl⟩ := hme
            exact ⟨m.k, m.v, hkv, r, hr, m, hm, by simpa using hmf, rfl, rfl⟩
    · obtain ⟨ox, hox, hokx, hmx⟩ := idxGet_op hix hx
      obtain ⟨oy, hoy, hoky, hmy⟩ := idxGet_op13 hix hy
      exact ⟨hne hy, k, v1, v2, hedge, ⟨oy, hoy, hoky, hmy⟩, ox, hox, Or.inr ⟨hokx, hmx, hnu⟩⟩
  exact key x y hxy

/-! ## The explainers and the analysis (rw_register.clj:737-905) -/

/-- An op's micro-ops (none past the end). -/
def mopsAt (h : History) (b : Nat) : List Mop := (h[b]?.map (·.value)).getD []

/-- `wr-explainer` (rw_register.clj:851): a value `a` writes that `b` reads (with D6's fix, any
external read). -/
def explainWr (h : History) (d6 : Bool) (a b : Nat) : Option Step :=
  (extWrites (mopsAt h a)).findSome? fun (k, v) =>
    if (rdOf d6 (mopsAt h b)).any (fun (k', v') => k == k' && v == v') then some { type := "wr", key := some k }
    else none

/-- `ww+rw-explainer` (rw_register.clj:737), without D1's unread pairs: `ww` when a version graph
orders `a`'s write before `b`'s, `rw` when it orders a version `a` read before `b`'s write. -/
def explainWwRw (vgs : VGraphs) (h : History) (d6 : Bool) (unread : List (Nat × Nat × Nat)) (a b : Nat) :
    Option Step :=
  match explainOpDeps vgs (extWrites (mopsAt h a)) (extWrites (mopsAt h b)) with
  | some k => some { type := "ww", key := some k }
  | none =>
    ((rdOf d6 (mopsAt h a)).findSome? fun r => match explainOpDeps vgs [r] (extWrites (mopsAt h b)) with
      | some k => if unread.contains (a, b, k) then none else some k
      | none => none).map fun k => ({ type := "rw", key := some k } : Step)

/-- The version graphs `graph` uses: `version-graphs`', with D13's fix with versions only `:info`
ops wrote stepped over. -/
def vgsOf (opts : Opts) (h : History) : VGraphs :=
  if opts.fixD13 = true then stepOverInfo h.toList (versionGraphs opts h).1 else (versionGraphs opts h).1

/-- The `ww`/`rw` graph `graph` builds. -/
def rrTxnGraph (opts : Opts) (h : History) : Graph :=
  versionGraphsToTxnGraph h.toList (vgsOf opts h) opts.fixD13 ((prohibitedAnomalyTypes opts).contains "G1a")
    opts.fixD6 []

/-- The analysis rw-register's `graph` returns: `wr`, then `ww`/`rw`, then the extra order. -/
def rrAnalysis (opts : Opts) (extra : Extra) (h : History) (gwr : Graph) : Analysis :=
  combine ([{ graph := gwr, explain := explainWr h opts.fixD6 },
            { graph := rrTxnGraph opts h, explain := explainWwRw (vgsOf opts h) h opts.fixD6 [],
              anomalies := if (versionGraphs opts h).2 = true then [("cyclic-versions", [])] else [] }] ++
    extraAnalysesOf extra h)

/-- **What `graph` returns** in D1's first pass. -/
theorem graphWith_ok {opts : Opts} {extra : Extra} {an : Analysis}
    (hg : graphWith opts extra h false = .ok an) :
    ∃ gwr, wrGraph h.toList opts.fixD13 opts.fixD6 = some gwr ∧ an = rrAnalysis opts extra h gwr := by
  unfold graphWith at hg
  simp only [bind, pure, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil] at hg
  split at hg
  · rename_i gwr hgwr
    simp only [Except.pure, Except.ok.injEq] at hg
    exact ⟨gwr, hgwr, hg.symm⟩
  · simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at hg

theorem explainOpDeps_some {vgs : VGraphs} {aKvs bKvs : List (Nat × Val)} {k : Nat}
    (h : explainOpDeps vgs aKvs bKvs = some k) :
    ∃ av bv, (k, av) ∈ aKvs ∧ bKvs.lookup k = some bv ∧ VGEdge vgs k av bv := by
  unfold explainOpDeps at h
  obtain ⟨⟨k', av⟩, hm, hf⟩ := Elle.R5.findSome_some h
  simp only at hf
  split at hf
  · rename_i es bv hes hbv
    split at hf
    · rename_i hany
      cases hf
      obtain ⟨⟨x, y⟩, hxy, he⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨x, y, hm, hbv, es, lookup_mem hes, hxy⟩
    · cases hf
  · cases hf

/-- A `wr` step: a value `a` writes externally that `b` reads externally. -/
theorem explainWr_some {d6 : Bool} {a b : Nat} {s : Step} (hs : explainWr h d6 a b = some s) :
    s.type = "wr" ∧ s.unread = false ∧
      ∃ k v, (k, v) ∈ extWrites (mopsAt h a) ∧ (k, v) ∈ rdOf d6 (mopsAt h b) := by
  unfold explainWr at hs
  obtain ⟨⟨k, v⟩, hm, hf⟩ := Elle.R5.findSome_some hs
  simp only at hf
  split at hf
  · rename_i hany
    cases hf
    obtain ⟨⟨k', v'⟩, hm', he⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl, k, v, hm, hm'⟩
  · cases hf

/-- A `ww` step: a version graph orders `a`'s write of a key before `b`'s; an `rw` step: before
`b`'s write, the version `a` read. -/
theorem explainWwRw_some {vgs : VGraphs} {d6 : Bool} {u : List (Nat × Nat × Nat)} {a b : Nat} {s : Step}
    (hs : explainWwRw vgs h d6 u a b = some s) :
    s.unread = false ∧
    ((s.type = "ww" ∧ ∃ k av bv, (k, av) ∈ extWrites (mopsAt h a) ∧
        (extWrites (mopsAt h b)).lookup k = some bv ∧ VGEdge vgs k av bv) ∨
     (s.type = "rw" ∧ ∃ k av bv, (k, av) ∈ rdOf d6 (mopsAt h a) ∧
        (extWrites (mopsAt h b)).lookup k = some bv ∧ VGEdge vgs k av bv)) := by
  unfold explainWwRw at hs
  split at hs
  · rename_i k hk
    cases hs
    obtain ⟨av, bv, hm, hl, he⟩ := explainOpDeps_some hk
    exact ⟨rfl, Or.inl ⟨rfl, k, av, bv, hm, hl, he⟩⟩
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨r, hr, hf⟩ := Elle.R5.findSome_some hk
    split at hf
    · rename_i k' hk'
      split at hf
      · cases hf
      simp only [Option.some.injEq] at hf
      subst hf
      obtain ⟨av, bv, hm, hl, he⟩ := explainOpDeps_some hk'
      simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨rfl, Or.inr ⟨rfl, k', av, bv, hr, hl, he⟩⟩
    · cases hf

/-! ## D1's second pass (the register form of D1's fix) -/

/-- D1's unread pairs as `ww` edges (`graph`'s `gun`). -/
def unGraph (u : List (Nat × Nat × Nat)) : Graph := u.foldl (fun g (r, w, _) => g.link r w Rels.WW) ({} : Graph)

/-- The unread pairs' explainer: an unread `ww` step. -/
def explainUn (u : List (Nat × Nat × Nat)) (a b : Nat) : Option Step :=
  (u.find? fun (r, w, _) => r == a && w == b).map fun (_, _, k) =>
    ({ type := "ww", key := some k, unread := true } : Step)

/-- `graph`'s `wr` analysis. -/
def rrWr (opts : Opts) (h : History) (gwr : Graph) : Analysis := { graph := gwr, explain := explainWr h opts.fixD6 }

/-- `graph`'s `ww`/`rw` analysis, the unread pairs' `rw` edges left out. -/
def rrWwRw (opts : Opts) (h : History) (u : List (Nat × Nat × Nat)) : Analysis :=
  { graph := versionGraphsToTxnGraph h.toList (vgsOf opts h) opts.fixD13
      ((prohibitedAnomalyTypes opts).contains "G1a") opts.fixD6 u,
    explain := explainWwRw (vgsOf opts h) h opts.fixD6 u,
    anomalies := if (versionGraphs opts h).2 = true then [("cyclic-versions", [])] else [] }

/-- The analysis `graph` returns, for a list of unread pairs: as `rrAnalysis` when there are none;
otherwise their `rw` edges left out of the `ww`/`rw` graph and explained as unread `ww` steps. -/
def rrAnalysisU (opts : Opts) (extra : Extra) (h : History) (gwr : Graph) (u : List (Nat × Nat × Nat)) : Analysis :=
  if u.isEmpty = true then combine ([rrWr opts h gwr, rrWwRw opts h u] ++ extraAnalysesOf extra h)
  else combine ([rrWr opts h gwr, rrWwRw opts h u, { graph := unGraph u, explain := explainUn u }] ++
    extraAnalysesOf extra h)

theorem rrAnalysis_eq {opts : Opts} {extra : Extra} {gwr : Graph} :
    rrAnalysis opts extra h gwr = rrAnalysisU opts extra h gwr [] := rfl

/-- **What `graph` returns in D1's second pass.** -/
theorem graphWith_unread_ok {opts : Opts} {extra : Extra} {an : Analysis}
    (hg : graphWith opts extra h true = .ok an) :
    ∃ gwr, wrGraph h.toList opts.fixD13 opts.fixD6 = some gwr ∧
      an = rrAnalysisU opts extra h gwr (unreadPairsRR h.toList (vgsOf opts h) opts.fixD13 opts.fixD6) := by
  unfold graphWith at hg
  simp only [bind, pure, ↓reduceIte] at hg
  rw [show (if opts.fixD13 = true then stepOverInfo h.toList (versionGraphs opts h).fst
    else (versionGraphs opts h).fst) = vgsOf opts h from rfl] at hg
  split at hg
  · rename_i gwr hgwr
    refine ⟨gwr, hgwr, ?_⟩
    unfold rrAnalysisU
    split at hg
    · rename_i hc
      simp only [hc, ↓reduceIte]
      simp only [Except.pure, Except.ok.injEq] at hg
      exact hg.symm
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp only [Except.pure, Except.ok.injEq] at hg
      exact hg.symm
  · simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at hg

theorem unGraph_pair : ∀ (u : List (Nat × Nat × Nat)) (g : Graph) {x y : Nat},
    (u.foldl (fun g (r, w, _) => g.link r w Rels.WW) g).HasPair x y → g.HasPair x y ∨ ∃ k, (x, y, k) ∈ u
  | [], _, _, _, hxy => Or.inl hxy
  | (r, w, k) :: u, g, x, y, hxy => by
    simp only [List.foldl_cons] at hxy
    rcases unGraph_pair u _ hxy with h1 | ⟨k', hk⟩
    · rcases link_pair h1 with ⟨rfl, rfl⟩ | h2
      · exact Or.inr ⟨k, List.mem_cons_self⟩
      · exact Or.inl h2
    · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk⟩

/-- An unread edge is an unread pair. -/
theorem unGraph_pair' {u : List (Nat × Nat × Nat)} {x y : Nat} (hxy : (unGraph u).HasPair x y) :
    ∃ k, (x, y, k) ∈ u := by
  rcases unGraph_pair u {} hxy with h1 | h1
  · obtain ⟨r, hr⟩ := h1; cases hr
  · exact h1

/-- An unread step: `ww`, unread, for an unread pair. -/
theorem explainUn_some {u : List (Nat × Nat × Nat)} {a b : Nat} {s : Step} (hs : explainUn u a b = some s) :
    s.type = "ww" ∧ s.unread = true ∧ ∃ k, (a, b, k) ∈ u := by
  unfold explainUn at hs
  obtain ⟨⟨r, w, k⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hs
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact ⟨rfl, rfl, k, List.mem_of_find?_eq_some hf⟩

theorem explainUn_ne_none {u : List (Nat × Nat × Nat)} {a b k : Nat} (hm : (a, b, k) ∈ u) : explainUn u a b ≠ none := by
  unfold explainUn
  intro hn
  rw [Option.map_eq_none_iff, List.find?_eq_none] at hn
  exact hn _ hm (by simp)

/-- What D1's unread pairs `(r, w, k)` are: `r` (`:ok`) reads a value `v1` of `k` externally and
writes `k` too; `w ≠ r` (`:ok`, with D13's fix possibly `:info`) writes `v2`; the version graphs
have the edge `v1 -> v2`. -/
def UnreadOK (h : History) (vgs : VGraphs) (d13 d6 : Bool) (u : List (Nat × Nat × Nat)) : Prop :=
  ∀ r w k, (r, w, k) ∈ u → r ≠ w ∧ ∃ v1 v2 or ow, h[r]? = some or ∧ or.type = .ok ∧ (k, v1) ∈ rdOf d6 or.value ∧
    (fw h r k).isSome ∧ h[w]? = some ow ∧ (ow.type = .ok ∨ (d13 = true ∧ ow.type = .info)) ∧
    (k, v2) ∈ extWrites ow.value ∧ VGEdge vgs k v1 v2

theorem unreadPairsRR_ok (hix : IdxOK h) {vgs : VGraphs} {d13 d6 : Bool} :
    UnreadOK h vgs d13 d6 (unreadPairsRR h.toList vgs d13 d6) := by
  intro r w k hm
  unfold unreadPairsRR at hm
  rw [mem_dedup] at hm
  obtain ⟨⟨k0, es⟩, hkes, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨v1, v2⟩, hv, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨r0, hr0, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨w0, hw0, hm⟩ := List.mem_filterMap.mp hm
  simp only at hm
  split at hm
  · cases hm
  · rename_i hne
    split at hm
    · rename_i v3 hv3
      split at hm
      · cases hm
      · simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨e1, e2, e3⟩ := hm
        subst r0; subst w0; subst k0
        obtain ⟨or, hor, hokr, hmr⟩ := idxGet_op hix hr0
        obtain ⟨ow, how, hokw, hmw⟩ := idxGet_op13 hix hw0
        obtain ⟨o, ho, hv3'⟩ := Option.bind_eq_some_iff.mp hv3
        have hoi := List.find?_some ho
        simp only [beq_iff_eq] at hoi
        have hat : h[r]? = some o := hoi ▸ op_at_ix hix (List.mem_of_find?_eq_some ho)
        refine ⟨by simpa using hne, v1, v2, or, ow, hor, hokr, hmr, ?_, how, hokw, hmw, es, hkes, hv⟩
        unfold fw; rw [hat]; simp [hv3']
    · cases hm

end Elle.R5.RR
