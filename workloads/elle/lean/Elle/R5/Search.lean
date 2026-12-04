import Elle.Bfs
import Elle.R4.GraphLemmas

/-!
# Round 5: the cycle search returns cycles of its graph, and terminates

`bfsSearch` (bfs.clj, BFSPath.java), as round 5 writes it: `searchFromOpN`, structural on the
depth of `trim-loop`'s nested searches.

- `bfsSearch_closedWalk`: a cycle the search returns is a closed walk of the graph it searched:
  at least two vertices, first equal to last, each consecutive pair an edge.
- `select_trimmed_lt`, `searchFromOpN_enough`: each nested search runs in a subgraph with fewer
  edges, so the depth `searchFromOp` gives (the edge count plus one) never runs out: any larger
  depth gives the same result. The search terminates, whatever the graph.
- `OrderOK`: both orders the replica uses (Bifurcan's hash order, and an order by rank) list only
  what they are given.
-/

namespace Elle.R5

open Elle Elle.R4

/-! ## Orders -/

/-- An order lists only elements of the list it is given. -/
def OrderOK (o : Order) : Prop := ∀ l x, x ∈ o.iter l → x ∈ l

theorem champOrder_mem {α : Type} (x : α) :
    ∀ (n : Nat) (items : List (α × UInt32)) (shift : Nat), 32 - shift = n →
      x ∈ Hash.champOrder items shift → ∃ h, (x, h) ∈ items := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro items shift hn hx
    rw [Hash.champOrder] at hx
    split at hx
    · obtain ⟨⟨y, h⟩, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨h, hy⟩
    · next hs =>
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨⟨c, grp⟩, hc, hg⟩ := List.mem_filterMap.mp hx
        obtain ⟨c', -, hcg⟩ := List.mem_map.mp hc
        have hgrp : items.filter (fun (_, h) => Hash.chunk h shift == c') = grp := congrArg Prod.snd hcg
        cases grp with
        | nil => simp at hg
        | cons y ys =>
          cases ys with
          | cons _ _ => simp at hg
          | nil =>
            simp at hg; subst hg
            have : y ∈ items.filter (fun (_, h) => Hash.chunk h shift == c') := by rw [hgrp]; simp
            exact ⟨y.2, (List.mem_filter.mp this).1⟩
      · obtain ⟨⟨c, grp⟩, hc, hg⟩ := List.mem_flatMap.mp hx
        obtain ⟨c', -, hcg⟩ := List.mem_map.mp hc
        have hgrp : items.filter (fun (_, h) => Hash.chunk h shift == c') = grp := congrArg Prod.snd hcg
        by_cases hl : grp.length ≥ 2
        · simp only [hl, ↓reduceIte] at hg
          obtain ⟨h, hh⟩ := ih (32 - (shift + 5)) (by omega) _ (shift + 5) rfl hg
          rw [← hgrp] at hh
          exact ⟨h, (List.mem_filter.mp hh).1⟩
        · simp [hl] at hg

/-- Bifurcan's hash order (`Hash.opsOrder`), the replica's default. -/
theorem default_orderOK : OrderOK {} := by
  intro l x hx
  obtain ⟨h, hh⟩ := champOrder_mem x _ _ 0 rfl hx
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hh
  simp only [Prod.mk.injEq] at he
  exact he.1 ▸ hy

/-- An order by rank (a sort). -/
theorem ofRank_orderOK (rank : Nat → Nat) : OrderOK (Order.ofRank rank) := by
  intro l x hx
  exact (List.mem_mergeSort).mp hx

/-! ## Edges -/

/-- A cycle: at least two vertices, the first equal to the last, each consecutive pair an edge. -/
def ClosedWalk (g : Graph) (c : List Nat) : Prop :=
  2 ≤ c.length ∧ c.head? = c.getLast? ∧ ∀ i, i + 1 < c.length → g.HasPair (c.getD i 0) (c.getD (i + 1) 0)

theorem out_pair {g : Graph} {o : Order} (hO : OrderOK o) {v w : Nat} (h : w ∈ g.out o v) : g.HasPair v w := by
  have := hO _ _ h
  obtain ⟨⟨a, b, r⟩, he, rfl⟩ := List.mem_map.mp this
  have := List.mem_filter.mp he
  simp only [beq_iff_eq] at this
  obtain ⟨hm, rfl⟩ := this
  exact ⟨r, hm⟩

theorem select_pair {g : Graph} {s : List Nat} {x y : Nat} (h : (g.select s).HasPair x y) :
    g.HasPair x y ∧ x ∈ s ∧ y ∈ s := by
  obtain ⟨r, hr⟩ := h
  have := List.mem_filter.mp hr
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact ⟨⟨r, this.1⟩, this.2.1, this.2.2⟩

theorem closedWalk_select {g : Graph} {s c : List Nat} (h : ClosedWalk (g.select s) c) : ClosedWalk g c :=
  ⟨h.1, h.2.1, fun i hi => (select_pair (h.2.2 i hi)).1⟩

theorem closedWalk_project {g : Graph} {t : Rels} {c : List Nat} (h : ClosedWalk (g.project t) c) :
    ClosedWalk g c :=
  ⟨h.1, h.2.1, fun i hi => R4.project_pair (h.2.2 i hi)⟩

/-! ## One step of a path (BFSPath.java:135-292) -/

theorem forIn_id_inv {α σ : Type} (P : σ → Prop) (f : α → σ → Id (ForInStep σ))
    (hf : ∀ a b, P b → ∀ b', (f a b = .yield b' ∨ f a b = .done b') → P b') :
    ∀ (l : List α) (s : σ), P s → P (forIn l s f) := by
  intro l
  induction l with
  | nil => intro s h; exact h
  | cons a as ih =>
    intro s h
    rw [List.forIn_cons]
    cases hfa : f a s with
    | done b' => exact hf a s h b' (Or.inr hfa)
    | yield b' => exact ih b' (hf a s h b' (Or.inl hfa))

/-- Every path a list holds is one step of `p` to `i`. -/
def StepsOf (p : BFSPath) (i : Nat) (s : List BFSPath) : Prop := ∀ q ∈ s, ∃ rel, p.stepRel rel i = some q

/-- Each path `step` returns is a `stepRel` of `p`: one more vertex, `i`. -/
theorem step_stepRel (p : BFSPath) (e : Rels) (i : Nat) : StepsOf p i (p.step e i) := by
  have G0 : StepsOf p i [] := by simp [StepsOf]
  have Y : ∀ (m : Rels) (s : List BFSPath), StepsOf p i s →
      StepsOf p i (forIn (m := Id) Rels.ALL s (fun b __s =>
        if (m.inter b != 0) = true then
          match p.stepRel (m.inter b) i with
          | some q => ForInStep.yield (__s ++ [q])
          | _ => ForInStep.yield __s
        else ForInStep.yield __s)) := by
    intro m s hs
    apply forIn_id_inv (StepsOf p i) _ _ _ _ hs
    intro b s hs s' hf
    split at hf
    · split at hf
      · next q' hq =>
        rcases hf with hf | hf <;> cases hf
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hs x hx
        · simp at hx; subst hx; exact ⟨_, hq⟩
      · rcases hf with hf | hf <;> cases hf; exact hs
    · rcases hf with hf | hf <;> cases hf; exact hs
  have D : ∀ (m : Rels) (s : List BFSPath), StepsOf p i s →
      ∀ r, (forIn (m := Id) Rels.ALL ((none : Option (List BFSPath)), ()) (fun b __s_1 =>
        if (m.inter b != 0) = true then
          match p.stepRel (m.inter b) i with
          | some q => ForInStep.done (some (s ++ [q]), ())
          | _ => ForInStep.yield (none, ())
        else ForInStep.yield (none, ()))).1 = some r → StepsOf p i r := by
    intro m s hs
    apply forIn_id_inv (fun (st : Option (List BFSPath) × Unit) => ∀ r, st.1 = some r → StepsOf p i r)
    · intro b st _ st' hf
      split at hf
      · split at hf
        · next q' hq =>
          rcases hf with hf | hf <;> cases hf
          intro r hr; cases hr
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hs x hx
          · simp at hx; subst hx; exact ⟨_, hq⟩
        · rcases hf with hf | hf <;> cases hf; intro r hr; cases hr
      · rcases hf with hf | hf <;> cases hf; intro r hr; cases hr
    · intro r hr; cases hr
  unfold BFSPath.step
  simp only [Id.run, bind, pure]
  generalize (if (decide (0 < p.wantRW) || p.rwMode == RWMode.single || p.rwMode == RWMode.nonadjacentFree) = true then
      Rels.ANY_RW else 0) = rwMask
  generalize p.wantMask.diff rwMask = wantM
  generalize (p.legal.diff rwMask).diff wantM = legalM
  generalize e.inter rwMask = m1
  generalize e.inter wantM = m2
  generalize e.inter legalM = m3
  repeat' split
  all_goals first
    | exact G0
    | exact Y _ _ G0
    | exact Y _ _ (Y _ _ G0)
    | exact D _ _ G0 _ (by assumption)
    | exact D _ _ (Y _ _ G0) _ (by assumption)
    | exact D _ _ (Y _ _ (Y _ _ G0)) _ (by assumption)

/-- What every branch of `stepRel` writes: the vertex `i` appended, the last vertex moved to the
index set. -/
theorem stepRel_fields {p q : BFSPath} {rel : Rels} {i : Nat} (h : p.stepRel rel i = some q) :
    q.ops = p.ops ++ [i] ∧ q.lastIndex = i ∧
      q.indexSet = (if p.lastIndex ≥ 0 then p.indexSet ++ [p.lastIndex.toNat] else p.indexSet) := by
  unfold BFSPath.stepRel at h
  by_cases h1 : (Rels.inter rel p.legal != 0) = true
  · simp only [h1, ↓reduceIte] at h
    cases h; exact ⟨rfl, rfl, rfl⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : rel.isAnyRW = true
    · simp only [h2, ↓reduceIte] at h
      cases hm : p.rwMode <;> rw [hm] at h <;> simp only at h <;> first | (cases h; exact ⟨rfl, rfl, rfl⟩) | cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-! ## Paths of the search -/

/-- What every path of a search in `g` satisfies: its vertices are a walk of `g`, its last vertex
is `lastIndex`, the others are `indexSet`, and those are distinct. -/
structure PathOK (g : Graph) (p : BFSPath) : Prop where
  ne : p.ops ≠ []
  last : p.lastIndex = ((p.ops.getLast?.getD 0 : Nat) : Int)
  idx : p.indexSet = p.ops.dropLast
  nodup : p.ops.dropLast.Nodup
  walk : ∀ i, i + 1 < p.ops.length → g.HasPair (p.ops.getD i 0) (p.ops.getD (i + 1) 0)

/-- The path a search starts from. -/
def Fresh (init : BFSPath) : Prop := init.ops = [] ∧ init.lastIndex = -1 ∧ init.indexSet = []

theorem fresh_specToPath (s : Spec) : Fresh (specToPath s) := ⟨rfl, rfl, rfl⟩

theorem start_ok (g : Graph) {init : BFSPath} (hi : Fresh init) (op : Nat) : PathOK g (init.start op) := by
  obtain ⟨h1, h2, h3⟩ := hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [BFSPath.start, h1, h3]

theorem getLast_mem_dropLast {l : List Nat} (hl : l ≠ []) (hloop : (l.getLast?.getD 0) ∈ l.dropLast) :
    2 ≤ l.length := by
  have := List.length_pos_of_mem hloop
  simp at this; omega

theorem isLoop_iff {g : Graph} {p : BFSPath} (hp : PathOK g p) :
    p.isLoop = true ↔ (p.ops.getLast?.getD 0) ∈ p.ops.dropLast := by
  unfold BFSPath.isLoop
  rw [hp.last, hp.idx]
  simp [List.contains_iff_mem]

theorem tail_iff {g : Graph} {p : BFSPath} (hp : PathOK g p) :
    p.tail = false ↔ p.ops.getLast?.getD 0 = p.ops.headD 0 := by
  unfold BFSPath.tail
  rw [hp.last]
  simp only [bne_eq_false_iff_eq, List.headD_eq_head?_getD]
  exact Int.ofNat_inj

/-- A path extended by an edge out of its last vertex, while it is not a loop. -/
theorem stepRel_ok {g : Graph} {p q : BFSPath} {rel : Rels} {i : Nat} (hp : PathOK g p)
    (hnl : p.isLoop = false) (he : g.HasPair (p.ops.getLast?.getD 0) i) (h : p.stepRel rel i = some q) :
    PathOK g q := by
  obtain ⟨hops, hlast, hidx⟩ := stepRel_fields h
  have hnl' : (p.ops.getLast?.getD 0) ∉ p.ops.dropLast := by
    intro hm; rw [← isLoop_iff hp] at hm; rw [hm] at hnl; cases hnl
  have hsplit : p.ops = p.ops.dropLast ++ [p.ops.getLast?.getD 0] := by
    have := List.dropLast_concat_getLast hp.ne
    rw [List.getLast?_eq_some_getLast hp.ne]; simpa using this.symm
  refine ⟨by simp [hops], by simp [hops, hlast], ?_, ?_, ?_⟩
  · rw [hidx, hops, List.dropLast_concat, hp.last]
    simp only [ge_iff_le, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    rw [hp.idx]; exact hsplit.symm
  · rw [hops, List.dropLast_concat, hsplit]
    exact List.nodup_append.mpr ⟨hp.nodup, by simp, fun a ha b hb he => by
      simp at hb; subst hb; subst he; exact hnl' ha⟩
  · intro j hj
    rw [hops] at hj ⊢
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j + 1 < p.ops.length
    · have := hp.walk j hjl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < p.ops.length by omega),
        List.getElem?_append_left hjl]
      simpa [List.getD_eq_getElem?_getD] using this
    · have hj' : j + 1 = p.ops.length := by omega
      have hlast' : p.ops.getLast?.getD 0 = p.ops.getD j 0 := by
        rw [List.getLast?_eq_getElem?]; simp [List.getD_eq_getElem?_getD, show p.ops.length - 1 = j by omega]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < p.ops.length by omega),
        List.getElem?_append_right (show p.ops.length ≤ j + 1 by omega), hj', Nat.sub_self]
      rw [List.getD_eq_getElem?_getD] at hlast'
      rw [← hlast']; simpa using he

theorem expand_ok {g : Graph} {o : Order} (hO : OrderOK o) {kept : List BFSPath}
    (hk : ∀ p ∈ kept, PathOK g p ∧ p.isLoop = false) : ∀ q ∈ expandPaths g o kept, PathOK g q := by
  intro q hq
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨hpo, hnl⟩ := hk p hp
  split at hq
  · cases hq
  · next v hv =>
    obtain ⟨w, hw, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨rel, hrel⟩ := step_stepRel p _ w q hq
    have hv' : p.ops.getLast?.getD 0 = v := by rw [hv]; rfl
    exact stepRel_ok hpo hnl (hv' ▸ out_pair hO hw) hrel

/-- A valid loop without a tail is a cycle of the graph. -/
theorem loop_closedWalk {g : Graph} {p : BFSPath} (hp : PathOK g p) (hl : p.isLoop = true)
    (ht : p.tail = false) : ClosedWalk g p.ops := by
  have hm := (isLoop_iff hp).mp hl
  refine ⟨getLast_mem_dropLast hp.ne hm, ?_, hp.walk⟩
  have := (tail_iff hp).mp ht
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hp.ne
  rw [hx] at this ⊢
  rw [List.getLast?_eq_some_getLast (by simp)] at this ⊢
  simp only [Option.getD_some, List.headD_cons] at this
  simp [this]

/-! ## Shells -/

theorem scan_inr {trim : BFSPath → Option (List Nat)} :
    ∀ {paths kept : List BFSPath}, scanShell trim paths = .inr kept → ∀ p ∈ kept, p ∈ paths ∧ p.isLoop = false := by
  intro paths
  induction paths with
  | nil => intro kept h p hp; simp [scanShell] at h; subst h; cases hp
  | cons x xs ih =>
    intro kept h p hp
    unfold scanShell at h
    split at h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · exact ⟨List.mem_cons_of_mem _ (ih h p hp).1, (ih h p hp).2⟩
      · exact ⟨List.mem_cons_of_mem _ (ih h p hp).1, (ih h p hp).2⟩
    · next hnl =>
      split at h
      · cases h
      · next kept' hk =>
        cases h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨List.mem_cons_self, by simpa using hnl⟩
        · exact ⟨List.mem_cons_of_mem _ (ih hk p hp).1, (ih hk p hp).2⟩

theorem scan_inl {trim : BFSPath → Option (List Nat)} :
    ∀ {paths : List BFSPath} {c : List Nat}, scanShell trim paths = .inl c →
      ∃ p ∈ paths, p.isLoop = true ∧ p.isValid = true ∧
        ((p.tail = false ∧ c = p.ops) ∨ (p.tail = true ∧ trim p = some c)) := by
  intro paths
  induction paths with
  | nil => intro c h; simp [scanShell] at h
  | cons x xs ih =>
    intro c h
    unfold scanShell at h
    split at h
    · next hl =>
      split at h
      · next hv =>
        split at h
        · next ht => cases h; exact ⟨x, List.mem_cons_self, hl, hv, Or.inl ⟨by simpa using ht, rfl⟩⟩
        · next ht =>
          split at h
          · next c' hc => cases h; exact ⟨x, List.mem_cons_self, hl, hv, Or.inr ⟨by simpa using ht, hc⟩⟩
          · obtain ⟨p, hp, r⟩ := ih h; exact ⟨p, List.mem_cons_of_mem _ hp, r⟩
      · obtain ⟨p, hp, r⟩ := ih h; exact ⟨p, List.mem_cons_of_mem _ hp, r⟩
    · split at h
      · next c' hc => cases h; obtain ⟨p, hp, r⟩ := ih hc; exact ⟨p, List.mem_cons_of_mem _ hp, r⟩
      · cases h

/-- What `trim` must give for `shells` to return cycles of `g`. -/
def TrimOK (g : Graph) (trim : BFSPath → Option (List Nat)) : Prop :=
  ∀ p, PathOK g p → p.isLoop = true → p.isValid = true → p.tail = true → ∀ c, trim p = some c → ClosedWalk g c

theorem shells_closedWalk {g : Graph} {o : Order} (hO : OrderOK o) {trim : BFSPath → Option (List Nat)}
    (ht : TrimOK g trim) : ∀ (n : Nat) (paths : List BFSPath), (∀ p ∈ paths, PathOK g p) →
      ∀ c, shells g o trim n paths = some c → ClosedWalk g c := by
  intro n
  induction n with
  | zero => intro paths _ c h; simp [shells] at h
  | succ n ih =>
    intro paths hp c h
    unfold shells at h
    split at h
    · cases h
    · split at h
      · next c' hc =>
        cases h
        obtain ⟨p, hpm, hl, hv, r⟩ := scan_inl hc
        rcases r with ⟨htl, rfl⟩ | ⟨htl, htr⟩
        · exact loop_closedWalk (hp p hpm) hl htl
        · exact ht p (hp p hpm) hl hv htl c htr
      · next kept hk =>
        exact ih _ (expand_ok hO fun p hpk => ⟨hp p (scan_inr hk p hpk).1, (scan_inr hk p hpk).2⟩) c h

theorem findSome_some {α β : Type} {l : List α} {f : α → Option β} {b : β} (h : l.findSome? f = some b) :
    ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.findSome?_cons] at h
    split at h
    · next b' hb => cases h; exact ⟨x, List.mem_cons_self, hb⟩
    · obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

/-- **A search from one vertex returns a cycle of its graph**, at any depth. -/
theorem searchFromOpN_closedWalk {o : Order} (hO : OrderOK o) {init : BFSPath} (hi : Fresh init) :
    ∀ (d : Nat) (g : Graph) (op : Nat) (c : List Nat), searchFromOpN d g o init op = some c → ClosedWalk g c := by
  intro d
  induction d with
  | zero => intro g op c h; simp [searchFromOpN] at h
  | succ d ih =>
    intro g op c h
    unfold searchFromOpN at h
    refine shells_closedWalk hO ?_ _ _ ?_ c h
    · intro p _ _ _ _ c hc
      obtain ⟨v, _, hv⟩ := findSome_some hc
      exact closedWalk_select (ih _ v c hv)
    · intro p hp; simp at hp; subst hp; exact start_ok g hi op

/-- **The cycle search returns a cycle of the graph it searched.** -/
theorem bfsSearch_closedWalk {g : Graph} {o : Order} (hO : OrderOK o) {s : Spec} {c : List Nat}
    (h : bfsSearch g o s = some c) : ClosedWalk g c := by
  obtain ⟨v, _, hv⟩ := findSome_some h
  exact searchFromOpN_closedWalk hO (fresh_specToPath s) _ g v c hv

/-! ## The search terminates: each nested search has fewer edges -/

/-- A loop with a tail does not come back to its first vertex: its trimmed loop leaves it out. -/
theorem head_not_trimmed {g : Graph} {p : BFSPath} (hp : PathOK g p) (hl : p.isLoop = true)
    (ht : p.tail = true) : p.ops.headD 0 ∉ trimmedOf p := by
  obtain ⟨a, rest, hops⟩ := List.exists_cons_of_ne_nil hp.ne
  have h2 := getLast_mem_dropLast hp.ne ((isLoop_iff hp).mp hl)
  have hrest : rest ≠ [] := by intro h; rw [hops, h] at h2; simp at h2
  have hpin : p.ops.getLast?.getD 0 = rest.getLast hrest := by
    rw [hops, List.getLast?_eq_some_getLast (by simp)]; simp [List.getLast_cons hrest]
  have hne : rest.getLast hrest ≠ a := by
    intro e
    have : p.tail = false := (tail_iff hp).mpr (by rw [hpin, e, hops]; rfl)
    rw [ht] at this; cases this
  have hnd := hp.nodup
  rw [hops, List.dropLast_cons_of_ne_nil hrest] at hnd
  have ha1 : a ∉ rest.dropLast := (List.nodup_cons.mp hnd).1
  have ha : a ∉ rest := by
    intro hm
    rw [← List.dropLast_concat_getLast hrest] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ha1 hm
    · simp at hm; exact hne hm.symm
  show p.ops.headD 0 ∉ p.ops.drop ((p.ops.findIdx? (· == p.ops.getLast?.getD 0)).getD 0)
  rw [hpin, hops, List.findIdx?_cons]
  have hb : (a == rest.getLast hrest) = false := by simpa using (Ne.symm hne)
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  have hs : (rest.findIdx? (· == rest.getLast hrest)).isSome = true := by
    rw [List.findIdx?_isSome]; exact List.any_eq_true.mpr ⟨_, List.getLast_mem hrest, by simp⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  rw [hk]
  simp only [Option.map_some, Option.getD_some, List.drop_succ_cons, List.headD_cons]
  exact fun hm => ha (List.mem_of_mem_drop hm)

/-- **Each nested search runs in a subgraph with fewer edges**: the first edge of the loop's
path leaves its first vertex, which the trimmed loop leaves out. -/
theorem select_trimmed_lt {g : Graph} {p : BFSPath} (hp : PathOK g p) (hl : p.isLoop = true)
    (ht : p.tail = true) : (g.select (trimmedOf p)).edges.length < g.edges.length := by
  have h2 := getLast_mem_dropLast hp.ne ((isLoop_iff hp).mp hl)
  obtain ⟨r, hr⟩ := hp.walk 0 (by omega)
  have h0 : p.ops.getD 0 0 = p.ops.headD 0 := by cases p.ops <;> rfl
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨_, hr, ?_⟩
  simp only [Bool.and_eq_true, List.contains_iff_mem, not_and]
  intro hm
  rw [h0] at hm
  exact absurd hm (head_not_trimmed hp hl ht)

theorem scan_congr {g : Graph} {t1 t2 : BFSPath → Option (List Nat)}
    (ht : ∀ p, PathOK g p → p.isLoop = true → p.isValid = true → p.tail = true → t1 p = t2 p) :
    ∀ (paths : List BFSPath), (∀ p ∈ paths, PathOK g p) → scanShell t1 paths = scanShell t2 paths := by
  intro paths
  induction paths with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hp
    have hx := hp x List.mem_cons_self
    have hxs : ∀ p ∈ xs, PathOK g p := fun p h => hp p (List.mem_cons_of_mem _ h)
    unfold scanShell
    by_cases hl : x.isLoop = true
    · by_cases hv : x.isValid = true
      · by_cases htl : x.tail = true
        · simp only [hl, hv, htl, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
          rw [ht x hx hl hv htl, ih hxs]
        · have htf : x.tail = false := by simpa using htl
          simp only [hl, hv, htf, ↓reduceIte, Bool.not_false]
      · simp only [hl, hv, ↓reduceIte, Bool.false_eq_true, ih hxs]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, ih hxs]

theorem shells_congr {g : Graph} {o : Order} (hO : OrderOK o) {t1 t2 : BFSPath → Option (List Nat)}
    (ht : ∀ p, PathOK g p → p.isLoop = true → p.isValid = true → p.tail = true → t1 p = t2 p) :
    ∀ (n : Nat) (paths : List BFSPath), (∀ p ∈ paths, PathOK g p) →
      shells g o t1 n paths = shells g o t2 n paths := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro paths hp
    unfold shells
    rw [scan_congr ht paths hp]
    split
    · rfl
    · split
      · rfl
      · next kept hk =>
        exact ih _ (expand_ok hO fun p hpk => ⟨hp p (scan_inr hk p hpk).1, (scan_inr hk p hpk).2⟩)

/-- **The depth never runs out**: with more depth than the graph has edges, the search gives the
same result at any depth. So `searchFromOp`, at the edge count plus one, is the search with no
bound on `trim-loop`'s nesting, and it always ends. -/
theorem searchFromOpN_enough {o : Order} (hO : OrderOK o) {init : BFSPath} (hi : Fresh init) :
    ∀ (E : Nat) (g : Graph), g.edges.length = E → ∀ (d op : Nat), E < d →
      searchFromOpN d g o init op = searchFromOpN (E + 1) g o init op := by
  intro E
  induction E using Nat.strongRecOn with
  | ind E ih =>
    intro g hE d op hd
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [searchFromOpN]
    apply shells_congr hO _ _ _ (fun p hp => by simp at hp; subst hp; exact start_ok g hi op)
    intro p hp hl _ htl
    have hlt := select_trimmed_lt hp hl htl
    congr 1; funext v
    have e1 := ih _ (hE ▸ hlt) (g.select (trimmedOf p)) rfl d v (by omega)
    have e2 := ih _ (hE ▸ hlt) (g.select (trimmedOf p)) rfl E v (by omega)
    rw [e1, e2]

/-- `searchFromOp` at any depth above the edge count. -/
theorem searchFromOp_eq {o : Order} (hO : OrderOK o) {init : BFSPath} (hi : Fresh init) (g : Graph)
    (op d : Nat) (hd : g.edges.length < d) : searchFromOpN d g o init op = searchFromOp g o init op :=
  searchFromOpN_enough hO hi _ g rfl d op hd

/-- **`search-from-op` and `trim-loop` as bfs.clj writes them**: the search from `op` is its
shells, with `trim-loop` (itself the search from each vertex of the trimmed loop, in its
subgraph) for each valid loop with a tail. These are the equations of round 1's mutually
recursive `partial def`s, which `searchFromOp` and `trimLoop` satisfy. -/
theorem searchFromOp_unfold {o : Order} (hO : OrderOK o) {init : BFSPath} (hi : Fresh init)
    (g : Graph) (op : Nat) :
    searchFromOp g o init op = shells g o (trimLoop g o init) (g.verts.length + 2) [init.start op] := by
  unfold searchFromOp
  simp only [searchFromOpN]
  apply shells_congr hO _ _ _ (fun p hp => by simp at hp; subst hp; exact start_ok g hi op)
  intro p hp hl _ htl
  unfold trimLoop
  congr 1; funext v
  exact searchFromOp_eq hO hi _ v _ (select_trimmed_lt hp hl htl)

end Elle.R5
