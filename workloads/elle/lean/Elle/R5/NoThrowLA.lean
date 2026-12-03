import Elle.R5.Analyze

/-!
# Round 5: list-append's check throws no exception

`analyze` (`elle.list-append/check` up to `result-map`) throws from three places besides the cycle
analysis (`la_cycles_noThrow`): `preprocess`'s two verification loops, `verify-mop-types` and
`verify-unique-appends` (list_append.clj:41-73), and `dirty-update-cases`' assertion
(list_append.clj:434). None fires on a well-formed history whose invocations append each element
once, with D8's fix:

- `verifyMopTypes_none`: every micro-op of a well-formed history is a read or an append.
- `verifyUniqueAppends_none`: the loop over invocations finds no element appended twice, when
  there is none (`InvAppendsUnique`, the precondition Elle's documentation states and this loop
  checks).
- `dirtyUpdateCases_some`: with D8's fix, `dirty-update-cases` passes over an element no op
  appended instead of asserting.
- `analyze_noThrow`: so `analyze` returns, when no search times out.
-/

namespace Elle.R5

open Elle Elle.R4 Elle.R4.LA Elle.ListAppend

variable {h : History}

/-! ## `verify-mop-types` (list_append.clj:41) -/

theorem verifyMopTypes_none (hwf : WF h) : verifyMopTypes h.toList = none := by
  unfold verifyMopTypes
  have : (h.toList.any fun o => o.value.any fun m => m.f != .r && m.f != .append) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨o, ho, hm⟩ := List.any_eq_true.mp hany
    obtain ⟨m, hm, hf⟩ := List.any_eq_true.mp hm
    rcases hwf.mops o ho m hm with hr | ⟨ha, -⟩
    · simp [hr] at hf
    · simp [ha] at hf
  simp [this]

/-! ## `verify-unique-appends` (list_append.clj:61) -/

/-- The (key, element) pairs a list of micro-ops appends. -/
def mopPairs (ms : List Mop) : List (Nat × Val) := (ms.filter fun m => m.f == .append).map fun m => (m.k, m.v)

/-- The (key, element) pairs the invocations of a history append, in order. -/
def invPairs (l : List Op) : List (Nat × Val) := l.flatMap fun o => if o.isInvoke then mopPairs o.value else []

/-- Elle's precondition for list-append (README, "list-append"): every element is appended once. -/
def InvAppendsUnique (h : History) : Prop := (invPairs h.toList).Nodup

theorem val_beq_int (x : Val) (e : Int) : (x == Val.int e) = true ↔ x = Val.int e := by
  cases x <;> simp [BEq.beq, Val.beq]

theorem contains_int (ws : List Val) (e : Int) : ws.contains (Val.int e) = true ↔ Val.int e ∈ ws := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    rw [List.contains_cons, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · cases x <;> simp_all [BEq.beq, Val.beq]
      · exact Or.inr h
    · rintro (h | h)
      · subst h; left; simp [BEq.beq, Val.beq]
      · exact Or.inr h

/-- `written` holds exactly the pairs `S`. -/
def Rep (w : List (Nat × List Val)) (S : List (Nat × Val)) : Prop :=
  ∀ k v, v ∈ (w.lookup k).getD [] ↔ (k, v) ∈ S

theorem rep_put {w : List (Nat × List Val)} {S : List (Nat × Val)} (hr : Rep w S) (k : Nat) (v : Val) :
    Rep (amPut w k ((w.lookup k).getD [] ++ [v])) (S ++ [(k, v)]) := by
  intro k' v'
  by_cases hk : k' = k
  · subst hk
    rw [amPut_self]
    simp only [Option.getD_some, List.mem_append, List.mem_singleton, Prod.mk.injEq, true_and]
    rw [hr]
  · rw [amPut_ne _ hk]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hk, false_and, or_false]
    exact hr k' v'

theorem mopPairs_take_succ (ms : List Mop) (j : Nat) (hj : j < ms.length) :
    mopPairs (ms.take (j + 1)) = mopPairs (ms.take j) ++ (if ms[j].f == .append then [(ms[j].k, ms[j].v)] else []) := by
  rw [← List.take_append_getElem hj]
  unfold mopPairs
  rw [List.filter_append]
  split <;> simp_all

theorem invPairs_take_succ (l : List Op) (n : Nat) (hn : n < l.length) :
    invPairs (l.take (n + 1)) = invPairs (l.take n) ++ (if l[n].isInvoke then mopPairs l[n].value else []) := by
  rw [← List.take_append_getElem hn]
  unfold invPairs
  rw [List.flatMap_append]
  simp

/-- The pairs of a history: those before op `n`, op `n`'s, those after. -/
theorem invPairs_split (l : List Op) (n : Nat) (hn : n < l.length) (hi : l[n].isInvoke = true) :
    invPairs l = invPairs (l.take n) ++ mopPairs l[n].value ++ invPairs (l.drop (n + 1)) := by
  have e : l = l.take n ++ (l[n] :: l.drop (n + 1)) := by
    rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]
  calc invPairs l = invPairs (l.take n ++ (l[n] :: l.drop (n + 1))) := congrArg invPairs e
    _ = _ := by simp only [invPairs, List.flatMap_append, List.flatMap_cons, hi, ↓reduceIte, List.append_assoc]

theorem mopPairs_split (ms : List Mop) (j : Nat) (hj : j < ms.length) (ha : (ms[j].f == .append) = true) :
    mopPairs ms = mopPairs (ms.take j) ++ [(ms[j].k, ms[j].v)] ++ mopPairs (ms.drop (j + 1)) := by
  have e : ms = ms.take j ++ (ms[j] :: ms.drop (j + 1)) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  calc mopPairs ms = mopPairs (ms.take j ++ (ms[j] :: ms.drop (j + 1))) := congrArg mopPairs e
    _ = _ := by
      simp only [mopPairs, List.filter_append, List.filter_cons, ha, ↓reduceIte, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.singleton_append]

theorem not_mem_of_nodup_mid {α : Type} {a b : List α} {x : α} (h : (a ++ [x] ++ b).Nodup) : x ∉ a := by
  intro hx
  rw [List.append_assoc, List.nodup_append] at h
  exact h.2.2 x hx x (by simp) rfl

/-- **`verify-unique-appends` passes** on a well-formed history whose invocations append each
element once. -/
theorem verifyUniqueAppends_none (hwf : WF h) (hu : InvAppendsUnique h) : verifyUniqueAppends h.toList = none := by
  unfold verifyUniqueAppends
  simp only [Id.run, bind, pure]
  generalize hS : forIn (m := Id) h.toList _ _ = S
  have key : S.1 = none ∧ Rep S.2 (invPairs (h.toList.take h.toList.length)) := by
    rw [← hS]
    refine forIn_list_idx_inv (P := fun n (st : Option (Option String) × List (Nat × List Val)) =>
      st.1 = none ∧ Rep st.2 (invPairs (h.toList.take n))) h.toList _ _ ?_ ?_
    · exact ⟨rfl, fun k v => by simp [invPairs]⟩
    · intro n hn st ⟨_, hrep⟩
      have ho : h.toList[n] ∈ h.toList := List.getElem_mem hn
      by_cases hinv : h.toList[n].isInvoke = true
      · simp only [hinv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hsplit := invPairs_split h.toList n hn hinv
        generalize hR : forIn (m := Id) h.toList[n].value _ _ = R
        have kin : R.1 = none ∧ Rep R.2 (invPairs (h.toList.take n) ++ mopPairs (h.toList[n].value.take
            h.toList[n].value.length)) := by
          rw [← hR]
          refine forIn_list_idx_inv (P := fun j (st : Option (Option String) × List (Nat × List Val)) =>
            st.1 = none ∧ Rep st.2 (invPairs (h.toList.take n) ++ mopPairs (h.toList[n].value.take j)))
            h.toList[n].value _ _ ?_ ?_
          · exact ⟨rfl, by simpa [mopPairs] using hrep⟩
          · intro j hj st' ⟨_, hrep'⟩
            have hm : h.toList[n].value[j] ∈ h.toList[n].value := List.getElem_mem hj
            by_cases ha : (h.toList[n].value[j].f == F.append) = true
            · obtain ⟨e, he⟩ : ∃ e, h.toList[n].value[j].v = Val.int e := by
                rcases hwf.mops _ ho _ hm with hr | ⟨_, e, he⟩
                · rw [hr] at ha; exact absurd ha (by decide)
                · exact ⟨e, he⟩
              have hnot : (h.toList[n].value[j].k, h.toList[n].value[j].v) ∉
                  invPairs (h.toList.take n) ++ mopPairs (h.toList[n].value.take j) := by
                have hu' := hu
                unfold InvAppendsUnique at hu'
                rw [hsplit, mopPairs_split _ j hj ha] at hu'
                apply not_mem_of_nodup_mid (b := mopPairs (h.toList[n].value.drop (j + 1)) ++
                  invPairs (h.toList.drop (n + 1)))
                simpa [List.append_assoc] using hu'
              have hc : ((st'.2.lookup h.toList[n].value[j].k).getD []).contains h.toList[n].value[j].v = false := by
                rw [Bool.eq_false_iff]
                intro hc
                rw [he, contains_int] at hc
                exact hnot ((hrep' _ _).mp (he ▸ hc))
              simp only [ha, hc, ↓reduceIte, Bool.false_eq_true]
              refine ⟨_, rfl, rfl, ?_⟩
              rw [mopPairs_take_succ _ j hj, if_pos ha, ← List.append_assoc]
              exact rep_put hrep' _ _
            · simp only [ha, ↓reduceIte, Bool.false_eq_true]
              refine ⟨_, rfl, rfl, ?_⟩
              rw [mopPairs_take_succ _ j hj, if_neg ha, List.append_nil]
              exact hrep'
        rw [kin.1]
        refine ⟨_, rfl, rfl, ?_⟩
        rw [invPairs_take_succ _ n hn, if_pos hinv]
        simpa using kin.2
      · simp only [Bool.not_eq_true] at hinv
        simp only [hinv, Bool.not_false, ↓reduceIte]
        refine ⟨_, rfl, rfl, ?_⟩
        rw [invPairs_take_succ _ n hn, if_neg (by rw [hinv]; decide), List.append_nil]
        exact hrep
  rw [key.1]

/-! ## `dirty-update-cases` (list_append.clj:434), with D8's fix -/

theorem forIn_option_some {α σ : Type} (l : List α) (f : α → σ → Option (ForInStep σ))
    (hf : ∀ a ∈ l, ∀ b, ∃ st, f a b = some st) : ∀ (s : σ), ∃ s', forIn l s f = some s' := by
  induction l with
  | nil => intro s; exact ⟨s, rfl⟩
  | cons x xs ih =>
    intro s
    rw [List.forIn_cons]
    obtain ⟨st, hst⟩ := hf x List.mem_cons_self s
    rw [hst]
    cases st with
    | done b => exact ⟨b, rfl⟩
    | yield b => exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b

theorem option_bind_exists {α β : Type} {x : Option α} {f : α → Option β} (hx : ∃ a, x = some a)
    (hf : ∀ a, ∃ b, f a = some b) : ∃ b, x.bind f = some b := by
  obtain ⟨a, rfl⟩ := hx
  exact hf a

/-- **With D8's fix, `dirty-update-cases` returns**: an element no op appended is passed over. -/
theorem dirtyUpdateCases_some (ai : List (Nat × List Int)) (h : History) :
    ∃ cs, dirtyUpdateCases ai h true = some cs := by
  unfold dirtyUpdateCases
  simp only [bind, pure]
  apply option_bind_exists
  · apply forIn_option_some
    intro x _ b
    apply option_bind_exists
    · apply forIn_option_some
      intro v _ st
      split
      · exact ⟨_, rfl⟩
      · next hn =>
        simp only [Bool.true_and, Bool.not_eq_true, Option.isNone_iff_eq_none] at hn
        obtain ⟨t2i, ht⟩ := Option.ne_none_iff_exists'.mp hn
        rw [ht]
        simp only [Option.bind_some]
        split <;> exact ⟨_, rfl⟩
    · intro _; exact ⟨_, rfl⟩
  · intro _; exact ⟨_, rfl⟩

/-! ## `preprocess` and `analyze` -/

/-- **`preprocess` returns** on a well-formed history whose invocations append each element once. -/
theorem preprocess_ok (hwf : WF h) (hu : InvAppendsUnique h) (flip : Bool) (fx : Fx) :
    ∃ p, preprocess h flip fx = .ok p := by
  unfold preprocess
  simp only [bind, pure]
  rw [verifyMopTypes_none hwf, verifyUniqueAppends_none hwf hu]
  exact ⟨_, rfl⟩

theorem dirtyUpdateCases_ne_none (ai : List (Nat × List Int)) (h : History) : dirtyUpdateCases ai h true ≠ none := by
  obtain ⟨cs, hcs⟩ := dirtyUpdateCases_some ai h
  rw [hcs]; simp

/-- `unread-cycles` (D1's second pass) returns. -/
theorem unreadCycles_noThrow {flip : Bool} {fx : Fx} {p : Pre} (hwf : WF h) (hp : preprocess h flip fx = .ok p)
    {extra : Extra} (he : ExtraOK extra) {o : Order} (hO : OrderOK o) (d20 : Bool) :
    ∃ u, unreadCycles p extra h o d20 = .ok u := by
  unfold unreadCycles
  simp only [bind, pure]
  split
  · exact ⟨_, rfl⟩
  · apply except_bind_exists (la_cycles_noThrow hwf hp he hO d20)
    intro _; exact ⟨_, rfl⟩

/-- **List-append's check throws no exception**: for a well-formed history whose invocations
append each element once, with D8's fix, `analyze` returns when no search times out. -/
theorem analyze_noThrow (hwf : WF h) (hu : InvAppendsUnique h) {extra : Extra} (he : ExtraOK extra)
    {o : Order} (hO : OrderOK o) (flip : Bool) {fx : Fx} (hd8 : fx.d8 = true) :
    ∃ m, analyze h extra o flip [] fx = .ok m := by
  obtain ⟨p, hp⟩ := preprocess_ok hwf hu flip fx
  unfold analyze
  simp only [bind, pure]
  rw [hp]
  simp only [Except.bind]
  obtain ⟨cyc, hc⟩ := la_cycles_noThrow (un := []) hwf hp he hO fx.d20
  rw [hc]
  simp only [hd8]
  split
  · split
    · apply except_bind_exists (unreadCycles_noThrow hwf hp he hO fx.d20)
      intro u
      apply except_bind_exists
      · apply forIn_except_ok
        intro _ _ _
        exact ⟨_, rfl⟩
      · intro _; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · next _ hn =>
    obtain ⟨cs, hcs⟩ := dirtyUpdateCases_some _ h
    exact absurd hcs (hn cs)

end Elle.R5
