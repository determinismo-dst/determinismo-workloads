import Elle.R5.Reported
import Elle.R4.Fixes
import Elle.R4.Orders

/-!
# Round 5: rw-register's clean interpretations, and what its indices hold

The model Theorem 1 for rw-register quantifies over, as round 4's `Interp` is for list-append:

- `WFR`: a register history as the service hands it to Elle: round 4's `RR.WF` (operations at their
  index, written values integers, each written once per key), and every micro-op a read or a write.
- `RInterp`, `RInterp.Clean`: who committed, and each key's version order (its committed writers,
  each installing its last write of the key). An `:ok` transaction's external read returns `nil`
  (the initial version) or the version another committed transaction installed.
- `RInterp.dsg`: the interpretation's DSG: `ww` between successive writers, `wr` from the writer
  of the version an external read returned, `rw` from that reader to the next writer, and the
  session and real-time orders as for list-append.

And what Elle's indices hold: `extReads` lists first reads of a key (before any write of it),
`extWrites` last writes, and `extIndex` the `:ok` operations with each.
-/

namespace Elle.R5.RR

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister

/-- A register history as the service hands it to Elle. -/
structure WFR (h : History) : Prop where
  wf : Elle.R4.RR.WF h
  rw : ∀ o ∈ h.toList, ∀ m ∈ o.value, m.f = .r ∨ m.f = .w
  nilReads : ∀ o ∈ h.toList, o.type ≠ .ok → ∀ m ∈ o.value, m.f = .r → m.v = .nil

/-! ## Lawful equality on values -/

mutual
theorem Val.eq_of_beq_r5 : ∀ a b : Val, Val.beq a b = true → a = b
  | .nil, .nil, _ => rfl
  | .int a, .int b, h => by simp only [Val.beq, beq_iff_eq] at h; rw [h]
  | .list a, .list b, h => by simp only [Val.beq, beq_iff_eq] at h; rw [h]
  | .kmap a, .kmap b, h => by simp only [Val.beq] at h; rw [Val.eq_of_beqMap_r5 a b h]
  | .unborn, .unborn, _ => rfl
  | .dead, .dead, _ => rfl
  | .nil, .int _, h | .nil, .list _, h | .nil, .kmap _, h | .nil, .unborn, h | .nil, .dead, h => by simp [Val.beq] at h
  | .int _, .nil, h | .int _, .list _, h | .int _, .kmap _, h | .int _, .unborn, h | .int _, .dead, h => by simp [Val.beq] at h
  | .list _, .nil, h | .list _, .int _, h | .list _, .kmap _, h | .list _, .unborn, h | .list _, .dead, h => by simp [Val.beq] at h
  | .kmap _, .nil, h | .kmap _, .int _, h | .kmap _, .list _, h | .kmap _, .unborn, h | .kmap _, .dead, h => by simp [Val.beq] at h
  | .unborn, .nil, h | .unborn, .int _, h | .unborn, .list _, h | .unborn, .kmap _, h | .unborn, .dead, h => by simp [Val.beq] at h
  | .dead, .nil, h | .dead, .int _, h | .dead, .list _, h | .dead, .kmap _, h | .dead, .unborn, h => by simp [Val.beq] at h
theorem Val.eq_of_beqMap_r5 : ∀ a b : List (Nat × Val), Val.beqMap a b = true → a = b
  | [], [], _ => rfl
  | (k, v) :: r, (k', v') :: r', h => by
    simp only [Val.beqMap, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hk, hv⟩, hr⟩ := h
    rw [hk, Val.eq_of_beq_r5 v v' hv, Val.eq_of_beqMap_r5 r r' hr]
  | [], _ :: _, h => by simp [Val.beqMap] at h
  | _ :: _, [], h => by simp [Val.beqMap] at h
end
mutual
theorem Val.beq_refl_r5 : ∀ a : Val, Val.beq a a = true
  | .nil => rfl
  | .int a => by simp [Val.beq]
  | .list a => by simp [Val.beq]
  | .kmap a => by simp only [Val.beq]; exact Val.beqMap_refl_r5 a
  | .unborn => rfl
  | .dead => rfl
theorem Val.beqMap_refl_r5 : ∀ a : List (Nat × Val), Val.beqMap a a = true
  | [] => rfl
  | (k, v) :: r => by simp only [Val.beqMap, Bool.and_eq_true, beq_self_eq_true, true_and]; exact ⟨Val.beq_refl_r5 v, Val.beqMap_refl_r5 r⟩
end
instance : LawfulBEq Val where
  eq_of_beq {a b} h := Val.eq_of_beq_r5 a b h
  rfl {a} := Val.beq_refl_r5 a

/-! ## External reads and writes (txn.clj:51-73) -/

theorem amPut_mem {α β : Type} [BEq α] [LawfulBEq α] {m : List (α × β)} {k : α} {v : β} {x : α × β}
    (hx : x ∈ amPut m k v) : x ∈ m ∨ x = (k, v) := by
  unfold amPut at hx
  split at hx
  · obtain ⟨⟨k', v'⟩, hm, he⟩ := List.mem_map.mp hx
    simp only at he
    by_cases hc : (k' == k) = true
    · simp only [hc, ↓reduceIte] at he; subst he; simp only [beq_iff_eq] at hc; subst hc; exact Or.inr rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at he; subst he; exact Or.inl hm
  · rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl hx
    · simp at hx; exact Or.inr hx

/-- An external read: the first micro-op of its key, a read. -/
def FirstRead (txn : List Mop) (k : Nat) (v : Val) : Prop :=
  ∃ (j : Nat) (m : Mop), txn[j]? = some m ∧ m.f = .r ∧ m.k = k ∧ m.v = v ∧
    ∀ (j' : Nat) (m' : Mop), j' < j → txn[j']? = some m' → m'.k ≠ k

theorem extReads_first {txn : List Mop} {k : Nat} {v : Val} (hx : (k, v) ∈ extReads txn) : FirstRead txn k v := by
  unfold extReads at hx
  simp only [Id.run, bind, pure] at hx
  let P : Nat → List (Nat × Val) × List Nat → Prop := fun n st =>
    (∀ x ∈ st.1, ∃ (j : Nat) (m : Mop), j < n ∧ txn[j]? = some m ∧ m.f = .r ∧ m.k = x.1 ∧ m.v = x.2 ∧
      ∀ (j' : Nat) (m' : Mop), j' < j → txn[j']? = some m' → m'.k ≠ x.1) ∧
    (∀ k', k' ∈ st.2 ↔ ∃ (j : Nat) (m : Mop), j < n ∧ txn[j]? = some m ∧ m.k = k')
  generalize hS : forIn (m := Id) txn _ _ = S at hx
  have key : P txn.length S := by
    rw [← hS]
    refine forIn_list_idx_inv txn ([], []) _ P ⟨fun x hx => (by cases hx), fun k' => (by simp)⟩ ?_
    intro n hn st ⟨h1, h2⟩
    have hm : txn[n]? = some txn[n] := List.getElem?_eq_getElem hn
    have hign : ∀ k', k' ∈ (if st.2.contains txn[n].k = true then st.2 else st.2 ++ [txn[n].k]) ↔
        ∃ j m, j < n + 1 ∧ txn[j]? = some m ∧ m.k = k' := by
      intro k'
      constructor
      · intro hk'
        split at hk'
        · obtain ⟨j, m, hj, hjm, hmk⟩ := (h2 k').mp hk'; exact ⟨j, m, by omega, hjm, hmk⟩
        · rcases List.mem_append.mp hk' with hk' | hk'
          · obtain ⟨j, m, hj, hjm, hmk⟩ := (h2 k').mp hk'; exact ⟨j, m, by omega, hjm, hmk⟩
          · simp at hk'; exact ⟨n, txn[n], by omega, hm, hk'.symm⟩
      · rintro ⟨j, m, hj, hjm, hmk⟩
        by_cases hjn : j = n
        · subst hjn; rw [hm] at hjm; cases hjm
          split
          · next hc => rw [← hmk]; exact List.contains_iff_mem.mp hc
          · exact List.mem_append_right _ (by simp [hmk])
        · have : k' ∈ st.2 := (h2 k').mpr ⟨j, m, by omega, hjm, hmk⟩
          split
          · exact this
          · exact List.mem_append_left _ this
    split
    · next hc =>
      refine ⟨_, rfl, fun x hx => ?_, hign⟩
      rcases amPut_mem hx with hx | rfl
      · obtain ⟨j, m, hj, rest⟩ := h1 x hx; exact ⟨j, m, by omega, rest⟩
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hc
        refine ⟨n, txn[n], by omega, hm, hc.1, rfl, rfl, fun j' m' hj' hm' hk => ?_⟩
        have : txn[n].k ∈ st.2 := (h2 _).mpr ⟨j', m', hj', hm', hk⟩
        rw [List.contains_iff_mem.mpr this] at hc; cases hc.2
    · refine ⟨_, rfl, fun x hx => ?_, hign⟩
      obtain ⟨j, m, hj, rest⟩ := h1 x hx; exact ⟨j, m, by omega, rest⟩
  obtain ⟨j, m, -, rest⟩ := key.1 _ hx
  exact ⟨j, m, rest⟩

/-- An external read of `k` returning `v`: a read micro-op with no write of `k` before it. What
`ext-reads` lists (`FirstRead`, the first micro-op of its key) and, with D6's fix, what
`all-ext-reads` lists. -/
def ExtReadAt (txn : List Mop) (k : Nat) (v : Val) : Prop :=
  ∃ (j : Nat) (m : Mop), txn[j]? = some m ∧ m.f = .r ∧ m.k = k ∧ m.v = v ∧
    ∀ (j' : Nat) (m' : Mop), j' < j → txn[j']? = some m' → m'.f = .w → m'.k ≠ k

theorem FirstRead.extReadAt {txn : List Mop} {k : Nat} {v : Val} (h : FirstRead txn k v) : ExtReadAt txn k v :=
  let ⟨j, m, a, b, c, d, e⟩ := h
  ⟨j, m, a, b, c, d, fun j' m' hj hm _ => e j' m' hj hm⟩

/-- `all-ext-reads` (D6's fix) lists external reads: each a read with no write of its key before. -/
theorem allExtReads_ext {txn : List Mop} {k : Nat} {v : Val} (hx : (k, v) ∈ allExtReads txn) :
    ExtReadAt txn k v := by
  unfold allExtReads at hx
  simp only [Id.run, bind, pure] at hx
  let P : Nat → List Nat × List (Nat × Val) → Prop := fun n st =>
    (∀ x ∈ st.2, ∃ (j : Nat) (m : Mop), j < n ∧ txn[j]? = some m ∧ m.f = .r ∧ m.k = x.1 ∧ m.v = x.2 ∧
      ∀ (j' : Nat) (m' : Mop), j' < j → txn[j']? = some m' → m'.f = .w → m'.k ≠ x.1) ∧
    (∀ (j : Nat) (m : Mop), j < n → txn[j]? = some m → m.f = .w → m.k ∈ st.1)
  generalize hS : forIn (m := Id) txn _ _ = S at hx
  have key : P txn.length S := by
    rw [← hS]
    refine forIn_list_idx_inv txn ([], []) _ P ⟨fun x hx => (by cases hx), fun j m hj => by omega⟩ ?_
    intro n hn st ⟨h1, h2⟩
    have hm : txn[n]? = some txn[n] := List.getElem?_eq_getElem hn
    have old1 : ∀ x ∈ st.2, ∃ (j : Nat) (m : Mop), j < n + 1 ∧ txn[j]? = some m ∧ m.f = .r ∧ m.k = x.1 ∧
        m.v = x.2 ∧ ∀ (j' : Nat) (m' : Mop), j' < j → txn[j']? = some m' → m'.f = .w → m'.k ≠ x.1 := by
      intro x hx; obtain ⟨j, m, hj, rest⟩ := h1 x hx; exact ⟨j, m, by omega, rest⟩
    have old2 : ∀ (j : Nat) (m : Mop), j < n + 1 → txn[j]? = some m → m.f = .w → j ≠ n → m.k ∈ st.1 := by
      intro j m hj hjm hf hne; exact h2 j m (by omega) hjm hf
    split
    · next hf =>
      split
      · refine ⟨_, rfl, old1, fun j m hj hjm hfw => ?_⟩
        by_cases hjn : j = n
        · subst hjn; rw [hm] at hjm; cases hjm; exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (old2 j m hj hjm hfw hjn)
      · next hc =>
        refine ⟨_, rfl, old1, fun j m hj hjm hfw => ?_⟩
        by_cases hjn : j = n
        · subst hjn; rw [hm] at hjm; cases hjm
          simpa using hc
        · exact old2 j m hj hjm hfw hjn
    · next hf =>
      have hnw : ∀ (j : Nat) (m : Mop), j < n + 1 → txn[j]? = some m → m.f = .w → m.k ∈ st.1 := by
        intro j m hj hjm hfw
        by_cases hjn : j = n
        · subst hjn; rw [hm] at hjm; cases hjm; rw [hf] at hfw; cases hfw
        · exact old2 j m hj hjm hfw hjn
      split
      · next hc =>
        refine ⟨_, rfl, fun x hx => ?_, hnw⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact old1 x hx
        · simp only [List.mem_singleton] at hx; subst hx
          refine ⟨n, txn[n], by omega, hm, hf, rfl, rfl, fun j' m' hj' hm' hfw' hk => ?_⟩
          have := h2 j' m' hj' hm' hfw'
          rw [hk] at this
          simp [this] at hc
      · exact ⟨_, rfl, old1, hnw⟩
    · next hf1 hf2 =>
      refine ⟨_, rfl, old1, fun j m hj hjm hfw => ?_⟩
      by_cases hjn : j = n
      · subst hjn; rw [hm] at hjm; cases hjm; exact absurd hfw hf1
      · exact old2 j m hj hjm hfw hjn
  obtain ⟨j, m, -, rest⟩ := key.1 _ hx
  exact ⟨j, m, rest⟩

/-- The external reads rw-register uses: `ext-reads`, or with D6's fix `all-ext-reads`. -/
def rdOf (d6 : Bool) : List Mop → List (Nat × Val) := if d6 then allExtReads else extReads

theorem rdOf_ext {d6 : Bool} {txn : List Mop} {k : Nat} {v : Val} (hx : (k, v) ∈ rdOf d6 txn) :
    ExtReadAt txn k v := by
  cases d6
  · exact (extReads_first hx).extReadAt
  · exact allExtReads_ext hx

/-- An external write: a write micro-op of the key with that value. -/
def SomeWrite (txn : List Mop) (k : Nat) (v : Val) : Prop :=
  ∃ (j : Nat) (m : Mop), txn[j]? = some m ∧ m.f ≠ .r ∧ m.k = k ∧ m.v = v

theorem extWrites_write {txn : List Mop} {k : Nat} {v : Val} (hx : (k, v) ∈ extWrites txn) : SomeWrite txn k v := by
  unfold extWrites at hx
  simp only [Id.run, bind, pure] at hx
  let P : Nat → List (Nat × Val) → Prop := fun n st =>
    ∀ x ∈ st, ∃ (j : Nat) (m : Mop), j < n ∧ txn[j]? = some m ∧ m.f ≠ .r ∧ m.k = x.1 ∧ m.v = x.2
  generalize hS : forIn (m := Id) txn _ _ = S at hx
  have key : P txn.length S := by
    rw [← hS]
    refine forIn_list_idx_inv txn [] _ P (fun x hx => (by cases hx)) ?_
    intro n hn st h1
    have hm : txn[n]? = some txn[n] := List.getElem?_eq_getElem hn
    split
    · next hc =>
      refine ⟨_, rfl, fun x hx => ?_⟩
      rcases amPut_mem hx with hx | rfl
      · obtain ⟨j, m, hj, rest⟩ := h1 x hx; exact ⟨j, m, by omega, rest⟩
      · exact ⟨n, txn[n], by omega, hm, by simpa using hc, rfl, rfl⟩
    · refine ⟨_, rfl, fun x hx => ?_⟩
      obtain ⟨j, m, hj, rest⟩ := h1 x hx; exact ⟨j, m, by omega, rest⟩
  obtain ⟨j, m, -, rest⟩ := key _ hx
  exact ⟨j, m, rest⟩

theorem amPut_keys {α β : Type} [BEq α] [LawfulBEq α] (m : List (α × β)) (k : α) (v : β)
    (hm : (m.map (·.1)).Nodup) : ((amPut m k v).map (·.1)).Nodup := by
  unfold amPut
  split
  · rw [List.map_map]
    have : ((fun x : α × β => x.1) ∘ fun (x : α × β) => if (x.1 == k) = true then (x.1, v) else (x.1, x.2)) =
        (·.1) := by funext x; simp only [Function.comp]; split <;> rfl
    rw [this]; exact hm
  · next hn =>
    rw [List.map_append, List.nodup_append]
    refine ⟨hm, by simp, fun a ha b hb => ?_⟩
    simp at hb; subst hb
    intro e; subst e
    apply hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact List.any_eq_true.mpr ⟨x, hx, by simp⟩

/-- `extWrites` has one entry per key. -/
theorem extWrites_keys (txn : List Mop) : ((extWrites txn).map (·.1)).Nodup := by
  unfold extWrites
  simp only [Id.run, bind, pure]
  generalize hS : forIn (m := Id) txn _ _ = S
  rw [← hS]
  refine forIn_list_inv txn [] _ (fun (st : List (Nat × Val)) => (st.map (·.1)).Nodup) (by simp) ?_
  intro m _ st hst
  by_cases hc : (m.f != F.r) = true
  · rw [if_pos hc]; exact amPut_keys _ _ _ hst
  · rw [if_neg hc]; exact hst

theorem lookup_nodup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} (hn : (l.map (·.1)).Nodup)
    {k : α} {v : β} (hm : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with he | hm'
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [List.lookup]
    · have hka : k ≠ a := by
        intro e; subst e; exact hn.1 (List.mem_map.mpr ⟨(k, v), hm', rfl⟩)
      simp only [List.lookup, show (k == a) = false by simpa using hka]
      exact ih hn.2 hm'

/-! ## Clean interpretations -/

/-- The last write of `w` to `k`: the version `w` installs, if it commits. -/
def fw (h : History) (w k : Nat) : Option Val := (h[w]?).bind fun o => (extWrites o.value).lookup k

theorem fw_of_mem {h : History} {w k : Nat} {o : Op} {v : Val} (ho : h[w]? = some o)
    (hm : (k, v) ∈ extWrites o.value) : fw h w k = some v := by
  unfold fw; rw [ho]; exact lookup_nodup (extWrites_keys _) hm

theorem mem_of_fw {h : History} {w k : Nat} {v : Val} (hf : fw h w k = some v) :
    ∃ o, h[w]? = some o ∧ (k, v) ∈ extWrites o.value := by
  unfold fw at hf
  cases ho : h[w]? with
  | none => rw [ho] at hf; cases hf
  | some o =>
    rw [ho] at hf
    obtain ⟨l1, l2, he, -⟩ := List.lookup_eq_some_iff.mp hf
    exact ⟨o, rfl, by rw [he]; simp⟩

/-- An interpretation: who committed, and each key's version order (its writers). -/
structure RInterp where
  com : Nat → Prop
  ord : Nat → List Nat

namespace RInterp

variable {h : History}

/-- Version `i` of `k`: `nil` first, then what each writer installs. -/
def ver (h : History) (I : RInterp) (k : Nat) : Nat → Val
  | 0 => .nil
  | i + 1 => (((I.ord k)[i]?).bind fun w => fw h w k).getD .nil

structure Clean (h : History) (I : RInterp) : Prop where
  okCom : ∀ i o, h[i]? = some o → o.type = .ok → I.com i
  comPoss : ∀ i, I.com i → ∃ o, h[i]? = some o ∧ (o.type = .ok ∨ o.type = .info)
  ordNodup : ∀ k, (I.ord k).Nodup
  ordMem : ∀ k w, w ∈ I.ord k ↔ I.com w ∧ (fw h w k).isSome
  extRead : ∀ t o, h[t]? = some o → o.type = .ok → ∀ j m, o.value[j]? = some m → m.f = .r →
    RR.writesBefore o j m.k = [] → ∃ i ≤ (I.ord m.k).length, m.v = ver h I m.k i ∧
      (i = 0 ∨ (I.ord m.k)[i - 1]? ≠ some t)

/-- An external read of `k` by `t` returned version `i`. -/
def ExtRead (h : History) (I : RInterp) (t k i : Nat) : Prop :=
  ∃ o j m, h[t]? = some o ∧ o.type = .ok ∧ o.value[j]? = some m ∧ m.f = .r ∧ m.k = k ∧
    RR.writesBefore o j k = [] ∧ m.v = ver h I k i

/-- The interpretation's DSG. -/
def dsg (h : History) (I : RInterp) : DSG where
  ww a b := ∃ k i, (I.ord k)[i]? = some a ∧ (I.ord k)[i + 1]? = some b
  wr a b := ∃ k i, ExtRead h I b k (i + 1) ∧ (I.ord k)[i]? = some a ∧ a ≠ b
  rw a b := ∃ k i, ExtRead h I a k i ∧ (I.ord k)[i]? = some b ∧ a ≠ b
  so a b := a ≠ b ∧ (∃ oa ob, h[a]? = some oa ∧ oa.type = .ok ∧ h[b]? = some ob ∧ oa.process = ob.process) ∧
    I.com b ∧ a < invIdx h b
  rt a b := a ≠ b ∧ (∃ oa, h[a]? = some oa ∧ oa.type = .ok) ∧ I.com b ∧ a < invIdx h b

theorem dsg_rw_irrefl (I : RInterp) : ∀ a, ¬ (dsg h I).rw a a := by
  intro a ⟨_, _, _, _, hne⟩; exact hne rfl

end RInterp

/-! ## Versions -/

open RInterp

variable {h : History} {I : RInterp}

theorem WFR.idx (hw : WFR h) : IdxOK h := hw.wf.index

/-- What a transaction installs is an integer. -/
theorem fw_int (hw : WFR h) {w k : Nat} {v : Val} (hf : fw h w k = some v) : ∃ n, v = .int n := by
  obtain ⟨o, ho, hm⟩ := mem_of_fw hf
  obtain ⟨j, m, hj, hfr, -, hv⟩ := extWrites_write hm
  have hmem := List.mem_of_getElem? hj
  have hom := op_mem h ho
  rcases hw.rw o hom m hmem with h1 | h1
  · exact absurd h1 hfr
  · obtain ⟨n, hn⟩ := hw.wf.intW o hom m hmem h1; exact ⟨n, by rw [← hv]; exact hn⟩

theorem fw_ne_nil (hw : WFR h) {w k : Nat} {v : Val} (hf : fw h w k = some v) : v ≠ .nil := by
  obtain ⟨n, rfl⟩ := fw_int hw hf; intro e; cases e

theorem com_ne_invoke (hI : I.Clean h) {w : Nat} (hc : I.com w) {o : Op} (ho : h[w]? = some o) :
    o.type ≠ .invoke := by
  obtain ⟨o', ho', ht⟩ := hI.comPoss w hc
  rw [ho] at ho'; cases ho'
  rcases ht with ht | ht <;> rw [ht] <;> decide

/-- One committed writer per version (values are written once per key). -/
theorem fw_unique (hw : WFR h) (hI : I.Clean h) {w w' k : Nat} {v : Val} (hc : I.com w) (hc' : I.com w')
    (hf : fw h w k = some v) (hf' : fw h w' k = some v) : w = w' := by
  obtain ⟨o, ho, hm⟩ := mem_of_fw hf
  obtain ⟨o', ho', hm'⟩ := mem_of_fw hf'
  obtain ⟨j, m, hj, hfr, hk, hv⟩ := extWrites_write hm
  obtain ⟨j', m', hj', hfr', hk', hv'⟩ := extWrites_write hm'
  have hw1 : m.f = .w := (hw.rw o (op_mem h ho) m (List.mem_of_getElem? hj)).resolve_left hfr
  have hw2 : m'.f = .w := (hw.rw o' (op_mem h ho') m' (List.mem_of_getElem? hj')).resolve_left hfr'
  exact (hw.wf.uniqW w w' j j' o o' m m' ho ho' (com_ne_invoke hI hc ho) (com_ne_invoke hI hc' ho')
    hj hj' hw1 hw2 (hk.trans hk'.symm) (hv.trans hv'.symm)).1

theorem ver_succ (hI : I.Clean h) {k i w : Nat} (hiw : (I.ord k)[i]? = some w) :
    I.com w ∧ ∃ v, fw h w k = some v ∧ ver h I k (i + 1) = v := by
  have hm := (hI.ordMem k w).mp (List.mem_of_getElem? hiw)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm.2
  exact ⟨hm.1, v, hv, by simp [ver, hiw, hv]⟩

/-- A committed writer's version is in the order. -/
theorem ord_pos (hI : I.Clean h) {w k : Nat} {v : Val} (hc : I.com w) (hf : fw h w k = some v) :
    ∃ p, (I.ord k)[p]? = some w ∧ ver h I k (p + 1) = v := by
  have hm : w ∈ I.ord k := (hI.ordMem k w).mpr ⟨hc, by rw [hf]; rfl⟩
  obtain ⟨p, hp, he⟩ := List.mem_iff_getElem.mp hm
  have hp' : (I.ord k)[p]? = some w := by rw [List.getElem?_eq_getElem hp, he]
  exact ⟨p, hp', by simp [ver, hp', hf]⟩

theorem ver_eq_nil (hw : WFR h) (hI : I.Clean h) {k i : Nat} (hi : i ≤ (I.ord k).length)
    (he : ver h I k i = .nil) : i = 0 := by
  rcases i with _ | i
  · rfl
  · exfalso
    obtain ⟨w, hiw⟩ : ∃ w, (I.ord k)[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨-, v, hv, hver⟩ := ver_succ hI hiw
    exact fw_ne_nil hw hv (hver ▸ he)

theorem nodup_idx {α : Type} {l : List α} (hn : l.Nodup) {i j : Nat} {w : α} (hi : l[i]? = some w)
    (hj : l[j]? = some w) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp at hi hj; subst hi; exact absurd (List.mem_of_getElem? hj) hn.1
    · simp at hi hj; subst hj; exact absurd (List.mem_of_getElem? hi) hn.1
    · simp at hi hj; rw [ih hn.2 hi hj]

/-- **Versions are distinct**: values are written once, and each writer appears once. -/
theorem ver_inj (hw : WFR h) (hI : I.Clean h) {k i j : Nat} (hi : i ≤ (I.ord k).length)
    (hj : j ≤ (I.ord k).length) (he : ver h I k i = ver h I k j) : i = j := by
  rcases i with _ | i
  · exact (ver_eq_nil hw hI hj he.symm).symm
  rcases j with _ | j
  · exact ver_eq_nil hw hI hi he
  obtain ⟨w, hiw⟩ : ∃ w, (I.ord k)[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨w', hjw⟩ : ∃ w, (I.ord k)[j]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨hc, v, hv, hver⟩ := ver_succ hI hiw
  obtain ⟨hc', v', hv', hver'⟩ := ver_succ hI hjw
  rw [hver, hver'] at he; subst he
  have := fw_unique hw hI hc hc' hv hv'; subst this
  rw [nodup_idx (hI.ordNodup k) hiw hjw]

/-- An external read (a read with no write of its key before it) of an `:ok` transaction: a
version of the order, not one the reader installed itself. -/
theorem extRead_of (hI : I.Clean h) {t k : Nat} {o : Op} {v : Val} (ho : h[t]? = some o) (hok : o.type = .ok)
    (hr : ExtReadAt o.value k v) :
    ∃ i ≤ (I.ord k).length, ExtRead h I t k i ∧ ver h I k i = v ∧ (i = 0 ∨ (I.ord k)[i - 1]? ≠ some t) := by
  obtain ⟨j, m, hj, hfr, hk, hv, hbefore⟩ := hr
  have hwb : RR.writesBefore o j k = [] := by
    unfold RR.writesBefore
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    obtain ⟨j', hj', hx'⟩ := List.getElem_of_mem hx
    simp only [List.getElem_take] at hx'
    have hj'j : j' < j := by simp at hj'; omega
    have hlt : j' < o.value.length := by simp at hj'; omega
    have := hbefore j' o.value[j'] hj'j (List.getElem?_eq_getElem hlt)
    rw [hx'] at this
    by_cases hfw : x.f = .w
    · simp [hfw, this hfw]
    · simp [hfw]
  obtain ⟨i, hi, hvi, hne⟩ := hI.extRead t o ho hok j m hj hfr (hk ▸ hwb)
  rw [hk] at hi hvi hne
  exact ⟨i, hi, ⟨o, j, m, ho, hok, hj, hfr, hk, hwb, hvi⟩, by rw [← hvi, hv], hne⟩

/-- Successive writers of the order are a path of write dependencies. -/
theorem ord_plus {k i j a b : Nat} (hij : i < j) (ha : (I.ord k)[i]? = some a) (hb : (I.ord k)[j]? = some b) :
    Plus (dsg h I).ww a b := by
  induction j generalizing b with
  | zero => omega
  | succ j ih =>
    have hj : j < (I.ord k).length := by
      have := (List.getElem?_eq_some_iff.mp hb).1; omega
    have hc : (I.ord k)[j]? = some (I.ord k)[j] := List.getElem?_eq_getElem hj
    have hstep : (dsg h I).ww (I.ord k)[j] b := ⟨k, j, hc, hb⟩
    rcases Nat.lt_or_ge i j with hlt | hge
    · exact (ih hlt hc).snoc hstep
    · have : i = j := by omega
      subst this; rw [ha] at hc; cases hc; exact .one hstep

theorem ord_star {k i j a b : Nat} (hij : i ≤ j) (ha : (I.ord k)[i]? = some a) (hb : (I.ord k)[j]? = some b) :
    Star (dsg h I).ww a b := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · rw [ha] at hb; cases hb; exact Star.refl _
  · exact Star.of_plus (ord_plus hlt ha hb)

/-! ## Version graphs: what an interpretation must agree with -/

/-- An edge `a -> b` of key `k`'s version graph. -/
def VGEdge (vgs : VGraphs) (k : Nat) (a b : Val) : Prop := ∃ es, (k, es) ∈ vgs ∧ (a, b) ∈ es

/-- Every edge of the version graphs orders the interpretation's versions: where both its values
are versions of the key, its source's comes first. -/
def VGSound (h : History) (I : RInterp) (vgs : VGraphs) : Prop :=
  ∀ k a b, VGEdge vgs k a b → ∀ i j, i ≤ (I.ord k).length → j ≤ (I.ord k).length →
    ver h I k i = a → ver h I k j = b → i < j

/-- No read sees a write that never committed (no aborted read, G1a), unless the reader wrote the
value itself: what D13's fix assumes of the `:info` writers an `:ok` read observed, for models that
prohibit G1a. -/
def ReadsCommitted (h : History) (I : RInterp) : Prop :=
  ∀ (t : Nat) (o : Op), h[t]? = some o → o.type = .ok → ∀ m ∈ o.value, m.f = .r →
    m.v = .nil ∨ (∃ m' ∈ o.value, m'.f = .w ∧ m'.k = m.k ∧ m'.v = m.v) ∨
    ∃ (w : Nat) (ow : Op) (m' : Mop), I.com w ∧ h[w]? = some ow ∧ m' ∈ ow.value ∧ m'.f = .w ∧ m'.k = m.k ∧ m'.v = m.v

/-- Writes follow reads (Elle's `:wfr-keys?`, an assumption about the database): a transaction's
write of a key installs a version after the one it read. -/
def WfrKeys (h : History) (I : RInterp) : Prop :=
  ∀ t k i p, ExtRead h I t k i → (I.ord k)[p]? = some t → i ≤ p

end Elle.R5.RR
