import Stm.Txn
import Stm.Counterexamples

/-!
# Snapshot reads, for every program and schedule

clojure.org/reference/refs: "All reads of Refs will see a consistent snapshot of the 'Ref world'
as of the starting point of the transaction (its 'read point'). The transaction will see any
changes it has made."

`snapshot_reads`: with `doCommute`'s in-transaction value taken from the read point
(`W.fixCommute`), every run of every program, any number of threads, transactions, operations
and refs, keeps the promise: no committed transaction read anything but its snapshot plus its
own changes. `snapshot_reads_fails`: on Clojure 1.12.3's `doCommute` it does not hold.

The proof is an invariant every step keeps (`Inv`): a ref's history ring is a prefix of every
version it ever had (`W.ghost`); every version's point is at most `lastPoint`; and for a thread
in a transaction's body, every in-transaction value is its snapshot plus its own appends. Where
it fails without the fix is the step `doCommute` takes for a ref with no in-transaction value:
it stores the newest version, which a commit after the read point makes differ from the
snapshot.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Stm

/-- A ref's version at read point `rp`, by every version it ever had. -/
def snapAt (g : List (List (V × Nat))) (rp r : Nat) : V := (versionAt (g.getD r []) rp).getD []

/-- A thread's own appends to ref `r` in its attempt. -/
def ownOf (th : Th) (r : Nat) : V := (th.own.lookup r).getD []

/-- Operation `i` of a thread's running transaction. -/
def opAt (th : Th) (i : Nat) : Option Op := (th.txns.headD [])[i]?

def Th.inBody (th : Th) : Prop := ∃ i k, th.pc = .body i k

/-- What a thread keeps, given every version (`g`) and the last point (`lp`). -/
structure ThInv (g : List (List (V × Nat))) (lp : Nat) (th : Th) : Prop where
  rp : th.readPoint ≤ lp
  bad : th.badReads = []
  beg : th.pc = .begin → th.vals = [] ∧ th.own = []
  vals : th.inBody → ∀ r v, th.vals.lookup r = some v → v = snapAt g th.readPoint r ++ ownOf th r
  noVal : th.inBody → ∀ r, th.vals.lookup r = none → ownOf th r = []
  carry : ∀ i k r x, th.pc = .body i k → 1 ≤ k → opAt th i = some (.alter r x) →
    th.carry = snapAt g th.readPoint r ++ ownOf th r ++ [x]

structure Inv (w : W) : Prop where
  len : w.refs.length = w.ghost.length
  pre : ∀ r, r < w.refs.length → (w.ref r).hist <+: w.ghost.getD r []
  pts : ∀ r e, e ∈ w.ghost.getD r [] → e.2 ≤ w.lastPoint
  ths : ∀ t, ThInv w.ghost w.lastPoint (w.th t)
  sv : w.snapshotViolations = []
  fix : w.fixCommute = true

/-! ## Accessors -/

theorem th_setTh (w : W) (t t' : Nat) (x : Th) :
    (w.setTh t x).th t' = if t' = t ∧ t < w.ths.length then x else w.th t' := by
  simp only [W.th, W.setTh, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : t' = t
  · subst h; by_cases h2 : t' < w.ths.length <;> simp [h2]
  · simp [h, Ne.symm h]

theorem ref_setRef (w : W) (r r' : Nat) (x : Ref) :
    (w.setRef r x).ref r' = if r' = r ∧ r < w.refs.length then x else w.ref r' := by
  simp only [W.ref, W.setRef, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r' = r
  · subst h; by_cases h2 : r' < w.refs.length <;> simp [h2]
  · simp [h, Ne.symm h]

theorem setTh_oob (w : W) (t : Nat) (x : Th) (h : ¬ t < w.ths.length) : w.setTh t x = w := by
  simp only [W.setTh]
  rw [List.set_eq_of_length_le (by omega)]

/-! ## Worlds that agree on what the invariant reads -/

structure Agree (w w' : W) : Prop where
  ghost : w'.ghost = w.ghost
  lp : w'.lastPoint = w.lastPoint
  ths : w'.ths = w.ths
  rlen : w'.refs.length = w.refs.length
  hist : ∀ r, (w'.ref r).hist = (w.ref r).hist
  sv : w'.snapshotViolations = w.snapshotViolations
  fix : w'.fixCommute = w.fixCommute

theorem Agree.refl (w : W) : Agree w w := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem Agree.trans {a b c : W} (h1 : Agree a b) (h2 : Agree b c) : Agree a c :=
  ⟨h2.ghost.trans h1.ghost, h2.lp.trans h1.lp, h2.ths.trans h1.ths, h2.rlen.trans h1.rlen,
   fun r => (h2.hist r).trans (h1.hist r), h2.sv.trans h1.sv, h2.fix.trans h1.fix⟩

theorem Agree.th {w w' : W} (h : Agree w w') (t : Nat) : w'.th t = w.th t := by
  simp [W.th, h.ths]

theorem Inv.agree {w w' : W} (hi : Inv w) (h : Agree w w') : Inv w' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.rlen, h.ghost]; exact hi.len
  · intro r hr; rw [h.hist, h.ghost]; exact hi.pre r (h.rlen ▸ hr)
  · intro r e he; rw [h.lp]; exact hi.pts r e (h.ghost ▸ he)
  · intro t; rw [h.th, h.ghost, h.lp]; exact hi.ths t
  · rw [h.sv]; exact hi.sv
  · rw [h.fix]; exact hi.fix

theorem Agree.setRef (w : W) (r : Nat) (x : Ref) (hx : x.hist = (w.ref r).hist) :
    Agree w (w.setRef r x) := by
  refine ⟨rfl, rfl, rfl, by simp [W.setRef], ?_, rfl, rfl⟩
  intro r'
  rw [ref_setRef]
  split
  · next h => rw [h.1]; exact hx
  · rfl

theorem Agree.setInfo (w : W) (i : Nat) (x : Info) : Agree w (w.setInfo i x) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem Agree.barge (w : W) (t o : Nat) : ∀ p ∈ w.barge t o, Agree w p.1 := by
  intro p hp
  simp only [W.barge] at hp
  split at hp
  · simp at hp
    rcases hp with rfl | rfl
    · exact Agree.setInfo _ _ _
    · exact Agree.refl _
  · simp at hp; subst hp; exact Agree.refl _

theorem Agree.foldWriter (l : List Nat) (w : W) :
    Agree w (l.foldl (fun w r => w.setRef r { w.ref r with writer := none }) w) := by
  induction l generalizing w with
  | nil => exact Agree.refl _
  | cons r rs ih =>
    rw [List.foldl_cons]
    exact (Agree.setRef w r { w.ref r with writer := none } rfl).trans (ih _)

theorem Agree.foldReaders (l : List Nat) (t : Nat) (w : W) :
    Agree w (l.foldl (fun w r => w.setRef r { w.ref r with readers := (w.ref r).readers.erase t }) w) := by
  induction l generalizing w with
  | nil => exact Agree.refl _
  | cons r rs ih =>
    rw [List.foldl_cons]
    exact (Agree.setRef w r { w.ref r with readers := (w.ref r).readers.erase t } rfl).trans (ih _)

theorem Inv.setTh {w : W} (hi : Inv w) (t : Nat) (x : Th) (hx : ThInv w.ghost w.lastPoint x) :
    Inv (w.setTh t x) := by
  refine ⟨hi.len, hi.pre, hi.pts, ?_, hi.sv, hi.fix⟩
  intro t'
  show ThInv w.ghost w.lastPoint ((w.setTh t x).th t')
  rw [th_setTh]; split
  · exact hx
  · exact hi.ths t'

/-- A thread out of the body (and not at `begin`) keeps only its read point and its reads. -/
theorem ThInv.outside {g lp} {th : Th} (hrp : th.readPoint ≤ lp) (hbad : th.badReads = [])
    (hpc : ∀ i k, th.pc ≠ .body i k) (hb : th.pc ≠ .begin) : ThInv g lp th :=
  ⟨hrp, hbad, fun h => absurd h hb, fun ⟨i, k, h⟩ => absurd h (hpc i k),
   fun ⟨i, k, h⟩ => absurd h (hpc i k), fun i k _ _ h => absurd h (hpc i k)⟩

theorem Agree.release (w : W) (t : Nat) : Agree w (w.release t) := by
  simp only [W.release]
  have h1 := (Agree.foldWriter (w.th t).locked w).trans (Agree.foldReaders (w.th t).ensures t _)
  split
  · exact h1.trans (Agree.setInfo _ _ _)
  · exact h1

theorem Inv.retry {w : W} (hi : Inv w) (t : Nat) : Inv (w.retry t) := by
  have hA := Agree.release w t
  simp only [W.retry]
  apply (hi.agree hA).setTh
  rw [hA.ghost, hA.lp]
  have h0 := hi.ths t
  refine ⟨h0.rp, rfl, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨i, k, h⟩; split at h <;> simp at h
  · rintro ⟨i, k, h⟩; split at h <;> simp at h
  · intro i k r x h; split at h <;> simp at h

/-! ## Versions and lookups -/

theorem versionAt_prefix {l₁ l₂ : List (V × Nat)} (h : l₁ <+: l₂) {p : Nat} {v : V}
    (hv : versionAt l₁ p = some v) : versionAt l₂ p = some v := by
  obtain ⟨u, rfl⟩ := h
  simp only [versionAt, Option.map_eq_some_iff] at hv ⊢
  obtain ⟨a, ha, rfl⟩ := hv
  exact ⟨a, by rw [List.find?_append, ha]; rfl, rfl⟩

/-- What `doGet` finds in a ref's ring is its snapshot. -/
theorem Inv.get {w : W} (hi : Inv w) {r rp : Nat} {v : V} (h : versionAt (w.ref r).hist rp = some v) :
    v = snapAt w.ghost rp r := by
  by_cases hr : r < w.refs.length
  · rw [snapAt, versionAt_prefix (hi.pre r hr) h]; rfl
  · have h1 : w.ref r = Ref.fresh := by
      simp [W.ref, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.refs.length ≤ r)]
    have h2 : w.ghost.getD r [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := hi.len; omega : w.ghost.length ≤ r)]
    rw [h1] at h
    simp [Ref.fresh, versionAt] at h
    subst h; rw [snapAt, h2]; rfl

/-- Versions committed after `rp` do not change the snapshot at `rp`. -/
theorem versionAt_newer (pre g : List (V × Nat)) (rp : Nat) (h : ∀ e ∈ pre, rp < e.2) :
    versionAt (pre ++ g) rp = versionAt g rp := by
  simp only [versionAt, List.find?_append]
  rw [List.find?_eq_none.mpr (by intro e he; have := h e he; simp; omega)]
  rfl

theorem lookup_filter_ne (l : List (Nat × V)) (r r' : Nat) (h : r' ≠ r) :
    (l.filter (·.1 != r)).lookup r' = l.lookup r' := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases ha : a1 = r
    · subst ha
      have h2 : (r' == a1) = false := beq_eq_false_iff_ne.mpr h
      simp [List.filter, List.lookup, h2, ih]
    · have h1 : ((a1, a2).1 != r) = true := by simp [ha]
      rw [List.filter_cons_of_pos (p := fun x : Nat × V => x.1 != r) h1]
      cases h2 : r' == a1
      · simp [List.lookup, h2, ih]
      · simp [List.lookup, h2]

theorem lookup_setv (l : List (Nat × V)) (r r' : Nat) (v : V) :
    (setv l r v).lookup r' = if r' = r then some v else l.lookup r' := by
  by_cases h : r' = r
  · subst h; simp [setv, List.lookup]
  · have h2 : (r' == r) = false := beq_eq_false_iff_ne.mpr h
    simp [setv, List.lookup, h2, h, lookup_filter_ne l r r' h]

theorem ownOf_addOwn (th : Th) (r r' : Nat) (x : Int) :
    ((addOwn th.own r x).lookup r').getD [] = if r' = r then ownOf th r ++ [x] else ownOf th r' := by
  simp only [addOwn, lookup_setv, ownOf]
  split <;> rfl

/-! ## A thread's updates -/

@[simp] theorem setTh_setTh (w : W) (t : Nat) (x y : Th) : (w.setTh t x).setTh t y = w.setTh t y := by
  simp [W.setTh, List.set_set]

@[simp] theorem ghost_setTh (w : W) (t : Nat) (x : Th) : (w.setTh t x).ghost = w.ghost := rfl
@[simp] theorem lp_setTh (w : W) (t : Nat) (x : Th) : (w.setTh t x).lastPoint = w.lastPoint := rfl
@[simp] theorem len_setTh (w : W) (t : Nat) (x : Th) : (w.setTh t x).ths.length = w.ths.length := by
  simp [W.setTh]

theorem th_setTh_self (w : W) (t : Nat) (x : Th) (ht : t < w.ths.length) : (w.setTh t x).th t = x := by
  rw [th_setTh]; simp [ht]

/-- The thread after an operation: the next operation's first step, or the commit. -/
theorem ThInv.next {g lp} {th' : Th} (hrp : th'.readPoint ≤ lp) (hbad : th'.badReads = [])
    (hpc : th'.pc = .cas ∨ ∃ j, th'.pc = .body j 0)
    (hvals : ∀ r v, th'.vals.lookup r = some v → v = snapAt g th'.readPoint r ++ ownOf th' r)
    (hnone : ∀ r, th'.vals.lookup r = none → ownOf th' r = []) : ThInv g lp th' := by
  refine ⟨hrp, hbad, ?_, fun _ => hvals, fun _ => hnone, ?_⟩
  · intro h; rcases hpc with h' | ⟨j, h'⟩ <;> rw [h'] at h <;> cases h
  · intro i k r x h hk _
    rcases hpc with h' | ⟨j, h'⟩ <;> rw [h'] at h <;> cases h
    omega

theorem nextPc (th : Th) (i : Nat) :
    (if i + 1 < (th.txns.headD []).length then Pc.body (i + 1) 0 else .cas) = .cas ∨
    ∃ j, (if i + 1 < (th.txns.headD []).length then Pc.body (i + 1) 0 else .cas) = .body j 0 := by
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- A read that is the snapshot plus the thread's own changes, then the next operation. -/
theorem Inv.readNext {w : W} (hi : Inv w) {t : Nat} (ht : t < w.ths.length) (hb : (w.th t).inBody)
    {r : Nat} {v : V} (hv : v = snapAt w.ghost (w.th t).readPoint r ++ ownOf (w.th t) r) (i : Nat) :
    Inv ((w.observe t (.read r v)).nextOp t i) := by
  have h0 := hi.ths t
  have hexp : (v == (versionAt (w.ghost.getD r []) (w.th t).readPoint).getD [] ++
      (((w.th t).own.lookup r).getD [])) = true := by
    rw [hv]; simp [snapAt, ownOf]
  simp only [W.observe, W.nextOp, th_setTh_self _ _ _ ht, setTh_setTh, hexp, ite_true]
  apply hi.setTh
  exact ThInv.next h0.rp h0.bad (nextPc _ i) (h0.vals hb) (h0.noVal hb)

/-- An append whose in-transaction value is the snapshot plus the thread's own changes and `x`,
then the next operation. -/
theorem Inv.appendNext {w : W} (hi : Inv w) {t : Nat} (ht : t < w.ths.length) (hb : (w.th t).inBody)
    {r : Nat} {x : Int} (th1 : Th) (c : V)
    (hc : c = snapAt w.ghost (w.th t).readPoint r ++ ownOf (w.th t) r ++ [x])
    (h1 : th1.vals = setv (w.th t).vals r c) (h2 : th1.own = (w.th t).own)
    (h3 : th1.readPoint = (w.th t).readPoint) (h4 : th1.badReads = []) (i : Nat) :
    Inv (((w.setTh t th1).observe t (.append r x)).nextOp t i) := by
  have h0 := hi.ths t
  simp only [W.observe, W.nextOp, th_setTh_self _ _ _ (by simpa using ht), setTh_setTh]
  apply hi.setTh
  refine ThInv.next (by rw [h3]; exact h0.rp) h4 (nextPc _ i) ?_ ?_
  · intro r' v' hl
    simp only [h1, lookup_setv] at hl
    simp only [ownOf, h3, h2, ownOf_addOwn (w.th t)]
    by_cases he : r' = r
    · subst he; simp at hl; subst hl; rw [hc]; simp [ownOf]
    · simp [he] at hl ⊢; exact h0.vals hb r' v' hl
  · intro r' hl
    simp only [h1, lookup_setv] at hl
    simp only [ownOf, h2, ownOf_addOwn (w.th t)]
    by_cases he : r' = r
    · simp [he] at hl
    · rw [if_neg he] at hl; simp only [he, if_false]; exact h0.noVal hb r' hl

/-! ## Reads, lock sections, other updates -/

/-- `doGet` gives its continuation the snapshot plus the thread's own changes. -/
theorem Inv.doGet {w : W} (hi : Inv w) {t r : Nat} (hb : (w.th t).inBody) {k : W → V → W}
    (hk : ∀ v, v = snapAt w.ghost (w.th t).readPoint r ++ ownOf (w.th t) r → Inv (k w v)) :
    ∀ w' ∈ w.doGet t r k, Inv w' := by
  have h0 := hi.ths t
  intro w' hw
  unfold W.doGet at hw
  by_cases hr : w.running t = true
  · cases hl : (w.th t).vals.lookup r with
    | some v =>
      simp [hr, hl] at hw; subst hw; exact hk v (h0.vals hb r v hl)
    | none =>
      by_cases hc : w.canRead r t = true
      · cases hg : versionAt (w.ref r).hist (w.th t).readPoint with
        | some v =>
          simp [hr, hl, hc, hg] at hw; subst hw
          apply hk
          rw [h0.noVal hb r hl, List.append_nil]
          exact hi.get hg
        | none =>
          simp [hr, hl, hc, hg] at hw; subst hw
          apply Inv.retry; exact hi.agree (Agree.setRef _ _ _ (by rfl))
      · simp [hr, hl, hc] at hw
  · simp [hr] at hw; subst hw; exact hi.retry t

theorem Inv.lockSection {w : W} (hi : Inv w) {t r : Nat} {k : W → W}
    (hk : ∀ w0, Agree w w0 → Inv (k w0)) : ∀ w' ∈ w.lockSection t r k, Inv w' := by
  intro w' hw
  unfold W.lockSection at hw
  cases hh : (w.ref r).hist.head? with
  | none => simp [hh] at hw; subst hw; apply Inv.retry; exact hi.agree (Agree.setRef _ _ _ (by rfl))
  | some e =>
    obtain ⟨v0, p⟩ := e
    by_cases hp : (w.th t).readPoint < p
    · simp [hh, hp] at hw; subst hw; apply Inv.retry; exact hi.agree (Agree.setRef _ _ _ (by rfl))
    · cases ho : (w.ref r).tinfo with
      | none =>
        simp [hh, hp, ho] at hw; subst hw
        exact hk _ ((Agree.setRef _ _ _ (by rfl)).trans (Agree.setRef _ _ _ (by rfl)))
      | some o =>
        by_cases hc : (some o != (w.th t).info && w.infoRunning o) = true
        · simp only [hh, hp, ho, hc, if_true, if_false, Option.some.injEq] at hw
          simp only [List.mem_map] at hw
          obtain ⟨⟨w1, b⟩, hm, rfl⟩ := hw
          have hA := Agree.barge w t _ _ hm
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply Inv.retry
            exact (hi.agree hA).agree (Agree.setRef _ _ _ (by rfl))
          · simp only [↓reduceIte]
            exact hk _ ((hA.trans (Agree.setRef _ _ _ (by rfl))).trans (Agree.setRef _ _ _ (by rfl)))
        · simp only [hh, hp, ho, hc, if_false, Bool.false_eq_true] at hw
          simp at hw; subst hw
          exact hk _ ((Agree.setRef _ _ _ (by rfl)).trans (Agree.setRef _ _ _ (by rfl)))

/-- A thread outside its body and not at `begin`. -/
theorem Inv.setThOut {w : W} (hi : Inv w) (t : Nat) (x : Th) (hrp : x.readPoint ≤ w.lastPoint)
    (hbad : x.badReads = []) (hpc : ∀ i k, x.pc ≠ .body i k) (hb : x.pc ≠ .begin) :
    Inv (w.setTh t x) :=
  hi.setTh t x (ThInv.outside hrp hbad hpc hb)

/-- A thread in its body whose read point, reads, values and own appends are unchanged. -/
theorem ThInv.same {g lp} {th th' : Th} (h : ThInv g lp th) (hb : th.inBody)
    (hrp : th'.readPoint = th.readPoint) (hbad : th'.badReads = th.badReads)
    (hvals : th'.vals = th.vals) (hown : th'.own = th.own) (hpc : th'.inBody)
    (hcarry : ∀ i k r x, th'.pc = .body i k → 1 ≤ k → opAt th' i = some (.alter r x) →
      th'.carry = snapAt g th.readPoint r ++ ownOf th r ++ [x]) : ThInv g lp th' := by
  have hown' : ∀ r, ownOf th' r = ownOf th r := fun r => by simp [ownOf, hown]
  refine ⟨hrp ▸ h.rp, hbad ▸ h.bad, ?_, ?_, ?_, ?_⟩
  · intro hp; obtain ⟨i, k, h'⟩ := hpc; rw [h'] at hp; cases hp
  · intro _ r v hl; rw [hvals] at hl; rw [hrp, hown']; exact h.vals hb r v hl
  · intro _ r hl; rw [hvals] at hl; rw [hown']; exact h.noVal hb r hl
  · intro i k r x hp hk ho; rw [hrp, hown']; exact hcarry i k r x hp hk ho

theorem ThInv.mono {g lp lp' th} (h : ThInv g lp th) (hl : lp ≤ lp') : ThInv g lp' th :=
  ⟨Nat.le_trans h.rp hl, h.bad, h.beg, h.vals, h.noVal, h.carry⟩

/-- A thread keeps its invariant when versions newer than its read point are added. -/
theorem ThInv.newer {g g' lp lp' th} (h : ThInv g lp th) (hl : lp ≤ lp')
    (hs : ∀ r, snapAt g' th.readPoint r = snapAt g th.readPoint r) : ThInv g' lp' th := by
  refine ⟨Nat.le_trans h.rp hl, h.bad, h.beg, ?_, h.noVal, ?_⟩
  · intro hb r v hv; rw [hs]; exact h.vals hb r v hv
  · intro i k r x hp hk ho; rw [hs]; exact h.carry i k r x hp hk ho

/-! ## The commit -/

/-- What the commit's writes keep, from `w1` (before them) to `w`: each ref's history is a prefix
of its versions, and each ref's versions are `w1`'s with new ones at `cp` in front. -/
structure Grow (w1 : W) (cp : Nat) (w : W) : Prop where
  rlen : w.refs.length = w1.refs.length
  glen : w.ghost.length = w1.ghost.length
  pre : ∀ r, r < w.refs.length → (w.ref r).hist <+: w.ghost.getD r []
  newer : ∀ r, ∃ pre, w.ghost.getD r [] = pre ++ w1.ghost.getD r [] ∧ ∀ e ∈ pre, e.2 = cp
  lp : w.lastPoint = w1.lastPoint
  ths : w.ths = w1.ths
  sv : w.snapshotViolations = w1.snapshotViolations
  fix : w.fixCommute = w1.fixCommute

theorem ghost_getD_set (g : List (List (V × Nat))) (r r' : Nat) (x : List (V × Nat)) :
    (g.set r x).getD r' [] = if r' = r ∧ r < g.length then x else g.getD r' [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r' = r
  · subst h; by_cases h2 : r' < g.length <;> simp [h2]
  · simp [h, Ne.symm h]

@[simp] theorem ths_setRef (w : W) (r : Nat) (x : Ref) : (w.setRef r x).ths = w.ths := rfl
@[simp] theorem ghost_setRef (w : W) (r : Nat) (x : Ref) : (w.setRef r x).ghost = w.ghost := rfl
@[simp] theorem refs_len_setRef (w : W) (r : Nat) (x : Ref) :
    (w.setRef r x).refs.length = w.refs.length := by simp [W.setRef]
@[simp] theorem ref_withGhost (w : W) (g : List (List (V × Nat))) (r : Nat) :
    ({ w with ghost := g } : W).ref r = w.ref r := rfl

theorem Grow.install {w1 w : W} {cp : Nat} (h : Grow w1 cp w) (hl : w.refs.length = w.ghost.length)
    (rv : Nat × V) : Grow w1 cp (W.install cp w rv) := by
  obtain ⟨r, v⟩ := rv
  have key : ∀ (x : Ref), (r < w.refs.length → x.hist <+: (v, cp) :: w.ghost.getD r []) →
      Grow w1 cp (({ w with ghost := w.ghost.set r ((v, cp) :: w.ghost.getD r []) } : W).setRef r x) := by
    intro x hx
    refine ⟨by simp [h.rlen], by simp [h.glen], ?_, ?_, h.lp, h.ths, h.sv, h.fix⟩
    · intro r' hr'
      simp only [refs_len_setRef] at hr'
      rw [ref_setRef, ghost_setRef, ghost_getD_set]
      by_cases he : r' = r
      · subst he
        rw [if_pos ⟨rfl, hr'⟩, if_pos ⟨rfl, by omega⟩]
        exact hx hr'
      · rw [if_neg (fun h => he h.1), if_neg (fun h => he h.1), ref_withGhost]
        exact h.pre r' hr'
    · intro r'
      rw [ghost_setRef, ghost_getD_set]
      by_cases he : r' = r ∧ r < w.ghost.length
      · obtain ⟨pre, hp, hpc⟩ := h.newer r
        rw [if_pos he, he.1]
        refine ⟨(v, cp) :: pre, by rw [hp]; rfl, ?_⟩
        intro e he'
        simp only [List.mem_cons] at he'
        rcases he' with rfl | he'
        · rfl
        · exact hpc e he'
      · rw [if_neg he]; exact h.newer r'
  simp only [W.install]
  split
  · apply key; intro hr; exact List.cons_prefix_cons.mpr ⟨rfl, h.pre r hr⟩
  · apply key; intro hr
    exact List.cons_prefix_cons.mpr ⟨rfl, (List.dropLast_prefix _).trans (h.pre r hr)⟩

theorem Grow.fold {w1 w : W} {cp : Nat} (h : Grow w1 cp w) (hl : w1.refs.length = w1.ghost.length)
    (l : List (Nat × V)) : Grow w1 cp (l.foldl (W.install cp) w) := by
  induction l generalizing w with
  | nil => exact h
  | cons a as ih =>
    rw [List.foldl_cons]
    exact ih (h.install (by rw [h.rlen, h.glen]; exact hl) a)

/-! ## A step in a transaction's body -/

theorem Inv.stepBody {w : W} (hi : Inv w) {t : Nat} (ht : t < w.ths.length) {i k : Nat}
    (hpc : (w.th t).pc = .body i k) : ∀ w' ∈ w.stepBody t i k, Inv w' := by
  have h0 := hi.ths t
  have hb : (w.th t).inBody := ⟨i, k, hpc⟩
  intro w' hw
  unfold W.stepBody at hw
  cases hop : ((w.th t).txns.headD [])[i]? with
  | none =>
    simp only [hop, List.mem_singleton] at hw; subst hw
    exact hi.setThOut t _ h0.rp h0.bad (by simp) (by simp)
  | some op =>
    have hopAt : opAt (w.th t) i = some op := hop
    cases op with
    | read r =>
      simp only [hop] at hw
      exact hi.doGet hb (fun v hv => hi.readNext ht hb hv i) w' hw
    | alter r x =>
      simp only [hop] at hw
      -- the carry a later step of this alter needs
      have hcar : ∀ (th' : Th) (r' : Nat) (x' : Int), opAt th' i = some (.alter r' x') →
          th'.txns = (w.th t).txns → th'.carry = (w.th t).carry → 1 ≤ k →
          th'.carry = snapAt w.ghost (w.th t).readPoint r' ++ ownOf (w.th t) r' ++ [x'] := by
        intro th' r' x' ho htx hc hk
        simp only [opAt, htx] at ho
        rw [show ((w.th t).txns.headD [])[i]? = some (Op.alter r x) from hop] at ho
        cases ho; rw [hc]; exact h0.carry i k r x hpc hk hop
      cases k with
      | zero =>
        refine hi.doGet hb (fun v hv => ?_) w' hw
        apply hi.setTh
        refine h0.same hb rfl rfl rfl rfl ⟨i, 1, rfl⟩ ?_
        intro i' k' r' x' hp _ ho
        simp only [Pc.body.injEq] at hp; obtain ⟨rfl, -⟩ := hp
        simp only [opAt] at ho
        rw [show ((w.th t).txns.headD [])[i]? = some (Op.alter r x) from hop] at ho
        cases ho; simp [hv]
      | succ k =>
        cases k with
        | zero =>
          cases hr : w.running t with
          | false => simp [hr] at hw; subst hw; exact hi.retry t
          | true =>
          by_cases hs : (w.th t).sets.contains r = true
          · have hs' : r ∈ (w.th t).sets := by simpa using hs
            simp [hr, hs'] at hw; subst hw
            apply hi.appendNext ht hb _ (w.th t).carry (h0.carry i 1 r x hpc (Nat.le_refl 1) hop)
            · rfl
            · rfl
            · rfl
            · exact h0.bad
          · have hs' : r ∉ (w.th t).sets := by simpa using hs
            by_cases he : r ∈ (w.th t).ensures
            · simp [hr, hs', he] at hw; subst hw
              simp only [th_setTh, ths_setRef, ht, and_self, ↓reduceIte]
              apply (hi.agree (Agree.setRef _ _ _ (by rfl))).setTh
              refine h0.same hb rfl rfl rfl rfl ⟨i, 2, rfl⟩ ?_
              intro i' k' r' x' hp hk' ho
              simp only [Pc.body.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
              exact hcar _ r' x' ho rfl rfl (by omega)
            · simp [hr, hs', he] at hw; subst hw
              apply hi.setTh
              refine h0.same hb rfl rfl rfl rfl ⟨i, 2, rfl⟩ ?_
              intro i' k' r' x' hp hk' ho
              simp only [Pc.body.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
              exact hcar _ r' x' ho rfl rfl (by omega)
        | succ k =>
          by_cases hc : w.canWrite r = true
          · simp only [hc, if_true] at hw
            have hA := Agree.setRef w r { w.ref r with writer := some t } rfl
            refine (hi.agree hA).lockSection (fun w0 h0A => ?_) w' hw
            have hA' := hA.trans h0A
            have hw0 : w0.th t = w.th t := hA'.th t
            have ht0 : t < w0.ths.length := by rw [hA'.ths]; exact ht
            have hi0 := hi.agree hA'
            simp only [hw0]
            have hb0 : (w0.th t).inBody := hw0 ▸ hb
            refine hi0.appendNext ht0 hb0 { w.th t with vals := setv (w.th t).vals r (w.th t).carry }
              (w.th t).carry ?_ (by rw [hw0]) (by rw [hw0]) (by rw [hw0]) h0.bad i
            rw [hw0, hA'.ghost]; exact h0.carry i (k + 2) r x hpc (by omega) hop
          · simp [hc] at hw; subst hw; exact hi.retry t
    | commute r x =>
      simp only [hop] at hw
      have hgo : ∀ (v : V) (cs : List (Nat × List Int)),
          v = snapAt w.ghost (w.th t).readPoint r ++ ownOf (w.th t) r →
          Inv (((w.setTh t { w.th t with vals := setv (w.th t).vals r (v ++ [x]), commutes := cs }).observe
            t (.append r x)).nextOp t i) := by
        intro v cs hv
        apply hi.appendNext ht hb _ (v ++ [x]) (by rw [hv])
        · rfl
        · rfl
        · rfl
        · exact h0.bad
      cases hr : w.running t with
      | false => simp [hr] at hw; subst hw; exact hi.retry t
      | true =>
        cases hl : (w.th t).vals.lookup r with
        | some v =>
          simp [hr, hl] at hw; subst hw
          exact hgo v _ (h0.vals hb r v hl)
        | none =>
          by_cases hc : w.canRead r t = true
          · have hf := hi.fix
            cases hg : versionAt (w.ref r).hist (w.th t).readPoint with
            | some v =>
              simp [hr, hl, hc, hf, hg] at hw; subst hw
              apply hgo v _
              rw [h0.noVal hb r hl, List.append_nil]; exact hi.get hg
            | none =>
              simp [hr, hl, hc, hf, hg] at hw; subst hw
              apply Inv.retry; exact hi.agree (Agree.setRef _ _ _ (by rfl))
          · simp [hr, hl, hc] at hw
    | ensure r =>
      simp only [hop] at hw
      have hens : ∀ (th' : Th), th'.txns = (w.th t).txns → th'.readPoint = (w.th t).readPoint →
          th'.badReads = (w.th t).badReads → th'.vals = (w.th t).vals → th'.own = (w.th t).own →
          th'.pc = .body i 1 → ThInv w.ghost w.lastPoint th' := by
        intro th' htx hrp hbad hv hown hp
        refine h0.same hb hrp hbad hv hown ⟨i, 1, hp⟩ ?_
        intro i' k' r' x' hp' _ ho
        rw [hp] at hp'; simp only [Pc.body.injEq] at hp'; obtain ⟨rfl, rfl⟩ := hp'
        simp only [opAt, htx] at ho
        rw [show ((w.th t).txns.headD [])[i]? = some (Op.ensure r) from hop] at ho
        cases ho
      cases k with
      | zero =>
        simp only at hw
        repeat' split at hw
        all_goals (try simp only [List.mem_singleton, List.mem_nil_iff, List.not_mem_nil] at hw)
        all_goals first
          | exact absurd hw id
          | (subst hw; exact hi.retry t)
          | (subst hw; exact hi.setTh _ _ (hens _ rfl rfl rfl rfl rfl rfl))
          | (subst hw; exact (hi.agree (Agree.setRef _ _ _ (by rfl))).setTh _ _ (hens _ rfl rfl rfl rfl rfl rfl))
      | succ k =>
        simp only at hw
        exact hi.doGet hb (fun v hv => hi.readNext ht hb hv i) w' hw

/-! ## The commit's world -/

theorem Inv.withHist {w : W} (hi : Inv w) (h : List Ev) : Inv { w with hist := h } :=
  hi.agree ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem Inv.foldWriter {w : W} (hi : Inv w) (l : List Nat) :
    Inv (l.foldl (fun w r => w.setRef r { w.ref r with writer := none }) w) :=
  hi.agree (Agree.foldWriter l w)

theorem Inv.foldReaders {w : W} (hi : Inv w) (l : List Nat) (t : Nat) :
    Inv (l.foldl (fun w r => w.setRef r { w.ref r with readers := (w.ref r).readers.erase t }) w) :=
  hi.agree (Agree.foldReaders l t w)

theorem Inv.setInfo {w : W} (hi : Inv w) (i : Nat) (x : Info) : Inv (w.setInfo i x) :=
  hi.agree (Agree.setInfo w i x)

/-- The commit's writes at `lastPoint + 1`, and the committing thread's reads (none bad). -/
theorem Inv.commit {w : W} (hi : Inv w) {t : Nat} (hbad : (w.th t).badReads = [])
    (pvs : List (Nat × Nat × Nat)) (f : Nat × V × V → Nat × Nat × V × V) :
    Inv { ((w.th t).vals.foldl (W.install (w.lastPoint + 1))
            { w with lastPoint := w.lastPoint + 1, protectViolations := pvs }) with
          snapshotViolations :=
            ((w.th t).vals.foldl (W.install (w.lastPoint + 1))
              { w with lastPoint := w.lastPoint + 1, protectViolations := pvs }).snapshotViolations ++
            (w.th t).badReads.map f } := by
  have hG := Grow.fold (w1 := { w with lastPoint := w.lastPoint + 1, protectViolations := pvs })
    (cp := w.lastPoint + 1)
    (w := { w with lastPoint := w.lastPoint + 1, protectViolations := pvs })
    ⟨rfl, rfl, hi.pre, fun r => ⟨[], rfl, by simp⟩, rfl, rfl, rfl, rfl⟩ hi.len (w.th t).vals
  have hsnap : ∀ rp, rp ≤ w.lastPoint → ∀ r,
      snapAt ((w.th t).vals.foldl (W.install (w.lastPoint + 1))
        { w with lastPoint := w.lastPoint + 1, protectViolations := pvs }).ghost rp r =
      snapAt w.ghost rp r := by
    intro rp hrp r
    obtain ⟨pre, hp, hpc⟩ := hG.newer r
    unfold snapAt
    rw [hp, versionAt_newer pre _ rp (fun e he => by rw [hpc e he]; omega)]
  generalize (w.th t).vals.foldl (W.install (w.lastPoint + 1))
    { w with lastPoint := w.lastPoint + 1, protectViolations := pvs } = W2 at hG hsnap ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show W2.refs.length = W2.ghost.length
    rw [hG.rlen, hG.glen]; exact hi.len
  · intro r hr; exact hG.pre r hr
  · intro r e he
    show e.2 ≤ W2.lastPoint
    obtain ⟨pre, hp, hpc⟩ := hG.newer r
    have he' : e ∈ pre ++ w.ghost.getD r [] := by rw [← hp]; exact he
    rw [hG.lp]
    rcases List.mem_append.mp he' with he | he
    · rw [hpc e he]; exact Nat.le_refl _
    · exact Nat.le_succ_of_le (hi.pts r e he)
  · intro t'
    have hth : W2.th t' = w.th t' := by simp only [W.th]; rw [hG.ths]
    show ThInv W2.ghost W2.lastPoint (W2.th t')
    rw [hth]
    have h1 := hi.ths t'
    exact h1.newer (by rw [hG.lp]; exact Nat.le_succ _) (hsnap _ h1.rp)
  · show W2.snapshotViolations ++ (w.th t).badReads.map f = []
    rw [hG.sv, hbad]; simp [hi.sv]
  · show W2.fixCommute = true
    rw [hG.fix]; exact hi.fix

/-! ## Every step -/

theorem Inv.step {w : W} (hi : Inv w) (t : Nat) : ∀ w' ∈ w.stepT t, Inv w' := by
  intro w' hw
  by_cases ht : t < w.ths.length
  case neg =>
    have hth : w.th t = { txns := [] } := by
      simp [W.th, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.ths.length ≤ t)]
    simp only [W.stepT, hth] at hw
    simp at hw; subst hw; rw [setTh_oob _ _ _ ht]; exact hi
  have h0 := hi.ths t
  unfold W.stepT at hw
  cases hpc : (w.th t).pc with
  | done => simp [hpc] at hw
  | stuck => simp [hpc] at hw
  | body i k =>
    simp only [hpc] at hw
    exact hi.stepBody ht hpc w' hw
  | begin =>
    simp only [hpc] at hw
    cases htx : (w.th t).txns with
    | nil =>
      simp [htx] at hw; subst hw
      exact hi.setThOut t _ h0.rp h0.bad (by simp) (by simp)
    | cons tx rest =>
      simp [htx] at hw; subst hw
      obtain ⟨hv, hown⟩ := h0.beg hpc
      apply Inv.setTh
      · exact ⟨hi.len, hi.pre, fun r e he => Nat.le_succ_of_le (hi.pts r e he),
          fun t' => (hi.ths t').mono (Nat.le_succ _), hi.sv, hi.fix⟩
      · refine ⟨Nat.le_refl _, h0.bad, ?_, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro _ r v hl; simp [hv] at hl
        · intro _ r _; simp [ownOf, hown]
        · intro i k r x hp hk _; simp only [Pc.body.injEq] at hp; omega
  | cas =>
    simp only [hpc] at hw
    repeat' split at hw
    all_goals (try simp only [List.mem_singleton, List.mem_nil_iff] at hw)
    all_goals first
      | exact absurd hw id
      | (subst hw; exact hi.retry t)
      | (subst hw; exact (hi.agree (Agree.setInfo _ _ _)).setThOut t _ h0.rp h0.bad (by simp) (by simp))
  | setLock rs =>
    simp only [hpc] at hw
    cases rs with
    | nil =>
      simp at hw; subst hw; exact hi.setThOut t _ h0.rp h0.bad (by simp) (by simp)
    | cons r rs =>
      simp only at hw
      split at hw
      · simp at hw; subst hw
        exact (hi.agree (Agree.setRef _ _ _ (by rfl))).setThOut t _ h0.rp h0.bad (by simp) (by simp)
      · simp at hw; subst hw; exact hi.retry t
  | commuteLock rs k =>
    simp only [hpc] at hw
    cases rs with
    | nil => simp at hw; subst hw; exact hi.setThOut t _ h0.rp h0.bad (by simp) (by simp)
    | cons r rs =>
      cases k with
      | zero =>
        simp only at hw
        split at hw
        · simp at hw; subst hw
          simp only [th_setTh, ths_setRef, ht, and_self, ↓reduceIte, setTh_setTh]
          exact (hi.agree (Agree.setRef _ _ _ (by rfl))).setThOut t _ h0.rp h0.bad (by simp) (by simp)
        · simp at hw; subst hw
          exact hi.setThOut t _ h0.rp h0.bad (by simp) (by simp)
      | succ k =>
        simp only at hw
        split at hw
        · simp at hw; subst hw; exact hi.retry t
        · have hW2 := (hi.agree (Agree.setRef w r { w.ref r with writer := some t } rfl)).setThOut t
            { w.th t with locked := (w.th t).locked ++ [r], pc := .commuteLock (r :: rs) (k + 1) }
            h0.rp h0.bad (by simp) (by simp)
          simp only [th_setTh, ths_setRef, ht, and_self, ↓reduceIte] at hw
          split at hw
          · simp at hw; subst hw; exact hW2.retry t
          · split at hw
            · split at hw
              · simp only [List.mem_map] at hw
                obtain ⟨⟨w1, b⟩, hm, rfl⟩ := hw
                have hA := Agree.barge _ t _ _ hm
                have hi1 := hW2.agree hA
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact hi1.retry t
                · simp only [↓reduceIte]
                  rw [hA.th t]
                  simp only [th_setTh, ths_setRef, ht, and_self, ↓reduceIte]
                  apply hi1.setThOut t
                  all_goals first | (rw [hA.lp]; exact h0.rp) | exact h0.bad | simp [hpc]
              · simp at hw; subst hw
                apply (hi.agree (Agree.setRef w r { w.ref r with writer := some t } rfl)).setThOut t
                all_goals first | exact h0.rp | exact h0.bad | simp [hpc]
            · simp at hw; subst hw
              apply (hi.agree (Agree.setRef w r { w.ref r with writer := some t } rfl)).setThOut t
              all_goals first | exact h0.rp | exact h0.bad | simp [hpc]
  | write =>
    simp only [hpc] at hw
    simp only [List.mem_singleton] at hw; subst hw
    apply Inv.setTh
    · apply Inv.withHist
      apply Inv.foldReaders
      apply Inv.foldWriter
      split
      · apply Inv.setInfo; exact hi.commit h0.bad _ _
      · exact hi.commit h0.bad _ _
    · refine ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · rintro ⟨i, k, h⟩; split at h <;> simp at h
      · rintro ⟨i, k, h⟩; split at h <;> simp at h
      · intro i k r x h; split at h <;> simp at h

/-! ## Every run -/

/-- `w'` is reachable from `w` by steps of any threads. -/
inductive Reach : W → W → Prop
  | refl (w : W) : Reach w w
  | step {w w₁ w₂ : W} (t : Nat) : Reach w w₁ → w₂ ∈ w₁.stepT t → Reach w w₂

theorem Reach.trans {a b c : W} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  induction h2 with
  | refl => exact h1
  | step t _ hm ih => exact Reach.step t ih hm

theorem Inv.start (nr : Nat) (progs : List (List (List Op))) (ma : Nat) :
    Inv (W.start nr progs ma (fixCommute := true)) := by
  refine ⟨by simp [W.start], ?_, ?_, ?_, rfl, rfl⟩
  · intro r hr
    simp only [W.start, List.length_replicate] at hr
    simp [W.start, W.ref, List.getD_eq_getElem?_getD, List.getElem?_replicate, hr, Ref.fresh]
  · intro r e he
    simp only [W.start, List.getD_eq_getElem?_getD, List.getElem?_replicate] at he
    split at he <;> simp at he
    simp [he, W.start]
  · intro t
    simp only [W.th, W.start, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : progs[t]? <;>
      exact ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl⟩, fun ⟨_, _, h⟩ => by simp at h,
        fun ⟨_, _, h⟩ => by simp at h, fun _ _ _ _ h => by simp at h⟩

theorem Inv.reach {w w' : W} (hi : Inv w) (h : Reach w w') : Inv w' := by
  induction h with
  | refl => exact hi
  | step t _ hm ih => exact ih.step t _ hm

/-- **Snapshot reads.** With `doCommute`'s in-transaction value taken from the read point
(`fixCommute`), in every run of every program (any number of threads, transactions, operations
and refs, any interleaving, any lock waits given up or barges done), no committed transaction
read anything but its snapshot plus its own changes: clojure.org/reference/refs, "All reads of
Refs will see a consistent snapshot of the 'Ref world' as of the starting point of the
transaction (its 'read point'). The transaction will see any changes it has made." -/
theorem snapshot_reads (nr : Nat) (progs : List (List (List Op))) (ma : Nat) (w : W)
    (h : Reach (W.start nr progs ma (fixCommute := true)) w) : w.snapshotViolations = [] :=
  ((Inv.start nr progs ma).reach h).sv

/-- `W.runSched` takes, at each step, the first outcome of a step the thread can take. -/
theorem reach_runSched (w : W) (sched : List Nat) : Reach w (w.runSched sched) := by
  induction sched generalizing w with
  | nil => exact Reach.refl w
  | cons t ts ih =>
    simp only [W.runSched]
    split
    · next w' rest hs =>
      exact (Reach.step t (Reach.refl w) (by rw [hs]; simp)).trans (ih w')
    · exact Reach.refl w

/-- **On Clojure 1.12.3's `doCommute`, it fails** (S1): `commute_read_not_snapshot`'s run is one
of its runs, and a transaction there read `[1 2]` where its snapshot plus its own change is
`[2]`. -/
theorem snapshot_reads_fails :
    ¬ ∀ (nr : Nat) (progs : List (List (List Op))) (ma : Nat) (w : W),
      Reach (W.start nr progs ma (fixCommute := false)) w → w.snapshotViolations = [] := by
  intro h
  have hr := reach_runSched (W.start 2 [[[.alter 0 1]], [[.commute 0 2, .read 0]]])
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
  have := h 2 _ 2 _ hr
  rw [commute_read_not_snapshot.2.1] at this
  simp at this

end Stm
