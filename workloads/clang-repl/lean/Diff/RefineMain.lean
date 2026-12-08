import Diff.RefineCompare

/-!
# The start, and the refinement theorem
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Diff.Sim

open Cpp Gen Diff

attribute [local irreducible] Gen.Fn.ofName

/-! ## The world before the first `Value` (checked by the kernel) -/

/-- Equality of values, as a `Bool` that is `true` only for equal ones (floats: never). -/
def valEqB : Val → Val → Bool
  | .int a, .int b => a == b
  | .ptr b o, .ptr c r => b == c && o == r
  | .fn f, .fn g => f == g
  | .vt a, .vt b => a == b
  | .undef, .undef => true
  | .unit, .unit => true
  | _, _ => false

theorem valEqB_eq (a b : Val) (h : valEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [valEqB]

def cellEqB : Cell → Cell → Bool
  | .byte x, .byte y => x == y
  | .frag v i n, .frag u j k => valEqB v u && i == j && n == k
  | .undef, .undef => true
  | _, _ => false

theorem cellEqB_eq (a b : Cell) (h : cellEqB a b = true) : a = b := by
  cases a with
  | byte x => cases b <;> simp_all [cellEqB]
  | frag v i n =>
    cases b with
    | frag u j k =>
      simp only [cellEqB, Bool.and_eq_true, beq_iff_eq] at h
      rw [valEqB_eq _ _ h.1.1, h.1.2, h.2]
    | _ => simp [cellEqB] at h
  | undef => cases b <;> simp_all [cellEqB]

def listEqB {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listEqB f as bs
  | _, _ => false

theorem listEqB_eq {α : Type} (f : α → α → Bool) (hf : ∀ a b, f a b = true → a = b) (l1 l2 : List α)
    (h : listEqB f l1 l2 = true) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all [listEqB]
  | cons a as ih =>
    cases l2 with
    | nil => simp [listEqB] at h
    | cons b bs =>
      simp only [listEqB, Bool.and_eq_true] at h
      rw [hf a b h.1, ih bs h.2]

def globEqB (a b : String × Val) : Bool := a.1 == b.1 && valEqB a.2 b.2

theorem globEqB_eq (a b : String × Val) (h : globEqB a b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [globEqB, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, valEqB_eq _ _ h.2]

/-- The world after the prelude. -/
def W0 : World := (exec prelude ({} : World)).2

theorem prelude_ok : exec prelude ({} : World) = (.ok (), W0) := by
  have h : (exec prelude ({} : World)).1 = .ok () := by
    have : (match (exec prelude ({} : World)).1 with | .ok _ => true | .error _ => false) = true := by decide +kernel
    revert this
    cases (exec prelude ({} : World)).1 <;> simp
  rw [← h]
  show exec prelude ({} : World) = ((exec prelude ({} : World)).1, (exec prelude ({} : World)).2)
  cases exec prelude ({} : World); rfl

theorem W0_size : W0.mem.size = 8 := by decide +kernel
theorem W0_glob : W0.globals = G0 :=
  listEqB_eq globEqB globEqB_eq _ _ (by decide +kernel)
theorem W0_events : W0.events = #[] := by
  have : W0.events.size = 0 := by decide +kernel
  exact Array.eq_empty_of_size_eq_zero this
theorem W0_b3l : (blk W0.mem 3).live = true := by decide +kernel
theorem W0_b3z : (blk W0.mem 3).cells.size = 8 := by decide +kernel
theorem W0_b3c : cellsAt (blk W0.mem 3).cells 0 8 = canaryCells :=
  listEqB_eq cellEqB cellEqB_eq _ _ (by decide +kernel)


/-! ## The slots -/

theorem exec_slots (nm : Nat → String) (n a : Nat) (acc : Array Val) (W : World) :
    ∃ W', exec (forIn (List.range' a n) acc fun k s => do
        let p ← alloc valueSize (nm k)
        pure (ForInStep.yield (s.push p))) W =
      (.ok (acc ++ ((List.range n).map fun j => Val.ptr (W.mem.size + j) 0).toArray), W') ∧
      W'.mem.size = W.mem.size + n ∧ (∀ b < W.mem.size, blk W'.mem b = blk W.mem b) ∧
      (∀ j < n, (blk W'.mem (W.mem.size + j)).live = true ∧ (blk W'.mem (W.mem.size + j)).cells = Array.replicate 48 .undef) ∧
      W'.globals = W.globals ∧ W'.events = W.events := by
  induction n generalizing a acc W with
  | zero => exact ⟨W, by simp [List.forIn_nil], rfl, fun _ _ => rfl, fun _ h => absurd h (by omega), rfl, rfl⟩
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons]
    simp only [exec_bind', exec_alloc, kBind_ok, exec_pure]
    obtain ⟨W', hE, hsz, hfr, hnew, hg, he⟩ := ih (a + 1) (acc.push (.ptr W.mem.size 0))
      { W with mem := W.mem.push { cells := Array.replicate valueSize .undef, what := nm a } }
    refine ⟨W', ?_, ?_, ?_, ?_, hg, he⟩
    · rw [hE]
      congr 2
      simp only [Array.size_push, List.range_succ_eq_map, List.map_cons, List.map_map]
      apply Array.ext'
      simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [hsz]; simp; omega
    · intro b hb; rw [hfr b (by simp; omega)]; exact blk_push_lt _ _ _ hb
    · intro j hj
      rcases j with _ | j
      · rw [Nat.add_zero, hfr _ (by simp)]; simp [blk_push_eq, valueSize]
      · have := hnew j (by omega)
        simp only [Array.size_push] at this
        rw [show W.mem.size + (j + 1) = W.mem.size + 1 + j by omega]; exact this

/-- An object's block before construction: all undefined. -/
def VC.undef : VC :=
  ⟨List.replicate 8 .undef, List.replicate 8 .undef, List.replicate 16 .undef, List.replicate 4 .undef, [.undef],
    List.replicate 11 .undef⟩

theorem vc_undef_arr : Array.replicate 48 Cell.undef = VC.undef.arr := nrfl rfl

theorem start_R (E n : Nat) : ∃ c w, exec (start n) ({} : World) = (.ok c, w) ∧
    R E 8 c (ClangRepl.Value.empty n) w := by
  unfold start
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', exec_bind', prelude_ok, kBind_ok]
  have hsize : [:n].size = n := by simp [Std.Legacy.Range.size]
  rw [hsize]
  obtain ⟨W', hE, hsz, hfr, hnew, hg, he⟩ := exec_slots (fun k => toString "slot " ++ toString k) n 0 #[] W0
  rw [hE]
  simp only [kBind_ok, exec_pure]
  refine ⟨_, _, rfl, ?_⟩
  have h8 := W0_size
  have h3 : blk W'.mem 3 = blk W0.mem 3 := hfr 3 (by omega)
  have hlen : (ClangRepl.Value.empty n).slots.length = n := by simp [ClangRepl.Value.empty]
  constructor
  · rw [hg]; exact W0_glob
  · omega
  · rw [h3]; exact W0_b3l
  · rw [h3, W0_b3z]; exact Nat.le_refl 8
  · rw [h3]; exact W0_b3c
  · omega
  · simp [hlen]
  · simp [hlen]
  · intro i hi; rw [hlen] at hi; simp [getElem!_def, hi, h8]
  · rw [hlen]; omega
  · intro i hi
    rw [hlen] at hi
    obtain ⟨hl, hc⟩ := hnew i hi
    rw [h8] at hl hc
    refine ⟨hl, VC.undef, by rw [hc, vc_undef_arr], by simp [VC.ok_eq, VC.undef], ?_⟩
    simp [ClangRepl.Value.slot, ClangRepl.Value.empty, getElem!_def, hi]
  · simp [ClangRepl.Value.empty]
  · intro k hk; simp [ClangRepl.Value.empty] at hk
  · intro k1 k2 _ hk; simp [ClangRepl.Value.empty] at hk
  · intro k hk; simp [ClangRepl.Value.empty] at hk
  · rw [he, W0_events]; simp [ClangRepl.Value.empty]
  · intro d k off h; simp [ClangRepl.Value.empty] at h

/-! ## Each operation, and the induction -/

theorem step_slots_length (m : HM) (o : ClangRepl.Value.Op) :
    (ClangRepl.Value.step m o).slots.length = m.slots.length := by
  cases o <;> simp only [ClangRepl.Value.step] <;> (repeat' split) <;>
    simp [ClangRepl.Value.setSlot, ClangRepl.Value.release_slots, ClangRepl.Value.retain_slots]

/-- What an operation needs to be one a C++ program can do: sizes in range for `create`, bytes
inside the payload for `construct`, and no self copy-assignment (`v = v`, a use after free when
`v` is the sole owner; `self_copy_assign_uaf`). -/
def OpOK (E : Nat) (m : HM) : ClangRepl.Value.Op → Prop
  | .create _ alloc dtor size n => CreateOK E alloc dtor size n
  | .construct i bytes => ConstructOK m i bytes
  | .copyAssign i j => i ≠ j
  | _ => True

/-- Every operation of the sequence is one a C++ program can do, in the state it runs in. -/
def WF (E : Nat) : HM → List ClangRepl.Value.Op → Prop
  | _, [] => True
  | m, o :: os => OpOK E m o ∧ WF E (ClangRepl.Value.step m o) os

theorem op_step (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (hI : ClangRepl.Value.Inv m)
    (hsl : m.slots.length < 2 ^ 31) (hF : E + 8 ≤ F) (o : ClangRepl.Value.Op) (hok : OpOK E m o) :
    ∃ c' w', exec (op F c o) w = (.ok c', w') ∧ R E base c' (ClangRepl.Value.step m o) w' := by
  cases o with
  | create i alloc dtor size n => exact op_create E base F c m w hR hF i alloc dtor size n hok
  | construct i bytes => exact op_construct E base F c m w hR hI hF i bytes hok
  | copyCtor i j => exact op_copyCtor E base F c m w hR hI hsl hF i j
  | moveCtor i j => exact op_moveCtor E base F c m w hR hF i j
  | copyAssign i j => exact op_copyAssign E base F c m w hR hI hsl hF i j hok
  | moveAssign i j => exact op_moveAssign E base F c m w hR hI hsl hF i j
  | clear i =>
    obtain ⟨w', h, h'⟩ := op_clear E base F c m w hR hI hsl hF i
    exact ⟨c, w', h, h'⟩
  | destroy i => exact op_destroy E base F c m w hR hI hsl hF i

theorem handUAF_false (m : HM) (hI : ClangRepl.Value.Inv m) : handUAF m = false := by
  unfold handUAF
  rw [List.any_eq_false]
  intro e he; simp [hI.noUAF e he]

theorem diffFrom_none (E base F : Nat) (hF : E + 8 ≤ F) (ops : List ClangRepl.Value.Op) :
    ∀ (c : CSide) (m : HM) (w : World) (k : Nat), R E base c m w → ClangRepl.Value.Inv m →
      m.slots.length < 2 ^ 31 → WF E m ops → diffFrom F c m w k ops = none := by
  induction ops with
  | nil => intro c m w k _ _ _ _; rfl
  | cons o os ih =>
    intro c m w k hR hI hsl hwf
    obtain ⟨hok, hwf'⟩ := hwf
    have hop : ∀ i, o ≠ .copyAssign i i := by
      intro i h; subst h; exact hok rfl
    have hI' := ClangRepl.Value.inv_step m hI o hop
    obtain ⟨c', w', hE, hR'⟩ := op_step E base F c m w hR hI hsl hF o hok
    have hsl' : (ClangRepl.Value.step m o).slots.length < 2 ^ 31 := by rw [step_slots_length]; exact hsl
    obtain ⟨n, rfl⟩ : ∃ n, F = n + 1 := ⟨F - 1, by omega⟩
    have hC := compare_ok E base n c' _ w' hR' hI' hsl'
    simp only [diffFrom, hE, handUAF_false _ hI', Bool.false_and, Bool.false_eq_true, ite_false, hC]
    exact ih c' _ w' (k + 1) hR' hI' hsl' hwf'

/-- **The generated Value.cpp refines the hand replica.** For every sequence of operations a C++
program can do (`WF`: no self copy-assignment, sizes in range, constructed bytes inside the
payload), on any number of slots, with any fuel `F` that covers the destructor loops (`E`, the most
elements a storage with a destructor has, plus 8): the C++ code, translated, agrees with the hand
replica after every operation — each slot's `IsManuallyAlloc` and storage, each storage's
`RefCnt` and whether it is freed, every destructor call with its offset — and never faults. So
`ClangRepl.Value.refcount_sound` is a theorem about the C++. -/
theorem refines (E F n : Nat) (hF : E + 8 ≤ F) (hn : n < 2 ^ 31) (ops : List ClangRepl.Value.Op)
    (hops : WF E (ClangRepl.Value.empty n) ops) : diffF F n ops = none := by
  obtain ⟨c, w, hE, hR⟩ := start_R E n
  unfold diffF
  rw [hE]
  exact diffFrom_none E 8 F hF ops c _ w 1 hR (ClangRepl.Value.inv_empty n) (by simp [ClangRepl.Value.empty, hn]) hops

end Diff.Sim

#print axioms Diff.Sim.refines
