import Diff.UndoRefine21

namespace Diff
open Cpp Gen

set_option maxHeartbeats 32000000

theorem eval_free_ptr (w : World) (b : Nat) (bl : Block)
    (hb0 : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true) :
    Eval (free (.ptr b 0)) w =
      (.ok (), { w with mem := w.mem.set! b { bl with live := false } }) := by
  simp [free, hb0, eval_bind, eval_get, hbl, hlive, eval_set]

theorem loadOpt_free_other (w : World) (b b' : Nat) (off : Int)
    (bl : Block) (hb0 : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hne : b' ≠ b) :
    loadOpt (Eval (free (.ptr b 0)) w).2 (.ptr b' off) .ptr =
      loadOpt w (.ptr b' off) .ptr := by
  rw [eval_free_ptr w b bl hb0 hbl hlive]
  apply loadOpt_ptr_congr
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  rw [if_neg (by omega : ¬ b = b')]

/-- A load over a nonempty spine at `vAdd p n` forces `p` to be a pointer. -/
theorem ptr_shape_of_vAdd_load (w : World) (p : Val) (n : Int) (v : Val)
    (h : loadOpt w (vAdd p n) .ptr = some v) : ∃ b o, p = .ptr b o := by
  cases p with
  | ptr b o => exact ⟨b, o, rfl⟩
  | int x => simp [vAdd, loadOpt] at h
  | flt f => simp [vAdd, loadOpt] at h
  | fn name => simp [vAdd, loadOpt] at h
  | vt cls => simp [vAdd, loadOpt] at h
  | undef => simp [vAdd, loadOpt] at h
  | unit => simp [vAdd, loadOpt] at h

theorem NodesRep_free_other (w : World) (b : Nat) (bl : Block)
    (hb0 : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    {L prev last : Val} {nodes tus : List Val}
    (h : NodesRep w L prev last nodes tus)
    (hother : ∀ p, (p = L ∨ p = prev ∨ p ∈ nodes) →
      ∀ bp op, p = .ptr bp (op : Int) → bp ≠ b) :
    NodesRep (Eval (free (.ptr b 0)) w).2 L prev last nodes tus := by
  revert prev last tus hother
  induction nodes with
  | nil =>
    intro prev last tus h hother
    cases tus with
    | nil =>
      rcases h with ⟨hlast, hnext, hback⟩
      refine ⟨hlast, ?_, ?_⟩
      · obtain ⟨bP, oP, hp⟩ := ptr_shape_of_vAdd_load w prev 0 L hnext
        have hne := hother prev (Or.inr (Or.inl rfl)) bP oP hp
        have hq : vAdd prev 0 = .ptr bP (oP : Int) := by simp [vAdd, hp]
        rw [hq]
        exact (loadOpt_free_other w b bP oP bl hb0 hbl hlive hne).trans (by simpa [hq] using hnext)
      · obtain ⟨bL, oL, hL⟩ := ptr_shape_of_vAdd_load w L 8 last hback
        have hne := hother L (Or.inl rfl) bL oL hL
        have hq : vAdd L 8 = .ptr bL (oL + 8 : Int) := by simp [vAdd, hL]
        rw [hq]
        exact (loadOpt_free_other w b bL (oL + 8) bl hb0 hbl hlive hne).trans (by simpa [hq] using hback)
    | cons t ts => cases h
  | cons n ns ih =>
    intro prev last tus h hother
    cases tus with
    | nil => cases h
    | cons t ts =>
      rcases h with ⟨hnext, hnprev, hntu, htail⟩
      have hotherTail : ∀ p, (p = L ∨ p = n ∨ p ∈ ns) →
          ∀ bp op, p = .ptr bp (op : Int) → bp ≠ b := by
        intro p hp bp op hshape
        apply hother p _ bp op hshape
        rcases hp with hp | hp | hp
        · exact Or.inl hp
        · exact Or.inr (Or.inr (by rw [hp]; simp))
        · exact Or.inr (Or.inr (List.mem_cons_of_mem n hp))
      refine ⟨?_, ?_, ?_, ih htail hotherTail⟩
      · obtain ⟨bP, oP, hp⟩ := ptr_shape_of_vAdd_load w prev 0 n hnext
        have hne := hother prev (Or.inr (Or.inl rfl)) bP oP hp
        have hq : vAdd prev 0 = .ptr bP (oP : Int) := by simp [vAdd, hp]
        rw [hq]
        exact (loadOpt_free_other w b bP oP bl hb0 hbl hlive hne).trans (by simpa [hq] using hnext)
      · obtain ⟨bN, oN, hn⟩ := ptr_shape_of_vAdd_load w n 8 prev hnprev
        have hne := hother n (Or.inr (Or.inr (by simp))) bN oN hn
        have hq : vAdd n 8 = .ptr bN (oN + 8 : Int) := by simp [vAdd, hn]
        rw [hq]
        exact (loadOpt_free_other w b bN (oN + 8) bl hb0 hbl hlive hne).trans (by simpa [hq] using hnprev)
      · obtain ⟨bN, oN, hn⟩ := ptr_shape_of_vAdd_load w n 16 (normPtr t) hntu
        have hne := hother n (Or.inr (Or.inr (by simp))) bN oN hn
        have hq : vAdd n 16 = .ptr bN (oN + 16 : Int) := by simp [vAdd, hn]
        rw [hq]
        exact (loadOpt_free_other w b bN (oN + 16) bl hb0 hbl hlive hne).trans (by simpa [hq] using hntu)

end Diff
