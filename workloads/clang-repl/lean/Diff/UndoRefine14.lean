import Diff.UndoRefine13

/-!
# The last node's `next` and `lastOr` agreement

Two small facts used by the general snoc induction:
* a nonempty spine's last node points at the sentinel;
* `lastOr prev (m :: ms) = lastOr m ms`, so the result of consing a head onto the recursive
  prefix has the expected last node.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem NodesRep.lastNext (w : World) (L prev last : Val) (nodes tus : List Val)
    (h : NodesRep w L prev last nodes tus) (hne : nodes ≠ []) :
    loadOpt w (vAdd last 0) .ptr = some L := by
  induction nodes generalizing prev last tus with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    cases tus with
    | nil => cases h
    | cons t ts =>
      rcases h with ⟨_hnext, _hprev, _htu, htail⟩
      cases ns with
      | nil =>
        cases ts with
        | nil =>
          rcases htail with ⟨hlast, hnextL, _hback⟩
          subst hlast
          simpa [vAdd] using hnextL
        | cons t' ts' => cases htail
      | cons m ms =>
        exact ih n last ts htail (by simp)

/-- The last element of a nonempty list, with a default for the empty case. -/
def lastOr (d : Val) : List Val → Val
  | [] => d
  | [x] => x
  | _ :: xs => lastOr d xs

theorem lastOr_cons_nonempty (d : Val) (x : Val) (xs : List Val) (h : xs ≠ []) :
    lastOr d (x :: xs) = lastOr d xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons y ys => rfl

theorem lastOr_default_irrel (d e : Val) (xs : List Val) (h : xs ≠ []) :
    lastOr d xs = lastOr e xs := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [lastOr_cons_nonempty d x (y :: ys) (by simp),
        lastOr_cons_nonempty e x (y :: ys) (by simp)]
      exact ih (by simp)

theorem lastOr_cons_cons (d e : Val) (x : Val) (xs : List Val) :
    lastOr d (x :: xs) = lastOr e (x :: xs) := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    rw [lastOr_cons_nonempty d x (y :: ys) (by simp),
      lastOr_cons_nonempty e x (y :: ys) (by simp)]
    exact lastOr_default_irrel d e (y :: ys) (by simp)

end Diff
