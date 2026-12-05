import Diff.UndoRefine18

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem loadOpt_ptr_mem_congr (w w' : World) (hmem : w'.mem = w.mem) (p : Val) :
    loadOpt w' p .ptr = loadOpt w p .ptr := by
  cases p with
  | ptr b off => simp only [loadOpt]; rw [hmem]
  | int v => simp [loadOpt]
  | flt f => simp [loadOpt]
  | fn name => simp [loadOpt]
  | vt cls => simp [loadOpt]
  | undef => simp [loadOpt]
  | unit => simp [loadOpt]

theorem PtrLiveAt_mem_congr (w w' : World) (b off n : Nat) (h : PtrLiveAt w b off n)
    (hmem : w'.mem = w.mem) : PtrLiveAt w' b off n := by
  rcases h with ⟨bl, hb, hbl, hlive, hbound⟩
  exact ⟨bl, hb, by rw [hmem]; exact hbl, hlive, hbound⟩

theorem NodesRep_mem_congr (w w' : World) (L prev last : Val) (nodes tus : List Val)
    (h : NodesRep w L prev last nodes tus) (hmem : w'.mem = w.mem) :
    NodesRep w' L prev last nodes tus := by
  induction nodes generalizing prev last tus with
  | nil =>
    cases tus with
    | nil =>
      rcases h with ⟨hlast, hnext, hback⟩
      exact ⟨hlast, by rw [loadOpt_ptr_mem_congr w w' hmem]; exact hnext,
        by rw [loadOpt_ptr_mem_congr w w' hmem]; exact hback⟩
    | cons t ts => cases h
  | cons n ns ih =>
    cases tus with
    | nil => cases h
    | cons t ts =>
      rcases h with ⟨hnext, hnprev, htu, htail⟩
      exact ⟨by rw [loadOpt_ptr_mem_congr w w' hmem]; exact hnext,
        by rw [loadOpt_ptr_mem_congr w w' hmem]; exact hnprev,
        by rw [loadOpt_ptr_mem_congr w w' hmem]; exact htu,
        ih n last ts htail⟩

end Diff
