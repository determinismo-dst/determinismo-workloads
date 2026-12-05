import Diff.UndoRefine6

/-!
# The integer size store and the full `buildList` spine

`buildList` writes the sentinel links, runs `buildNodes`, then writes the size at `+16`. The
integer store needs its own frame: it writes bytes, not pointer fragments, but it is at `lst+16`
and therefore disjoint from `next`/`prev` and from every node field. This file proves that frame
and composes it with `buildNodes_spine`, giving `NodesRep` for the full `buildList` run.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

/-- `store` with an integer type writes `bytesOf s n`. -/
theorem eval_store_int (w : World) (b off : Nat) (bl : Block) (s : Nat) (sg : Bool) (n : Int)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + s ≤ bl.cells.size) :
    Eval (Cpp.store (.ptr b (off : Int)) (.int s sg) (.int n)) w =
      (.ok (), { w with mem := w.mem.set! b (show Block from
        { bl with cells := Cpp.setCellsGo bl.cells off (Cpp.bytesOf s n) }) }) := by
  simp only [Cpp.store, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w b (off : Int) bl s "store" hb hbl hlive hoff (by simpa using hbound)]
  simp [eval_setCells, Val.toInt, hbl, Array.set!_eq_setIfInBounds]

/-- An integer store preserves every live pointer: it changes cells only. -/
theorem store_int_ptrLiveAt (w : World) (b0 off0 : Nat) (bl0 : Block) (s : Nat) (sg : Bool)
    (n : Int) (hb0 : b0 ≠ 0) (hbl0 : w.mem[b0]? = some bl0) (hlive0 : bl0.live = true)
    (hoff0 : 0 ≤ (off0 : Int)) (hbound0 : off0 + s ≤ bl0.cells.size)
    (b off m : Nat) (h : PtrLiveAt w b off m) :
    PtrLiveAt (Eval (Cpp.store (.ptr b0 (off0 : Int)) (.int s sg) (.int n)) w).2 b off m := by
  rw [eval_store_int w b0 off0 bl0 s sg n hb0 hbl0 hlive0 hoff0 hbound0]
  exact PtrLiveAt_setCells w b0 off0 bl0 (Cpp.bytesOf s n) b off m hbl0 h

theorem loadOpt_store_int_other (w : World) (b off : Nat) (bl : Block) (s : Nat) (sg : Bool)
    (n : Int) (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + s ≤ bl.cells.size)
    (b' : Nat) (off' : Int) (t : Ty) (hne : b' ≠ b) :
    loadOpt (Eval (Cpp.store (.ptr b (off : Int)) (.int s sg) (.int n)) w).2
        (.ptr b' off') t = loadOpt w (.ptr b' off') t := by
  rw [eval_store_int w b off bl s sg n hb hbl hlive hoff hbound]
  apply loadOpt_ptr_congr
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [show b ≠ b' by omega]

theorem loadOpt_store_int_frame_same (w : World) (b off : Nat) (bl : Block) (s : Nat) (sg : Bool)
    (n : Int) (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + s ≤ bl.cells.size)
    (qoff : Nat) (t : Ty) (hqbound : qoff + t.size ≤ bl.cells.size)
    (hdisj : qoff + t.size ≤ off ∨ off + s ≤ qoff) :
    loadOpt (Eval (Cpp.store (.ptr b (off : Int)) (.int s sg) (.int n)) w).2
        (.ptr b (qoff : Int)) t = loadOpt w (.ptr b (qoff : Int)) t := by
  rw [eval_store_int w b off bl s sg n hb hbl hlive hoff hbound]
  have hlt : b < w.mem.size := by
    rcases Array.getElem?_eq_some_iff.mp hbl with ⟨h, _⟩; exact h
  change loadOpt
    { w with mem := w.mem.set! b ({ bl with cells := Cpp.setCellsGo bl.cells off (Cpp.bytesOf s n) } : Block) }
    (.ptr b (qoff : Int)) t = loadOpt w (.ptr b (qoff : Int)) t
  refine loadOpt_extract_congr w
    { w with mem := w.mem.set! b ({ bl with cells := Cpp.setCellsGo bl.cells off (Cpp.bytesOf s n) } : Block) }
    b qoff bl ({ bl with cells := Cpp.setCellsGo bl.cells off (Cpp.bytesOf s n) } : Block) t
    hb hbl ?_ hlive ?_ hqbound ?_ ?_
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp [hlt]
  · simp [hlive]
  · simpa [setCellsGo_size] using hqbound
  · simpa [Cpp.bytesOf] using setCellsGo_extract_frame bl.cells off (Cpp.bytesOf s n) qoff t.size
      (by simpa [Cpp.bytesOf] using hdisj)

/-- The size store at `lst+16` preserves the list spine, for an arbitrary `prev` link. -/
theorem NodesRep_frame_size (w : World) (bL oL : Nat) (bl : Block) (n : Int)
    (hbL : bL ≠ 0) (hbl : w.mem[bL]? = some bl) (hlive : bl.live = true)
    (hbound : oL + 24 ≤ bl.cells.size)
    {prev last : Val} {nodes tus : List Val}
    (h : NodesRep w (.ptr bL (oL : Int)) prev last nodes tus)
    (hprevShape : ∃ bP oP : Nat, prev = .ptr bP (oP : Int))
    (hprevDisj : ∀ bP oP : Nat, prev = .ptr bP (oP : Int) →
      bP ≠ bL ∨ oP + 8 ≤ oL + 16 ∨ oL + 24 ≤ oP)
    (hprevBound : ∀ bP oP : Nat, prev = .ptr bP (oP : Int) → oP + 8 ≤ bl.cells.size)
    (hnodes : ∀ m ∈ nodes, ∃ b, m = .ptr b 0 ∧ PtrLiveAt w b 0 32 ∧ b ≠ bL) :
    NodesRep (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
      (.int n)) w).2 (.ptr bL (oL : Int)) prev last nodes tus := by
  have hoff : 0 ≤ (((oL + 16 : Nat)) : Int) := by omega
  have hbnd : (oL + 16) + 8 ≤ bl.cells.size := by omega
  have hreadPrev : loadOpt (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
      (.int n)) w).2 (vAdd prev 0) .ptr = loadOpt w (vAdd prev 0) .ptr := by
    obtain ⟨bP, oP, hp⟩ := hprevShape
    subst hp
    have hpr := hprevDisj bP oP rfl
    have hpb := hprevBound bP oP rfl
    by_cases hb : bP = bL
    · rw [hb] at hpr
      rw [hb]
      have hqb : oP + Ty.ptr.size ≤ bl.cells.size := by
        simpa [Ty.size] using hpb
      have hdisj : oP + Ty.ptr.size ≤ oL + 16 ∨ (oL + 16) + 8 ≤ oP := by
        rcases hpr with h | h | h
        · exact absurd rfl h
        · exact Or.inl (by simpa [Ty.size] using h)
        · exact Or.inr (by omega)
      have hq : vAdd (.ptr bL (oP : Int)) 0 = .ptr bL (oP : Int) := rfl
      rw [hq]
      exact loadOpt_store_int_frame_same w bL (oL + 16) bl 8 false n hbL hbl hlive hoff hbnd
        oP .ptr hqb hdisj
    · have hq : vAdd (.ptr bP (oP : Int)) 0 = .ptr bP (oP : Int) := rfl
      rw [hq]
      exact loadOpt_store_int_other w bL (oL + 16) bl 8 false n hbL hbl hlive hoff hbnd
        bP oP .ptr hb
  have hread8 : loadOpt (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
      (.int n)) w).2 (vAdd (.ptr bL (oL : Int)) 8) .ptr =
      loadOpt w (vAdd (.ptr bL (oL : Int)) 8) .ptr := by
    have hq : vAdd (.ptr bL (oL : Int)) 8 = .ptr bL ((oL + 8 : Nat) : Int) := by
      simp only [vAdd]; congr 1
    rw [hq]
    exact loadOpt_store_int_frame_same w bL (oL + 16) bl 8 false n hbL hbl hlive hoff hbnd
      (oL + 8) .ptr (by simp [Ty.size]; omega) (Or.inl (by simp [Ty.size]))
  induction nodes generalizing prev last tus with
  | nil =>
    cases tus with
    | nil =>
      rcases h with ⟨hlast, hnext, hback⟩
      subst hlast
      exact ⟨rfl, hreadPrev.trans hnext, hread8.trans hback⟩
    | cons t ts => cases h
  | cons m ms ih =>
    cases tus with
    | nil => cases h
    | cons t ts =>
      rcases h with ⟨hnext, hprevLink, htu, htail⟩
      obtain ⟨b, hm, hliveM, hbne⟩ := hnodes m (by simp)
      subst hm
      have hnext' : loadOpt (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
          (.int n)) w).2 (vAdd prev 0) .ptr = some (.ptr b 0) :=
        hreadPrev.trans hnext
      have hprev' : loadOpt (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
          (.int n)) w).2 (vAdd (.ptr b 0) 8) .ptr = some prev := by
        have hq : vAdd (.ptr b 0) 8 = .ptr b 8 := rfl
        rw [hq]
        exact (loadOpt_store_int_other w bL (oL + 16) bl 8 false n hbL hbl hlive hoff hbnd
          b 8 .ptr hbne).trans hprevLink
      have htu' : loadOpt (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
          (.int n)) w).2 (vAdd (.ptr b 0) 16) .ptr = some (normPtr t) := by
        have hq : vAdd (.ptr b 0) 16 = .ptr b 16 := rfl
        rw [hq]
        exact (loadOpt_store_int_other w bL (oL + 16) bl 8 false n hbL hbl hlive hoff hbnd
          b 16 .ptr hbne).trans htu
      refine ⟨hnext', hprev', htu', ih htail ⟨b, 0, rfl⟩ ?_ ?_ ?_ ?_⟩
      · intro bP oP hp
        injection hp with hb ho
        subst hb
        exact Or.inl hbne
      · intro bP oP hp
        injection hp with hb ho
        subst hb
        rcases hliveM with ⟨blM, _, hblM, hliveM', hboundM⟩
        omega
      · intro x hx
        exact hnodes x (List.mem_cons_of_mem (Val.ptr b 0) hx)
      · have hq : vAdd (Val.ptr b 0) 0 = Val.ptr b 0 := rfl
        rw [hq]
        exact loadOpt_store_int_other w bL (oL + 16) bl 8 false n hbL hbl hlive hoff hbnd
          b 0 .ptr hbne

/-- Full `buildList`: the sentinel links, all nodes, and the size store. -/
theorem buildList_spec (w : World) (bL oL : Nat) (tus : List Val)
    (hL : PtrLiveAt w bL oL 24)
    (htus : ∀ t ∈ tus, ∃ b o : Nat, t = .ptr b (o : Int) ∧ b ≠ 0) :
    ∃ w' last nodes,
      Eval (buildList (.ptr bL (oL : Int)) tus) w = (.ok (), w') ∧
      Spine w' bL oL bL oL last nodes tus := by
  have hLcopy := hL
  have hbL : bL ≠ 0 := by rcases hL with ⟨_, hb, _, _, _⟩; exact hb
  have hvL : (match (Val.ptr bL (oL : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by simp [hbL]
  rcases hL with ⟨bl0, hb0, hbl0, hlive0, hbound0⟩
  let W1 : World := { w with mem := w.mem.set! bL ({ bl0 with cells := Cpp.setCellsGo bl0.cells oL ((List.range 8).map fun i => Cell.frag (.ptr bL (oL : Int)) i 8) } : Block) }
  have h1 : Eval (Cpp.store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))) w = (.ok (), W1) := by
    rw [eval_store_ptr_frags w bL oL bl0 (.ptr bL (oL : Int)) hbL hbl0 hlive0
      (by omega) (by omega) hvL]
  have hW1 : (Eval (Cpp.store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))) w).2 = W1 := by
    rw [h1]
  have hL1 : PtrLiveAt W1 bL oL 24 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bL oL bl0 (.ptr bL (oL : Int)) bL oL 24 hbL hbl0 hlive0
      (by omega) (by omega) hLcopy
  have hL1copy := hL1
  rcases hL1 with ⟨bl1, hb1, hbl1, hlive1, hbound1⟩
  let W2 : World := { W1 with mem := W1.mem.set! bL ({ bl1 with cells := Cpp.setCellsGo bl1.cells (oL + 8) ((List.range 8).map fun i => Cell.frag (.ptr bL (oL : Int)) i 8) } : Block) }
  have h2 : Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr bL (oL : Int))) W1 =
      (.ok (), W2) := by
    rw [eval_store_ptr_frags W1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) hb1 hbl1 hlive1
      (by omega) (by omega) hvL]
  have hW2 : (Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr bL (oL : Int))) W1).2 =
      W2 := by rw [h2]
  have hL2 : PtrLiveAt W2 bL oL 24 := by
    rw [← hW2]
    exact store_ptr_ptrLiveAt W1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) bL oL 24 hb1 hbl1 hlive1
      (by omega) (by omega) hL1copy
  have hL2_8 : PtrLiveAt W2 bL oL 8 := by
    rcases hL2 with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  obtain ⟨w1, first, last, nodes, hbuild, _hfirst, spine⟩ :=
    buildNodes_spine W2 bL oL bL oL (fun _ => rfl) hL2 hL2_8 tus htus
  rcases spine.liveL with ⟨bl3, hb3, hbl3, hlive3, hbound3⟩
  let W3 : World := { w1 with mem := w1.mem.set! bL ({ bl3 with cells := Cpp.setCellsGo bl3.cells (oL + 16) (Cpp.bytesOf 8 (tus.length : Int)) } : Block) }
  have h3 : Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
      (.int (tus.length : Int))) w1 = (.ok (), W3) := by
    rw [eval_store_int w1 bL (oL + 16) bl3 8 false (tus.length : Int) hb3 hbl3 hlive3
      (by omega) (by omega)]
  have hW3 : (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
      (.int (tus.length : Int))) w1).2 = W3 := by rw [h3]
  have hrep : NodesRep W3 (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) last nodes tus := by
    rw [← hW3]
    refine NodesRep_frame_size w1 bL oL bl3 (tus.length : Int) hb3 hbl3 hlive3 hbound3
      spine.rep ⟨bL, oL, rfl⟩ ?_ ?_ ?_
    · intro bP oP hp
      injection hp with hb ho
      subst hb
      have ho' : oP = oL := by omega
      subst ho'
      exact Or.inr (Or.inl (by omega))
    · intro bP oP hp
      injection hp with hb ho
      subst hb
      have ho' : oP = oL := by omega
      subst ho'
      omega
    · intro m hm
      obtain ⟨b, hb, hlive⟩ := spine.liveNodes m hm
      exact ⟨b, hb, hlive, spine.neL m hm b hb⟩
  refine ⟨W3, last, nodes, ?_, ?_⟩
  · rw [buildList]
    simp only [eval_bind, eval_ptrAdd_ptr']
    rw [h1]
    dsimp only
    rw [show (oL : Int) + 8 = ((oL + 8 : Nat) : Int) by omega]
    rw [h2]
    dsimp only
    rw [hbuild]
    dsimp only
    rw [show (oL : Int) + 16 = ((oL + 16 : Nat) : Int) by omega]
    rw [h3]
  · exact {
      rep := hrep
      liveL := by
        rw [← hW3]
        exact store_int_ptrLiveAt w1 bL (oL + 16) bl3 8 false (tus.length : Int)
          hb3 hbl3 hlive3 (by omega) (by omega) bL oL 24 spine.liveL
      liveP := by
        rw [← hW3]
        exact store_int_ptrLiveAt w1 bL (oL + 16) bl3 8 false (tus.length : Int)
          hb3 hbl3 hlive3 (by omega) (by omega) bL oL 8
          (by rcases spine.liveP with ⟨blP, hbP, hblP, hliveP, hboundP⟩
              exact ⟨blP, hbP, hblP, hliveP, by omega⟩)
      liveNodes := by
        intro m hm
        obtain ⟨b, hb, hlive⟩ := spine.liveNodes m hm
        refine ⟨b, hb, ?_⟩
        rw [← hW3]
        exact store_int_ptrLiveAt w1 bL (oL + 16) bl3 8 false (tus.length : Int)
          hb3 hbl3 hlive3 (by omega) (by omega) b 0 32 hlive
      neL := spine.neL
      neP := spine.neP
      nodupV := spine.nodupV
      addr := spine.addr }

end Diff