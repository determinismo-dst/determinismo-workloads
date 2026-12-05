import Diff.UndoRefine

/-!
# Arbitrary-list refinement of the generated `Interpreter::Undo` (part 2)

This file continues `Diff/UndoRefine.lean`.  It first records why the `Chain` predicate in that
file cannot describe lists of length ≥ 2 (its recursive step forces every node's `prev` to be the
sentinel), and then builds the refinement on `NodesRep`, which is the tail-first builder's exact
invariant. The completed part is the empty-list `buildNodes_nil_spec` and the frame lemmas
(`NodesRep_frame_store_at`, `NodesRep_frame_header_next`, `NodesRep_alloc`). The cons case,
`buildList_ListRep`, `readList_ListRep`, and the generated-`Undo` refinement remain.

All proofs are kernel checked; there is no `sorry`, `admit`, `native_decide` or new axiom.
-/

namespace Diff

open Cpp Gen

set_option maxHeartbeats 8000000

/-! ## Evaluating `M` (successful and throwing bodies, balanced scopes) -/

theorem eval_body_ok (b : M Unit) (w w' : World)
    (h : Eval b w = (.ok (), w')) :
    Eval (Cpp.body b) w = (.ok .unit, w') := by
  unfold Cpp.body
  rw [eval_tryCatch]
  simp only [eval_bind, h, eval_pure]

theorem eval_body_ret (b : M Unit) (w w' : World) (v : Val)
    (h : Eval b w = (.error (.ret v), w')) :
    Eval (Cpp.body b) w = (.ok v, w') := by
  unfold Cpp.body
  rw [eval_tryCatch]
  simp only [eval_bind, h, eval_pure]

theorem eval_scope_balanced {α} (dtor : String → Val → M Unit) (body : M α)
    (w w' : World) (a : α) (hsc : w'.scopes = w.scopes)
    (h : Eval body { w with scopes := [] :: w.scopes } =
      (.ok a, { w' with scopes := [] :: w.scopes })) :
    Eval (Cpp.scope dtor body) w = (.ok a, w') := by
  unfold Cpp.scope
  simp only [eval_bind, eval_modify, eval_tryCatch]
  rw [h]
  simp only [eval_pure, eval_get]
  simp only [List.headD_cons, eval_modify, eval_bind, eval_pure]
  rw [eval_runCleanups_nil]
  simp only [List.tail_cons]
  rw [← hsc]

theorem eval_scope_throw {α} (dtor : String → Val → M Unit) (body : M α)
    (w w' : World) (e : Sig) (hsc : w'.scopes = w.scopes)
    (h : Eval body { w with scopes := [] :: w.scopes } =
      (.error e, { w' with scopes := [] :: w.scopes })) :
    Eval (Cpp.scope dtor body) w = (.error e, w') := by
  unfold Cpp.scope
  simp only [eval_bind, eval_modify, eval_tryCatch]
  rw [h]
  simp only [eval_pure, eval_get]
  simp only [List.headD_cons, eval_modify, eval_bind, eval_pure]
  cases e with
  | ret v =>
    simp only [eval_bind, eval_runCleanups_nil, eval_pure, eval_throw]
    simp only [List.tail_cons]
    rw [← hsc]
  | brk =>
    simp only [eval_bind, eval_runCleanups_nil, eval_pure, eval_throw]
    simp only [List.tail_cons]
    rw [← hsc]
  | cont =>
    simp only [eval_bind, eval_runCleanups_nil, eval_pure, eval_throw]
    simp only [List.tail_cons]
    rw [← hsc]
  | fault m =>
    simp only [eval_bind, eval_runCleanups_nil, eval_pure, eval_throw]
    simp only [List.tail_cons]
    rw [← hsc]
  | fuel =>
    simp only [eval_bind, eval_runCleanups_nil, eval_pure, eval_throw]
    simp only [List.tail_cons]
    rw [← hsc]

theorem eval_fullExpr_balanced {α} (dtor : String → Val → M Unit) (body : M α)
    (w w' : World) (a : α) (hsc : w'.temps = w.temps)
    (h : Eval body { w with temps := [] :: w.temps } =
      (.ok a, { w' with temps := [] :: w.temps })) :
    Eval (Cpp.fullExpr dtor body) w = (.ok a, w') := by
  unfold Cpp.fullExpr
  simp only [eval_bind, eval_modify]
  rw [h]
  simp only [eval_pure, eval_get]
  simp only [List.headD_cons, eval_modify, eval_bind, eval_pure]
  rw [eval_runCleanups_nil]
  simp only [List.tail_cons]
  rw [← hsc]

theorem eval_fullExpr_error {α} (dtor : String → Val → M Unit) (body : M α)
    (w w' : World) (e : Sig)
    (h : Eval body { w with temps := [] :: w.temps } =
      (.error e, w')) :
    Eval (Cpp.fullExpr dtor body) w = (.error e, w') := by
  unfold Cpp.fullExpr
  simp only [eval_bind, eval_modify]
  rw [h]

/-! ## `alloc`, pointer arithmetic, the generated `_M_base` -/

theorem eval_alloc (w : World) (n : Nat) (s : String) :
    Eval (Cpp.alloc n s) w =
      (.ok (.ptr w.mem.size 0),
        { w with mem := w.mem.push { cells := Array.replicate n .undef, live := true, what := s } }) := by
  unfold Cpp.alloc
  simp [eval_bind, eval_get, eval_set]

@[simp] theorem eval_ptrAdd_ptr' (w : World) (b : Nat) (off n : Int) :
    Eval (Cpp.ptrAdd (.ptr b off) n) w = (.ok (.ptr b (off + n)), w) := rfl

@[simp] theorem eval_truthy_ptr (w : World) (b : Nat) (off : Int) :
    Eval (Cpp.truthy (.ptr b off)) w = (.ok (b != 0 || off != 0), w) := rfl

@[simp] theorem eval_truthy_int (w : World) (n : Int) :
    Eval (Cpp.truthy (.int n)) w = (.ok (n != 0), w) := rfl

@[simp] theorem run_succ_base (ext) (fuel : Nat) (args : List Val) :
    Gen.run ext (fuel + 1) Fn.«std::__detail::_List_node_base::_M_base()» args =
      Gen.«std::__detail::_List_node_base::_M_base()» (Gen.run ext fuel) fuel args := rfl

theorem gen_list_node_base (k : Nat) (w : World) (b : Nat) (o : Int) (hb : b ≠ 0) :
    Eval (Gen.run undoExt (k + 1) Fn.«std::__detail::_List_node_base::_M_base()» [.ptr b o]) w =
      (.ok (.ptr b (o + 0)), w) := by
  rw [run_succ_base]
  unfold Gen.«std::__detail::_List_node_base::_M_base()»
  apply eval_body_ret
  apply eval_scope_throw (w' := w)
  · rfl
  · simp only [eval_bind, eval_pure]
    have hinner : Eval (Cpp.scope (fun (d : String) (p : Val) => do
        let _ ← Gen.run undoExt k (Fn.ofName d) [p]; pure ())
        (do let x ← pure (Cpp.arg [.ptr b o] 0); throw (.ret x); pure ()))
        { w with scopes := [] :: w.scopes } =
        (.error (.ret (.ptr b o)), { w with scopes := [] :: w.scopes }) := by
      apply eval_scope_throw (w' := { w with scopes := [] :: w.scopes })
      · rfl
      · simp only [eval_bind, eval_pure, eval_throw, Cpp.arg, List.getD_cons_zero]
    rw [hinner]
    simp

/-! ## A successful pointer load from a pure `loadOpt` fact -/

theorem loadOpt_ptr_exists (w : World) (p : Val) (v : Val)
    (h : loadOpt w p .ptr = some v) :
    ∃ b off bl cs, p = .ptr b off ∧ w.mem[b]? = some bl ∧ bl.live = true ∧
      b ≠ 0 ∧ 0 ≤ off ∧ off.toNat + 8 ≤ bl.cells.size ∧
      (bl.cells.extract off.toNat (off.toNat + 8)).toList = cs ∧ loadVal .ptr cs = some v := by
  cases p with
  | ptr b off =>
    simp only [loadOpt] at h
    by_cases hb : b = 0
    · rw [dif_pos hb] at h; simp at h
    · rw [dif_neg hb] at h
      cases hmem : w.mem[b]? with
      | none => rw [hmem] at h; simp at h
      | some bl =>
        simp only [hmem] at h
        by_cases hl : bl.live = false
        · rw [dif_pos hl] at h; simp at h
        · rw [dif_neg hl] at h
          by_cases hbnd : off < 0 ∨ off.toNat + (Ty.ptr.size) > bl.cells.size
          · rw [dif_pos hbnd] at h; simp at h
          · rw [dif_neg hbnd] at h
            have hoff' : 0 ≤ off := by omega
            have hbound' : off.toNat + 8 ≤ bl.cells.size := by
              have hbnd' : ¬ (off < 0 ∨ off.toNat + (Ty.ptr.size) > bl.cells.size) := hbnd
              simp only [Ty.size] at hbnd'
              omega
            simp only [Ty.size] at h
            refine ⟨b, off, bl, (bl.cells.extract off.toNat (off.toNat + 8)).toList,
              rfl, hmem, ?_, hb, hoff', hbound', rfl, h⟩
            simp [hl]
  | int v => simp [loadOpt] at h
  | flt f => simp [loadOpt] at h
  | fn name => simp [loadOpt] at h
  | vt cls => simp [loadOpt] at h
  | undef => simp [loadOpt] at h
  | unit => simp [loadOpt] at h

theorem eval_load_ptr_of_loadVal (w : World) (b : Nat) (off : Int) (bl : Block) (cs : List Cell) (v : Val)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ off) (hbound : off.toNat + 8 ≤ bl.cells.size)
    (hcs : (bl.cells.extract off.toNat (off.toNat + 8)).toList = cs)
    (hv : loadVal .ptr cs = some v) :
    Eval (Cpp.load (.ptr b off) .ptr) w = (.ok v, w) := by
  rw [Cpp.load]
  simp only [eval_bind, Ty.size]
  rw [eval_block_success w b off bl 8 "load" hb hbl hlive hoff (by simpa using hbound)]
  dsimp only
  rw [hcs]
  cases cs with
  | nil =>
    simp [loadVal] at hv
    rcases hv with ⟨a, hdec, rfl⟩
    simp [hdec]
  | cons c cs =>
    cases c with
    | byte x =>
      simp [loadVal] at hv
      rcases hv with ⟨a, hdec, rfl⟩
      simp [hdec]
    | undef =>
      simp [loadVal] at hv
      rcases hv with ⟨a, hdec, _⟩
      simp [Cpp.decode] at hdec
    | frag v0 i n =>
      by_cases hi : i = 0 ∧ n = 8
      · obtain ⟨rfl, rfl⟩ := hi
        simp only [loadVal] at hv
        split
        · rename_i v' rest' heq
          injection heq with hhead htail
          injection hhead with hv0 _ _
          subst hv0
          subst htail
          split
          · rename_i hgc
            split at hv
            · rename_i hl
              simp only [Option.some.injEq] at hv
              subst hv
              simp
            · simp at hv
          · rename_i hgn
            split at hv
            · rename_i hl
              exact absurd hl hgn
            · simp at hv
        · rename_i hgn
          exact False.elim (hgn v0 cs rfl)
      · split
        · rename_i v' rest' heq
          exfalso
          injection heq with hhead _
          injection hhead with _ hi0 hn0
          exact hi ⟨hi0, hn0⟩
        · simp only [loadVal] at hv
          simp [Option.map_eq_some_iff] at hv
          rcases hv with ⟨a, hdec, rfl⟩
          simp [hdec]

theorem eval_load_ptr_of_loadOpt (w : World) (p : Val) (v : Val)
    (h : loadOpt w p .ptr = some v) :
    Eval (Cpp.load p .ptr) w = (.ok v, w) := by
  obtain ⟨b, off, bl, cs, rfl, hmem, hlive, hb, hoff, hbound, hcs, hv⟩ :=
    loadOpt_ptr_exists w p v h
  exact eval_load_ptr_of_loadVal w b off bl cs v hb hmem hlive hoff hbound hcs hv

/-! ## Allocations and the old part of memory -/

theorem loadOpt_push_old (w : World) (bl : Block) (b : Nat) (off : Int) (t : Ty)
    (hb : b < w.mem.size) :
    loadOpt { w with mem := w.mem.push bl } (.ptr b off) t = loadOpt w (.ptr b off) t := by
  apply loadOpt_ptr_congr
  rw [Array.getElem?_push]
  have hne : b ≠ w.mem.size := by omega
  simp [hne]

theorem loadOpt_alloc_old (w : World) (n : Nat) (s : String) (b : Nat) (off : Int) (t : Ty)
    (hb : b < w.mem.size) :
    loadOpt (Eval (Cpp.alloc n s) w).2 (.ptr b off) t = loadOpt w (.ptr b off) t := by
  rw [eval_alloc]
  exact loadOpt_push_old w _ b off t hb

/-! ## The tail-first builder, empty case -/

theorem buildNodes_nil_spec (w : World) (bL oL : Nat)
    (hL : PtrLiveAt w bL oL 24) :
    ∃ w', Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) []) w =
        (.ok ⟨.ptr bL (oL : Int), .ptr bL (oL : Int), []⟩, w') ∧
      NodesRep w' (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) [] [] ∧
      PtrLiveAt w' bL oL 24 := by
  have hLcopy := hL
  rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
  have hv : (match (Val.ptr bL (oL : Int)) with | .ptr 0 _ => False | .int _ => False | _ => True) := by
    simp [hb]
  have h1 := eval_store_ptr_frags w bL oL bl (.ptr bL (oL : Int)) hb hbl hlive
    (by omega) (by omega) hv
  let w1 := (Eval (Cpp.store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))) w).2
  have hlive1 : PtrLiveAt w1 bL oL 24 := by
    rw [show w1 = (Eval (Cpp.store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))) w).2 from rfl]
    exact store_ptr_ptrLiveAt w bL oL bl (.ptr bL (oL : Int)) bL oL 24 hb hbl hlive
      (by omega) (by omega) hLcopy
  have hlive1copy := hlive1
  rcases hlive1 with ⟨bl1, hb1, hbl1, hlive1', hbound1⟩
  have hv2 : (match (Val.ptr bL (oL : Int)) with | .ptr 0 _ => False | .int _ => False | _ => True) := by
    simp [hb]
  have h2 := eval_store_ptr_frags w1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) hb1 hbl1 hlive1'
    (by omega) (by omega) hv2
  have hnext1 : loadOpt w1 (vAdd (.ptr bL (oL : Int)) 0) .ptr = some (.ptr bL (oL : Int)) := by
    simpa [vAdd] using loadOpt_store_ptr_frags w bL oL bl (.ptr bL (oL : Int)) hb hbl hlive
      (by omega) (by omega) hv
  have hnext2 : loadOpt (Eval (Cpp.store (.ptr bL (oL + 8 : Int)) .ptr (.ptr bL (oL : Int))) w1).2
      (vAdd (.ptr bL (oL : Int)) 0) .ptr = some (.ptr bL (oL : Int)) := by
    have hqb : oL + 8 ≤ bl1.cells.size := by omega
    have hframe := loadOpt_store_ptr_frags_frame_same w1 bL (oL + 8) bl1 (.ptr bL (oL : Int))
      oL .ptr hb1 hbl1 hlive1' (by omega) (by omega) hv2
      (by simpa [Ty.size] using hqb) (Or.inl (by simp [Ty.size]))
    exact hframe.trans hnext1
  have hback2 : loadOpt (Eval (Cpp.store (.ptr bL (oL + 8 : Int)) .ptr (.ptr bL (oL : Int))) w1).2
      (vAdd (.ptr bL (oL : Int)) 8) .ptr = some (.ptr bL (oL : Int)) := by
    have hvAdd : vAdd (.ptr bL (oL : Int)) 8 = .ptr bL ((oL + 8 : Nat) : Int) := by
      change Val.ptr bL ((oL : Int) + 8) = Val.ptr bL ((oL + 8 : Nat) : Int)
      rw [show (oL : Int) + 8 = ((oL + 8 : Nat) : Int) by omega]
    rw [hvAdd]
    exact loadOpt_store_ptr_frags w1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) hb1 hbl1 hlive1'
      (by omega) (by omega) hv2
  have hlive2 : PtrLiveAt (Eval (Cpp.store (.ptr bL (oL + 8 : Int)) .ptr (.ptr bL (oL : Int))) w1).2
      bL oL 24 :=
    store_ptr_ptrLiveAt w1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) bL oL 24 hb1 hbl1 hlive1'
      (by omega) (by omega) hlive1copy
  refine ⟨_, ?_, ?_, hlive2⟩
  · simp only [buildNodes, eval_bind, eval_ptrAdd_ptr']
    simp only [show (oL : Int) + 0 = (oL : Int) by omega]
    have h2c := h2
    simp only [w1, h1] at h2c
    simp only [h1, eval_bind, eval_ptrAdd_ptr']
    simp only [show (oL : Int) + 8 = ((oL + 8 : Nat) : Int) by omega]
    simp only [w1, h1]
    rw [h2c]
    simp
  · exact NodesRep.empty (by simpa [vAdd] using hnext2) hback2


/-! ## A store at a node's `prev` field leaves the tail representation alone -/

theorem NodesRep_frame_store_at (w : World) (bS off : Nat) (blS : Block) (vS : Val)
    (hSb : bS ≠ 0) (hSbl : w.mem[bS]? = some blS) (hSlive : blS.live = true)
    (hSoff : 0 ≤ (off : Int)) (hSbound : off + 8 ≤ blS.cells.size)
    (hSv : (match vS with | .ptr 0 _ => False | .int _ => False | _ => True))
    {lst prev last : Val} {ns ts : List Val}
    (h : NodesRep w lst prev last ns ts)
    (hLshape : ∃ bL oL, lst = .ptr bL oL)
    (hL : ∀ bL oL, lst = .ptr bL oL → bL ≠ bS)
    (hprevShape : ∃ bP, prev = .ptr bP 0)
    (hprev : ∀ bP, prev = .ptr bP 0 → bP ≠ bS ∨ off + 8 ≤ 0 ∨ 8 ≤ off)
    (hns : ∀ m ∈ ns, ∃ b, m = .ptr b 0 ∧ b ≠ bS) :
    NodesRep (Eval (Cpp.store (.ptr bS (off : Int)) .ptr vS) w).2 lst prev last ns ts := by
  induction ns generalizing prev last ts with
  | nil =>
    cases ts with
    | nil =>
      rcases h with ⟨hlast, hnext, hback⟩
      subst hlast
      refine ⟨rfl, ?_, ?_⟩
      · obtain ⟨bP, rfl⟩ := hprevShape
        have hv' := hprev bP rfl
        by_cases hb : bP = bS
        · subst hb
          have hdisj : 0 + Ty.ptr.size ≤ off ∨ off + 8 ≤ 0 := by
            rcases hv' with h | h | h
            · exact absurd rfl h
            · exact Or.inr h
            · exact Or.inl (by simpa [Ty.size] using h)
          have hqb : 0 + 8 ≤ blS.cells.size := by omega
          exact (loadOpt_store_ptr_frags_frame_same w bP off blS vS 0 .ptr hSb hSbl hSlive
            hSoff hSbound hSv (by simpa [Ty.size] using hqb) hdisj).trans hnext
        · exact (loadOpt_store_ptr_frags_other w bS off blS vS hSb hSbl hSlive hSoff hSbound
            hSv bP 0 .ptr hb).trans hnext
      · obtain ⟨bL, oL, rfl⟩ := hLshape
        have hbne := hL bL oL rfl
        have hq : vAdd (.ptr bL oL) 8 = .ptr bL (oL + 8) := by
          change Val.ptr bL (oL + 8) = Val.ptr bL (oL + 8); rfl
        rw [hq]
        exact (loadOpt_store_ptr_frags_other w bS off blS vS hSb hSbl hSlive hSoff hSbound
          hSv bL (oL + 8) .ptr hbne).trans hback
    | cons t ts => exact h
  | cons n ns ih =>
    cases ts with
    | nil => exact h
    | cons t ts =>
      rcases h with ⟨hprevnext, hnprev, hntu, htail⟩
      obtain ⟨bn, hnEq, hnNe⟩ := hns n (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · obtain ⟨bP, rfl⟩ := hprevShape
        have hv' := hprev bP rfl
        by_cases hb : bP = bS
        · subst hb
          have hdisj : 0 + Ty.ptr.size ≤ off ∨ off + 8 ≤ 0 := by
            rcases hv' with h | h | h
            · exact absurd rfl h
            · exact Or.inr h
            · exact Or.inl (by simpa [Ty.size] using h)
          have hqb : 0 + 8 ≤ blS.cells.size := by omega
          exact (loadOpt_store_ptr_frags_frame_same w bP off blS vS 0 .ptr hSb hSbl hSlive
            hSoff hSbound hSv (by simpa [Ty.size] using hqb) hdisj).trans hprevnext
        · exact (loadOpt_store_ptr_frags_other w bS off blS vS hSb hSbl hSlive hSoff hSbound
            hSv bP 0 .ptr hb).trans hprevnext
      · subst hnEq
        have hq : vAdd (.ptr bn 0) 8 = .ptr bn 8 := by rfl
        rw [hq]
        exact (loadOpt_store_ptr_frags_other w bS off blS vS hSb hSbl hSlive hSoff hSbound
          hSv bn 8 .ptr hnNe).trans hnprev
      · subst hnEq
        have hq : vAdd (.ptr bn 0) 16 = .ptr bn 16 := by rfl
        rw [hq]
        exact (loadOpt_store_ptr_frags_other w bS off blS vS hSb hSbl hSlive hSoff hSbound
          hSv bn 16 .ptr hnNe).trans hntu
      · exact ih htail ⟨bn, hnEq⟩
          (fun bP hbP => Or.inl (by
            rw [hnEq] at hbP
            injection hbP with hb
            intro hbS
            exact hnNe (by omega)))
          (fun m hm => hns m (List.mem_cons_of_mem n hm))

theorem NodesRep_frame_header_next (w : World) (bL oL : Nat) (bl : Block) (vS : Val)
    (hbL : bL ≠ 0) (hbl : w.mem[bL]? = some bl) (hlive : bl.live = true)
    (hbound : oL + 24 ≤ bl.cells.size)
    (hvS : (match vS with | .ptr 0 _ => False | .int _ => False | _ => True))
    {lst prev last : Val} {ns ts : List Val}
    (h : NodesRep w lst prev last ns ts)
    (hL : lst = .ptr bL oL)
    (hprevShape : ∃ bP, prev = .ptr bP 0)
    (hprevNe : ∀ bP, prev = .ptr bP 0 → bP ≠ bL)
    (hnodes : ∀ m ∈ ns, ∃ b, m = .ptr b 0 ∧ b ≠ bL) :
    NodesRep (Eval (Cpp.store (.ptr bL (oL : Int)) .ptr vS) w).2 lst prev last ns ts := by
  induction ns generalizing prev last ts with
  | nil =>
    cases ts with
    | nil =>
      rcases h with ⟨hlast, hnext, hback⟩
      subst hlast
      subst hL
      refine ⟨rfl, ?_, ?_⟩
      · obtain ⟨bP, rfl⟩ := hprevShape
        have hbne := hprevNe bP rfl
        exact (loadOpt_store_ptr_frags_other w bL oL bl vS hbL hbl hlive (by omega) (by omega)
          hvS bP 0 .ptr hbne).trans hnext
      · have hq : vAdd (.ptr bL oL) 8 = .ptr bL (oL + 8) := by
          change Val.ptr bL (oL + 8) = Val.ptr bL (oL + 8); rfl
        rw [hq]
        have hqb : oL + 8 + 8 ≤ bl.cells.size := by omega
        have hdisj : (oL + 8) + Ty.ptr.size ≤ oL ∨ oL + 8 ≤ oL + 8 := by
          right; omega
        exact (loadOpt_store_ptr_frags_frame_same w bL oL bl vS (oL + 8) .ptr hbL hbl hlive
          (by omega) (by omega) hvS (by simpa [Ty.size] using hqb) hdisj).trans hback
    | cons t ts => exact h
  | cons n ns ih =>
    cases ts with
    | nil => exact h
    | cons t ts =>
      rcases h with ⟨hprevnext, hnprev, hntu, htail⟩
      obtain ⟨bn, hnEq, hnNe⟩ := hnodes n (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · obtain ⟨bP, rfl⟩ := hprevShape
        have hbne := hprevNe bP rfl
        exact (loadOpt_store_ptr_frags_other w bL oL bl vS hbL hbl hlive (by omega) (by omega)
          hvS bP 0 .ptr hbne).trans hprevnext
      · subst hnEq
        have hq : vAdd (.ptr bn 0) 8 = .ptr bn 8 := by rfl
        rw [hq]
        exact (loadOpt_store_ptr_frags_other w bL oL bl vS hbL hbl hlive (by omega) (by omega)
          hvS bn 8 .ptr hnNe).trans hnprev
      · subst hnEq
        have hq : vAdd (.ptr bn 0) 16 = .ptr bn 16 := by rfl
        rw [hq]
        exact (loadOpt_store_ptr_frags_other w bL oL bl vS hbL hbl hlive (by omega) (by omega)
          hvS bn 16 .ptr hnNe).trans hntu
      · exact ih htail ⟨bn, hnEq⟩
          (fun bP hbP => by
            have h : bn = bP := by
              have hh := hnEq.symm.trans hbP
              injection hh with hb
            intro hbS
            exact hnNe (by omega))
          (fun m hm => hnodes m (List.mem_cons_of_mem n hm))

theorem NodesRep_alloc (w : World) (n : Nat) (s : String)
    {lst prev last : Val} {ns ts : List Val}
    (h : NodesRep w lst prev last ns ts)
    (hLshape : ∃ bL oL, lst = .ptr bL oL)
    (hLlt : ∀ bL oL, lst = .ptr bL oL → bL < w.mem.size)
    (hprevShape : ∃ bP oP, prev = .ptr bP oP)
    (hprevlt : ∀ bP oP, prev = .ptr bP oP → bP < w.mem.size)
    (hnodes : ∀ m ∈ ns, ∃ b, m = .ptr b 0 ∧ b < w.mem.size) :
    NodesRep (Eval (Cpp.alloc n s) w).2 lst prev last ns ts := by
  induction ns generalizing prev last ts with
  | nil =>
    cases ts with
    | nil =>
      rcases h with ⟨hlast, hnext, hback⟩
      subst hlast
      refine ⟨rfl, ?_, ?_⟩
      · obtain ⟨bP, oP, hp⟩ := hprevShape
        subst hp
        have hlt := hprevlt bP oP rfl
        exact (loadOpt_alloc_old w n s bP oP .ptr hlt).trans hnext
      · obtain ⟨bL, oL, rfl⟩ := hLshape
        have hlt := hLlt bL oL rfl
        have hq : vAdd (.ptr bL oL) 8 = .ptr bL (oL + 8) := by
          change Val.ptr bL (oL + 8) = Val.ptr bL (oL + 8); rfl
        rw [hq]
        exact (loadOpt_alloc_old w n s bL (oL + 8) .ptr hlt).trans hback
    | cons t ts => exact h
  | cons n' ns ih =>
    cases ts with
    | nil => exact h
    | cons t ts =>
      rcases h with ⟨hprevnext, hnprev, hntu, htail⟩
      obtain ⟨bn, hnEq, hnLt⟩ := hnodes n' (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · obtain ⟨bP, oP, hp⟩ := hprevShape
        subst hp
        have hlt := hprevlt bP oP rfl
        exact (loadOpt_alloc_old w n s bP oP .ptr hlt).trans hprevnext
      · subst hnEq
        have hq : vAdd (.ptr bn 0) 8 = .ptr bn 8 := by rfl
        rw [hq]
        exact (loadOpt_alloc_old w n s bn 8 .ptr hnLt).trans hnprev
      · subst hnEq
        have hq : vAdd (.ptr bn 0) 16 = .ptr bn 16 := by rfl
        rw [hq]
        exact (loadOpt_alloc_old w n s bn 16 .ptr hnLt).trans hntu
      · exact ih htail ⟨bn, 0, hnEq⟩
          (fun bP oP hbP => by
            have hh := hnEq.symm.trans hbP
            injection hh with hb _
            subst hb
            exact hnLt)
          (fun m hm => hnodes m (List.mem_cons_of_mem n' hm))


/-! ## The block-disjointness invariant of built nodes -/

def nodeBlock : Val → Nat
  | .ptr b _ => b
  | _ => 0

@[simp] theorem nodeBlock_ptr (b : Nat) (o : Int) : nodeBlock (.ptr b o) = b := rfl

structure NodesPtrInv (w : World) (bL : Nat) (nodes : List Val) : Prop where
  shape : ∀ n ∈ nodes, ∃ b, n = .ptr b 0 ∧ b ≠ 0
  nodup : (nodes.map nodeBlock).Nodup
  lt : ∀ n ∈ nodes, nodeBlock n < w.mem.size
  neL : ∀ n ∈ nodes, nodeBlock n ≠ bL

namespace NodesPtrInv

theorem away {w : World} {bL : Nat} {nodes : List Val} (h : NodesPtrInv w bL nodes)
    {bS : Nat} (hbS : bS = w.mem.size) :
    ∀ m ∈ nodes, ∃ b, m = .ptr b 0 ∧ b ≠ bS := by
  intro m hm
  obtain ⟨b, hb, hb0⟩ := h.shape m hm
  refine ⟨b, hb, ?_⟩
  have hlt := h.lt m hm
  rw [hb] at hlt
  simp only [nodeBlock_ptr] at hlt
  omega

theorem neL' {w : World} {bL : Nat} {nodes : List Val} (h : NodesPtrInv w bL nodes)
    {bS : Nat} (hbS : bS = w.mem.size) (hbL : bL < w.mem.size) :
    ∀ m ∈ nodes, nodeBlock m ≠ bS := by
  intro m hm
  have hlt := h.lt m hm
  omega

end NodesPtrInv

theorem NodesPtrInv_cons {w w' : World} {bL : Nat} {nodes : List Val}
    (h : NodesPtrInv w bL nodes) {node : Val} {bN : Nat}
    (hnode : node = .ptr bN 0) (hbN0 : bN ≠ 0)
    (hbN : bN = w.mem.size) (hbLlt : bL < w.mem.size)
    (hsize : w'.mem.size = w.mem.size + 1) :
    NodesPtrInv w' bL (node :: nodes) := by
  have hmap : (node :: nodes).map nodeBlock = bN :: nodes.map nodeBlock := by
    simp [hnode]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨bN, hnode, hbN0⟩
    · exact h.shape m hm
  · rw [hmap]
    refine List.nodup_cons.mpr ⟨?_, h.nodup⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨m, hm, hbm⟩
    have hlt := h.lt m hm
    rw [hbm] at hlt
    omega
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [hnode, nodeBlock_ptr, hsize, hbN]
      omega
    · have hlt := h.lt m hm
      rw [hsize]
      omega
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [hnode, nodeBlock_ptr, hbN]
      omega
    · exact h.neL m hm


end Diff
