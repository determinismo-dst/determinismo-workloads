import Diff.Undo

/-!
# A refinement attempt for the generated `Interpreter::Undo`

This file is the first half of the arbitrary-PTU-list refinement of
`Gen.«clang::Interpreter::Undo(unsigned int)»`.  It contains, all checked by Lean's kernel and
without `sorry`, `admit`, new axioms or `native_decide`:

* a small semantic calculus for the `M = ExceptT Sig (StateM World)` monad (`Eval` and its
  `pure`/`bind`/`get`/`set`/`modify`/`tryCatch`/`map` rules), used to execute generated code
  symbolically;
* the generated-code lemmas `eval_block_success` (a successful `block`) and
  `eval_load_int_success` (a successful integer load), plus a frame lemma for reads that only
  depend on `World.mem`;
* `gen_size_spec` and `gen_size_spec_loadOpt`: the generated
  `std::list<PartialTranslationUnit>::size()` returns the 8-byte value stored at `header + 16`,
  for every fuel `k+1` and every header block (not just concrete sizes), the latter stated
  directly with the pure `loadOpt` used by `ListRep`;
* a pure `loadOpt` derived from `Cpp.load`, the `Chain`/`ListRep` predicates for the fake
  libstdc++ list (header next/prev/size, node next/prev, TU at node+16), and their structural
  consequences (`last_next`, `first_prev`, `size_eq`, ...);
* the pure specification `undoN` of removing the last `n` PTUs, with `undoN_append_last`.

The remaining half is the *refinement* from the generated code to `ListRep`: `buildList` must be
shown to establish `ListRep`, `readList` to read it back, and the generated
`pop_back`/`_M_erase`/`_M_unhook`/`Undo(1)` to carry `ListRep (tus ++ [t])` to `ListRep tus`.
These need the store-after-load/frame lemmas for `Cpp.setCells` (the `Array` fold of byte/fragment
writes) that are not finished here; consequently no theorem in this file claims the arbitrary-list
generated `Undo` result yet.  What is below is a complete, placeholder-free slice of the proof.
-/

namespace Diff

open Cpp Gen

set_option maxHeartbeats 8000000

/-! ## Evaluating `M` -/

/-- Run an `M` computation on a world, keeping both the result and the final world. -/
abbrev Eval {α : Type} (m : M α) (w : World) : Except Sig α × World := m.run w

@[simp] theorem id_bind_apply {α β : Type} (a : α) (f : α → Id β) : (a >>= f : Id β) = f a := rfl
@[simp] theorem id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl
@[simp] theorem stateT_pure_apply {σ α : Type} (a : α) (s : σ) :
    (pure a : StateT σ Id α) s = (a, s) := rfl
@[simp] theorem stateT_bind_apply {σ : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : StateT σ m α) (f : α → StateT σ m β) (s : σ) :
    (x >>= f) s = (x s >>= fun p => f p.1 p.2) := rfl

@[simp] theorem eval_pure {α : Type} (a : α) (w : World) :
    Eval (pure a : M α) w = (.ok a, w) := rfl

@[simp] theorem eval_bind {α β : Type} (x : M α) (f : α → M β) (w : World) :
    Eval (x >>= f) w = match Eval x w with
      | (.ok a, w') => Eval (f a) w'
      | (.error e, w') => (.error e, w') := by
  unfold Eval
  rw [ExceptT.run_bind]
  rw [stateT_bind_apply]
  cases h : (ExceptT.run x) w with
  | mk r w' =>
    cases r with
    | ok a => rfl
    | error e => rfl

@[simp] theorem eval_throw {α : Type} (e : Sig) (w : World) :
    Eval (throw e : M α) w = (.error e, w) := rfl

@[simp] theorem eval_fault {α : Type} (msg : String) (w : World) :
    Eval (fault msg : M α) w = (.error (.fault msg), w) := rfl

@[simp] theorem eval_get (w : World) : Eval (get : M World) w = (.ok w, w) := rfl

@[simp] theorem eval_set (s : World) (w : World) : Eval (set s : M Unit) w = (.ok (), s) := rfl

@[simp] theorem eval_modify (f : World → World) (w : World) :
    Eval (modify f : M Unit) w = (.ok (), f w) := rfl

@[simp] theorem eval_modifyGet {α : Type} (f : World → α × World) (w : World) :
    Eval (modifyGet f : M α) w = (match f w with | (a, s) => (.ok a, s)) := rfl

@[simp] theorem eval_tryCatch {α : Type} (x : M α) (h : Sig → M α) (w : World) :
    Eval (tryCatch x h) w = match Eval x w with
      | (.ok a, w') => (.ok a, w')
      | (.error e, w') => Eval (h e) w' := by
  change (ExceptT.run (ExceptT.tryCatch x h)) w = match x w with
    | (.ok a, w') => (.ok a, w')
    | (.error e, w') => Eval (h e) w'
  rw [ExceptT.tryCatch]
  simp only [ExceptT.run, ExceptT.mk]
  rw [stateT_bind_apply]
  cases hx : x w with
  | mk r w' =>
    cases r with
    | ok a => simp
    | error e => rfl

@[simp] theorem eval_map {α β : Type} (f : α → β) (x : M α) (w : World) :
    Eval (f <$> x) w = (match Eval x w with
      | (.ok a, w') => (.ok (f a), w')
      | (.error e, w') => (.error e, w')) := by
  change (ExceptT.run (ExceptT.map f x)) w = match x w with
    | (.ok a, w') => (.ok (f a), w')
    | (.error e, w') => (.error e, w')
  rw [ExceptT.map]
  simp only [ExceptT.run, ExceptT.mk]
  rw [stateT_bind_apply]
  cases hx : x w with
  | mk r w' =>
    cases r with
    | ok a => simp
    | error e => rfl

@[simp] theorem eval_runCleanups_nil (dtor : String → Val → M Unit) (w : World) :
    Eval (Cpp.runCleanups dtor []) w = (.ok (), w) := rfl

/-! ## Heap reads and a generated-code lemma -/

/-- A successful `block` at a live block, with the offset in range. -/
theorem eval_block_success (w : World) (b : Nat) (off : Int) (bl : Block) (n : Nat) (why : String)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ off) (hbound : off.toNat + n ≤ bl.cells.size) :
    Eval (Cpp.block (.ptr b off) n why) w = (.ok (b, off.toNat, bl), w) := by
  have hno : ¬ (off < 0 ∨ bl.cells.size < off.toNat + n) := by omega
  simp [Cpp.block, hbl, hb, hlive, hno]

/-- A successful integer load: if the bytes at `off` decode to `n`, the generated `load` returns
`Val.int (wrap s sg n)` and leaves the world unchanged. -/
theorem eval_load_int_success (w : World) (b : Nat) (off : Int) (bl : Block) (s : Nat) (sg : Bool) (n : Int)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ off) (hbound : off.toNat + s ≤ bl.cells.size)
    (hdec : Cpp.decode ((bl.cells.extract off.toNat (off.toNat + s)).toList) = some n) :
    Eval (Cpp.load (.ptr b off) (.int s sg)) w = (.ok (.int (Cpp.wrap s sg n)), w) := by
  rw [Cpp.load]
  simp only [eval_bind, Ty.size]
  rw [eval_block_success w b off bl s "load" hb hbl hlive hoff hbound]
  have htake : (bl.cells.extract off.toNat (off.toNat + s)).toList =
      List.take s (List.drop off.toNat bl.cells.toList) := by
    simp [Array.toList_extract, List.extract_eq_take_drop]
  rw [htake] at hdec
  simp [hdec]

/-- Reads that only depend on `World.mem` give the same value in worlds with the same memory.  This
is what lets a proof about the logical heap ignore the scope frames the generated code pushes. -/
theorem eval_load_int_fst_sameMem (w w' : World) (hm : w.mem = w'.mem)
    (b : Nat) (off : Int) (bl : Block) (s : Nat) (sg : Bool) (n : Int)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ off) (hbound : off.toNat + s ≤ bl.cells.size)
    (hdec : Cpp.decode ((bl.cells.extract off.toNat (off.toNat + s)).toList) = some n) :
    (Eval (Cpp.load (.ptr b off) (.int s sg)) w).1 = (Eval (Cpp.load (.ptr b off) (.int s sg)) w').1 := by
  have hbl' : w'.mem[b]? = some bl := by rw [← hm]; exact hbl
  rw [eval_load_int_success w b off bl s sg n hb hbl hlive hoff hbound hdec,
      eval_load_int_success w' b off bl s sg n hb hbl' hlive hoff hbound hdec]

/-! ## The generated `size()` -/

@[simp] theorem run_succ_size (ext) (fuel : Nat) (args : List Val) :
    Gen.run ext (fuel + 1) Fn.«std::list<clang::PartialTranslationUnit>::size()» args =
      Gen.«std::list<clang::PartialTranslationUnit>::size()» (Gen.run ext fuel) fuel args := rfl

@[simp] theorem run_succ_get_size (ext) (fuel : Nat) (args : List Val) :
    Gen.run ext (fuel + 1)
      Fn.«std::_List_base<clang::PartialTranslationUnit, std::allocator<clang::PartialTranslationUnit>>::_M_get_size()» args =
      Gen.«std::_List_base<clang::PartialTranslationUnit, std::allocator<clang::PartialTranslationUnit>>::_M_get_size()»
        (Gen.run ext fuel) fuel args := rfl

/-- **The generated `std::list<PartialTranslationUnit>::size()` on an arbitrary header.**  The
generated code reads 8 bytes at `header + 16`; if they decode to `n`, the result is
`Val.int (wrap 8 false n)`.  The fuel is `k+1` so the nested `_M_get_size` call has a successor
to reduce. -/
theorem gen_size_spec (k : Nat) (w : World) (b : Nat) (off : Int) (bl : Block) (n : Int)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ off + 16) (hbound : (off + 16).toNat + 8 ≤ bl.cells.size)
    (hdec : Cpp.decode ((bl.cells.extract (off + 16).toNat ((off + 16).toNat + 8)).toList) = some n) :
    (Eval (Gen.«std::list<clang::PartialTranslationUnit>::size()» (Gen.run undoExt (k + 1)) (k + 1) [.ptr b off]) w).1 =
      .ok (.int (Cpp.wrap 8 false n)) := by
  have hblS : ({ w with scopes := [] :: [] :: [] :: [] :: w.scopes }).mem[b]? = some bl := by
    simpa using hbl
  simp [Gen.«std::list<clang::PartialTranslationUnit>::size()»,
    Gen.«std::_List_base<clang::PartialTranslationUnit, std::allocator<clang::PartialTranslationUnit>>::_M_get_size()»,
    Cpp.body, Cpp.scope, Cpp.truthy, Cpp.arg, Cpp.ptrAdd]
  rw [eval_load_int_success ({ w with scopes := [] :: [] :: [] :: [] :: w.scopes }) b (off + 16) bl 8 false n
    hb hblS hlive hoff hbound hdec]
  simp

/-! ## A pure view of the fake libstdc++ list -/

/-- Pure pointer arithmetic, the read-only companion of `Cpp.ptrAdd`. -/
def vAdd : Val → Int → Val
  | .ptr b o, 0 => .ptr b o
  | .ptr b o, n => .ptr b (o + n)
  | v, _ => v

/-- The pure counterpart of the value part of `Cpp.load`: `none` means the load would fault or
the bytes are not a value of the requested type (the latter is enough for the list fields, which
are integers and pointers). -/
def loadVal : Ty → List Cell → Option Val
  | .int s sg, cs => (Cpp.decode cs).map (fun n => .int (Cpp.wrap s sg n))
  | .bool, cs => (Cpp.decode cs).map (fun n => Cpp.ofBool (n != 0))
  | .ptr, cs =>
    match cs with
    | .frag v 0 8 :: rest =>
      if rest.length == 7 && (rest.zipIdx.all fun x => match x.fst with
          | .frag _ j 8 => j == x.snd + 1 | _ => false) then some v else none
    | _ => (Cpp.decode cs).map (fun n => .ptr 0 n)
  | .flt _, cs => match cs with
    | .frag v 0 _ :: _ => some v
    | _ => none
  | .bytes _, _ => none
  | .void, _ => some .unit

/-- A pure load: the value `Cpp.load` would return, or `none` if it would fault (or if the cells do
not decode to the requested type).  This is the read function `ListRep` is stated with. -/
def loadOpt (w : World) (p : Val) (t : Ty) : Option Val :=
  match p with
  | .ptr b off =>
    if _ : b = 0 then none
    else match w.mem[b]? with
      | none => none
      | some bl =>
        if _ : bl.live = false then none
        else if _ : off < 0 ∨ off.toNat + t.size > bl.cells.size then none
        else loadVal t ((bl.cells.extract off.toNat (off.toNat + t.size)).toList)
  | _ => none

/-- The node links of the fake list, from a first node to a last node.  The header's `next` and
`prev` are kept in `ListRep`; this predicate is only the `next`/`prev` chain inside the nodes. -/
def Chain (w : World) (lst first last : Val) : List Val → Prop
  | [] => first = lst ∧ last = lst
  | [n] => first = n ∧ last = n ∧ loadOpt w n .ptr = some lst ∧
      loadOpt w (vAdd n 8) .ptr = some lst
  | n :: m :: rest =>
      first = n ∧ loadOpt w n .ptr = some m ∧ loadOpt w (vAdd m 8) .ptr = some n ∧
      loadOpt w (vAdd n 8) .ptr = some lst ∧ Chain w lst m last (m :: rest)

namespace Chain

theorem last_next {w : World} {lst first last : Val} {ns : List Val}
    (h : Chain w lst first last ns) (hne : ns ≠ []) : loadOpt w last .ptr = some lst := by
  induction ns generalizing first last with
  | nil => simp at hne
  | cons n ns ih =>
    cases ns with
    | nil => rw [h.2.1]; exact h.2.2.1
    | cons m rest =>
      exact ih h.2.2.2.2 (by simp)

theorem first_prev {w : World} {lst first last : Val} {ns : List Val}
    (h : Chain w lst first last ns) (hne : ns ≠ []) : loadOpt w (vAdd first 8) .ptr = some lst := by
  induction ns generalizing first last with
  | nil => simp at hne
  | cons n ns ih =>
    cases ns with
    | nil => rw [h.1]; exact h.2.2.2
    | cons m rest => rw [h.1]; exact h.2.2.2.1

end Chain

/-- What a pointer field reads back as after the generated `store`: an offset pointer is stored as
bytes and reads back wrapped; an integer is stored as a pointer-sized integer; everything else is
stored as fragments and reads back unchanged. -/
def normPtr : Val → Val
  | .ptr 0 off => .ptr 0 (Cpp.wrap 8 false off)
  | .int n => .ptr 0 (Cpp.wrap 8 false n)
  | v => v

/-- The node spine built by `buildNodes`: `prev.next` is the first node, each node's `next`/`prev`
and TU field are as stored, and the last node's `next` is the sentinel. `last` is the last node
(or `prev` for the empty list). -/
def NodesRep (w : World) (lst prev last : Val) : List Val → List Val → Prop
  | [], [] =>
      prev = last ∧ loadOpt w (vAdd prev 0) .ptr = some lst ∧
      loadOpt w (vAdd lst 8) .ptr = some last
  | n :: ns, t :: ts =>
      loadOpt w (vAdd prev 0) .ptr = some n ∧
      loadOpt w (vAdd n 8) .ptr = some prev ∧
      loadOpt w (vAdd n 16) .ptr = some (normPtr t) ∧
      NodesRep w lst n last ns ts
  | _, _ => False

namespace NodesRep

/-- The chain after the first node of a nonempty representation. -/
theorem tail {w : World} {lst prev last n : Val} {ns : List Val} {t : Val} {ts : List Val}
    (h : NodesRep w lst prev last (n :: ns) (t :: ts)) :
    NodesRep w lst n last ns ts := h.2.2.2

/-- Re-link the first node's `prev` to a new incoming node. -/
theorem relink {w : World} {lst prev prev' last n : Val} {ns : List Val} {t : Val} {ts : List Val}
    (h : NodesRep w lst prev last (n :: ns) (t :: ts))
    (hprev : loadOpt w (vAdd prev' 0) .ptr = some n)
    (hn : loadOpt w (vAdd n 8) .ptr = some prev') :
    NodesRep w lst prev' last (n :: ns) (t :: ts) :=
  ⟨hprev, hn, h.2.2.1, h.2.2.2⟩

/-- The empty representation. -/
theorem empty {w : World} {lst prev : Val}
    (hnext : loadOpt w (vAdd prev 0) .ptr = some lst)
    (hback : loadOpt w (vAdd lst 8) .ptr = some prev) :
    NodesRep w lst prev prev [] [] :=
  ⟨rfl, hnext, hback⟩

/-- A one-node representation. -/
theorem singleton {w : World} {lst prev node t : Val}
    (hprev : loadOpt w (vAdd prev 0) .ptr = some node)
    (hn : loadOpt w (vAdd node 8) .ptr = some prev)
    (htu : loadOpt w (vAdd node 16) .ptr = some (normPtr t))
    (hnext : loadOpt w (vAdd node 0) .ptr = some lst)
    (hback : loadOpt w (vAdd lst 8) .ptr = some node) :
    NodesRep w lst prev node [node] [t] :=
  ⟨hprev, hn, htu, ⟨rfl, hnext, hback⟩⟩

end NodesRep

/-- The list layout of `Diff/Undo.lean`: a header `lst` with `next`, `prev` and `size` at
`+0`, `+8`, `+16`, and `nodes` with `next`, `prev` and the TU pointer at `+0`, `+8`, `+16`.
`tus` is the list of TU pointers in order. -/
structure ListRep (w : World) (lst : Val) (tus : List Val) : Type where
  nodes : List Val
  first : Val
  last : Val
  chain : Chain w lst first last nodes
  len : nodes.length = tus.length
  tus_eq : ∀ i (hi : i < tus.length),
    loadOpt w (vAdd (nodes.get ⟨i, by rw [len]; exact hi⟩) 16) .ptr = some (tus.get ⟨i, hi⟩)
  hnext : loadOpt w lst .ptr = some first
  hprev : loadOpt w (vAdd lst 8) .ptr = some last
  hsize : loadOpt w (vAdd lst 16) (.int 8 false) = some (.int tus.length)

namespace ListRep

variable {w : World} {lst : Val} {tus : List Val}

theorem nodes_length (r : ListRep w lst tus) : r.nodes.length = tus.length := r.len

theorem size_eq (r : ListRep w lst tus) :
    loadOpt w (vAdd lst 16) (.int 8 false) = some (.int tus.length) := r.hsize

theorem nodes_ne_nil_of_tus_ne_nil (r : ListRep w lst tus) (h : tus ≠ []) : r.nodes ≠ [] := by
  intro hn
  apply h
  have hlen : tus.length = 0 := by rw [← r.len, hn]; rfl
  exact List.eq_nil_of_length_eq_zero hlen

theorem last_next (r : ListRep w lst tus) (hne : r.nodes ≠ []) :
    loadOpt w r.last .ptr = some lst := r.chain.last_next hne

theorem first_prev (r : ListRep w lst tus) (hne : r.nodes ≠ []) :
    loadOpt w (vAdd r.first 8) .ptr = some lst := r.chain.first_prev hne

end ListRep

/-- `loadOpt` and the generated integer load agree: if `loadOpt` sees `v` at `p`, the generated
`load` returns `v`.  This is the bridge a `ListRep` proof uses for the list's size and the saved
`InitPTUSize`. -/
theorem eval_load_int_of_loadOpt (w : World) (b : Nat) (off : Int) (s : Nat) (sg : Bool) (v : Val)
    (h : loadOpt w (.ptr b off) (.int s sg) = some v) :
    (Eval (Cpp.load (.ptr b off) (.int s sg)) w).1 = .ok v := by
  by_cases hb : b = 0
  · simp [loadOpt, hb] at h
  · cases hmem : w.mem[b]? with
    | none => simp [loadOpt, hb, hmem] at h
    | some bl =>
      by_cases hl : bl.live = false
      · simp [loadOpt, hb, hmem, hl] at h
      · by_cases hbnd : off < 0 ∨ bl.cells.size < off.toNat + (Ty.int s sg).size
        · simp [loadOpt, hb, hmem, hl, hbnd] at h
        · simp [loadOpt, hb, hmem, hl, hbnd, loadVal, Option.map_eq_some_iff] at h
          obtain ⟨a, hdec, hv⟩ := h
          subst hv
          have hlive : bl.live = true := by simpa using hl
          have hoff : 0 ≤ off := by omega
          have hbound' : off.toNat + s ≤ bl.cells.size := by
            have : ¬ (off < 0 ∨ bl.cells.size < off.toNat + s) := by simpa [Ty.size] using hbnd
            omega
          have htake : (bl.cells.extract off.toNat (off.toNat + s)).toList =
              List.take s (List.drop off.toNat bl.cells.toList) := by
            simp [Array.toList_extract, List.extract_eq_take_drop]
          have hdec' : Cpp.decode ((bl.cells.extract off.toNat (off.toNat + s)).toList) = some a := by
            rw [htake]
            simpa [Ty.size] using hdec
          rw [eval_load_int_success w b off bl s sg a hb hmem hlive hoff hbound' hdec']


/-- Unfolding `loadOpt` for an integer load: if it succeeds, it gives a live block, an in-range
offset, the decoded integer and the wrapped result.  This is the fact package used to move between
the pure `ListRep` and the generated `load`. -/
theorem loadOpt_int_exists (w : World) (p : Val) (s : Nat) (sg : Bool) (v : Val)
    (h : loadOpt w p (.int s sg) = some v) :
    ∃ b off bl n, p = .ptr b off ∧ w.mem[b]? = some bl ∧ bl.live = true ∧
      0 ≤ off ∧ off.toNat + s ≤ bl.cells.size ∧
      Cpp.decode ((bl.cells.extract off.toNat (off.toNat + s)).toList) = some n ∧
      v = .int (Cpp.wrap s sg n) := by
  cases p with
  | ptr b off =>
    by_cases hb : b = 0
    · simp [loadOpt, hb] at h
    · cases hmem : w.mem[b]? with
      | none => simp [loadOpt, hb, hmem] at h
      | some bl =>
        by_cases hl : bl.live = false
        · simp [loadOpt, hb, hmem, hl] at h
        · by_cases hbnd : off < 0 ∨ bl.cells.size < off.toNat + (Ty.int s sg).size
          · simp [loadOpt, hb, hmem, hl, hbnd] at h
          · simp [loadOpt, hb, hmem, hl, hbnd, loadVal, Option.map_eq_some_iff] at h
            obtain ⟨a, hdec, hv⟩ := h
            refine ⟨b, off, bl, a, rfl, hmem, ?_, ?_, ?_, ?_, hv.symm⟩
            · simpa using hl
            · omega
            · have : ¬ (off < 0 ∨ bl.cells.size < off.toNat + s) := by simpa [Ty.size] using hbnd
              omega
            · have htake : (bl.cells.extract off.toNat (off.toNat + s)).toList =
                  List.take s (List.drop off.toNat bl.cells.toList) := by
                simp [Array.toList_extract, List.extract_eq_take_drop]
              rw [htake]
              simpa [Ty.size] using hdec
  | int v => simp [loadOpt] at h
  | flt f => simp [loadOpt] at h
  | fn name => simp [loadOpt] at h
  | vt cls => simp [loadOpt] at h
  | undef => simp [loadOpt] at h
  | unit => simp [loadOpt] at h

/-- `wrap 8 false` is idempotent (the size field's value is already wrapped). -/
theorem wrap8_false_idem (v : Int) : Cpp.wrap 8 false (Cpp.wrap 8 false v) = Cpp.wrap 8 false v := by
  simp [Cpp.wrap]

/-- **The generated `size()` seen through `ListRep`**: if the pure load of the header's size field
is `some (.int n)`, the generated `size()` returns `wrap 8 false n`. -/
theorem gen_size_spec_loadOpt (k : Nat) (w : World) (b : Nat) (off : Int) (n : Int)
    (hb : b ≠ 0) (h : loadOpt w (.ptr b (off + 16)) (.int 8 false) = some (.int n)) :
    (Eval (Gen.«std::list<clang::PartialTranslationUnit>::size()» (Gen.run undoExt (k + 1)) (k + 1) [.ptr b off]) w).1 =
      .ok (.int (Cpp.wrap 8 false n)) := by
  obtain ⟨b', off', bl, n', hp, hbl, hlive, hoff, hbound, hdec, hv⟩ :=
    loadOpt_int_exists w (.ptr b (off + 16)) 8 false (.int n) h
  cases hp
  cases hv
  rw [wrap8_false_idem]
  exact gen_size_spec k w b off bl n' hb hbl hlive hoff hbound hdec

/-! ## The pure specification of removing the last `n` PTUs -/

/-- Remove the last `n` elements (the shape of the generated `Undo`'s loop). -/
def undoN : Nat → List α → List α
  | 0, l => l
  | _n + 1, [] => []
  | n + 1, l => undoN n l.dropLast

/-- **Removing `n+1` PTUs from `tus ++ [t]` removes `t` and then `n` more**: the pure
specification the generated `Undo(n+1)` has to refine. -/
theorem undoN_append_last (n : Nat) (tus : List α) (t : α) :
    undoN (n + 1) (tus ++ [t]) = undoN n tus := by
  induction n generalizing tus with
  | zero => simp [undoN]
  | succ n ih => simp [undoN]

/-! ## `setCells` reads -/

/-- Writes below the written range are untouched. -/
theorem setCellsGo_low (a : Array Cell) (off : Nat) (cs : List Cell) (j : Nat) (hj : j < off) :
    (Cpp.setCellsGo a off cs)[j]? = a[j]? := by
  induction cs generalizing a off with
  | nil => rfl
  | cons c cs ih =>
    simp only [Cpp.setCellsGo]
    rw [ih (a.set! off c) (off + 1) (by omega)]
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    have hne : off ≠ j := by omega
    simp [hne]

/-- The `i`-th written cell is read back at `off + i`. -/
theorem setCellsGo_in (a : Array Cell) (off : Nat) (cs : List Cell) (i : Nat)
    (hi : i < cs.length) (hbound : off + cs.length ≤ a.size) :
    (Cpp.setCellsGo a off cs)[off + i]? = some cs[i] := by
  induction cs generalizing a off i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero =>
      simp only [Cpp.setCellsGo, Nat.add_zero]
      rw [setCellsGo_low (a.set! off c) (off + 1) cs off (by omega)]
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      have hoff : off < a.size := by omega
      simp [hoff]
    | succ i =>
      simp only [Cpp.setCellsGo]
      have h : off + (i + 1) = off + 1 + i := by omega
      rw [h]
      exact ih (a.set! off c) (off + 1) i (by simp at hi; omega)
        (by rw [Array.size_set!]; simp at hbound; omega)

theorem setCellsGo_size (a : Array Cell) (off : Nat) (cs : List Cell) :
    (Cpp.setCellsGo a off cs).size = a.size := by
  induction cs generalizing a off with
  | nil => rfl
  | cons c cs ih => simp [Cpp.setCellsGo, ih]

/-- The written range, read back as a list. -/
theorem setCellsGo_extract (a : Array Cell) (off : Nat) (cs : List Cell)
    (h : off + cs.length ≤ a.size) :
    (Cpp.setCellsGo a off cs).extract off (off + cs.length) = cs.toArray := by
  apply Array.toList_inj.mp
  rw [Array.toList_extract, List.extract_eq_take_drop]
  have hlen : off + cs.length - off = cs.length := by omega
  rw [hlen]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < cs.length
  · rw [if_pos hi, Array.getElem?_toList, setCellsGo_in a off cs i hi h]
    rw [Array.getElem?_toList, List.getElem?_toArray, List.getElem?_eq_getElem hi]
  · rw [if_neg hi, Array.getElem?_toList, List.getElem?_toArray]
    simp [hi]

/-- The state after `setCells`: the block's cells are the direct recursion's result. -/
@[simp] theorem eval_setCells (w : World) (b : Nat) (off : Nat) (cs : List Cell) :
    Eval (Cpp.setCells b off cs) w = (.ok (), match w.mem[b]? with
      | some bl => { w with mem := w.mem.set! b { bl with cells := Cpp.setCellsGo bl.cells off cs } }
      | none => w) := by
  unfold Cpp.setCells
  rw [eval_modify]
  rfl

/-- `loadVal` on the eight fragments of a non-offset pointer gives that value back. -/
theorem loadVal_ptr_frags (v : Val)
    (hv : (match v with | .ptr 0 _ => False | .int _ => False | _ => True)) :
    loadVal .ptr ((List.range 8).map fun i => Cell.frag v i 8) = some v := by
  have hcs : (List.range 8).map (fun i => Cell.frag v i 8) =
      [Cell.frag v 0 8, Cell.frag v 1 8, Cell.frag v 2 8, Cell.frag v 3 8,
       Cell.frag v 4 8, Cell.frag v 5 8, Cell.frag v 6 8, Cell.frag v 7 8] := by
    rfl
  rw [hcs]
  cases v with
  | ptr b off =>
    cases b with
    | zero => simp at hv
    | succ b => simp [loadVal]
  | int n => simp at hv
  | fn name => simp [loadVal]
  | vt cls => simp [loadVal]
  | flt f => simp [loadVal]
  | undef => simp [loadVal]
  | unit => simp [loadVal]

/-! ## Pointer validity -/

/-- A pointer into a live block with `n` bytes available at its offset. -/
def PtrLive (w : World) (p : Val) (n : Nat) : Prop :=
  ∃ (b : Nat) (off : Nat) (bl : Block), p = .ptr b (off : Int) ∧ b ≠ 0 ∧
    w.mem[b]? = some bl ∧ bl.live = true ∧ off + n ≤ bl.cells.size

/-- Validity of a known block/offset: the block is live and has `n` bytes at `off`. -/
def PtrLiveAt (w : World) (b off n : Nat) : Prop :=
  ∃ bl, b ≠ 0 ∧ w.mem[b]? = some bl ∧ bl.live = true ∧ off + n ≤ bl.cells.size

theorem PtrLiveAt_alloc (w : World) (n : Nat) (s : String) (b off m : Nat) (hw : b < w.mem.size)
    (h : PtrLiveAt w b off m) :
    PtrLiveAt (Eval (Cpp.alloc n s) w).2 b off m := by
  rcases h with ⟨bl, hb, hbl, hlive, hbound⟩
  refine ⟨bl, hb, ?_, hlive, hbound⟩
  change (w.mem.push { cells := Array.replicate n .undef, live := true, what := s })[b]? = some bl
  rw [Array.getElem?_push]
  rw [if_neg (by omega)]
  simpa [Array.getElem?_eq_getElem hw] using hbl

/-- Replacing one block's cells (with the same liveness/size) preserves `PtrLiveAt`. -/
theorem PtrLiveAt_setCells (w : World) (b0 off0 : Nat) (bl0 : Block) (cs : List Cell)
    (b off n : Nat) (hbl0 : w.mem[b0]? = some bl0) (h : PtrLiveAt w b off n) :
    PtrLiveAt { w with mem := w.mem.set! b0 { bl0 with cells := Cpp.setCellsGo bl0.cells off0 cs } }
      b off n := by
  rcases h with ⟨bl, hb, hbl, hlive, hbound⟩
  by_cases hEq : b = b0
  · subst b
    have hEqBl : bl = bl0 := by
      rw [hbl0] at hbl
      exact (Option.some.inj hbl).symm
    subst bl
    refine ⟨{ bl0 with cells := Cpp.setCellsGo bl0.cells off0 cs }, hb, ?_, ?_, ?_⟩
    · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      rcases Array.getElem?_eq_some_iff.mp hbl0 with ⟨hlt, _⟩
      simp [hlt]
    · simpa using hlive
    · rw [setCellsGo_size]; exact hbound
  · refine ⟨bl, hb, ?_, hlive, hbound⟩
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    have hbne : b0 ≠ b := fun hEq' => hEq hEq'.symm
    simp [hbne, hbl]

/-- A fresh allocation is a live pointer with the requested size (the world must already have
the null block, which `World`'s default does). -/
theorem alloc_ptrLive (w : World) (n : Nat) (s : String) (hw : 0 < w.mem.size) :
    PtrLive (Eval (Cpp.alloc n s) w).2 (.ptr w.mem.size 0) n := by
  refine ⟨w.mem.size, 0, { cells := Array.replicate n .undef, live := true, what := s },
    rfl, by omega, ?_, rfl, ?_⟩
  · simp [Cpp.alloc]
  · simp [Cpp.alloc]

/-! ## A successful pointer store and the load that follows it -/

/-- The state after storing a non-offset pointer: the destination block's cells are the fragment
list of the value. -/
theorem eval_store_ptr_frags (w : World) (b off : Nat) (bl : Block) (v : Val)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size)
    (hv : (match v with | .ptr 0 _ => False | .int _ => False | _ => True)) :
    Eval (Cpp.store (.ptr b (off : Int)) .ptr v) w =
      (.ok (), { w with mem := w.mem.set! b (show Block from
        { bl with cells := Cpp.setCellsGo bl.cells off ((List.range 8).map fun i => Cell.frag v i 8) }) }) := by
  simp only [Cpp.store, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w b (off : Int) bl 8 "store" hb hbl hlive hoff (by simpa using hbound)]
  cases v with
  | ptr b' off' =>
    cases b' with
    | zero => simp at hv
    | succ b' => simp [eval_setCells, hbl]
  | int n => simp at hv
  | fn name => simp [eval_setCells, hbl]
  | vt cls => simp [eval_setCells, hbl]
  | flt f => simp [eval_setCells, hbl]
  | undef => simp [eval_setCells, hbl]
  | unit => simp [eval_setCells, hbl]

/-- Reading a block whose cells were just written by `setCells` returns the written cell list. -/
theorem loadOpt_setCells (w : World) (b off : Nat) (bl : Block) (cs : List Cell)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hlen : cs.length = 8) (hbound : off + 8 ≤ bl.cells.size) :
    loadOpt { w with mem := w.mem.set! b { bl with cells := Cpp.setCellsGo bl.cells off cs } }
      (.ptr b off) .ptr = loadVal .ptr cs := by
  have hlt : b < w.mem.size := by
    rcases Array.getElem?_eq_some_iff.mp hbl with ⟨h, _⟩; exact h
  have hget : (w.mem.set! b { bl with cells := Cpp.setCellsGo bl.cells off cs })[b]? =
      some { bl with cells := Cpp.setCellsGo bl.cells off cs } := by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp [hlt]
  have hsize : (Cpp.setCellsGo bl.cells off cs).size = bl.cells.size :=
    setCellsGo_size bl.cells off cs
  simp only [loadOpt]
  rw [dif_neg hb]
  simp only [hget]
  rw [dif_neg (by simp [hlive])]
  rw [dif_neg (by rw [hsize]; simp only [Ty.size]; omega)]
  simp only [Ty.size, Int.toNat_natCast]
  have hext : (Cpp.setCellsGo bl.cells off cs).extract off (off + 8) = cs.toArray := by
    simpa [hlen] using setCellsGo_extract bl.cells off cs (by simpa [hlen] using hbound)
  rw [hext, List.toList_toArray]

/-- **A non-offset pointer store, read back at the same address, returns the stored pointer.**
This is the `ListRep` link lemma: header/node `next` and `prev` are exactly these stores. -/
theorem loadOpt_store_ptr_frags (w : World) (b off : Nat) (bl : Block) (v : Val)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size)
    (hv : (match v with | .ptr 0 _ => False | .int _ => False | _ => True)) :
    loadOpt (Eval (Cpp.store (.ptr b (off : Int)) .ptr v) w).2 (.ptr b (off : Int)) .ptr = some v := by
  rw [eval_store_ptr_frags w b off bl v hb hbl hlive hoff hbound hv]
  have hlen : ((List.range 8).map fun i => Cell.frag v i 8).length = 8 := by simp
  rw [loadOpt_setCells w b off bl _ hb hbl hlive hlen hbound]
  exact loadVal_ptr_frags v hv

/-- Writes that stop before `j` (or start after it) leave cell `j` untouched. -/
theorem setCellsGo_high (a : Array Cell) (off : Nat) (cs : List Cell) (j : Nat)
    (hj : j < off ∨ off + cs.length ≤ j) :
    (Cpp.setCellsGo a off cs)[j]? = a[j]? := by
  induction cs generalizing a off with
  | nil => rfl
  | cons c cs ih =>
    simp only [Cpp.setCellsGo, List.length_cons] at hj ⊢
    have hj' : j < off + 1 ∨ (off + 1) + cs.length ≤ j := by
      rcases hj with h | h
      · left; omega
      · right; omega
    rw [ih (a.set! off c) (off + 1) hj']
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    have hne : off ≠ j := by
      rintro rfl
      rcases hj with h | h <;> omega
    simp [hne]

/-- A write range that does not overlap `[j, j+n)` leaves that extraction unchanged. -/
theorem setCellsGo_extract_frame (a : Array Cell) (off : Nat) (cs : List Cell) (j n : Nat)
    (hj : j + n ≤ off ∨ off + cs.length ≤ j) :
    (Cpp.setCellsGo a off cs).extract j (j + n) = a.extract j (j + n) := by
  apply Array.toList_inj.mp
  rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.extract_eq_take_drop, show j + n - j = n by omega]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, Array.getElem?_toList, Array.getElem?_toList]
    rcases hj with hj | hj
    · rw [setCellsGo_low _ _ _ _ (by omega)]
    · rw [setCellsGo_high _ _ _ _ (Or.inr (by omega))]
  · rw [if_neg hi, if_neg hi]

/-- Two worlds with the same block at an address and the same extracted bytes give the same pure
load. -/
theorem loadOpt_extract_congr (w w' : World) (b off : Nat) (bl bl' : Block) (t : Ty)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hbl' : w'.mem[b]? = some bl')
    (hlive : bl.live = true) (hlive' : bl'.live = true)
    (hbound : off + t.size ≤ bl.cells.size) (hbound' : off + t.size ≤ bl'.cells.size)
    (hext : bl'.cells.extract off (off + t.size) = bl.cells.extract off (off + t.size)) :
    loadOpt w' (.ptr b (off : Int)) t = loadOpt w (.ptr b (off : Int)) t := by
  simp only [loadOpt, Int.toNat_natCast]
  rw [dif_neg hb, dif_neg hb]
  rw [hbl', hbl]
  dsimp only
  rw [dif_neg (by simp [hlive']), dif_neg (by omega : ¬ ((off : Int) < 0 ∨ off + t.size > bl'.cells.size))]
  rw [dif_neg (by simp [hlive]), dif_neg (by omega : ¬ ((off : Int) < 0 ∨ off + t.size > bl.cells.size))]
  rw [hext]

theorem eval_store_ptr_offset (w : World) (b off : Nat) (bl : Block) (off' : Int)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size) :
    Eval (Cpp.store (.ptr b (off : Int)) .ptr (.ptr 0 off')) w =
      (.ok (), { w with mem := w.mem.set! b (show Block from
        { bl with cells := Cpp.setCellsGo bl.cells off (Cpp.bytesOf 8 off') }) }) := by
  simp only [Cpp.store, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w b (off : Int) bl 8 "store" hb hbl hlive hoff (by simpa using hbound)]
  simp [eval_setCells, hbl]

theorem eval_store_ptr_int (w : World) (b off : Nat) (bl : Block) (n : Int)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size) :
    Eval (Cpp.store (.ptr b (off : Int)) .ptr (.int n)) w =
      (.ok (), { w with mem := w.mem.set! b (show Block from
        { bl with cells := Cpp.setCellsGo bl.cells off (Cpp.bytesOf 8 n) }) }) := by
  simp only [Cpp.store, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w b (off : Int) bl 8 "store" hb hbl hlive hoff (by simpa using hbound)]
  simp [eval_setCells, hbl]

/-- Every pointer store preserves `PtrLiveAt`: it changes cells only, never liveness or size. -/
theorem store_ptr_ptrLiveAt (w : World) (b0 off0 : Nat) (bl0 : Block) (v : Val)
    (b off n : Nat)
    (hb0 : b0 ≠ 0) (hbl0 : w.mem[b0]? = some bl0) (hlive0 : bl0.live = true)
    (hoff0 : 0 ≤ (off0 : Int)) (hbound0 : off0 + 8 ≤ bl0.cells.size)
    (h : PtrLiveAt w b off n) :
    PtrLiveAt (Eval (Cpp.store (.ptr b0 (off0 : Int)) .ptr v) w).2 b off n := by
  cases v with
  | ptr b' off' =>
    by_cases hb' : b' = 0
    · subst hb'
      rw [eval_store_ptr_offset w b0 off0 bl0 off' hb0 hbl0 hlive0 hoff0 hbound0]
      exact PtrLiveAt_setCells w b0 off0 bl0 _ b off n hbl0 h
    · rw [eval_store_ptr_frags w b0 off0 bl0 (.ptr b' off') hb0 hbl0 hlive0 hoff0 hbound0
        (by simp [hb'])]
      exact PtrLiveAt_setCells w b0 off0 bl0 _ b off n hbl0 h
  | int n' =>
    rw [eval_store_ptr_int w b0 off0 bl0 n' hb0 hbl0 hlive0 hoff0 hbound0]
    exact PtrLiveAt_setCells w b0 off0 bl0 _ b off n hbl0 h
  | fn name =>
    rw [eval_store_ptr_frags w b0 off0 bl0 (.fn name) hb0 hbl0 hlive0 hoff0 hbound0 (by simp)]
    exact PtrLiveAt_setCells w b0 off0 bl0 _ b off n hbl0 h
  | vt cls =>
    rw [eval_store_ptr_frags w b0 off0 bl0 (.vt cls) hb0 hbl0 hlive0 hoff0 hbound0 (by simp)]
    exact PtrLiveAt_setCells w b0 off0 bl0 _ b off n hbl0 h
  | flt f =>
    rw [eval_store_ptr_frags w b0 off0 bl0 (.flt f) hb0 hbl0 hlive0 hoff0 hbound0 (by simp)]
    exact PtrLiveAt_setCells w b0 off0 bl0 _ b off n hbl0 h
  | undef =>
    rw [eval_store_ptr_frags w b0 off0 bl0 .undef hb0 hbl0 hlive0 hoff0 hbound0 (by simp)]
    exact PtrLiveAt_setCells w b0 off0 bl0 _ b off n hbl0 h
  | unit =>
    rw [eval_store_ptr_frags w b0 off0 bl0 .unit hb0 hbl0 hlive0 hoff0 hbound0 (by simp)]
    exact PtrLiveAt_setCells w b0 off0 bl0 _ b off n hbl0 h

/-- A fragment-pointer store in the same block leaves a disjoint load unchanged. -/
theorem loadOpt_store_ptr_frags_frame_same (w : World) (b off : Nat) (bl : Block) (v : Val)
    (qoff : Nat) (t : Ty)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size)
    (hv : (match v with | .ptr 0 _ => False | .int _ => False | _ => True))
    (hqbound : qoff + t.size ≤ bl.cells.size)
    (hdisj : qoff + t.size ≤ off ∨ off + 8 ≤ qoff) :
    loadOpt (Eval (Cpp.store (.ptr b (off : Int)) .ptr v) w).2 (.ptr b (qoff : Int)) t =
      loadOpt w (.ptr b (qoff : Int)) t := by
  rw [eval_store_ptr_frags w b off bl v hb hbl hlive hoff hbound hv]
  have hlt : b < w.mem.size := by
    rcases Array.getElem?_eq_some_iff.mp hbl with ⟨h, _⟩; exact h
  change loadOpt
    { w with mem := w.mem.set! b ({ bl with cells := Cpp.setCellsGo bl.cells off ((List.range 8).map fun i => Cell.frag v i 8) } : Block) }
    (.ptr b (qoff : Int)) t = loadOpt w (.ptr b (qoff : Int)) t
  refine loadOpt_extract_congr w
    { w with mem := w.mem.set! b ({ bl with cells := Cpp.setCellsGo bl.cells off ((List.range 8).map fun i => Cell.frag v i 8) } : Block) }
    b qoff bl ({ bl with cells := Cpp.setCellsGo bl.cells off ((List.range 8).map fun i => Cell.frag v i 8) } : Block) t
    hb hbl ?_ hlive ?_ hqbound ?_ ?_
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    simp [hlt]
  · simp [hlive]
  · simpa [setCellsGo_size] using hqbound
  · simpa using setCellsGo_extract_frame bl.cells off _ qoff t.size (by simpa using hdisj)

/-- A pure load at a pointer depends only on its block's entry. -/
theorem loadOpt_ptr_congr (w w' : World) (b : Nat) (off : Int) (t : Ty)
    (h : w'.mem[b]? = w.mem[b]?) : loadOpt w' (.ptr b off) t = loadOpt w (.ptr b off) t := by
  cases t <;> simp [loadOpt, h]

/-- **A fragment-pointer store in block `b` does not change a load in another block.** -/
theorem loadOpt_store_ptr_frags_other (w : World) (b off : Nat) (bl : Block) (v : Val)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size)
    (hv : (match v with | .ptr 0 _ => False | .int _ => False | _ => True))
    (b' : Nat) (off' : Int) (t : Ty) (hne : b' ≠ b) :
    loadOpt (Eval (Cpp.store (.ptr b (off : Int)) .ptr v) w).2 (.ptr b' off') t =
      loadOpt w (.ptr b' off') t := by
  rw [eval_store_ptr_frags w b off bl v hb hbl hlive hoff hbound hv]
  apply loadOpt_ptr_congr
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [show b ≠ b' by omega]

/-- A fragment-pointer store preserves validity of every pointer: the target block keeps its
liveness and size, and other blocks are unchanged. -/
theorem store_ptr_frags_ptrLive (w : World) (b off : Nat) (bl : Block) (v q : Val) (n : Nat)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size)
    (hv : (match v with | .ptr 0 _ => False | .int _ => False | _ => True))
    (hq : PtrLive w q n) :
    PtrLive (Eval (Cpp.store (.ptr b (off : Int)) .ptr v) w).2 q n := by
  rw [eval_store_ptr_frags w b off bl v hb hbl hlive hoff hbound hv]
  rcases hq with ⟨b', off', bl', hq, hb', hbl', hlive', hbound'⟩
  subst hq
  by_cases hEq : b' = b
  · subst b'
    have hblEq : bl' = bl := by
      rw [hbl] at hbl'
      exact (Option.some.inj hbl').symm
    subst bl'
    have hlt : b < w.mem.size := by
      rcases Array.getElem?_eq_some_iff.mp hbl with ⟨h, _⟩; exact h
    refine ⟨b, off', { bl with cells := Cpp.setCellsGo bl.cells off ((List.range 8).map fun i => Cell.frag v i 8) },
      rfl, hb, ?_, ?_, ?_⟩
    · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      simp [hlt]
    · simp [hlive]
    · rw [setCellsGo_size]; exact hbound'
  · refine ⟨b', off', bl', rfl, hb', ?_, hlive', hbound'⟩
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    have hbne : b ≠ b' := fun h => hEq h.symm
    simpa [hbne] using hbl' 


theorem PtrLiveAt_store_self (w : World) (b off : Nat) (bl : Block) (v : Val) (n : Nat)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size)
    (hv : (match v with | .ptr 0 _ => False | .int _ => False | _ => True))
    (h : PtrLiveAt w b off n) :
    PtrLiveAt (Eval (Cpp.store (.ptr b (off : Int)) .ptr v) w).2 b off n := by
  rw [eval_store_ptr_frags w b off bl v hb hbl hlive hoff hbound hv]
  rcases h with ⟨bl', hb', hbl', hlive', hbound'⟩
  have hEq : bl' = bl := by
    rw [hbl] at hbl'
    exact (Option.some.inj hbl').symm
  subst bl' 
  refine ⟨{ bl with cells := Cpp.setCellsGo bl.cells off ((List.range 8).map fun i => Cell.frag v i 8) },
    hb, ?_, ?_, ?_⟩
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    rcases Array.getElem?_eq_some_iff.mp hbl with ⟨hlt, _⟩
    simp [hlt]
  · simpa using hlive
  · rw [setCellsGo_size]; exact hbound'

theorem PtrLiveAt_store_other (w : World) (b off : Nat) (bl : Block) (v : Val) (n : Nat)
    (b' off' : Nat)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hoff : 0 ≤ (off : Int)) (hbound : off + 8 ≤ bl.cells.size)
    (hv : (match v with | .ptr 0 _ => False | .int _ => False | _ => True))
    (hne : b' ≠ b) (h : PtrLiveAt w b' off' n) :
    PtrLiveAt (Eval (Cpp.store (.ptr b (off : Int)) .ptr v) w).2 b' off' n := by
  rw [eval_store_ptr_frags w b off bl v hb hbl hlive hoff hbound hv]
  rcases h with ⟨bl', hb', hbl', hlive', hbound'⟩
  refine ⟨bl', hb', ?_, hlive', hbound'⟩
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  have hbne : b ≠ b' := fun hEq => hne hEq.symm
  simp [hbne, hbl']


/-! ## Axiom check -/

#print axioms eval_load_int_of_loadOpt
#print axioms gen_size_spec_loadOpt
#print axioms gen_size_spec
#print axioms ListRep.last_next
#print axioms ListRep.size_eq
#print axioms undoN_append_last
#print axioms setCellsGo_extract
#print axioms loadOpt_store_ptr_frags
#print axioms loadOpt_store_ptr_frags_other
#print axioms setCellsGo_high
#print axioms alloc_ptrLive
#print axioms store_ptr_frags_ptrLive
#print axioms PtrLiveAt_store_self
#print axioms PtrLiveAt_store_other
#print axioms PtrLiveAt_alloc
#print axioms store_ptr_ptrLiveAt
#print axioms NodesRep.tail
#print axioms NodesRep.relink
#print axioms NodesRep.empty
#print axioms NodesRep.singleton
#print axioms setCellsGo_extract_frame
#print axioms loadOpt_extract_congr
#print axioms loadOpt_store_ptr_frags_frame_same

end Diff
