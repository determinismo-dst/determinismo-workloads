import Diff.Exec

/-!
# Blocks by field

A `Value` object's 48 bytes and a `ValueStorage` block's header and payload, as lists of cells by
field. A store or a copy into a field gives the same shape with that field replaced, and a load
from a field reads it; so the symbolic execution of the generated code keeps every block in this
form, whatever the order of its writes.
-/

namespace Diff.Sim
open Cpp

theorem setMany_toArray (l cs : List Cell) (o : Nat) (h : o + cs.length ≤ l.length) :
    setMany l.toArray o cs = (l.take o ++ (cs ++ l.drop (o + cs.length))).toArray := by
  apply Array.ext_getElem?
  intro j
  rw [getElem?_setMany, List.getElem?_toArray, List.getElem?_toArray]
  simp only [List.size_toArray, List.getElem?_append, List.length_take, List.getElem?_take, List.getElem?_drop]
  by_cases h1 : o ≤ j ∧ j < o + cs.length ∧ j < l.length
  · rw [ite_t h1, ite_f (by omega), ite_t (by omega)]
    congr 1; omega
  · rw [ite_f h1]
    by_cases h2 : j < o
    · rw [ite_t (by omega), ite_t h2]
    · rw [ite_f (by omega), ite_f (by omega)]
      by_cases h3 : j < l.length
      · congr 1; omega
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem cellsAt_toArray (l : List Cell) (o n : Nat) : cellsAt l.toArray o n = (l.drop o).take n := by
  simp [cellsAt, List.extract]

/-! ## Small blocks written whole: parameters, locals, temporaries -/

@[sxc, sxd] theorem setMany_replicate (n : Nat) (c : Cell) (cs : List Cell) (h : cs.length = n) :
    setMany (Array.replicate n c) 0 cs = cs.toArray := by
  rw [← List.toArray_replicate, setMany_toArray _ _ _ (by simp [h])]
  simp [h]

@[sxc, sxd] theorem cellsAt_full (cs : List Cell) (n : Nat) (h : cs.length = n) : cellsAt cs.toArray 0 n = cs := by
  rw [cellsAt_toArray]; simp [← h]

@[sx, sxd] theorem size_toArray' (cs : List Cell) : cs.toArray.size = cs.length := by simp

/-! ## A `Value` object -/

/-- `Interp` (0), `OpaqueType` (8), `Data` (16, 16 bytes), `ValueKind` (32), `IsManuallyAlloc`
(36), padding (37-47): Value.h, with the layout Clang computed. -/
structure VC where
  interp : List Cell
  opq : List Cell
  data : List Cell
  kind : List Cell
  manual : List Cell
  pad : List Cell

def VC.arr (v : VC) : Array Cell := (v.interp ++ (v.opq ++ (v.data ++ (v.kind ++ (v.manual ++ v.pad))))).toArray

def VC.Ok (v : VC) : Prop :=
  v.interp.length = 8 ∧ v.opq.length = 8 ∧ v.data.length = 16 ∧ v.kind.length = 4 ∧ v.manual.length = 1 ∧
    v.pad.length = 11

macro "vc_tac" : tactic => `(tactic| (
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (‹VC.Ok _› : VC.Ok _)
  unfold VC.arr
  first
  | (rw [setMany_toArray _ _ _ (by simp [*])]; congr 1;
     simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le, *])
  | (rw [cellsAt_toArray];
     simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le, *])))

@[sxc, sxd] theorem vc_size (v : VC) (h : v.Ok) : v.arr.size = 48 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; simp [VC.arr, *]

@[sxc] theorem vc_set_interp (v : VC) (h : v.Ok) (cs : List Cell) (hc : cs.length = 8) :
    setMany v.arr 0 cs = { v with interp := cs }.arr := by vc_tac
@[sxc] theorem vc_set_opq (v : VC) (h : v.Ok) (cs : List Cell) (hc : cs.length = 8) :
    setMany v.arr 8 cs = { v with opq := cs }.arr := by vc_tac
@[sxc] theorem vc_set_data (v : VC) (h : v.Ok) (cs : List Cell) (hc : cs.length = 16) :
    setMany v.arr 16 cs = { v with data := cs }.arr := by vc_tac
@[sxc] theorem vc_set_data8 (v : VC) (h : v.Ok) (cs : List Cell) (hc : cs.length = 8) :
    setMany v.arr 16 cs = { v with data := cs ++ v.data.drop 8 }.arr := by vc_tac
@[sxc] theorem vc_set_kind (v : VC) (h : v.Ok) (cs : List Cell) (hc : cs.length = 4) :
    setMany v.arr 32 cs = { v with kind := cs }.arr := by vc_tac
@[sxc] theorem vc_set_manual (v : VC) (h : v.Ok) (cs : List Cell) (hc : cs.length = 1) :
    setMany v.arr 36 cs = { v with manual := cs }.arr := by vc_tac

@[sxc, sxd] theorem vc_get_interp (v : VC) (h : v.Ok) : cellsAt v.arr 0 8 = v.interp := by vc_tac
@[sxc, sxd] theorem vc_get_opq (v : VC) (h : v.Ok) : cellsAt v.arr 8 8 = v.opq := by vc_tac
@[sxc, sxd] theorem vc_get_data (v : VC) (h : v.Ok) : cellsAt v.arr 16 16 = v.data := by vc_tac
@[sxc, sxd] theorem vc_get_data8 (v : VC) (h : v.Ok) : cellsAt v.arr 16 8 = v.data.take 8 := by vc_tac
@[sxc, sxd] theorem vc_get_kind (v : VC) (h : v.Ok) : cellsAt v.arr 32 4 = v.kind := by vc_tac
@[sxc, sxd] theorem vc_get_manual (v : VC) (h : v.Ok) : cellsAt v.arr 36 1 = v.manual := by vc_tac

/-- `memset(p, 0, 48)` on a `Value` object. -/
def VC.zero : VC :=
  { interp := List.replicate 8 (.byte 0), opq := List.replicate 8 (.byte 0), data := List.replicate 16 (.byte 0),
    kind := List.replicate 4 (.byte 0), manual := [.byte 0], pad := List.replicate 11 (.byte 0) }

@[sxc] theorem setMany_all (a : Array Cell) (cs : List Cell) (h : cs.length = a.size) : setMany a 0 cs = cs.toArray := by
  apply Array.ext_getElem?
  intro j
  rw [getElem?_setMany]
  by_cases hj : j < a.size
  · rw [ite_t ⟨Nat.zero_le _, by omega, hj⟩, Nat.sub_zero, List.getElem?_toArray]
  · rw [ite_f (by omega), Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by simp; omega)]

@[sxc] theorem vc_memset (a : Array Cell) (h : a.size = 48) :
    setMany a 0 (List.replicate 48 (.byte 0)) = VC.zero.arr := by
  rw [setMany_all _ _ (by simp [h])]
  simp only [VC.arr, VC.zero, List.replicate_append_replicate]
  rfl

@[sx, sxd] theorem vc_zero_ok : VC.zero.Ok := by simp [VC.Ok, VC.zero]

/-! ## A `ValueStorage` block -/

/-- `RefCnt` (0), padding (4), `Dtor` (8), `AllocSize` (16), `Elements` (24), the payload (32):
Value.cpp 28-95, with the layout Clang computed. -/
structure SC where
  rc : List Cell
  pad : List Cell
  dtor : List Cell
  asz : List Cell
  elems : List Cell
  payload : List Cell

def SC.arr (s : SC) : Array Cell := (s.rc ++ (s.pad ++ (s.dtor ++ (s.asz ++ (s.elems ++ s.payload))))).toArray

def SC.Ok (s : SC) : Prop :=
  s.rc.length = 4 ∧ s.pad.length = 4 ∧ s.dtor.length = 8 ∧ s.asz.length = 8 ∧ s.elems.length = 8 ∧ 8 ≤ s.payload.length

macro "sc_tac" : tactic => `(tactic| (
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (‹SC.Ok _› : SC.Ok _)
  unfold SC.arr
  first
  | (rw [setMany_toArray _ _ _ (by simp [*] <;> omega)]; congr 1;
     simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le, *])
  | (rw [cellsAt_toArray];
     simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le, *])))

@[sxc, sxd] theorem sc_size (s : SC) (h : s.Ok) : s.arr.size = 32 + s.payload.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; simp [SC.arr, *] <;> omega

@[sxc] theorem sc_set_rc (s : SC) (h : s.Ok) (cs : List Cell) (hc : cs.length = 4) :
    setMany s.arr 0 cs = { s with rc := cs }.arr := by sc_tac
@[sxc] theorem sc_set_dtor (s : SC) (h : s.Ok) (cs : List Cell) (hc : cs.length = 8) :
    setMany s.arr 8 cs = { s with dtor := cs }.arr := by sc_tac
@[sxc] theorem sc_set_asz (s : SC) (h : s.Ok) (cs : List Cell) (hc : cs.length = 8) :
    setMany s.arr 16 cs = { s with asz := cs }.arr := by sc_tac
@[sxc] theorem sc_set_elems (s : SC) (h : s.Ok) (cs : List Cell) (hc : cs.length = 8) :
    setMany s.arr 24 cs = { s with elems := cs }.arr := by sc_tac
@[sxc] theorem sc_set_head (s : SC) (h : s.Ok) (cs : List Cell) (hc : cs.length = 8) :
    setMany s.arr 32 cs = { s with payload := cs ++ s.payload.drop 8 }.arr := by sc_tac

@[sxc, sxd] theorem sc_get_rc (s : SC) (h : s.Ok) : cellsAt s.arr 0 4 = s.rc := by sc_tac
@[sxc, sxd] theorem sc_get_dtor (s : SC) (h : s.Ok) : cellsAt s.arr 8 8 = s.dtor := by sc_tac
@[sxc, sxd] theorem sc_get_asz (s : SC) (h : s.Ok) : cellsAt s.arr 16 8 = s.asz := by sc_tac
@[sxc, sxd] theorem sc_get_elems (s : SC) (h : s.Ok) : cellsAt s.arr 24 8 = s.elems := by sc_tac
@[sxc, sxd] theorem sc_get_head (s : SC) (h : s.Ok) : cellsAt s.arr 32 8 = s.payload.take 8 := by sc_tac

/-- The JIT writing byte `k` of the payload. -/
@[sxc] theorem sc_set_byte (s : SC) (h : s.Ok) (k : Nat) (hk : k < s.payload.length) (c : Cell) :
    setMany s.arr (32 + k) [c] = { s with payload := s.payload.set k c }.arr := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold SC.arr
  rw [setMany_toArray _ _ _ (by simp [*] <;> omega)]
  congr 1
  rw [List.set_eq_take_append_cons_drop, ite_t (by omega)]
  simp (disch := omega) only [List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le,
    List.append_assoc, List.nil_append, List.cons_append, h1, h2, h3, h4, h5]
  rw [show 32 + k - 4 - 4 - 8 - 8 - 8 = k by omega, show 32 + k + [c].length - 4 - 4 - 8 - 8 - 8 = k + 1 by simp; omega]

/-- `new unsigned char[32 + a]`: uninitialized. -/
def SC.undef (a : Nat) : SC :=
  { rc := List.replicate 4 .undef, pad := List.replicate 4 .undef, dtor := List.replicate 8 .undef,
    asz := List.replicate 8 .undef, elems := List.replicate 8 .undef, payload := List.replicate a .undef }

@[sxc] theorem sc_undef (a : Nat) : Array.replicate (32 + a) Cell.undef = (SC.undef a).arr := by
  simp only [SC.arr, SC.undef, List.replicate_append_replicate, ← List.toArray_replicate]
  congr 2; omega

/-- A freed block that held these cells: a parameter's or a local's, after its function returned. -/
def junk (what : String) (cs : List Cell) : Block := { cells := cs.toArray, live := false, what }

/-- The keys of the globals the functions look up (macros, so that they are the literals). -/
macro "dummyKey" : term => `("_ZZN12_GLOBAL__N_112ValueStorage16getPayloadOffsetEvE5Dummy")
macro "canaryKey" : term => `("_ZN12_GLOBAL__N_112ValueStorage6CanaryE")
macro "litRelease" : term => `("lit:Can't release if reference count is already zero")
macro "litElements" : term => `("lit:We at least should have 1 element in Value")

@[sx, sxd] theorem VC.ok_eq (v : VC) : v.Ok = (v.interp.length = 8 ∧ v.opq.length = 8 ∧ v.data.length = 16 ∧
    v.kind.length = 4 ∧ v.manual.length = 1 ∧ v.pad.length = 11) := nrfl rfl
@[sx, sxd] theorem SC.ok_eq (s : SC) : s.Ok = (s.rc.length = 4 ∧ s.pad.length = 4 ∧ s.dtor.length = 8 ∧
    s.asz.length = 8 ∧ s.elems.length = 8 ∧ 8 ≤ s.payload.length) := nrfl rfl
@[sx] theorem junk_eq (what : String) (cs : List Cell) : junk what cs = { cells := cs.toArray, live := false, what } :=
  nrfl rfl
@[sx, sxd] theorem SC.undef_eq (a : Nat) :
    SC.undef a = ⟨List.replicate 4 .undef, List.replicate 4 .undef, List.replicate 8 .undef,
      List.replicate 8 .undef, List.replicate 8 .undef, List.replicate a .undef⟩ := nrfl rfl

end Diff.Sim
