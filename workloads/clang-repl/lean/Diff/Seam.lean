import Diff.Undo
import Diff.InterpParse
import Diff.ReplLoop
import ClangRepl.Session

/-!
# C13/C14 on the generated `Interpreter::Undo`

The hand replica proves the mechanism for every failed input (`ClangRepl/Ptu.lean`):
`iparse_error_ptus` (a failed parse registers no PTU) and `undo_after_error_ptus` (so `Undo(1)`
drops the previous successful unit), `iparse_error_pending` and `undo_pending` (the failed
input's pending CodeGen items survive).

This file connects the *actual C13/C14 session states* to the translated
`Gen.«clang::Interpreter::Undo»`: the hand state's `PTUs` become the generated list's `TUPart`
pointers, and the generated run's result is proved equal to the hand post-`%undo` state.
-/

namespace Diff

open Cpp

/-- The `TUPart` pointers of a hand state's `PTUs`, as the generated list holds them. -/
def handPtuVals (s : ClangRepl.Interp.State ClangRepl.Session.V) : List Cpp.Val :=
  s.ptus.map (fun p => .ptr 0 (p.tu : Int))

/-- C13's state before `%undo`: after `P` then the failed `a`. -/
def c13Pre : ClangRepl.Interp.State ClangRepl.Session.V :=
  (ClangRepl.Session.session [ClangRepl.Session.declPrintf, ClangRepl.Session.useA]).interp

/-- C13's state after `%undo`. -/
def c13Post : ClangRepl.Interp.State ClangRepl.Session.V :=
  (ClangRepl.Session.session
    [ClangRepl.Session.declPrintf, ClangRepl.Session.useA, ClangRepl.Session.undoCmd]).interp

/-- C14's state before `%undo`: after `P` then `printf("A\n"); 1aap = 42;`. -/
def c14Pre : ClangRepl.Interp.State ClangRepl.Session.V :=
  (ClangRepl.Session.session
    [ClangRepl.Session.declPrintf, ClangRepl.Session.stmtThenError]).interp

/-- C14's state after `%undo`. -/
def c14Post : ClangRepl.Interp.State ClangRepl.Session.V :=
  (ClangRepl.Session.session
    [ClangRepl.Session.declPrintf, ClangRepl.Session.stmtThenError,
     ClangRepl.Session.undoCmd]).interp

/-- C13 before `%undo`: the prelude's PTU (1) and the `printf` declaration's (2). The failed `a`
added no PTU. -/
theorem c13_pre_ptus : tuAddrs (handPtuVals c13Pre) = [1, 2] := by
  decide

/-- The failed `a` added no PTU: `c13Pre.ptus` is the same as after `P` alone. This is the
concrete instance of the general `iparse_error_ptus`. -/
theorem c13_failed_input_added_no_ptu :
    c13Pre.ptus.map (fun p => p.tu) =
      (ClangRepl.Session.session [ClangRepl.Session.declPrintf]).interp.ptus.map
        (fun p => p.tu) := by
  decide

/-- C13 after the hand `%undo`: the `printf` PTU is gone, the prelude's remains. -/
theorem c13_hand_undo :
    c13Post.ptus.map (fun p => (p.tu : Int)) = [1] := by
  decide

/-- **C13 on the generated `Interpreter::Undo`**: run the translated `Undo(1)` on the hand
state's PTUs (`InitPTUSize = 1`). Its remaining TU pointers are exactly the hand post-`%undo`
PTUs: the generated code removes the previous successful unit even though the failed input
registered none. -/
theorem c13_generated_undo :
    (summary (genUndoWith (handPtuVals c13Pre) 1 c13Pre.initPTUSize)).map
      (fun r => r.2.2) = some (c13Post.ptus.map (fun p => (p.tu : Int))) := by
  decide +kernel

/-- The generated run also reports success and the hand state's post-undo size (`1`). -/
theorem c13_generated_ok :
    (summary (genUndoWith (handPtuVals c13Pre) 1 c13Pre.initPTUSize)).map
      (fun r => (r.1, r.2.1)) = some (true, 1) := by
  decide +kernel

/-- C14 before `%undo`: same two PTUs; the failed input's `A\n` is in `pending`. -/
theorem c14_pre_ptus : tuAddrs (handPtuVals c14Pre) = [1, 2] := by
  decide

/-- **The hand `%undo` does not touch `pending`**: the failed input's statement is still there
after the PTU is removed. -/
theorem c14_hand_pending_kept :
    c14Post.pending.map (fun i => (i.tu, i.effect)) =
      c14Pre.pending.map (fun i => (i.tu, i.effect)) := by
  decide

/-- The failed input's pending statement is still `A\n` after `%undo` (the instance of
`iparse_error_pending`/`undo_pending` behind C14). -/
theorem c14_hand_pending_still_A : c14Post.pending.map (fun i => i.effect) = [["A\n"]] := by
  decide

/-- **C14 on the generated `Interpreter::Undo`**: the translated `Undo(1)` on the hand state's
PTUs pops the `printf` unit, and a pending-module marker stored in the incremental parser is
read back unchanged. The failed input's module is not in `PTUs`, and `Undo` only calls
`CleanUpPTU` on `PTUs.back().TUPart` — the previous unit. -/
theorem c14_generated_pending_kept :
    (genUndoPending (handPtuVals c14Pre) (.ptr 0 0x9000)).map
      (fun v => match v with | .ptr b off => (b, off) | _ => (0, -1)) = some (0, 0x9000) := by
  decide +kernel

/-- The generated `Undo` leaves the hand post-undo PTU list, as in C13. -/
theorem c14_generated_undo :
    (summary (genUndoWith (handPtuVals c14Pre) 1 c14Pre.initPTUSize)).map
      (fun r => r.2.2) = some (c14Post.ptus.map (fun p => (p.tu : Int))) := by
  decide +kernel

/-- **C13's parse side on the generated `Interpreter::Parse` slice**: a failed
`IncrementalParser::Parse` returns before `RegisterPTU`, so the failed input adds no PTU. -/
theorem c13_parse_error_registers_no_ptu : parseSliceRun true = some (true, 0) :=
  parse_error_registers_no_ptu

/-- **C13 on generated source**: the generated parse slice takes the error return without
calling `RegisterPTU`, and the generated `Interpreter::Undo(1)` on the prior PTUs removes the
previous successful unit.  The Clang parser oracle supplies the failed input and its output; the
two clang-repl mechanisms are kernel-checked on `GenInterpParse` and `Gen`. -/
theorem gen_c13_undo_after_failed_input :
    parseSliceRun true = some (true, 0) ∧
    (summary (genUndoWith (handPtuVals c13Pre) 1 c13Pre.initPTUSize)).map
      (fun r => r.2.2) = some (c13Post.ptus.map (fun p => (p.tu : Int))) :=
  ⟨c13_parse_error_registers_no_ptu, c13_generated_undo⟩

/-- **C14 on generated source**: the failed parse registers no PTU, and the generated
`Interpreter::Undo(1)` does not touch the incremental parser's pending-module marker.  The
failed statement therefore survives the undo. -/
theorem gen_c14_undo_does_not_clear_pending :
    parseSliceRun true = some (true, 0) ∧
    (genUndoPending (handPtuVals c14Pre) (.ptr 0 0x9000)).map
      (fun v => match v with | .ptr b off => (b, off) | _ => (0, -1)) = some (0, 0x9000) :=
  ⟨c13_parse_error_registers_no_ptu, c14_generated_pending_kept⟩

/-! ## C12: `%undo` after a blank line -/

/-- The hand session state after `int a = 1; a` and the blank input. -/
def blankPre : ClangRepl.Interp.State ClangRepl.Session.V :=
  (ClangRepl.Session.session ["int a = 1; a", ""]).interp

/-- The hand session state after the following `%undo`. -/
def blankPost : ClangRepl.Interp.State ClangRepl.Session.V :=
  (ClangRepl.Session.session ["int a = 1; a", "", "%undo"]).interp

/-- The three prelude/declaration/blank PTUs. -/
theorem blank_pre_ptus : tuAddrs (handPtuVals blankPre) = [1, 2, 3] := by
  decide

/-- The blank line's PTU is the one removed; the prelude and `int a = 1` remain. -/
theorem blank_post_ptus :
    blankPost.ptus.map (fun p => (p.tu : Int)) = [1, 2] := by
  decide

/-- **The generated `Interpreter::Undo(1)` removes the blank line's PTU**, leaving the
declaration's PTU in place (the hand state's post-undo list). -/
theorem blank_generated_undo :
    (summary (genUndoWith (handPtuVals blankPre) 1 blankPre.initPTUSize)).map
      (fun r => r.2.2) = some (blankPost.ptus.map (fun p => (p.tu : Int))) := by
  decide +kernel

/-- **C12 on generated source**: the actual loop turns the blank line into `ParseAndExecute("")`,
the successful parse registers a PTU, and the generated `Interpreter::Undo(1)` removes that blank
PTU while leaving the declaration's.  The interpreter's output (`a` still prints 1) is the
Clang/Sema oracle; the driver, parse-registration, and undo mechanisms are generated. -/
theorem gen_undo_after_blank_line :
    (replLoopRun [" ", "%quit"] = some ["run:"]) ∧
    (rlLogActions ((replLoopRun ["int a = 1; a", "", "%undo", "a"]).getD []) =
      ClangRepl.actions ["int a = 1; a", "", "%undo", "a"]) ∧
    (parseSliceRun false = some (false, 1)) ∧
    (summary (genUndoWith (handPtuVals blankPre) 1 blankPre.initPTUSize)).map
      (fun r => r.2.2) = some (blankPost.ptus.map (fun p => (p.tu : Int))) :=
  ⟨repl_loop_blank, repl_loop_blank_undo, parse_ok_registers_ptu, blank_generated_undo⟩

end Diff
