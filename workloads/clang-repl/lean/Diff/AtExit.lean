import GenJIT.Run
import Diff.Undo

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

/-!
# C20: a dangling JIT atexit destructor after `%undo`

`GenJIT` contains the actual `LLJIT.cpp` atexit helpers.  `registerAtExitHelper` forwards to
`ItaniumCXAAtExitSupport::registerAtExit`, which stores `{F, Ctx}` in the platform's
`AtExitRecords` map; `runAtExitsHelper` forwards to `runAtExits`, which calls the stored function
pointers.  The map itself is a libstdc++/LLVM container outside the generated slice, so this
harness records its registrations explicitly.

The scenario is C20: a global's destructor is registered for the PTU's DSO handle, then
`Interpreter::Undo(1)` removes the PTU and its module (via the generated Undo/executor harness).
The atexit registration is not removed.  At interpreter destruction, the generated
`runAtExitsHelper` calls the stale pointer — the removed destructor code.
-/

namespace Diff

open Cpp GenJIT

/-- The external `ItaniumCXAAtExitSupport` registry used by the generated helpers. -/
def atExitExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZN4llvm3orc23ItaniumCXAAtExitSupport14registerAtExitEPFvPvES2_S2_", [_, f, _, dso] => do
      let c ← global "atExitF" 8
      let d ← global "atExitDso" 8
      let n ← global "atExitCount" 8
      store c .ptr f
      store d .ptr dso
      store n (.int 8 false) (.int 1)
      pure .unit
  | "_ZN4llvm3orc23ItaniumCXAAtExitSupport10runAtExitsEPv", [_, dso] => do
      let c ← global "atExitF" 8
      let d ← global "atExitDso" 8
      let n ← global "atExitCount" 8
      let cnt ← (← load n (.int 8 false)).toInt
      let saved ← load d .ptr
      if cnt != 0 && (← valEq saved dso) then do
        let f ← load c .ptr
        let called ← global "atExitCalled" 8
        store called .ptr f
        event "atexitCall" [f]
        store n (.int 8 false) (.int 0)
      else pure ()
      pure .unit
  | "__assert_fail", _ => pure .unit
  | "__builtin_expect", [v, _] => pure v
  | _, _ => fault s!"unmodeled atexit ext: {name} / {args.length}"

def atExitCall (f : Fn) (args : List Val) : M Val := GenJIT.run atExitExt 4000 f args

/-- Register the removed module's destructor (pointer `0x9000`) for DSO `0x7100`, run the
generated `Interpreter::Undo(1)`/executor path, then run the generated atexit helper.  Returns
(registered handler, undo success, handler after undo, handler called at teardown). -/
def atExitRun : Option (Int × Bool × Int × Int) :=
  let go : M (Int × Bool × Int × Int) := do
    let platform ← alloc 160 "GenericLLVMIRPlatformSupport"
    memset platform 0 160
    let _ ← atExitCall
      Fn.«LLJIT.cpp:(anonymous namespace)::GenericLLVMIRPlatformSupport::registerAtExitHelper(void *, void *, void (*)(void))»
      [platform, .ptr 0 0x7100, .ptr 0 0x9000]
    let c ← global "atExitF" 8
    let registered ← (← load c .ptr).toInt
    -- The generated Undo/executor path removes the PTU and its module.
    let undoOk := (summary (genUndoWithExec [.ptr 0 1001] 1 0 true false)).map (fun r => r.1)
    let afterUndo ← (← load c .ptr).toInt
    let _ ← atExitCall
      Fn.«LLJIT.cpp:(anonymous namespace)::GenericLLVMIRPlatformSupport::runAtExitsHelper(void *, void *)»
      [platform, .ptr 0 0x7100]
    let cc ← global "atExitCalled" 8
    let called ← (← load cc .ptr).toInt
    pure (registered, undoOk.getD false, afterUndo, called)
  match ((go.run).run {}).1 with
  | .ok r => some r
  | _ => none

#eval atExitRun

/-- **C20 on the generated JIT atexit path**: after the destructor pointer `0x9000` is registered,
the translated `Interpreter::Undo(1)`/executor successfully removes its PTU (the generated Undo
result is `true`), but the atexit registry still holds `0x9000`; the generated
`runAtExitsHelper` then calls that stale pointer. -/
theorem gen_c20_undo_leaves_dangling_destructor :
    atExitRun = some (0x9000, true, 0x9000, 0x9000) := by
  decide +kernel

end Diff
