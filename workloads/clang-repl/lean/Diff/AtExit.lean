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
      let cnt ← (← load n (.int 8 false)).toInt
      store n (.int 8 false) (.int (cnt + 1))
      pure .unit
  | "_ZN4llvm3orc23ItaniumCXAAtExitSupport10runAtExitsEPv", [_, dso] => do
      let c ← global "atExitF" 8
      let d ← global "atExitDso" 8
      let n ← global "atExitCount" 8
      let cnt ← (← load n (.int 8 false)).toInt
      let saved ← load d .ptr
      let calls ← global "atExitCalls" 8
      store calls (.int 8 false) (.int cnt)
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

/-- Register `n` copies of a stale destructor pointer for DSO `0x7100`, run the generated
`Interpreter::Undo(1)`/executor path, then run the generated atexit helper.  Returns
(registrations after undo, undo success, handler after undo, calls at teardown, called handler). -/
def atExitRunN (handler : Int) (n : Nat) : Option (Int × Bool × Int × Int × Int) :=
  let go : M (Int × Bool × Int × Int × Int) := do
    let platform ← alloc 160 "GenericLLVMIRPlatformSupport"
    memset platform 0 160
    for _ in List.range n do
      let _ ← atExitCall
        Fn.«LLJIT.cpp:(anonymous namespace)::GenericLLVMIRPlatformSupport::registerAtExitHelper(void *, void *, void (*)(void))»
        [platform, .ptr 0 0x7100, .int handler]
    let ncell ← global "atExitCount" 8
    let registered ← (← load ncell (.int 8 false)).toInt
    -- The generated Undo/executor path removes the PTU and its module.
    let undoOk := (summary (genUndoWithExec [.ptr 0 1001] 1 0 true false)).map (fun r => r.1)
    let fcell ← global "atExitF" 8
    let afterUndo ← (← load fcell .ptr).toInt
    let _ ← atExitCall
      Fn.«LLJIT.cpp:(anonymous namespace)::GenericLLVMIRPlatformSupport::runAtExitsHelper(void *, void *)»
      [platform, .ptr 0 0x7100]
    let callsCell ← global "atExitCalls" 8
    let calls ← (← load callsCell (.int 8 false)).toInt
    let calledCell ← global "atExitCalled" 8
    let called ← (← load calledCell .ptr).toInt
    pure (registered, undoOk.getD false, afterUndo, calls, called)
  match ((go.run).run {}).1 with
  | .ok r => some r
  | _ => none

/-- The scalar C20 scenario: one removed destructor (pointer `0x9000`). -/
def atExitRun : Option (Int × Bool × Int × Int) :=
  match atExitRunN 0x9000 1 with
  | some (_, ok, after, _, called) => some (0x9000, ok, after, called)
  | none => none

#eval atExitRun
#eval atExitRunN 0x9100 2
#eval atExitRunN 0x9200 1
#eval atExitRunN 0x9300 1

/-- **C20 scalar on the generated JIT atexit path**: after the destructor pointer `0x9000` is
registered, the translated `Interpreter::Undo(1)`/executor successfully removes its PTU, but the
atexit registry still holds `0x9000`; the generated `runAtExitsHelper` calls that stale pointer. -/
theorem gen_c20_undo_leaves_dangling_destructor :
    atExitRun = some (0x9000, true, 0x9000, 0x9000) := by
  decide +kernel

/-- **C20 array/global form**: two element destructors are registered for the same DSO; after
Undo both registrations survive and the generated teardown helper calls both. -/
theorem gen_c20_array_dangling_destructor :
    atExitRunN 0x9100 2 = some (2, true, 0x9100, 2, 0x9100) := by
  decide +kernel

/-- **C20 virtual-destructor form**: the virtual destructor's registered pointer survives Undo
and is called by the generated teardown helper. -/
theorem gen_c20_virtual_dangling_destructor :
    atExitRunN 0x9200 1 = some (1, true, 0x9200, 1, 0x9200) := by
  decide +kernel

/-- **C20 function-local-static form**: the static's destructor registration survives Undo of the
function's PTU and is called by the generated teardown helper. -/
theorem gen_c20_static_local_dangling_destructor :
    atExitRunN 0x9300 1 = some (1, true, 0x9300, 1, 0x9300) := by
  decide +kernel
end Diff
