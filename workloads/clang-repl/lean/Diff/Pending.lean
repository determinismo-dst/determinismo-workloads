import Diff.Print
import Diff.InterpParse

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-!
# A statement before a parse error runs with the next input

`statement-before-error-runs-later` is the generated `IncrementalParser` /
`IncrementalAction` side of fail.cpp: a statement before an error is already in CodeGen's
module when the parse fails.  The failed parse takes the early return and never calls
`RegisterPTU` (`Diff.InterpParse`), so that module is not released or discarded.  On the next
successful input, `RegisterPTU` calls `IncrementalAction::GenModule`, which releases the pending
module, and `Interpreter::Execute` passes the resulting PTU to the executor's `addModule`.

CodeGen and the executor are opaque external pointers: this proves the ownership/execution path
around them, with the pending module represented by pointer `0x9000`.
-/

namespace Diff

open Cpp Gen

/-- The external calls of `GenModule`, `RegisterPTU`, and `Execute` on the pending path. -/
def pendingExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  -- IncrementalAction::getCodeGen
  | "_ZNKSt10unique_ptrIN5clang14FrontendActionESt14default_deleteIS1_EE3getEv", [p] =>
      load p .ptr
  | "_ZNK5clang14FrontendAction12hasIRSupportEv", _ => pure (.int 1)
  | "_ZNK5clang13CodeGenAction16getCodeGeneratorEv", _ => pure (.ptr 0 0x6000)
  | "_ZN5clang13CodeGenerator13ReleaseModuleEv", [_, sret] => do
      store sret .ptr (.ptr 0 0x9000); pure sret
  | "_ZN5clang13CodeGenerator11StartModuleEN4llvm9StringRefERNS1_11LLVMContextE", _ =>
      pure .unit
  | "_ZNK4llvm6Module10getContextEv", [_] => pure (.ptr 0 0x5000)
  -- generated IncrementalAction calls reached through the ext boundary
  | "_ZN5clang17IncrementalAction9GenModuleEv", [a, sret] =>
      call "_ZN5clang17IncrementalAction9GenModuleEv" [a, sret]
  | "_ZNK5clang17IncrementalAction10getCodeGenEv", [a] =>
      call "_ZNK5clang17IncrementalAction10getCodeGenEv" [a]
  -- the PTU list
  | "_ZNSt8__detail15_List_node_base7_M_hookEPS0_", [node, prev] => do
      let next ← load prev .ptr
      store node .ptr next
      store (← ptrAdd node 8) .ptr prev
      store (← ptrAdd next 8) .ptr node
      store prev .ptr node
      pure .unit
  | "_Znwm", [n] | "_Znam", [n] | "__builtin_operator_new", [n] =>
      alloc (← n.toInt).toNat "operator new"
  | "_ZdlPv", [_] | "_ZdaPv", [_] => pure .unit
  -- Interpreter::Execute
  | "_ZNKSt10unique_ptrIN4llvm6ModuleESt14default_deleteIS1_EEcvbEv", [p] => do
      let q ← load p .ptr; pure (ofBool (!(← valEq q .null)))
  | "_ZNKSt10unique_ptrIN5clang19IncrementalExecutorESt14default_deleteIS1_EEcvbEv", [p] => do
      let q ← load p .ptr; pure (ofBool (!(← valEq q .null)))
  | "_ZNKSt10unique_ptrIN5clang19IncrementalExecutorESt14default_deleteIS1_EEptEv", [p] =>
      load p .ptr
  | "_ZN5clang19IncrementalExecutor9addModuleERNS_22PartialTranslationUnitE", [_, err, ptu] => do
      let m ← load (← ptrAdd ptu 8) .ptr
      event "addModule" [m]
      let fails := match (← get).extState.lookup "addModuleFails" with
        | some (.int 1) => true
        | _ => false
      if fails then store err .ptr (.ptr 0 0xdead) else store err .ptr .null
      pure .unit
  | "_ZNK5clang19IncrementalExecutor8runCtorsEv", [_, err] => do
      event "runCtors" []
      store err .ptr .null; pure .unit
  | "_ZN4llvm5ErrorD1Ev", _ => pure .unit
  | "_ZNSt17reference_wrapperIN5clang22PartialTranslationUnitEED1Ev", _ => pure .unit
  | "_ZN4llvm8ExpectedIRN5clang22PartialTranslationUnitEEUt_D1Ev", _ => pure .unit
  | "_ZN4llvm8ExpectedIRN5clang22PartialTranslationUnitEED1Ev", _ => pure .unit
  -- libc
  | "__builtin_memcpy", [d, s, n] | "memcpy", [d, s, n] => do
      memcpy d s (← n.toInt).toNat; pure d
  | "memset", [d, c, n] => do memset d (← c.toInt) (← n.toInt).toNat; pure d
  | "__builtin_is_constant_evaluated", [] => pure (.int 0)
  | "__builtin_strlen", [p] | "strlen", [p] => do
      let s ← readCString p; pure (.int s.length)
  | "__builtin_expect", [v, _] => pure v
  | "__assert_fail", _ => pure .unit
  | _, _ => fault s!"unmodeled pending ext: {name} / {args.length}"

def pendingCall (f : Fn) (args : List Val) : M Val := Gen.run pendingExt 30000 f args

/-- A fake IncrementalAction whose wrapped CodeGenAction and CodeGenerator are pointers. -/
def mkAction : M Val := do
  let action ← alloc 200 "IncrementalAction"
  memset action 0 200
  let wrapped ← alloc 16 "FrontendAction"
  memset wrapped 0 16
  store wrapped .ptr (.vt "clang::FrontendAction")
  store (← ptrAdd action 104) .ptr wrapped
  pure action

/-- A fake IncrementalParser with a real empty `std::list<PartialTranslationUnit>` reference at
+48 and the action at +40. -/
def mkParser (action : Val) : M Val := do
  let parser ← alloc 64 "IncrementalParser"
  memset parser 0 64
  let lst ← alloc 24 "PTU list"
  memset lst 0 24
  store lst .ptr lst
  store (← ptrAdd lst 8) .ptr lst
  store (← ptrAdd lst 16) (.int 8 false) (.int 0)
  store (← ptrAdd parser 48) .ptr lst
  store (← ptrAdd parser 40) .ptr action
  pure parser

/-- Run generated `IncrementalAction::GenModule`: it releases the pending CodeGen module. -/
def genModuleRun : Option Int :=
  let go : M Int := do
    let action ← mkAction
    let sret ← alloc 8 "moduleU"
    let _ ← pendingCall Fn.«clang::IncrementalAction::GenModule()» [action, sret]
    (← load sret .ptr).toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | _ => none

/-- Run generated `IncrementalParser::RegisterPTU` with an empty module: it calls
`GenModule` and stores the released pending module in the new PTU. -/
def registerPTURun : Option Int :=
  let go : M Int := do
    let action ← mkAction
    let parser ← mkParser action
    let moduleU ← alloc 8 "moduleU"
    store moduleU .ptr .null
    let ptu ← pendingCall
      Fn.«clang::IncrementalParser::RegisterPTU(TranslationUnitDecl *, std::unique_ptr<llvm::Module>)»
      [parser, .ptr 0 0x7000, moduleU]
    (← load (← ptrAdd ptu 8) .ptr).toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | _ => none

/-- Run generated `Interpreter::Execute` on a PTU whose module is the pending one; the
executor's `addModule` receives the module pointer. -/
def executeRun : Option Int :=
  let go : M Int := do
    let interp ← alloc 96 "Interpreter"
    memset interp 0 96
    let exec ← alloc 16 "Executor"
    memset exec 0 16
    store (← ptrAdd interp 32) .ptr exec
    let ptu ← alloc 16 "PTU"
    memset ptu 0 16
    store (← ptrAdd ptu 8) .ptr (.ptr 0 0x9000)
    let err ← alloc 8 "Error"
    let _ ← pendingCall Fn.«clang::Interpreter::Execute(PartialTranslationUnit &)» [interp, err, ptu]
    let w ← get
    match w.events.toList.find? (fun e => e.what == "addModule") with
    | some e => match e.args with | [.ptr _ off] => pure off | _ => pure (-2)
    | none => pure (-1)
  match ((go.run).run {}).1 with
  | .ok n => some n
  | _ => none

#eval genModuleRun
#eval registerPTURun
#eval executeRun
/-- Run the generated `Interpreter::Execute` and report the returned error's address, how many
times `addModule` ran, and how many times `runCtors` ran.  `addModuleFails` makes the executor's
`addModule` return the opaque error `0xdead` (the JIT's missing-symbol error). -/
def executeCountsRun (addModuleFails : Bool) : Option (Int × Nat × Nat) :=
  let go : M (Int × Nat × Nat) := do
    let interp ← alloc 96 "Interpreter"
    memset interp 0 96
    let exec ← alloc 16 "Executor"
    memset exec 0 16
    store (← ptrAdd interp 32) .ptr exec
    let ptu ← alloc 16 "PTU"
    memset ptu 0 16
    store (← ptrAdd ptu 8) .ptr (.ptr 0 0x9000)
    let err ← alloc 8 "Error"
    let _ ← pendingCall Fn.«clang::Interpreter::Execute(PartialTranslationUnit &)» [interp, err, ptu]
    let e ← (← load err .ptr).toInt
    let evs := (← get).events.toList
    let add := evs.filter (fun e => e.what == "addModule") |>.length
    let ctor := evs.filter (fun e => e.what == "runCtors") |>.length
    pure (e, add, ctor)
  let w : World := if addModuleFails then { ({} : World) with extState := [("addModuleFails", .int 1)] } else {}
  match ((go.run).run w).1 with
  | .ok r => some r
  | _ => none

#eval executeCountsRun true
#eval executeCountsRun false

/-- The pending CodeGen module is released by the generated `GenModule`. -/
theorem gen_module_releases_pending : genModuleRun = some 0x9000 := by
  decide +kernel

/-- The generated `RegisterPTU` calls `GenModule` and stores the pending module in the new PTU. -/
theorem gen_register_stores_pending : registerPTURun = some 0x9000 := by
  decide +kernel

/-- The generated `Interpreter::Execute` passes the PTU's pending module to `addModule`. -/
theorem gen_execute_adds_pending : executeRun = some 0x9000 := by
  decide +kernel

/-- **C2 on generated source**: a failed parse never calls `RegisterPTU` (so the pending module
is not released or discarded), and the next input's `RegisterPTU` -> `GenModule` releases the
pending CodeGen module and `Interpreter::Execute` hands it to the executor.  `0x9000` is the
opaque pending module; CodeGen and the executor are the external boundary. -/
theorem gen_statement_before_error_runs_later :
    (parseSliceRun true = some (true, 0)) ∧
    genModuleRun = some 0x9000 ∧
    registerPTURun = some 0x9000 ∧
    executeRun = some 0x9000 :=
  ⟨parse_error_registers_no_ptu, gen_module_releases_pending,
   gen_register_stores_pending, gen_execute_adds_pending⟩

/-- **The JIT's `addModule` failure aborts the generated `Execute` before `runCtors`**: the opaque
error is returned and the constructor pass is skipped.  This is the generated control flow every
missing-helper materialization failure takes; the specific missing-symbol error is the external
JIT boundary. -/
theorem gen_execute_addModule_error_skips_ctors :
    executeCountsRun true = some (0xdead, 1, 0) := by
  decide +kernel

/-- The control: a successful `addModule` runs the constructor pass and returns success. -/
theorem gen_execute_addModule_ok_runs_ctors :
    executeCountsRun false = some (0, 1, 1) := by
  decide +kernel

end Diff
