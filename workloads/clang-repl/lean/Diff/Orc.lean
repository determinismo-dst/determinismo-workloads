import Diff.Overload

/-!
# C98 on the generated `OrcIncrementalExecutor::addModule`

`OrcIncrementalExecutor.cpp` 60-66 is already translated into `Gen`. This harness runs that
generated body with a fake `LLJIT`/`JITDylib` and records the three ORC calls it makes:

```
getMainJITDylib
createResourceTracker
addIRModule
```

So every PTU's module is added with a resource tracker created on the **main** JITDylib, which is
the clang-repl side of C98. The symbol-binding half (a lazy call stub patched on first use is not
updated by a later strong `operator new` definition) is inside LLVM's ORC/JITLink library, which
cpp2lean treats as external; `ClangRepl.NewReplacement` is that explicit external model.
-/

namespace Diff

open Cpp Gen

/-- Append `s` to the C98 event trace. -/
def orcEvent (s : String) : M Unit := do
  let w ← get
  let ev := match w.extState.lookup "orcEvent" with
    | some (.fn t) => t
    | _ => ""
  let ev := if ev == "" then s else ev ++ "," ++ s
  set { w with extState := ("orcEvent", .fn ev) :: w.extState.filter (fun p => p.1 != "orcEvent") }

/-- The ORC calls reached by the generated `addModule`. -/
def orcExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  match name, args with
  | "_ZN4llvm3orc5LLJIT15getMainJITDylibEv", _ => do
      orcEvent "getMainJITDylib"
      fakePtr "dylib"
  | "_ZN4llvm3orc8JITDylib21createResourceTrackerEv", [_, sret] => do
      orcEvent "createResourceTracker"
      let rt ← fakePtr "rt"
      store sret .ptr rt
      pure sret
  | "_ZN4llvm3orc5LLJIT11addIRModuleENS_18IntrusiveRefCntPtrINS0_15ResourceTrackerEEENS0_16ThreadSafeModuleE",
      [_lljit, sret, _rt, _tsm] => do
      orcEvent "addIRModule"
      store sret .ptr .null
      pure sret
  | "_ZN4llvm3orc16ThreadSafeModuleC1ESt10unique_ptrINS_6ModuleESt14default_deleteIS3_EENS0_17ThreadSafeContextE",
      [tsm, modulePtr, _ctx] => do
      store tsm .ptr (← load modulePtr .ptr)
      pure .unit
  | "_ZN4llvm3orc17ThreadSafeContextC1ERKS1_", _ => pure .unit
  | "_ZN4llvm3orc16ThreadSafeModuleD1Ev", _ => pure .unit
  | "_ZN4llvm3orc17ThreadSafeContextD1Ev", _ => pure .unit
  | "__assert_fail", _ => pure .unit
  | _, _ => printExt call name args

/-- The `call` boundary for the generated `addModule`: container/RAII handles are faked; the
generated statement sequence is not. -/
def orcCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | Fn.«std::unique_ptr<llvm::orc::LLJIT>::operator->()» => fakePtr "lljit"
  | Fn.«llvm::DenseMapBase<llvm::DenseMap<const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>>, const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>, llvm::DenseMapInfo<const clang::PartialTranslationUnit *>, llvm::detail::DenseMapPair<const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>>>::operator[](const struct clang::PartialTranslationUnit *&&)» =>
      fakePtr "slot"
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::operator=(IntrusiveRefCntPtr<class llvm::orc::ResourceTracker>)» => do
      let dst := arg args 0
      let src := arg args 1
      store dst .ptr (← load src .ptr)
      pure dst
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::IntrusiveRefCntPtr(const IntrusiveRefCntPtr<class llvm::orc::ResourceTracker> &)» => do
      let dst := arg args 0
      let src := arg args 1
      store dst .ptr (← load src .ptr)
      pure dst
  | Fn.«std::unique_ptr<llvm::Module>::unique_ptr(unique_ptr<class llvm::Module> &&)» => do
      let dst := arg args 0
      let src := arg args 1
      store dst .ptr (← load src .ptr)
      pure dst
  | Fn.«std::unique_ptr<llvm::Module>::~unique_ptr()» => pure .unit
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::~IntrusiveRefCntPtr()» => pure .unit
  | Fn.«llvm::Error::~Error()» => pure .unit
  | Fn.«llvm::DenseMap<const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>>::~DenseMap()» => pure .unit
  | Fn.«std::unique_ptr<llvm::orc::LLJIT>::~unique_ptr()» => pure .unit
  | .ext name => Gen.run orcExt 4000 (.ext name) args
  | _ => pure (.int 0)

/-- Run the generated `addModule` on a fake main JITDylib and return the ORC trace. -/
def genAddModuleTrace : Option String :=
  let go : M String := do
    let this ← alloc 64 "OrcIncrementalExecutor"
    memset this 0 64
    let ptu ← alloc 32 "PartialTranslationUnit"
    memset ptu 0 32
    let module ← alloc 16 "Module"
    memset module 0 16
    let lljit ← alloc 16 "LLJIT"
    memset lljit 0 16
    let dylib ← alloc 16 "JITDylib"
    memset dylib 0 16
    let rt ← alloc 16 "ResourceTracker"
    memset rt 0 16
    let slot ← alloc 16 "ResourceTrackers slot"
    memset slot 0 16
    let ctx ← alloc 16 "ThreadSafeContext"
    memset ctx 0 16
    store (← ptrAdd this 8) .ptr lljit
    store (← ptrAdd this 16) .ptr ctx
    store (← ptrAdd ptu 8) .ptr module
    let w ← get
    set { w with extState :=
      [("lljit", lljit), ("dylib", dylib), ("rt", rt), ("slot", slot)] ++ w.extState }
    let sret ← alloc 8 "Error"
    let _ ← Gen.«clang::OrcIncrementalExecutor::addModule(PartialTranslationUnit &)»
      orcCall 4000 [this, sret, ptu]
    match (← get).extState.lookup "orcEvent" with
    | some (.fn s) => pure s
    | _ => pure ""
  match ((go.run).run ({} : World)).1 with
  | .ok s => some s
  | .error _ => none

/-- The generated `addModule` creates the resource tracker on the main JITDylib and passes it to
`addIRModule`; this is the clang-repl side of C98. -/
theorem gen_addModule_creates_main_rt :
    genAddModuleTrace = some "getMainJITDylib,createResourceTracker,addIRModule" := by
  decide +kernel

end Diff
