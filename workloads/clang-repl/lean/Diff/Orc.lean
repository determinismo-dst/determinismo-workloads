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

/-! ## C24: `%undo` leaves a function pointer, and the next PTU reuses its code address

The `OrcIncrementalExecutor` bodies (`addModule`/`removeModule`) are generated.  What is external
is the ORC/JITLink memory manager (which block it hands out) and the machine code's return value;
both are explicit models below.  The generated control flow decides when a tracker is created,
when `ResourceTracker::remove` frees the block, and when the next module is added to the same
address. -/
/-- C24's external JITLink/JIT executor boundary: the `LLJIT`/ORC calls the generated
`OrcIncrementalExecutor` bodies make.  The block allocator hands out a code block per resource
tracker and reuses a block after `ResourceTracker::remove`; `addIRModule` materializes the
current PTU's code word at that block's address. -/
def c24Ext (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZN4llvm3orc5LLJIT15getMainJITDylibEv", [_] => pure (.ptr 0 0x8000)
  | "_ZN4llvm3orc8JITDylib21createResourceTrackerEv", [_, sret] => do
      let free ← global "reuseFree" 8
      let fp ← load free .ptr
      let base ← if samePtr fp .null then alloc 64 "code block" else pure fp
      store free .ptr .null
      let tr ← alloc 16 "ResourceTracker"
      store (← ptrAdd tr 0) .ptr base
      store (← ptrAdd tr 8) (.int 8 false) (.int 1)
      let slot ← global "reuseSlot" 8
      store slot .ptr tr
      store sret .ptr tr
      pure sret
  | "_ZN4llvm3orc15ResourceTracker6removeEv", [tr, err] => do
      let base ← load (← ptrAdd tr 0) .ptr
      let free ← global "reuseFree" 8
      store free .ptr base
      store err .ptr .null
      pure err
  | "_ZN4llvm3orc5LLJIT11addIRModuleENS_18IntrusiveRefCntPtrINS0_15ResourceTrackerEEENS0_16ThreadSafeModuleE",
      [_lljit, sret, rt, _tsm] => do
      let tr ← load rt .ptr
      let base ← load (← ptrAdd tr 0) .ptr
      let code ← (← load (← global "reuseCode" 8) (.int 8 false)).toInt
      store base (.int 8 false) (.int code)
      let last ← global "reuseLastBase" 8
      store last .ptr base
      store sret .ptr .null
      pure sret
  | "_ZN4llvm3orc16ThreadSafeModuleC1ESt10unique_ptrINS_6ModuleESt14default_deleteIS3_EENS0_17ThreadSafeContextE",
      [tsm, modulePtr, _ctx] => do
      store tsm .ptr (← load modulePtr .ptr)
      pure .unit
  | "_ZN4llvm3orc17ThreadSafeContextC1ERKS1_", _ => pure .unit
  | "_ZN4llvm3orc16ThreadSafeModuleD1Ev", _ => pure .unit
  | "_ZN4llvm3orc17ThreadSafeContextD1Ev", _ => pure .unit
  | "_ZN4llvm5Error7successEv", [sret] => do store sret .ptr .null; pure sret
  | "_ZN4llvm5ErrorC1EOS0_", [dst, src] => do memcpy dst src 8; pure dst
  | "_ZN4llvm5ErrorD1Ev", _ => pure .unit
  | "_ZN4llvm5ErrorcvbEv", [this] => do
      let p ← load this .ptr
      pure (.int (if samePtr p .null then 0 else 1))
  | "_ZN4llvm5Error15assertIsCheckedEv", _ => pure .unit
  | "__assert_fail", _ => pure .unit
  | __builtin_expect, [v, _] => pure v
  | _, _ => fault s!"unmodeled C24 ext: {name} / {args.length}"

/-- The `call` boundary for the generated `addModule`/`removeModule`: container and RAII
handles are explicit stubs; every other call is a `c24Ext` boundary. -/
def c24Call (f : Fn) (args : List Val) : M Val :=
  match f with
  | Fn.«std::unique_ptr<llvm::orc::LLJIT>::operator->()» => load (arg args 0) .ptr
  | Fn.«std::unique_ptr<llvm::Module>::unique_ptr(unique_ptr<class llvm::Module> &&)» => do
      let dst := arg args 0
      let src := arg args 1
      store dst .ptr (← load src .ptr)
      pure dst
  | Fn.«std::unique_ptr<llvm::Module>::~unique_ptr()» => pure .unit
  | Fn.«std::unique_ptr<llvm::orc::LLJIT>::~unique_ptr()» => pure .unit
  | Fn.«llvm::DenseMapBase<llvm::DenseMap<const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>>, const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>, llvm::DenseMapInfo<const clang::PartialTranslationUnit *>, llvm::detail::DenseMapPair<const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>>>::operator[](const struct clang::PartialTranslationUnit *&&)» =>
      global "reuseSlot" 8
  | Fn.«llvm::DenseMapBase<llvm::DenseMap<const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>>, const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>, llvm::DenseMapInfo<const clang::PartialTranslationUnit *>, llvm::detail::DenseMapPair<const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>>>::erase(const struct clang::PartialTranslationUnit *const &)» =>
      pure (.int 0)
  | Fn.«llvm::DenseMap<const clang::PartialTranslationUnit *, llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>>::~DenseMap()» => pure .unit
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::IntrusiveRefCntPtr(const IntrusiveRefCntPtr<class llvm::orc::ResourceTracker> &)» => do
      let dst := arg args 0
      let src := arg args 1
      store dst .ptr (← load src .ptr)
      pure dst
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::IntrusiveRefCntPtr(IntrusiveRefCntPtr<class llvm::orc::ResourceTracker> &&)» => do
      let dst := arg args 0
      let src := arg args 1
      store dst .ptr (← load src .ptr)
      pure dst
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::operator=(IntrusiveRefCntPtr<class llvm::orc::ResourceTracker>)» => do
      let dst := arg args 0
      let src := arg args 1
      store dst .ptr (← load src .ptr)
      pure dst
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::operator bool()» => do
      let p ← load (arg args 0) .ptr
      pure (.int (if samePtr p .null then 0 else 1))
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::operator->()» => load (arg args 0) .ptr
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::~IntrusiveRefCntPtr()» => pure .unit
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::retain()» => pure .unit
  | Fn.«llvm::IntrusiveRefCntPtr<llvm::orc::ResourceTracker>::release()» => pure (.int 0)
  | Fn.«llvm::Error::operator bool()» => do
      let p ← load (arg args 0) .ptr
      pure (.int (if samePtr p .null then 0 else 1))
  | Fn.«llvm::Error::success()» => do
      let sret := arg args 0
      store sret .ptr .null
      pure sret
  | Fn.«llvm::Error::Error(Error &&)» => do
      let dst := arg args 0
      let src := arg args 1
      memcpy dst src 8
      pure dst
  | Fn.«llvm::Error::~Error()» => pure .unit
  | Fn.«llvm::ErrorSuccess::~ErrorSuccess() [implicit]» => pure .unit
  | .ext name => c24Ext name args
  | _ => fault s!"unmodeled C24 call: {repr f}"

def c24MkExec : M Val := do
  let exec ← alloc 64 "OrcIncrementalExecutor"
  memset exec 0 64
  let lljit ← alloc 16 "LLJIT"
  memset lljit 0 16
  store (← ptrAdd exec 8) .ptr lljit
  pure exec

def c24MkPTU (module : Val) : M Val := do
  let ptu ← alloc 32 "PartialTranslationUnit"
  memset ptu 0 32
  store (← ptrAdd ptu 8) .ptr module
  pure ptu

def c24AddModule (exec ptu : Val) : M Unit := do
  let sret ← alloc 8 "Error"
  let _ ← Gen.«clang::OrcIncrementalExecutor::addModule(PartialTranslationUnit &)»
    c24Call 4000 [exec, sret, ptu]
  pure ()

def c24RemoveModule (exec ptu : Val) : M Unit := do
  let sret ← alloc 8 "Error"
  let _ ← Gen.«clang::OrcIncrementalExecutor::removeModule(PartialTranslationUnit &)»
    c24Call 4000 [exec, sret, ptu]
  pure ()

/-- Execute the code a `void *` global points at.  The instruction semantics are the external
machine-code boundary; the pointer and the materialized word are real heap state. -/
def c24IndirectCall : M Int := do
  let gp ← global "reuseGp" 8
  let addr ← load gp .ptr
  let code ← load addr (.int 8 false)
  pure (← code.toInt)

/-- The C24 scenario: add module `f` (code word 42), save its address in `gp`, optionally
remove it with the generated `removeModule`, then add the next PTU (code word 788867344) and
call through `gp`.  The last component says whether the second module got `f`'s block. -/
def c24Run (undo : Bool) : Option (Int × Option Int × Int × Bool) :=
  let go : M (Int × Option Int × Int × Bool) := do
    let exec ← c24MkExec
    let free ← global "reuseFree" 8
    let code ← global "reuseCode" 8
    let last ← global "reuseLastBase" 8
    let gp ← global "reuseGp" 8
    store free .ptr .null
    store code (.int 8 false) (.int 42)
    store last .ptr .null
    store gp .ptr .null
    let ptuF ← c24MkPTU (← alloc 16 "Module")
    c24AddModule exec ptuF
    let baseF ← load last .ptr
    store gp .ptr baseF
    let before ← c24IndirectCall
    let removed ←
      if undo then
        c24RemoveModule exec ptuF
        pure (some (← c24IndirectCall))
      else pure none
    -- the next PTU: a value-producing input, code materialized at the same address if freed
    store code (.int 8 false) (.int 788867344)
    let ptu1 ← c24MkPTU (← alloc 16 "Module")
    c24AddModule exec ptu1
    let base2 ← load last .ptr
    let after ← c24IndirectCall
    pure (before, removed, after, samePtr baseF base2)
  match ((go.run).run ({} : World)).1 with
  | .ok r => some r
  | .error (.fault m) => dbg_trace "FAULT {m}"; none
  | _ => none


/-- **C24 on the generated executor**: `gp` still holds `f`'s address after `%undo`, and the
block stays mapped, so an immediate indirect call still returns 42.  When the next PTU is added,
the allocator reuses the freed block and overwrites it with the new code, so the same `gp` call
silently returns 788867344.  Without `%undo`, the first block is still live, the next module gets
a different block, and `gp` keeps returning 42. -/
theorem gen_c24_undo_reuses_code :
    c24Run true = some (42, some 42, 788867344, true) ∧
    c24Run false = some (42, none, 42, false) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **C23**: a detached thread's program counter stays at `spin`'s block; after `%undo` the next
PTU reuses that block for `g`.  `true` means the thread's next fetch sees the reused `g` word. -/
def c23Run (undo : Bool) : Option (Int × Bool) :=
  let go : M (Int × Bool) := do
    let exec ← c24MkExec
    let free ← global "reuseFree" 8
    let code ← global "reuseCode" 8
    let last ← global "reuseLastBase" 8
    store free .ptr .null
    store code (.int 8 false) (.int 5) -- spin's code word
    store last .ptr .null
    let ptuSpin ← c24MkPTU (← alloc 16 "Module")
    c24AddModule exec ptuSpin
    let spinBase ← load last .ptr
    -- the detached thread's PC stays here across undo
    let threadPc := spinBase
    if undo then c24RemoveModule exec ptuSpin
    -- next PTU `g`, reusing the freed block
    store code (.int 8 false) (.int 9) -- g's code word
    let ptuG ← c24MkPTU (← alloc 16 "Module")
    c24AddModule exec ptuG
    let gBase ← load last .ptr
    let word ← (← load threadPc (.int 8 false)).toInt
    pure (word, samePtr spinBase gBase)
  match ((go.run).run ({} : World)).1 with
  | .ok r => some r
  | _ => none

/-- **C23 on the generated executor**: after `%undo`, the next PTU's code is materialized at the
detached thread's PC, so its next fetch gets `g`'s word; without undo the thread keeps `spin`'s
block and the second module gets a different one. -/
theorem gen_c23_thread_reuses_code :
    c23Run true = some (9, true) ∧ c23Run false = some (5, false) :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
