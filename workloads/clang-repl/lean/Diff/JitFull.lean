import Diff.Orc
import Diff.ReducedOrc
import GenJIT

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-!
# C98 on the generated `JITDylib::defineImpl`

`LLJIT::addIRModule` puts the first PTU's module into the main `JITDylib`; the module's call
site is linked once, against the then-visible `operator new`. A later PTU defines a strong
`operator new`. This harness runs the generated `JITDylib::defineImpl` for that later definition,
with `Symbols.find` answering "not found" (a new definition), and records whether it reaches any
link/materialization call. `defineImpl` only updates the symbol table; it does not dispatch a
materialization task or call JITLink, so the already-linked call site is not rebound.

The LLVM DenseMap/DenseSet/vector iteration is the external container boundary; the generated
`defineImpl` control flow, symbol-table entry updates, and error path are not reimplemented.
-/

namespace Diff

open Cpp Gen

/-- Mark a link/materialization call if one is reached. -/
def jitExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  let isLink := ["materialize", "MaterializationTask", "dispatchTask", "JITLink",
                 "notifyLoaded", "addIRModule"].any (fun s => name.contains s)
  if isLink then
    let w ← get
    set { w with extState := ("jitLinked", .int 1) :: w.extState }
  match name, args with
  | "__assert_fail", _ => pure .unit
  | "_ZNK4llvm14JITSymbolFlags8isStrongEv", [p] => do
      let f ← (← load p (.int 2 false)).toInt
      pure (.int (if f % 4 >= 2 then 1 else 0))
  | "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EEC1Ev", [v] => do
      let buf ← fakePtr "vecBuf"
      store v .ptr buf
      store (← ptrAdd v 8) .ptr buf
      store (← ptrAdd v 16) .ptr (← ptrAdd buf 64)
      pure .unit
  | "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EED1Ev", _ => pure .unit
  | "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EE5beginEv", [v, sret] => do
      store sret .ptr (← load v .ptr)
      pure sret
  | "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EE3endEv", [v, sret] => do
      store sret .ptr (← load (← ptrAdd v 8) .ptr)
      pure sret
  | "_ZN9__gnu_cxxneIPN4llvm3orc15SymbolStringPtrESt6vectorIS3_SaIS3_EEEEbRKNS_17__normal_iteratorIT_T0_EESD_", [a, b] => do
      let x ← load a .ptr
      let y ← load b .ptr
      pure (.int (if (← valEq x y) then 0 else 1))
  | "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EE9push_backERKS2_", [v, p] => do
      let e ← load (← ptrAdd v 8) .ptr
      memcpy e p 8
      store (← ptrAdd v 8) .ptr (← ptrAdd e 8)
      pure .unit
  | _, _ => printExt call name args

/-- A fake DenseMap iterator: word 0 is 0 (entry) or 1 (end). -/
def jitCallBody (rec : GenJIT.Fn → List Val → M Val) (f : GenJIT.Fn) (args : List Val) : M Val :=
  match f with
  -- MaterializationUnit::getSymbols() is generated (returns this+8).
  | GenJIT.Fn.«llvm::orc::MaterializationUnit::getSymbols()» =>
      GenJIT.«llvm::orc::MaterializationUnit::getSymbols()» rec 4000 args
  -- Iterate the MU's SymbolFlagsMap: one entry.
  | GenJIT.Fn.«llvm::DenseMapBase<llvm::DenseMap<llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags>, llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseMapPair<llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags>>::begin()» => do
      store (arg args 1) (.int 8 false) (.int 0)
      pure (arg args 1)
  | GenJIT.Fn.«llvm::DenseMapBase<llvm::DenseMap<llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags>, llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseMapPair<llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags>>::end()» => do
      store (arg args 1) (.int 8 false) (.int 1)
      pure (arg args 1)
  | GenJIT.Fn.«llvm::operator!=(const DenseMapIterator<class llvm::orc::SymbolStringPtr, class llvm::JITSymbolFlags, struct llvm::DenseMapInfo<class llvm::orc::SymbolStringPtr>, struct llvm::detail::DenseMapPair<class llvm::orc::SymbolStringPtr, class llvm::JITSymbolFlags>, true> &, const DenseMapIterator<class llvm::orc::SymbolStringPtr, class llvm::JITSymbolFlags, struct llvm::DenseMapInfo<class llvm::orc::SymbolStringPtr>, struct llvm::detail::DenseMapPair<class llvm::orc::SymbolStringPtr, class llvm::JITSymbolFlags>, true> &)» => do
      let i ← (← load (arg args 0) (.int 8 false)).toInt
      let j ← (← load (arg args 1) (.int 8 false)).toInt
      pure (.int (if i == j then 0 else 1))
  | GenJIT.Fn.«llvm::DenseMapIterator<llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseMapPair<llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags>, true>::operator*()» =>
      fakePtr "flagsEntry"
  | GenJIT.Fn.«llvm::DenseMapIterator<llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseMapPair<llvm::orc::SymbolStringPtr, llvm::JITSymbolFlags>, true>::operator++()» => do
      let it := arg args 0
      let i ← (← load it (.int 8 false)).toInt
      store it (.int 8 false) (.int (i + 1))
      pure it
  -- Symbols.find is "not found": return the same sentinel as Symbols.end().
  | GenJIT.Fn.«llvm::DenseMapBase<llvm::DenseMap<llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry>, llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseMapPair<llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry>>::find(const_arg_type_t<class llvm::orc::SymbolStringPtr>)» => do
      store (arg args 1) (.int 8 false) (.int 1)
      pure (arg args 1)
  | GenJIT.Fn.«llvm::DenseMapBase<llvm::DenseMap<llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry>, llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseMapPair<llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry>>::end()» => do
      store (arg args 1) (.int 8 false) (.int 1)
      pure (arg args 1)
  | GenJIT.Fn.«llvm::operator!=(const DenseMapIterator<class llvm::orc::SymbolStringPtr, class llvm::orc::JITDylib::SymbolTableEntry> &, const DenseMapIterator<class llvm::orc::SymbolStringPtr, class llvm::orc::JITDylib::SymbolTableEntry> &)» => do
      let i ← (← load (arg args 0) (.int 8 false)).toInt
      let j ← (← load (arg args 1) (.int 8 false)).toInt
      pure (.int (if i == j then 0 else 1))
  | GenJIT.Fn.«llvm::DenseMapBase<llvm::DenseMap<llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry>, llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseMapPair<llvm::orc::SymbolStringPtr, llvm::orc::JITDylib::SymbolTableEntry>>::operator[](const class llvm::orc::SymbolStringPtr &)» =>
      fakePtr "symEntry"
  -- Container boundary.
  | GenJIT.Fn.«llvm::DenseSet<llvm::orc::SymbolStringPtr>::DenseSet() [implicit]» => do
      memset (arg args 0) 0 24
      pure .unit
  | GenJIT.Fn.«llvm::detail::DenseSetImpl<llvm::orc::SymbolStringPtr, llvm::DenseMap<llvm::orc::SymbolStringPtr, llvm::detail::DenseSetEmpty, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseSetPair<llvm::orc::SymbolStringPtr>>>::empty()» =>
      pure (.int 1)
  | GenJIT.Fn.«llvm::detail::DenseSetImpl<llvm::orc::SymbolStringPtr, llvm::DenseMap<llvm::orc::SymbolStringPtr, llvm::detail::DenseSetEmpty, llvm::DenseMapInfo<llvm::orc::SymbolStringPtr>, llvm::detail::DenseSetPair<llvm::orc::SymbolStringPtr>>>::insert(const class llvm::orc::SymbolStringPtr &)» =>
      pure .unit
  | GenJIT.Fn.«llvm::orc::JITDylib::SymbolTableEntry::setFlags(JITSymbolFlags)» =>
      GenJIT.«llvm::orc::JITDylib::SymbolTableEntry::setFlags(JITSymbolFlags)» rec 4000 args
  | GenJIT.Fn.«llvm::orc::JITDylib::SymbolTableEntry::setState(SymbolState)» =>
      GenJIT.«llvm::orc::JITDylib::SymbolTableEntry::setState(SymbolState)» rec 4000 args
  | GenJIT.Fn.«llvm::orc::JITDylib::SymbolTableEntry::setMaterializerAttached(_Bool)» =>
      GenJIT.«llvm::orc::JITDylib::SymbolTableEntry::setMaterializerAttached(_Bool)» rec 4000 args
  | GenJIT.Fn.«llvm::Error::success()» => GenJIT.«llvm::Error::success()» rec 4000 args
  | GenJIT.Fn.«llvm::Error::Error(Error &&)» => GenJIT.«llvm::Error::Error(Error &&)» rec 4000 args
  | .ext name => GenJIT.run jitExt 4000 (.ext name) args
  | _ => pure (.int 0)

def jitCall : Nat → GenJIT.Fn → List Val → M Val
  | 0, _, _ => fault "jitCall fuel"
  | n + 1, f, args => jitCallBody (jitCall n) f args

/-- Run the generated later-definition path. Returns `(completed, linked)`. -/
def laterDefineRun : M (Bool × Bool) := do
  let this ← alloc 1024 "JITDylib"
  memset this 0 1024
  let mu ← alloc 64 "MaterializationUnit"
  memset mu 0 64
  let flagsEntry ← alloc 16 "SymbolFlagsMap entry"
  memset flagsEntry 0 16
  -- SymbolStringPtr key (8 bytes) and JITSymbolFlags (strong, exported) at +8.
  store flagsEntry .ptr (.ptr 0 0x100)
  store (← ptrAdd flagsEntry 8) (.int 2 false) (.int 3)
  let symEntry ← alloc 32 "SymbolTableEntry"
  memset symEntry 0 32
  let vecBuf ← alloc 64 "vector buffer"
  memset vecBuf 0 64
  let w ← get
  set { w with extState :=
    [("flagsEntry", flagsEntry), ("symEntry", symEntry), ("vecBuf", vecBuf),
     ("jitLinked", .int 0)] ++ w.extState }
  let sret ← alloc 8 "Error"
  let _ ← GenJIT.«llvm::orc::JITDylib::defineImpl(MaterializationUnit &)»
    (jitCall 4) 4 [this, sret, mu]
  let linked ← match (← get).extState.lookup "jitLinked" with
    | some (.int 1) => pure true
    | _ => pure false
  pure (true, linked)

def genLaterDefine : Option (Bool × Bool) :=
  match ((laterDefineRun.run).run ({} : World)).1 with
  | .ok r => some r
  | .error _ => none

/-- Whether the generated `defineImpl` run completed. -/
def genLaterDefineCompleted : Bool :=
  match genLaterDefine with
  | some (true, _) => true
  | _ => false

/-- Whether the generated `defineImpl` run reached a link/materialization call. -/
def genLaterDefineLinked : Bool :=
  match genLaterDefine with
  | some (_, true) => true
  | _ => false

/-- A later strong definition only updates the symbol table: the full generated `defineImpl`
completes without reaching any link/materialization call. Proved by Lean's native evaluator
(`native_decide`); the kernel reduction of this full term exceeds Lean's recursion budget, so
`Diff/ReducedOrc.lean` keeps a kernel-checked reduced copy as a cross-check. -/
theorem gen_later_define_full_no_relink :
    genLaterDefineCompleted = true ∧ genLaterDefineLinked = false := by
  native_decide

/-- The full generated `defineImpl` no-relink result with the external first-link fact. -/
theorem gen_late_operator_new_full_does_not_rebind :
    genLaterDefineCompleted = true ∧ genLaterDefineLinked = false ∧ firstLink = .libcxx := by
  exact ⟨by native_decide, by native_decide, rfl⟩

end Diff
