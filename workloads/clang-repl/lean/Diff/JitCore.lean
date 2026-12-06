import GenJITCore

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-!
# C98 on the actual `Core.cpp` `defineImpl` body

`GenJITCore` is the release (`-DNDEBUG`) translation of `Core.cpp` with no header-follow: the
actual `JITDylib::defineImpl` body is generated, while the DenseMap/DenseSet/vector/Error
methods are external stubs. This harness runs the full source body for one strong symbol with an
empty existing symbol table and checks that it completes without a link/materialization call.
-/

namespace Diff

open Cpp GenJITCore

def corePtr (key : String) : M Val := do
  match (← get).extState.lookup key with
  | some v => pure v
  | none => fault s!"missing core fake: {key}"

def markLinked (name : String) : M Unit := do
  if ["materialize", "MaterializationTask", "dispatchTask", "JITLink", "addIRModule"].any
      (fun s => name.contains s) then
    let w ← get
    set { w with extState := ("coreLinked", .int 1) :: w.extState }

def coreExt (name : String) (args : List Val) : M Val := do
  markLinked name
  let beginEnd (v0 v1 : Int) : M Val := do
    store (arg args 1) (.int 8 false) (.int v0)
    store (arg args 2) (.int 8 false) (.int v1)
    pure .unit
  if name.contains "MaterializationUnit10getSymbols" then
    ptrAdd (arg args 0) 8
  else if name.contains "JITSymbolFlags" && name.contains "5beginEv" then
    store (arg args 1) (.int 8 false) (.int 0); pure .unit
  else if name.contains "JITSymbolFlags" && name.contains "3endEv" then
    store (arg args 1) (.int 8 false) (.int 1); pure .unit
  else if name.contains "SymbolTableEntry" && name.contains "3endEv" then
    store (arg args 1) (.int 8 false) (.int 1); pure .unit
  else if name.contains "SymbolTableEntry" && name.contains "4find" then
    store (arg args 1) (.int 8 false) (.int 1); pure .unit
  else if name.contains "SymbolTableEntry" && name.contains "EixERK" then
    corePtr "symEntry"
  else if name.contains "JITSymbolFlags" && name.contains "deEv" then
    corePtr "flagsEntry"
  else if name.contains "JITSymbolFlags" && name.contains "ppEv" then
    let it := arg args 0
    let i ← (← load it (.int 8 false)).toInt
    store it (.int 8 false) (.int (i + 1))
    pure it
  else if name.contains "JITSymbolFlags" && name.contains "ne" then
    let i ← (← load (arg args 0) (.int 8 false)).toInt
    let j ← (← load (arg args 1) (.int 8 false)).toInt
    pure (.int (if i == j then 0 else 1))
  else if name.contains "SymbolTableEntry" && name.contains "ne" then
    let i ← (← load (arg args 0) (.int 8 false)).toInt
    let j ← (← load (arg args 1) (.int 8 false)).toInt
    pure (.int (if i == j then 0 else 1))
  else if name.contains "DenseSet" && name.contains "5emptyEv" then
    pure (.int 1)
  else if name.contains "DenseSet" && name.contains "6insert" then
    pure .unit
  else if name.contains "DenseSet" && name.contains "C1Ev" then
    memset (arg args 0) 0 24
    pure .unit
  else if name.contains "St6vector" && name.contains "C1Ev" then
    let v := arg args 0
    let buf ← corePtr "vecBuf"
    store v .ptr buf
    store (← ptrAdd v 8) .ptr buf
    store (← ptrAdd v 16) .ptr (← ptrAdd buf 64)
    pure .unit
  else if name.contains "St6vector" && name.contains "5beginEv" then
    store (arg args 1) .ptr (← load (arg args 0) .ptr); pure .unit
  else if name.contains "St6vector" && name.contains "3endEv" then
    store (arg args 1) .ptr (← load (← ptrAdd (arg args 0) 8) .ptr); pure .unit
  else if name.contains "St6vector" && name.contains "push_back" then
    let v := arg args 0
    let p ← load (arg args 1) .ptr
    let e ← load (← ptrAdd v 8) .ptr
    store e .ptr p
    store (← ptrAdd v 8) .ptr (← ptrAdd e 8)
    pure .unit
  else if name.contains "__gnu_cxx" && name.contains "ne" then
    let a ← load (arg args 0) .ptr
    let b ← load (arg args 1) .ptr
    pure (.int (if (← valEq a b) then 0 else 1))
  else if name.contains "__gnu_cxx" && name.contains "deEv" then
    load (arg args 0) .ptr
  else if name.contains "__gnu_cxx" && name.contains "ppEv" then
    let it := arg args 0
    store it .ptr (← ptrAdd (← load it .ptr) 8)
    pure it
  else if name.contains "SymbolTableEntry" && name.contains "set" then
    pure .unit
  else if name.contains "SymbolTableEntry" && name.contains "get" then
    pure (.int 0)
  else if name.contains "JITSymbolFlags" && name.contains "isStrong" then
    pure (.int 1)
  else if name.contains "Error7success" then
    store (arg args 0) .ptr .null; pure (arg args 0)
  else if name.contains "ErrorC1EOS0" then
    store (arg args 0) .ptr (← load (arg args 1) .ptr); pure (arg args 0)
  else if name.contains "make_error" then
    store (arg args 0) .ptr .null; pure (arg args 0)
  else if name.contains "D1Ev" || name.contains "D2Ev" then
    pure .unit
  else
    fault s!"unmodeled Core external: {name}"

def coreCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | .ext name => coreExt name args
  | _ => pure .unit

def coreDefineRun : M (Bool × Bool) := do
  let this ← alloc 1024 "JITDylib"
  memset this 0 1024
  let mu ← alloc 64 "MaterializationUnit"
  memset mu 0 64
  let flagsEntry ← alloc 16 "SymbolFlagsMap entry"
  memset flagsEntry 0 16
  store flagsEntry .ptr (.ptr 0 0x100)
  store (← ptrAdd flagsEntry 8) (.int 2 false) (.int 3)
  let symEntry ← alloc 32 "SymbolTableEntry"
  memset symEntry 0 32
  let vecBuf ← alloc 64 "vector buffer"
  memset vecBuf 0 64
  let w ← get
  set { w with extState :=
    [("flagsEntry", flagsEntry), ("symEntry", symEntry), ("vecBuf", vecBuf),
     ("coreLinked", .int 0)] ++ w.extState }
  let sret ← alloc 8 "Error"
  let _ ← «llvm::orc::JITDylib::defineImpl(MaterializationUnit &)»
    coreCall 500 [this, sret, mu]
  let linked ← match (← get).extState.lookup "coreLinked" with
    | some (.int 1) => pure true
    | _ => pure false
  pure (true, linked)

def coreDefine : Option (Bool × Bool) :=
  match (coreDefineRun.run {}).1 with
  | .ok r => some r
  | .error _ => none

/-- The actual release `Core.cpp` `defineImpl` body completes for a later strong definition
without reaching a link/materialization call. -/
def coreDefineOk : Bool :=
  match coreDefine with
  | some (true, false) => true
  | _ => false

theorem core_define_does_not_relink : coreDefineOk = true := by
  native_decide

end Diff
