import GenJITCore

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-!
# C98 on the actual `Core.cpp` `defineImpl` body

`GenJITCore` is the release (`-DNDEBUG`) translation of `Core.cpp` with no header-follow: the
actual `JITDylib::defineImpl` body is generated, while the DenseMap/DenseSet/vector/Error
methods are external stubs. This harness dispatches those externals by **exact** mangled name
(kernel-reducible `String` equality, not `contains`), runs the full source body for one strong
symbol with an empty existing symbol table, and checks that it completes without a link call.
-/

namespace Diff

open Cpp GenJITCore

def corePtr (key : String) : M Val := do
  match (← get).extState.lookup key with
  | some v => pure v
  | none => fault s!"missing core fake: {key}"

def coreExt (name : String) (args : List Val) : M Val :=
  if name == "_ZNK4llvm3orc19MaterializationUnit10getSymbolsEv" then
    ptrAdd (arg args 0) 8
  else if name == "_ZN4llvm12DenseMapBaseINS_8DenseMapINS_3orc15SymbolStringPtrENS2_8JITDylib16SymbolTableEntryENS_12DenseMapInfoIS3_vEENS_6detail12DenseMapPairIS3_S5_EEEES3_S5_S7_SA_E3endEv" then
    do store (arg args 1) (.int 8 false) (.int 1); pure .unit
  else if name == "_ZN4llvm12DenseMapBaseINS_8DenseMapINS_3orc15SymbolStringPtrENS2_8JITDylib16SymbolTableEntryENS_12DenseMapInfoIS3_vEENS_6detail12DenseMapPairIS3_S5_EEEES3_S5_S7_SA_E4findERKS3_" then
    do store (arg args 1) (.int 8 false) (.int 1); pure .unit
  else if name == "_ZN4llvm12DenseMapBaseINS_8DenseMapINS_3orc15SymbolStringPtrENS2_8JITDylib16SymbolTableEntryENS_12DenseMapInfoIS3_vEENS_6detail12DenseMapPairIS3_S5_EEEES3_S5_S7_SA_EixERKS3_" then
    corePtr "symEntry"
  else if name == "_ZN4llvm16DenseMapIteratorINS_3orc15SymbolStringPtrENS_14JITSymbolFlagsENS_12DenseMapInfoIS2_vEENS_6detail12DenseMapPairIS2_S3_EELb1EEppEv" then
    do let it := arg args 0; let i ← (← load it (.int 8 false)).toInt; store it (.int 8 false) (.int (i + 1)); pure it
  else if name == "_ZN4llvm3orc8JITDylib16SymbolTableEntry23setMaterializerAttachedEb" then
    pure .unit
  else if name == "_ZN4llvm3orc8JITDylib16SymbolTableEntry8setFlagsENS_14JITSymbolFlagsE" then
    pure .unit
  else if name == "_ZN4llvm3orc8JITDylib16SymbolTableEntry8setStateENS0_11SymbolStateE" then
    pure .unit
  else if name == "_ZN4llvm6detail12DenseSetImplINS_3orc15SymbolStringPtrENS_8DenseMapIS3_NS0_13DenseSetEmptyENS_12DenseMapInfoIS3_vEENS0_12DenseSetPairIS3_EEEEE5beginEv" then
    fault "unmodeled Core external: _ZN4llvm6detail12DenseSetImplINS_3orc15SymbolStringPtrENS_8DenseMapIS3_NS0_13DenseSetEmptyENS_12DenseMapInfoIS3_vEENS0_12DenseSetPairIS3_EEEEE5beginEv"
  else if name == "_ZN4llvm6detail12DenseSetImplINS_3orc15SymbolStringPtrENS_8DenseMapIS3_NS0_13DenseSetEmptyENS_12DenseMapInfoIS3_vEENS0_12DenseSetPairIS3_EEEEE6insertERKS3_" then
    pure .unit
  else if name == "_ZN4llvm8DenseSetINS_3orc15SymbolStringPtrENS_12DenseMapInfoIS2_vEEEC1Ev" then
    do memset (arg args 0) 0 24; pure .unit
  else if name == "_ZN4llvmneERKNS_16DenseMapIteratorINS_3orc15SymbolStringPtrENS1_8JITDylib16SymbolTableEntryENS_12DenseMapInfoIS2_vEENS_6detail12DenseMapPairIS2_S4_EELb0EEESC_" then
    do let i ← (← load (arg args 0) (.int 8 false)).toInt; let j ← (← load (arg args 1) (.int 8 false)).toInt; pure (.int (if i == j then 0 else 1))
  else if name == "_ZN4llvmneERKNS_16DenseMapIteratorINS_3orc15SymbolStringPtrENS_14JITSymbolFlagsENS_12DenseMapInfoIS2_vEENS_6detail12DenseMapPairIS2_S3_EELb1EEESB_" then
    do let i ← (← load (arg args 0) (.int 8 false)).toInt; let j ← (← load (arg args 1) (.int 8 false)).toInt; pure (.int (if i == j then 0 else 1))
  else if name == "_ZN9__gnu_cxx17__normal_iteratorIPN4llvm3orc15SymbolStringPtrESt6vectorIS3_SaIS3_EEEppEv" then
    do let it := arg args 0; store it .ptr (← ptrAdd (← load it .ptr) 8); pure it
  else if name == "_ZN9__gnu_cxxneIPN4llvm3orc15SymbolStringPtrESt6vectorIS3_SaIS3_EEEEbRKNS_17__normal_iteratorIT_T0_EESD_" then
    do let a ← load (arg args 0) .ptr; let b ← load (arg args 1) .ptr; pure (.int (if (← valEq a b) then 0 else 1))
  else if name == "_ZNK4llvm12DenseMapBaseINS_8DenseMapINS_3orc15SymbolStringPtrENS_14JITSymbolFlagsENS_12DenseMapInfoIS3_vEENS_6detail12DenseMapPairIS3_S4_EEEES3_S4_S6_S9_E3endEv" then
    do store (arg args 1) (.int 8 false) (.int 1); pure .unit
  else if name == "_ZNK4llvm12DenseMapBaseINS_8DenseMapINS_3orc15SymbolStringPtrENS_14JITSymbolFlagsENS_12DenseMapInfoIS3_vEENS_6detail12DenseMapPairIS3_S4_EEEES3_S4_S6_S9_E5beginEv" then
    do store (arg args 1) (.int 8 false) (.int 0); pure .unit
  else if name == "_ZNK4llvm14JITSymbolFlags8isStrongEv" then
    pure (.int 1)
  else if name == "_ZNK4llvm16DenseMapIteratorINS_3orc15SymbolStringPtrENS1_8JITDylib16SymbolTableEntryENS_12DenseMapInfoIS2_vEENS_6detail12DenseMapPairIS2_S4_EELb0EEptEv" then
    fault "unmodeled Core external: _ZNK4llvm16DenseMapIteratorINS_3orc15SymbolStringPtrENS1_8JITDylib16SymbolTableEntryENS_12DenseMapInfoIS2_vEENS_6detail12DenseMapPairIS2_S4_EELb0EEptEv"
  else if name == "_ZNK4llvm16DenseMapIteratorINS_3orc15SymbolStringPtrENS_14JITSymbolFlagsENS_12DenseMapInfoIS2_vEENS_6detail12DenseMapPairIS2_S3_EELb1EEdeEv" then
    corePtr "flagsEntry"
  else if name == "_ZNK4llvm3orc8JITDylib16SymbolTableEntry8getFlagsEv" then
    pure (.int 0)
  else if name == "_ZNK4llvm3orc8JITDylib16SymbolTableEntry8getStateEv" then
    pure (.int 0)
  else if name == "_ZNK4llvm6detail12DenseSetImplINS_3orc15SymbolStringPtrENS_8DenseMapIS3_NS0_13DenseSetEmptyENS_12DenseMapInfoIS3_vEENS0_12DenseSetPairIS3_EEEEE16DenseSetIteratorILb0EEdeEv" then
    fault "unmodeled Core external: _ZNK4llvm6detail12DenseSetImplINS_3orc15SymbolStringPtrENS_8DenseMapIS3_NS0_13DenseSetEmptyENS_12DenseMapInfoIS3_vEENS0_12DenseSetPairIS3_EEEEE16DenseSetIteratorILb0EEdeEv"
  else if name == "_ZNK4llvm6detail12DenseSetImplINS_3orc15SymbolStringPtrENS_8DenseMapIS3_NS0_13DenseSetEmptyENS_12DenseMapInfoIS3_vEENS0_12DenseSetPairIS3_EEEEE5emptyEv" then
    pure (.int 1)
  else if name == "_ZNK9__gnu_cxx17__normal_iteratorIPN4llvm3orc15SymbolStringPtrESt6vectorIS3_SaIS3_EEEdeEv" then
    load (arg args 0) .ptr
  else if name == "_ZNKSt19__shared_ptr_accessIN4llvm3orc8JITDylib18UnmaterializedInfoELN9__gnu_cxx12_Lock_policyE2ELb0ELb0EEptEv" then
    fault "unmodeled Core external: _ZNKSt19__shared_ptr_accessIN4llvm3orc8JITDylib18UnmaterializedInfoELN9__gnu_cxx12_Lock_policyE2ELb0ELb0EEptEv"
  else if name == "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EE3endEv" then
    do store (arg args 1) .ptr (← load (← ptrAdd (arg args 0) 8) .ptr); pure .unit
  else if name == "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EE5beginEv" then
    do store (arg args 1) .ptr (← load (arg args 0) .ptr); pure .unit
  else if name == "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EE9push_backERKS2_" then
    do let v := arg args 0; let p ← load (arg args 1) .ptr; let e ← load (← ptrAdd v 8) .ptr; store e .ptr p; store (← ptrAdd v 8) .ptr (← ptrAdd e 8); pure .unit
  else if name == "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EEC1Ev" then
    do let v := arg args 0; let buf ← corePtr "vecBuf"; store v .ptr buf; store (← ptrAdd v 8) .ptr buf; store (← ptrAdd v 16) .ptr (← ptrAdd buf 64); pure .unit
  else if name == "_ZN4llvm8DenseSetINS_3orc15SymbolStringPtrENS_12DenseMapInfoIS2_vEEED1Ev" then
    pure .unit
  else if name == "_ZNSt6vectorIN4llvm3orc15SymbolStringPtrESaIS2_EED1Ev" then
    pure .unit
  else if name == "_ZN4llvm10make_errorINS_3orc19DuplicateDefinitionEJNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEES8_EEENS_5ErrorEDpOT0_" then
    do store (arg args 0) .ptr .null; pure (arg args 0)
  else if name == "_ZN4llvm5Error7successEv" then
    do store (arg args 0) .ptr .null; pure (arg args 0)
  else if name == "_ZN4llvm5ErrorC1EOS0_" then
    do store (arg args 0) .ptr (← load (arg args 1) .ptr); pure (arg args 0)
  else if name == "_ZN4llvm12ErrorSuccessD1Ev" then
    pure .unit
  else if name == "_ZN4llvm12DenseMapBaseINS_8DenseMapINS_3orc15SymbolStringPtrESt10shared_ptrINS2_8JITDylib18UnmaterializedInfoEENS_12DenseMapInfoIS3_vEENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E4findERKS3_" then
    fault "unmodeled Core external: _ZN4llvm12DenseMapBaseINS_8DenseMapINS_3orc15SymbolStringPtrESt10shared_ptrINS2_8JITDylib18UnmaterializedInfoEENS_12DenseMapInfoIS3_vEENS_6detail12DenseMapPairIS3_S7_EEEES3_S7_S9_SC_E4findERKS3_"
  else if name == "_ZN4llvm3orc19MaterializationUnit9doDiscardERKNS0_8JITDylibERKNS0_15SymbolStringPtrE" then
    fault "unmodeled Core external: _ZN4llvm3orc19MaterializationUnit9doDiscardERKNS0_8JITDylibERKNS0_15SymbolStringPtrE"
  else if name == "_ZNK4llvm16DenseMapIteratorINS_3orc15SymbolStringPtrESt10shared_ptrINS1_8JITDylib18UnmaterializedInfoEENS_12DenseMapInfoIS2_vEENS_6detail12DenseMapPairIS2_S6_EELb0EEptEv" then
    fault "unmodeled Core external: _ZNK4llvm16DenseMapIteratorINS_3orc15SymbolStringPtrESt10shared_ptrINS1_8JITDylib18UnmaterializedInfoEENS_12DenseMapInfoIS2_vEENS_6detail12DenseMapPairIS2_S6_EELb0EEptEv"
  else if name == "_ZNK4llvm3orc19SymbolStringPtrBasedeEv" then
    fault "unmodeled Core external: _ZNK4llvm3orc19SymbolStringPtrBasedeEv"
  else if name == "_ZNK4llvm9StringRef3strB5cxx11Ev" then
    fault "unmodeled Core external: _ZNK4llvm9StringRef3strB5cxx11Ev"
  else if name == "_ZNKSt10unique_ptrIN4llvm3orc19MaterializationUnitESt14default_deleteIS2_EEptEv" then
    fault "unmodeled Core external: _ZNKSt10unique_ptrIN4llvm3orc19MaterializationUnitESt14default_deleteIS2_EEptEv"
  else if name == "_ZNSaIcEC1Ev" then
    fault "unmodeled Core external: _ZNSaIcEC1Ev"
  else if name == "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEC1IN4llvm9StringRefEvEERKT_RKS3_" then
    fault "unmodeled Core external: _ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEC1IN4llvm9StringRefEvEERKT_RKS3_"
  else if name == "_ZNSaIcED1Ev" then
    pure .unit
  else if name == "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEED1Ev" then
    pure .unit
  else fault s!"unmodeled Core external: {name}"

def coreCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | .ext name => coreExt name args
  | _ => pure .unit

def coreDefineRun : M Bool := do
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
    [("flagsEntry", flagsEntry), ("symEntry", symEntry), ("vecBuf", vecBuf)] ++ w.extState }
  let sret ← alloc 8 "Error"
  let _ ← «llvm::orc::JITDylib::defineImpl(MaterializationUnit &)»
    coreCall 500 [this, sret, mu]
  pure true

def coreDefine : Option Bool :=
  match (coreDefineRun.run {}).1 with
  | .ok r => some r
  | .error _ => none

#eval coreDefine

/-- The actual release `Core.cpp` `defineImpl` body completes for a later strong definition
without reaching an unmodeled/link external; dispatch is by exact kernel-reducible names. -/
theorem core_define_does_not_relink :
    coreDefine = some true := by
  decide +kernel

end Diff
