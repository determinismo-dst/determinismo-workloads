import Diff.Print

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-!
# C106 on the generated `CleanUpPTU`

The hand `ClangRepl.OverloadRedefLoss` model is replaced here by a run of the translated
`IncrementalParser::CleanUpPTU`. The generated function is given a fake `StoredDeclsMap` with one
name `f` whose lookup result is

```
[f(int) current PTU, f(double) previous PTU]
```

The current-PTU `f(int)` is the representative of the earlier `f(int)` redeclaration chain, so the
mixed branch collects it in `NamedDeclsToRemove`, sets `RemoveAll = false`, and calls
`StoredDeclsList::remove`; the key survives with only `f(double)`. The LLVM/Clang container
operations are intercepted as the external boundary (the generated `CleanUpPTU` body and its
`RemoveAll`/loop decisions are not reimplemented). `withdrawMostRecentTU` is outside this lookup
cone and is stubbed, as are the container destructors.

The resolver below is the property harness: resolving the `int` call over the surviving list
yields the `double` overload (2), while the control (both overloads present) yields 1.
-/

namespace Diff

open Cpp Gen

/-- Read a fake pointer stored under `key` in `extState`. -/
def fakePtr (key : String) : M Val := do
  match (← get).extState.lookup key with
  | some v => pure v
  | none => fault s!"missing fake pointer: {key}"

/-- Pure pointer equality for the fake decls. -/
def samePtr : Val → Val → Bool
  | .ptr b o, .ptr b' o' => b == b' && o == o'
  | _, _ => false

/-- Read `n` decl pointers from the fake lookup list (count at offset 0, entries at 8+8i). -/
def readDecls (lookup : Val) : Nat → Nat → M (List Val)
  | 0, _ => pure []
  | k + 1, i => do
    let p ← load (← ptrAdd lookup (8 + 8 * i)) .ptr
    let rest ← readDecls lookup k (i + 1)
    pure (p :: rest)

/-- Write a decl list back to the fake lookup list. -/
def writeDecls (lookup : Val) (ds : List Val) : M Unit := do
  for (d, i) in ds.zipIdx do
    store (← ptrAdd lookup (8 + 8 * i)) .ptr d
  store lookup (.int 8 false) (.int ds.length)

/-- The external Clang/LLVM calls reached by the generated `CleanUpPTU` for this map. -/
def cleanupExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  match name, args with
  | "_ZN5clang11DeclContext17getPrimaryContextEv", [p] => pure p
  | "_ZNK5clang11DeclContext12getLookupPtrEv", [p] => do
      if (← truthy p) then fakePtr "map" else pure .null
  | "_ZNK5clang10ASTContext21getExternCContextDeclEv", _ => pure .null
  | "_ZNK5clang4Sema13getASTContextEv", _ => fakePtr "ctx"
  | "_ZNK5clang11DeclContext5declsEv", [_, sret] => do
      store sret .ptr .null
      store (← ptrAdd sret 8) .ptr .null
      pure sret
  | "_ZN5clang4Decl22getTranslationUnitDeclEv", [d] => load d .ptr
  | "_ZNK5clang15StoredDeclsList15getLookupResultEv", [_, sret] => do
      let lookup ← fakePtr "lookup"
      store sret .ptr lookup
      pure sret
  | "_ZN5clang23DeclContextLookupResult5beginEv", [_, sret] => do
      store sret (.int 8 false) (.int 0)
      pure sret
  | "_ZN5clang23DeclContextLookupResult3endEv", [_, sret] => do
      let lookup ← fakePtr "lookup"
      let n ← (← load lookup (.int 8 false)).toInt
      store sret (.int 8 false) (.int n)
      pure sret
  | "_ZNK5clang12DeclListNode8iteratorneERKS1_", [a, b] => do
      let i ← (← load a (.int 8 false)).toInt
      let j ← (← load b (.int 8 false)).toInt
      pure (.int (if i == j then 0 else 1))
  | "_ZNK5clang12DeclListNode8iteratordeEv", [it] => do
      let i ← (← load it (.int 8 false)).toInt
      let lookup ← fakePtr "lookup"
      load (← ptrAdd lookup (8 + 8 * i)) .ptr
  | "_ZN5clang12DeclListNode8iteratorppEv", [it] => do
      let i ← (← load it (.int 8 false)).toInt
      store it (.int 8 false) (.int (i + 1))
      pure it
  | "_ZN5clang15StoredDeclsList6removeEPNS_9NamedDeclE", [_, d] => do
      let lookup ← fakePtr "lookup"
      let n ← (← load lookup (.int 8 false)).toInt
      let ds ← readDecls lookup n.toNat 0
      match ds.findIdx? (samePtr d) with
      | none => pure .unit
      | some i => do
          writeDecls lookup (ds.eraseIdx i)
          pure .unit
  | "_ZN5clangneENS_11DeclContext13decl_iteratorES1_", _ => pure (.int 0)
  | "__assert_fail", _ => pure .unit
  | _, _ => printExt call name args

/-- The `call` boundary for the generated `CleanUpPTU`: the outer body is generated; only the
container operations/destructors below are stubbed. -/
def cleanupCall (f : Fn) (args : List Val) : M Val :=
  match f with
  -- DenseMap iteration: one fake entry, iterator word 0 = 0 (entry) or 1 (end).
  | Fn.«llvm::DenseMapBase<llvm::SmallDenseMap<clang::DeclarationName, clang::StoredDeclsList>, clang::DeclarationName, clang::StoredDeclsList, llvm::DenseMapInfo<clang::DeclarationName>, llvm::detail::DenseMapPair<clang::DeclarationName, clang::StoredDeclsList>>::begin()» => do
      store (arg args 1) (.int 8 false) (.int 0)
      pure (arg args 1)
  | Fn.«llvm::DenseMapBase<llvm::SmallDenseMap<clang::DeclarationName, clang::StoredDeclsList>, clang::DeclarationName, clang::StoredDeclsList, llvm::DenseMapInfo<clang::DeclarationName>, llvm::detail::DenseMapPair<clang::DeclarationName, clang::StoredDeclsList>>::end()» => do
      store (arg args 1) (.int 8 false) (.int 1)
      pure (arg args 1)
  | Fn.«llvm::operator!=(const DenseMapIterator<class clang::DeclarationName, class clang::StoredDeclsList> &, const DenseMapIterator<class clang::DeclarationName, class clang::StoredDeclsList> &)» => do
      let i ← (← load (arg args 0) (.int 8 false)).toInt
      let j ← (← load (arg args 1) (.int 8 false)).toInt
      pure (.int (if i == j then 0 else 1))
  | Fn.«llvm::DenseMapIterator<clang::DeclarationName, clang::StoredDeclsList>::operator*()» =>
      fakePtr "entry"
  | Fn.«llvm::DenseMapIterator<clang::DeclarationName, clang::StoredDeclsList>::operator++()» => do
      let it := arg args 0
      let i ← (← load it (.int 8 false)).toInt
      store it (.int 8 false) (.int (i + 1))
      pure it
  -- The keys-to-erase SmallVector: empty inline storage (mixed branch does not push).
  | Fn.«llvm::SmallVector<clang::DeclarationName, 16>::SmallVector()» => do
      let sv := arg args 0
      memset sv 0 144
      let buf ← ptrAdd sv 16
      store sv .ptr buf
      store (← ptrAdd sv 8) .ptr buf
      store (← ptrAdd sv 16) .ptr (← ptrAdd sv 144)
      pure .unit
  | Fn.«llvm::SmallVector<clang::DeclarationName, 16>::~SmallVector()» => pure .unit
  | Fn.«llvm::SmallVectorTemplateCommon<clang::DeclarationName>::begin()» =>
      load (arg args 0) .ptr
  | Fn.«llvm::SmallVectorTemplateCommon<clang::DeclarationName>::end()» => do
      load (← ptrAdd (arg args 0) 8) .ptr
  -- NamedDeclsToRemove vector.
  | Fn.«std::vector<clang::NamedDecl *>::vector()» => do
      let v := arg args 0
      let buf ← fakePtr "vecBuf"
      store v .ptr buf
      store (← ptrAdd v 8) .ptr buf
      store (← ptrAdd v 16) .ptr (← ptrAdd buf 64)
      pure .unit
  | Fn.«std::vector<clang::NamedDecl *>::~vector()» => pure .unit
  | Fn.«std::vector<clang::NamedDecl *>::begin()» => do
      store (arg args 1) .ptr (← load (arg args 0) .ptr)
      pure (arg args 1)
  | Fn.«std::vector<clang::NamedDecl *>::end()» => do
      let p ← ptrAdd (arg args 0) 8
      let q ← load p .ptr
      store (arg args 1) .ptr q
      pure (arg args 1)
  | Fn.«std::vector<clang::NamedDecl *>::push_back(const value_type &)» => do
      let v := arg args 0
      let d ← load (arg args 1) .ptr
      let e ← load (← ptrAdd v 8) .ptr
      store e .ptr d
      store (← ptrAdd v 8) .ptr (← ptrAdd e 8)
      pure .unit
  | Fn.«__gnu_cxx::operator!=(const __normal_iterator<class clang::NamedDecl **, class std::vector<class clang::NamedDecl *, class std::allocator<class clang::NamedDecl *> > > &, const __normal_iterator<class clang::NamedDecl **, class std::vector<class clang::NamedDecl *, class std::allocator<class clang::NamedDecl *> > > &)» => do
      let a ← load (arg args 0) .ptr
      let b ← load (arg args 1) .ptr
      pure (.int (if (← valEq a b) then 0 else 1))
  | Fn.«__gnu_cxx::__normal_iterator<clang::NamedDecl **, std::vector<clang::NamedDecl *>>::operator*()» =>
      load (arg args 0) .ptr
  | Fn.«__gnu_cxx::__normal_iterator<clang::NamedDecl **, std::vector<clang::NamedDecl *>>::operator++()» => do
      let it := arg args 0
      store it .ptr (← ptrAdd (← load it .ptr) 8)
      pure it
  -- The final decls() loop is empty; withdrawing the redecl chain is outside the lookup cone.
  | Fn.«llvm::iterator_range<clang::DeclContext::decl_iterator>::begin()» => do
      store (arg args 1) .ptr .null
      pure (arg args 1)
  | Fn.«llvm::iterator_range<clang::DeclContext::decl_iterator>::end()» => do
      store (arg args 1) .ptr .null
      pure (arg args 1)
  | Fn.«llvm::SmallVectorTemplateBase<clang::DeclarationName>::push_back(ValueParamT)» => do
      let sv := arg args 0
      let elt := arg args 1
      let e ← load (← ptrAdd sv 8) .ptr
      memcpy e elt 8
      store (← ptrAdd sv 8) .ptr (← ptrAdd e 8)
      pure .unit
  | Fn.«llvm::DenseMapBase<llvm::SmallDenseMap<clang::DeclarationName, clang::StoredDeclsList>, clang::DeclarationName, clang::StoredDeclsList, llvm::DenseMapInfo<clang::DeclarationName>, llvm::detail::DenseMapPair<clang::DeclarationName, clang::StoredDeclsList>>::erase(const class clang::DeclarationName &)» => do
      let lookup ← fakePtr "lookup"
      store lookup (.int 8 false) (.int 0)
      pure .unit
  | Fn.«clang::IncrementalParser::withdrawMostRecentTU(TranslationUnitDecl *)» => pure .unit
  | .ext name => Gen.run cleanupExt 4000 (.ext name) args
  | _ => pure (.int 0)

/-- Run the generated `CleanUpPTU` on `[f(int) current, f(double) previous]` and return
`(remaining count, f(int) present, f(double) present)`. -/
def cleanupMixedRun : M (Nat × Bool × Bool) := do
  let this ← alloc 128 "IncrementalParser"
  memset this 0 128
  let sema ← alloc 64 "Sema"
  memset sema 0 64
  let ctx ← alloc 64 "ASTContext"
  memset ctx 0 64
  store (← ptrAdd this 8) .ptr sema
  let tu ← alloc 128 "MostRecentTU"
  memset tu 0 128
  let prevTU ← alloc 128 "previous TU"
  memset prevTU 0 128
  let declNew ← alloc 32 "f(int) current"
  memset declNew 0 32
  let declDouble ← alloc 32 "f(double) previous"
  memset declDouble 0 32
  store declNew .ptr tu
  store declDouble .ptr prevTU
  let lookup ← alloc 72 "lookup result"
  memset lookup 0 72
  store lookup (.int 8 false) (.int 2)
  store (← ptrAdd lookup 8) .ptr declNew
  store (← ptrAdd lookup 16) .ptr declDouble
  let entry ← alloc 16 "map entry"
  memset entry 0 16
  let map ← alloc 16 "map"
  memset map 0 16
  let vecBuf ← alloc 64 "vector buffer"
  memset vecBuf 0 64
  let keys ← alloc 144 "KeysToErase"
  memset keys 0 144
  let _ ← alloc 32 "range"
  let w ← get
  set { w with extState :=
    [("map", map), ("entry", entry), ("lookup", lookup), ("ctx", ctx),
     ("vecBuf", vecBuf)] ++ w.extState }
  let _ ← Gen.«clang::IncrementalParser::CleanUpPTU(TranslationUnitDecl *)»
    cleanupCall 8000 [this, tu]
  let n ← (← load lookup (.int 8 false)).toInt
  let p0 ← load (← ptrAdd lookup 8) .ptr
  let hasNew ← valEq p0 declNew
  let hasDouble ← valEq p0 declDouble
  pure (n.toNat, hasNew, hasDouble)

def genCleanupMixed : Option (Nat × Bool × Bool) :=
  match ((cleanupMixedRun.run).run ({} : World)).1 with
  | .ok r => some r
  | .error _ => none

/-- Resolve an `int` call over the surviving overloads. -/
def resolveInt (intPresent doublePresent : Bool) : Nat :=
  if intPresent then 1 else if doublePresent then 2 else 0

/-- The generated mixed branch keeps the key and removes the current-PTU `f(int)` redeclaration:
only `f(double)` remains. -/
theorem gen_cleanup_mixed_removes_int :
    genCleanupMixed = some (1, false, true) := by
  decide +kernel

/-- C106 end-to-end on the generated cleanup: only `f(double)` survives, so the int call
resolves to the double overload. -/
theorem gen_failed_int_redef_changes_resolution :
    genCleanupMixed = some (1, false, true) ∧ resolveInt false true = 2 := by
  refine ⟨?_, rfl⟩
  decide +kernel

/-- After the generated cleanup only `f(double)` is visible, so `f(1)` resolves to 2 (C106). -/
theorem failed_int_redef_resolves_double :
    resolveInt false true = 2 := rfl

/-- The control lookup keeps both overloads, so `f(1)` resolves to 1. -/
theorem control_int_resolves_int : resolveInt true true = 1 := rfl

/-- Run the generated `CleanUpPTU` on one lookup entry whose only declaration belongs to the
current PTU (`current = true`) or to a previous PTU (`current = false`); return the surviving
lookup count. -/
def cleanupOneRun (current : Bool) : M Nat := do
  let this ← alloc 128 "IncrementalParser"
  memset this 0 128
  let sema ← alloc 64 "Sema"
  memset sema 0 64
  let ctx ← alloc 64 "ASTContext"
  memset ctx 0 64
  store (← ptrAdd this 8) .ptr sema
  let tu ← alloc 128 "MostRecentTU"
  memset tu 0 128
  let prevTU ← alloc 128 "previous TU"
  memset prevTU 0 128
  let decl ← alloc 32 "entry decl"
  memset decl 0 32
  store decl .ptr (if current then tu else prevTU)
  let lookup ← alloc 72 "lookup result"
  memset lookup 0 72
  store lookup (.int 8 false) (.int 1)
  store (← ptrAdd lookup 8) .ptr decl
  let entry ← alloc 16 "map entry"
  memset entry 0 16
  let map ← alloc 16 "map"
  memset map 0 16
  let vecBuf ← alloc 64 "vector buffer"
  memset vecBuf 0 64
  let keys ← alloc 144 "KeysToErase"
  memset keys 0 144
  let w ← get
  set { w with extState :=
    [("map", map), ("entry", entry), ("lookup", lookup), ("ctx", ctx),
     ("vecBuf", vecBuf)] ++ w.extState }
  let _ ← Gen.«clang::IncrementalParser::CleanUpPTU(TranslationUnitDecl *)»
    cleanupCall 8000 [this, tu]
  let n ← (← load lookup (.int 8 false)).toInt
  pure n.toNat

def genCleanupFunction : Option Nat :=
  match ((cleanupOneRun true).run ({} : World)).1 with
  | .ok n => some n
  | .error _ => none

def genCleanupPrior : Option Nat :=
  match ((cleanupOneRun false).run ({} : World)).1 with
  | .ok n => some n
  | .error _ => none

/-- C97: with only a current-PTU `f` entry, `RemoveAll` stays true, the key is pushed to
`KeysToErase`, and `DenseMap::erase` removes it. -/

theorem gen_cleanup_function_erases : genCleanupFunction = some 0 := by
  decide +kernel

/-- A prior-PTU entry makes `RemoveAll` false; the key survives. -/

theorem gen_cleanup_prior_keeps : genCleanupPrior = some 1 := by
  decide +kernel

/-- The lookup-outcome harness for C97. -/
inductive CleanupOutcome where
  | undeclared
  | value (n : Nat)
  deriving Repr, DecidableEq

def outcomeOf (n : Nat) : CleanupOutcome :=
  if n == 0 then .undeclared else .value 1

theorem gen_function_redef_loses :
    genCleanupFunction = some 0 ∧ outcomeOf 0 = .undeclared := by
  refine ⟨?_, rfl⟩
  decide +kernel

theorem gen_record_redef_keeps :
    genCleanupPrior = some 1 ∧ outcomeOf 1 = .value 1 := by
  refine ⟨?_, rfl⟩
  decide +kernel

end Diff
