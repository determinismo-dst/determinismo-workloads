import Diff.ParseWrap
import Diff.Overload

/-!
# The consumer-rejection branch leaves the rejected input's declaration

`ParseOrWrap` returns as soon as `HandleTopLevelDecl` returns `false`, before `CleanUpPTU`.
The next input's diagnostics-error branch then calls `CleanUpPTU` on **its own** translation
unit, not on the rejected one, so a declaration made before the rejected value survives.

This runs the extracted generated slice twice with explicit translation-unit identities and a
lookup model: `y` is declared in the rejected unit; only a cleanup of that same unit removes it.
-/

namespace Diff

open Cpp GenParseWrap

/-- A translation unit pointer per run; cleanup records the unit it was called on. -/
def leakExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK5clang10ASTContext22getTranslationUnitDeclEv", [_] => do
      let g ← global "leakTU" 8
      load g .ptr
  | "pwCleanup", [tu] => do
      let g ← global "leakCleaned" 8
      store g .ptr tu
      pwExt call name args
  | _, _ => pwExt call name args

def leakCall (f : Fn) (args : List Val) : M Val := GenParseWrap.run leakExt 30000 f args

/-- Run the generated parse slice with `mode`/`diag`/current-`tu`; return
`(isError, cleanupCount, cleanedTheRejectedUnit, yStillDeclared)`.  `y` is declared in the
rejected unit `0x7000`, and only a cleanup of `0x7000` removes it. -/
def leakRun (mode : Nat) (diag : Bool) (tu : Nat) : Option (Bool × Int × Bool × Bool) :=
  let go : M (Bool × Int × Bool × Bool) := do
    let arr ← alloc 16 "decl array"
    store arr .ptr (.ptr 0 0x8000)
    let ga ← global "rejectArr" 8; store ga .ptr arr
    let errObj ← alloc 16 "ErrorInfoBase"; memset errObj 0 16
    store errObj .ptr (.vt "llvm::ErrorInfoBase")
    let ge ← global "rejectErr" 8; store ge .ptr errObj
    let parser ← alloc 16 "Parser"; memset parser 0 16
    let consumer ← alloc 64 "InProcessPrintingASTConsumer"; memset consumer 0 64
    let interp ← alloc 8 "Interpreter"; store (← ptrAdd consumer 56) .ptr interp
    store consumer .ptr (.vt "clang::InProcessPrintingASTConsumer")
    let sema ← alloc 16 "Sema"; memset sema 0 16
    let ctx ← alloc 16 "ASTContext"; memset ctx 0 16
    let sret ← alloc 16 "Expected<TU*>"
    let cleanup := Val.fn "pwCleanup"
    let tug ← global "leakTU" 8
    store tug .ptr (.ptr 0 tu)
    let cg ← global "leakCleaned" 8
    store cg .ptr .null
    let _ ← leakCall Fn.«clang::parse_or_wrap_slice(Parser &, ASTConsumer &, Sema &, ASTContext &, void (*)(TranslationUnitDecl *))»
      [sret, parser, consumer, sema, ctx, cleanup]
    let isErr ← (← load (← ptrAdd sret 8) .bool).toInt
    let cc ← global "pwCleanupCount" 8
    let cn ← (← load cc (.int 8 false)).toInt
    let cleaned ← load cg .ptr
    let cleanedRejected := samePtr cleaned (.ptr 0 0x7000)
    let y ← if samePtr cleaned (.ptr 0 0x7000) then pure false
         else pure true
    pure (isErr != 0, cn, cleanedRejected, y)
  let w : World :=
    { ({} : World) with extState :=
      [("pwMode", .int mode), ("pwDiag", .int (if diag then 1 else 0))] }
  match ((go.run).run w).1 with
  | .ok r => some r
  | .error (.fault m) => dbg_trace "FAULT {m}"; none
  | _ => none

#eval leakRun 0 false 0x7000
#eval leakRun 1 true 0x7001
#eval leakRun 1 true 0x7000

/-- **Consumer rejection leaks a declaration on the generated parse slice**: the rejected run
(`mode 0`) calls no cleanup, and the following diagnostics-error run (`mode 1`) cleans only its
own unit `0x7001`, so the declaration in `0x7000` survives; a cleanup of `0x7000` would remove
it. -/
theorem gen_reject_decl_leak :
    leakRun 0 false 0x7000 = some (true, 0, false, true) ∧
    leakRun 1 true 0x7001 = some (true, 1, false, true) ∧
    leakRun 1 true 0x7000 = some (true, 1, true, false) := by
  decide +kernel

end Diff
