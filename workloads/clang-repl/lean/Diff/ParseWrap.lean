import GenParseWrap
import Diff.Reject

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

/-!
# `IncrementalParser::ParseOrWrapTopLevelDecl`: consumer rejection and diagnostics error

`GenParseWrap` translates `slices/ParseOrWrapSlice.cpp`, which contains the actual
`IncrementalParser.cpp` loop and its two error branches:

* `!Consumer->HandleTopLevelDecl(ADecl.get())` returns "Parsing failed. The consumer rejected a
  decl";
* `Diags.hasErrorOccurred()` calls `CleanUpPTU`, `Diags.Reset`, clears the client, and returns
  "Parsing failed.".

The parser, consumer, Sema/context, diagnostics, and `CleanUpPTU` callback are external.  This
proves the next input after a rejected value returns the "Parsing failed." error (and resets the
diagnostics, unlike the consumer-rejection branch), and that the succeeding control returns a TU.
-/

namespace Diff

open Cpp GenParseWrap

/-- External calls of the generated `parse_or_wrap_slice`. -/
def pwExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  -- Parser: mode 0 is the rejected input's parse, modes 1/2 are EOF (next/control).
  | "_ZN5clang6Parser22ParseFirstTopLevelDeclERNS_9OpaquePtrINS_12DeclGroupRefEEERNS_4Sema17ModuleImportStateE", [_, aDecl, _] => do
      let w ← get
      let mode : Int := match w.extState.lookup "pwMode" with
        | some (.int m) => m
        | _ => 0
      if mode == 0 then
        store aDecl .ptr (.ptr 0 0x7000)
        pure (.int 0)
      else
        store aDecl .ptr .null
        pure (.int 1)
  | "_ZN5clang6Parser17ParseTopLevelDeclERNS_9OpaquePtrINS_12DeclGroupRefEEERNS_4Sema17ModuleImportStateE", _ =>
      fault "ParseTopLevelDecl reached: the slice should have stopped on the previous line"
  | "_ZN5clang9OpaquePtrINS_12DeclGroupRefEEC1EDn", [p, _] => do
      memset p 0 8; pure .unit
  | "_ZNK5clang9OpaquePtrINS_12DeclGroupRefEEcvbEv", [p] => do
      let q ← load p .ptr; pure (ofBool (!(← valEq q .null)))
  | "_ZNK5clang9OpaquePtrINS_12DeclGroupRefEE3getEv", [p, sret] => do
      store sret .ptr (← load p .ptr); pure sret
  -- ASTConsumer::HandleTopLevelDecl dispatches to the generated printing consumer.
  | "_ZN5clang11ASTConsumer18HandleTopLevelDeclENS_12DeclGroupRefE", [consumer, dgr] =>
      Gen.run rejectExt 20000 Gen.Fn.«clang::InProcessPrintingASTConsumer::HandleTopLevelDecl(DeclGroupRef)»
        [consumer, dgr]
  -- Sema / ASTContext / diagnostics.
  | "_ZNK5clang4Sema14getDiagnosticsEv", [_] => pure (.ptr 0 0x8300)
  | "_ZNK5clang10ASTContext22getTranslationUnitDeclEv", [_] => pure (.ptr 0 0x7400)
  | "_ZNK5clang17DiagnosticsEngine16hasErrorOccurredEv", [_] => do
      let w ← get
      pure (.int (match w.extState.lookup "pwDiag" with | some (.int 1) => 1 | _ => 0))
  | "_ZN5clang17DiagnosticsEngine5ResetEb", [_, _] => do
      let c ← global "pwReset" 8
      let n ← (← load c (.int 8 false)).toInt
      store c (.int 8 false) (.int (n + 1))
      let w ← get
      set { w with extState := ("pwDiag", .int 0) :: w.extState.filter (fun p => p.1 != "pwDiag") }
      pure .unit
  | "_ZN5clang17DiagnosticsEngine9getClientEv", [_] => pure (.ptr 0 0x8400)
  | "_ZN5clang18DiagnosticConsumer5clearEv", [_] => pure .unit
  -- the CleanUpPTU function pointer
  | "pwCleanup", [_] => do
      let c ← global "pwCleanupCount" 8
      let n ← (← load c (.int 8 false)).toInt
      store c (.int 8 false) (.int (n + 1))
      pure .unit
  -- StringError/make_error plumbing
  | "_ZNSt10error_codeC1Ev", [p] => do memset p 0 16; pure .unit
  | "_ZSt11make_uniqueIN4llvm11StringErrorEJRA45_KcSt10error_codeEENSt8__detail9_MakeUniqIT_E15__single_objectEDpOT0_", [sret, _, _]
  | "_ZSt11make_uniqueIN4llvm11StringErrorEJRA16_KcSt10error_codeEENSt8__detail9_MakeUniqIT_E15__single_objectEDpOT0_", [sret, _, _] => do
      let e ← alloc 16 "StringError"
      memset e 0 16
      store e .ptr (.vt "llvm::ErrorInfoBase")
      store sret .ptr e
      pure sret
  | "_ZN4llvm13ErrorInfoBaseD1Ev", _ => pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EEC1INS0_11StringErrorES2_IS6_EvEEOS_IT_T0_E", [dst, src] => do
      let q ← load src .ptr
      store dst .ptr q
      store src .ptr .null
      pure .unit
  | "_ZNSt10unique_ptrIN4llvm11StringErrorESt14default_deleteIS1_EED1Ev", _ => pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EE7releaseEv", [p] => do
      let q ← load p .ptr
      store p .ptr .null
      pure q
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EEC1IS3_vEEPS1_", [p, q] => do
      store p .ptr q; pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EEC1EOS4_", [dst, src] => do
      let q ← load src .ptr
      store dst .ptr q
      store src .ptr .null
      pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EED1Ev", _ => pure .unit
  | "_ZN4llvm5ErrorD1Ev", _ => pure .unit
  | "_ZN4llvm8ExpectedIPN5clang19TranslationUnitDeclEEUt_D1Ev", _ => pure .unit
  | "__assert_fail", _ => pure .unit
  | "memset", [d, c, n] => do memset d (← c.toInt) (← n.toInt).toNat; pure d
  | "memcpy", [d, s, n] | "__builtin_memcpy", [d, s, n] => do
      memcpy d s (← n.toInt).toNat; pure d
  | "__builtin_is_constant_evaluated", [] => pure (.int 0)
  | "__builtin_expect", [v, _] => pure v
  | _, _ => fault s!"unmodeled parse-wrap ext: {name} / {args.length}"

def pwCall (f : Fn) (args : List Val) : M Val := GenParseWrap.run pwExt 30000 f args

/-- Run the extracted `ParseOrWrapTopLevelDecl` slice: (result-is-error, reset count, cleanup
count).  `mode = 0` is the rejected input, `mode = 1` the next input, `mode = 2` the control
after a reset. -/
def parseWrapRun (mode : Nat) (diag : Bool) : Option (Bool × Int × Int) :=
  let go : M (Bool × Int × Int) := do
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
    let _ ← pwCall Fn.«clang::parse_or_wrap_slice(Parser &, ASTConsumer &, Sema &, ASTContext &, void (*)(TranslationUnitDecl *))»
      [sret, parser, consumer, sema, ctx, cleanup]
    let isErr ← (← load (← ptrAdd sret 8) .bool).toInt
    let rc ← global "pwReset" 8
    let rn ← (← load rc (.int 8 false)).toInt
    let cc ← global "pwCleanupCount" 8
    let cn ← (← load cc (.int 8 false)).toInt
    pure (isErr != 0, rn, cn)
  let w : World :=
    { ({} : World) with extState :=
      [("pwMode", .int mode), ("pwDiag", .int (if diag then 1 else 0))] }
  match ((go.run).run w).1 with
  | .ok r => some r
  | .error (.fault m) => some (true, -1, -1)
  | _ => none

#eval parseWrapRun 0 false
#eval parseWrapRun 1 true
#eval parseWrapRun 2 false

/-- The rejected input's consumer refusal returns "Parsing failed. The consumer rejected a
decl", before the diagnostics reset. -/
theorem pw_reject_returns_error :
    parseWrapRun 0 false = some (true, 0, 0) := by
  decide +kernel

/-- The next input sees `Diags.hasErrorOccurred()`, runs `CleanUpPTU`, resets diagnostics, and
returns "Parsing failed."; the reset is visible. -/
theorem pw_next_diag_error :
    parseWrapRun 1 true = some (true, 1, 1) := by
  decide +kernel

/-- The control after the reset parses successfully and returns the translation unit. -/
theorem pw_after_reset_ok :
    parseWrapRun 2 false = some (false, 0, 0) := by
  decide +kernel

/-- **The rejected-value case on the full generated parser path**: the printed consumer rejects
the semimissing statement, the next input's `ParseOrWrapTopLevelDecl` sees the diagnostic error
and returns "Parsing failed." after `CleanUpPTU` and `Diags.Reset`, and the failed parse registers
no PTU.  The control after the reset parses successfully. -/
theorem gen_rejected_value_fails_next_input :
    (rejectRun false = some 0) ∧
    (rejectRun true = some 1) ∧
    (parseWrapRun 0 false = some (true, 0, 0)) ∧
    (parseWrapRun 1 true = some (true, 1, 1)) ∧
    (parseWrapRun 2 false = some (false, 0, 0)) ∧
    (parseSliceRun true = some (true, 0)) :=
  ⟨gen_reject_value_returns_false, gen_after_error_skips,
   pw_reject_returns_error, pw_next_diag_error, pw_after_reset_ok,
   parse_error_registers_no_ptu⟩

end Diff
