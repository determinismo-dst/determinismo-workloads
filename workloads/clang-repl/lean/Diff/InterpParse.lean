import GenInterpParse
import Diff.Print

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-!
# The failed-parse branch of `clang::Interpreter::Parse`

`GenInterpParse` translates `slices/InterpParseSlice.cpp`, mechanically extracted from
`Interpreter.cpp:565-571`: the actual lines

    llvm::Expected<TranslationUnitDecl *> TuOrErr = IncrParser->Parse(Code);
    if (!TuOrErr)
      return TuOrErr.takeError();
    PartialTranslationUnit &LastPTU = IncrParser->RegisterPTU(*TuOrErr);
    return LastPTU;

with the incremental parser and code as parameters.  This proves on the generated code that a
failed `IncrementalParser::Parse` returns before `RegisterPTU`: C13's parse-side mechanism.
-/

namespace Diff

open Cpp GenInterpParse

def ipExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNKSt10unique_ptrIN5clang17IncrementalParserESt14default_deleteIS1_EEptEv", [p] =>
      load p .ptr
  | "_ZN5clang17IncrementalParser5ParseEN4llvm9StringRefE", [_, sret, _] => do
      let fail := match (← get).extState.lookup "parseFails" with
        | some (.int 1) => true
        | _ => false
      memset sret 0 16
      if fail then
        store (← ptrAdd sret 8) .bool (.int 1)
      else
        store sret .ptr (.ptr 0 0x7000)
        store (← ptrAdd sret 8) .bool (.int 0)
      pure .unit
  | "_ZN5clang17IncrementalParser11RegisterPTUEPNS_19TranslationUnitDeclESt10unique_ptrIN4llvm6ModuleESt14default_deleteIS5_EE", _ => do
      let c ← global "ipRegCount" 8
      let n ← (← load c (.int 8 false)).toInt
      store c (.int 8 false) (.int (n + 1))
      pure (.ptr 0 0x7100)
  | "_ZNSt10unique_ptrIN4llvm6ModuleESt14default_deleteIS1_EEC1IS3_vEEv", [p] => do
      store p .ptr .null; pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EEC1EOS4_", [dst, src] => do
      let p ← load src .ptr
      store dst .ptr p
      store src .ptr .null
      pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EE7releaseEv", [p] => do
      let q ← load p .ptr
      store p .ptr .null
      pure q
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EEC1IS3_vEEPS1_", [p, q] => do
      store p .ptr q; pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EED1Ev", _ => pure .unit
  | "_ZNSt10unique_ptrIN4llvm6ModuleESt14default_deleteIS1_EED1Ev", _ => pure .unit
  | "_ZNSt17reference_wrapperIN5clang22PartialTranslationUnitEEC1IRS1_vPS1_EEOT_", [sret, p] => do
      store sret .ptr p; pure sret
  | "_ZN4llvm8ExpectedIPN5clang19TranslationUnitDeclEEUt_D1Ev", _ => pure .unit
  | "_ZN4llvm13ErrorInfoBaseD1Ev", _ => pure .unit
  | "__assert_fail", _ => pure .unit
  | _, _ => fault s!"unmodeled interp-parse ext: {name} / {args.length}"

def ipCall (f : Fn) (args : List Val) : M Val := GenInterpParse.run ipExt 4000 f args

def parseSliceM : M (Bool × Int) := do
  let parser ← alloc 16 "IncrementalParser"
  memset parser 0 16
  let parserU ← alloc 8 "unique_ptr<IncrementalParser>"
  store parserU .ptr parser
  let codeBytes ← alloc 11 "code"
  writeBytes codeBytes "1aap = 42;".toUTF8.toList
  let code ← alloc 16 "StringRef"
  store code .ptr codeBytes
  store (← ptrAdd code 8) (.int 8 false) (.int 10)
  let sret ← alloc 16 "Expected<PTU&>"
  memset sret 0 16
  let _ ← ipCall Fn.«clang::parse_error_slice(std::unique_ptr<IncrementalParser> &, llvm::StringRef)»
    [sret, parserU, code]
  let isErr ← (← load (← ptrAdd sret 8) .bool).toInt
  let c ← global "ipRegCount" 8
  let n ← (← load c (.int 8 false)).toInt
  pure (isErr != 0, n)

/-- Run the extracted `Interpreter::Parse` error branch with `parseFails`; return
(result-is-error, RegisterPTU count). -/
def parseSliceRun (parseFails : Bool) : Option (Bool × Int) :=
  let w : World := if parseFails then { ({} : World) with extState := [("parseFails", .int 1)] } else {}
  match ((parseSliceM.run).run w).1 with
  | .ok r => some r
  | .error _ => none

#eval parseSliceRun true
#eval parseSliceRun false
#eval! (let w : World := {}
  match ((parseSliceM.run).run w).1 with
  | .ok r => s!"ok {r}"
  | .error (.fault m) => "fault: " ++ m
  | .error _ => "stopped")

/-- A failed `IncrementalParser::Parse` takes the early return: the generated slice reports an
error and never calls `RegisterPTU`. -/
theorem parse_error_registers_no_ptu : parseSliceRun true = some (true, 0) := by
  decide +kernel

/-- The control: a successful parse reaches `RegisterPTU` exactly once. -/
theorem parse_ok_registers_ptu : parseSliceRun false = some (false, 1) := by
  decide +kernel

end Diff
