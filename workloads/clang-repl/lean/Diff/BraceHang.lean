import GenCompound.Run
import Diff.Print
import Diff.Overload

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-!
# C32/C33: the generated parser loops spin on `annot_repl_input_end`

`Parser::ParseCompoundStatementBody` (ParseStmt.cpp:1141-1292) and
`Parser::ParseInnerNamespace` (ParseDeclCXX.cpp:226-262) are copied verbatim into
`slices/ParseCompoundSlice.cpp` and translated into `GenCompound`.  Their loops run while
`Tok` is not `}` and not `eof`; an incremental input ends at `annot_repl_input_end`, and
`ParseStatementOrDeclaration`/`ParseExternalDeclaration` diagnose without consuming it, so the
loop never terminates.

The token queries and the parser/Sema calls are explicit external models here; the loops,
branches and fuel are the generated C++.
-/

namespace Diff

open Cpp GenCompound

/-- The token/parser boundary of the two generated loops. -/
def braceExt (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK5clang5Token2isENS_3tok9TokenKindE", _ => pure (.int 0)
  | "_ZNK5clang5Token5isNotENS_3tok9TokenKindE", [_, k] => do
      let kk ← k.toInt
      match (← get).extState.lookup "closed" with
      | some (.int 1) => pure (.int (if kk == 25 then 0 else 1))
      | _ => pure (.int 1)
  | "_ZNK5clang5Token11getLocationEv", [_, sret] => do
      store sret (.int 4 false) (.int 0); pure sret
  | "_ZNK5clang5Token17getAnnotationValueEv", _ => pure .null
  | "_ZN5clang6Parser29tryParseMisplacedModuleImportEv", _ => pure (.int 0)
  | "_ZN5clang6Parser15ConsumeNullStmtERN4llvm11SmallVectorIPNS_4StmtELj24EEE", _ => pure (.int 0)
  | "_ZN5clang6Parser27ParseStatementOrDeclarationERN4llvm11SmallVectorIPNS_4StmtELj24EEENS0_17ParsedStmtContextEPNS_14SourceLocationEPNS_9LabelDeclE",
      [_, sret, _, _, _, _] => do
      store sret .ptr .null; pure sret
  | "_ZN5clang12ActionResultIPNS_4StmtELb1EEC1Eb", [sret, _] => do
      store sret .ptr .null; pure sret
  | "_ZNK5clang12ActionResultIPNS_4StmtELb1EE8isUsableEv", _ => pure (.int 0)
  | "_ZNK5clang12ActionResultIPNS_4StmtELb1EE9isInvalidEv", _ => pure (.int 1)
  | "_ZNK5clang12ActionResultIPNS_4StmtELb1EE3getEv", _ => pure .null
  | "_ZN5clang24BalancedDelimiterTracker11consumeOpenEv", _ => pure (.int 0)
  | "_ZNK5clang12Preprocessor16getSourceManagerEv", _ => pure (.ptr 0 0x7001)
  | "_ZNK5clang12Preprocessor12getTargetInfoEv", _ => pure (.ptr 0 0x7002)
  | "_ZNK5clang10TargetInfo23supportSourceEvalMethodEv", _ => pure (.int 1)
  | "__assert_fail", _ => pure .unit
  | _, _ => pure (.int 0)

def braceCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | Fn.«llvm::SmallVectorBase<unsigned int>::size()» => pure (.int 0)
  | .ext name => braceExt name args
  | _ => pure (.int 0)

def braceWorld (closed : Bool) : World :=
  if closed then { ({} : World) with extState := [("closed", .int 1)] } else {}

/-- Run the generated `ParseCompoundStatementBody` on a parser stopped at the incremental end
token; `closed` makes the token look like `}` so the loop exits. -/
def compoundRun (closed : Bool) : Option String :=
  let go : M String := do
    let this ← alloc 512 "Parser"
    memset this 0 512
    let sret ← alloc 8 "StmtResult"
    let _ ← GenCompound.«clang::Parser::ParseCompoundStatementBody(_Bool)»
      braceCall 40 [this, sret, .int 0]
    pure "returned"
  match (go.run).run (braceWorld closed) with
  | (.ok s, _) => some s
  | (.error (.fuel), _) => some "fuel"
  | (.error (.fault m), _) => some ("fault: " ++ m)
  | _ => none

/-- Run the generated `ParseInnerNamespace` at `index == size`, i.e. inside the namespace body
loop; `closed` makes the token look like `}`. -/
def namespaceRun (closed : Bool) : Option String :=
  let go : M String := do
    let this ← alloc 512 "Parser"
    memset this 0 512
    let inner ← alloc 32 "InnerNSs"
    memset inner 0 32
    let inlineLoc ← alloc 4 "InlineLoc"
    memset inlineLoc 0 4
    let attrs ← alloc 80 "attrs"
    memset attrs 0 80
    let tracker ← alloc 64 "Tracker"
    memset tracker 0 64
    let _ ← GenCompound.«clang::Parser::ParseInnerNamespace(const InnerNamespaceInfoList &, unsigned int, SourceLocation &, ParsedAttributes &, BalancedDelimiterTracker &)»
      braceCall 40 [this, inner, .int 0, inlineLoc, attrs, tracker]
    pure "returned"
  match (go.run).run (braceWorld closed) with
  | (.ok s, _) => some s
  | (.error (.fuel), _) => some "fuel"
  | (.error (.fault m), _) => some ("fault: " ++ m)
  | _ => none

/-- **C32 on generated source**: `ParseCompoundStatementBody` spins on the incremental end token;
with a real `}` the control returns. -/
theorem gen_compound_body_repl_end_hangs :
    compoundRun false = some "fuel" ∧ compoundRun true = some "returned" :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **C33 on generated source**: `ParseInnerNamespace` has the same loop; the closed control
returns. -/
theorem gen_inner_namespace_repl_end_hangs :
    namespaceRun false = some "fuel" ∧ namespaceRun true = some "returned" :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
