import GenMemberLoop.Run
import Diff.Print

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-!
# C34: the generated member-specification loop spins on `annot_repl_input_end`

The actual loop from `Parser::ParseCXXMemberSpecification` (`ParseDeclCXX.cpp:3689-3701`) is
copied verbatim by `extract-member-loop.py` into a reduced wrapper: `LoopToken::isNot`,
`tryParseMisplacedModuleImport`, the member-declaration call, `MaybeDestroyTemplateIds` and
`Tracker::consumeClose` have empty/fixed bodies.  The loop, branches and fuel are the generated
C++.

The incremental end token is neither `}` nor `eof`, and the member-declaration call consumes
nothing, so the loop never terminates.  The closed-brace token is the control.
-/

namespace Diff

open Cpp GenMemberLoop

/-- No external calls: the reduced wrapper supplies every helper. -/
def memberLoopExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected member-loop ext: {name} / {args.length}"

def memberLoopCall (f : Fn) (args : List Val) : M Val :=
  GenMemberLoop.run memberLoopExt 1000 f args

/-- Run the generated member loop.  `closed` sets `Tok.Kind` to `r_brace`; otherwise it is
`annot_repl_input_end`. -/
def memberLoopRun (closed : Bool) : Option String :=
  let go : M String := do
    let this ← alloc 32 "MemberLoopSlice"
    memset this 0 32
    let tag ← alloc 8 "TagDecl"
    memset tag 0 8
    -- the tag must be non-null so the generated `if (TagDecl)` enters the loop
    let _ ← memberLoopCall Fn.«determinismo::MemberLoopSlice::setTag(void *)» [this, tag]
    let _ ← if closed then
      memberLoopCall Fn.«determinismo::MemberLoopSlice::setClose()» [this]
    else
      memberLoopCall Fn.«determinismo::MemberLoopSlice::setReplEnd()» [this]
    let _ ← GenMemberLoop.«determinismo::MemberLoopSlice::run()» memberLoopCall 20 [this]
    pure "returned"
  match (go.run).run ({} : World) with
  | (.ok s, _) => some s
  | (.error (.fuel), _) => some "fuel"
  | (.error (.fault m), _) => some ("fault: " ++ m)
  | _ => none

/-- **C34 on generated source**: the copied member-specification loop spins on the incremental
end token; the closed-brace control returns. -/
theorem gen_member_spec_repl_end_hangs :
    memberLoopRun false = some "fuel" ∧ memberLoopRun true = some "returned" :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
