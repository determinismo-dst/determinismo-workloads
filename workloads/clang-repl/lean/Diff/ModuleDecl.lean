import GenModuleDecl.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C30: an incremental PTU is an included file, so a module declaration is rejected

`Preprocessor::EnterSourceFileWithLexer` pushes the current lexer when a file is entered while
one is already current.  In incremental mode the previous PTU is still stopped at
`annot_repl_input_end`, so entering the next input leaves a non-empty `IncludeMacroStack`; the
module-declaration check then rejects `export module M;` with
`module declaration must not come from an #include directive`.

This is the reduced generated include-stack model from `PPLexerChange.cpp:109-113` and the
rejection check from `PPDirectives.cpp:4452-4455`.
-/

namespace Diff

open Cpp GenModuleDecl

def moduleDeclExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected module-decl ext: {name} / {args.length}"

def moduleDeclCall (f : Fn) (args : List Val) : M Val :=
  GenModuleDecl.run moduleDeclExt 1000 f args

/-- Run the generated include-stack/model check; `true` is the incremental entry with a current
lexer, `false` is a real main file. -/
def moduleDeclRun (incremental : Bool) : Option Int :=
  let go : M Int := do
    let r ← if incremental then
      moduleDeclCall Fn.«determinismo::incrementalModuleDecl(void *)» [Val.ptr 0 1]
    else
      moduleDeclCall Fn.«determinismo::mainModuleDecl(void *)» [Val.ptr 0 1]
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C30 on generated source**: entering an incremental input with a current lexer pushes the
include stack and the module declaration is rejected; a real main file has an empty stack and is
accepted. -/
theorem gen_module_decl_rejected_in_ptu :
    moduleDeclRun true = some 1 ∧ moduleDeclRun false = some 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
