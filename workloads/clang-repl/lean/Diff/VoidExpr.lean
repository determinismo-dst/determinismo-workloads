import Diff.Print
import Gen.Run

/-!
# C96: the generated `InterfaceKindVisitor` drops a `void` expression

`InterpreterValuePrinter.cpp`'s `InterfaceKindVisitor::VisitBuiltinType` decides whether the
top-level expression `E` is appended to the synthesized `__clang_Interpreter_SetValueNoAlloc`
call.  For a `void` builtin type the `isVoidType()` branch is empty: it falls through to
`return InterfaceKind::NoAlloc` without appending `E`, so the expression is never a subexpression
of the code that runs.  A floating type appends `E` and is the control.

The generated `VisitBuiltinType` body is run here on a fake visitor and a fake `BuiltinType`.
Only the type predicates and the `Args` `SmallVector` are external; the branch structure is the
translated C++.
-/

namespace Diff

open Cpp Gen

/-- The type predicates `VisitBuiltinType` asks and the generated integral helper. -/
def voidExt (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK5clang4Type13isNullPtrTypeEv", _ => pure (.int 0)
  | "_ZNK5clang4Type14isFloatingTypeEv", _ => do
      match (← get).extState.lookup "voidKind" with
      | some (.fn "float") => pure (.int 1)
      | _ => pure (.int 0)
  | "_ZNK5clang4Type27isIntegralOrEnumerationTypeEv", _ => pure (.int 0)
  | "_ZNK5clang4Type10isVoidTypeEv", _ => do
      match (← get).extState.lookup "voidKind" with
      | some (.fn "void") => pure (.int 1)
      | _ => pure (.int 0)
  | "_ZN5clang24InterfaceKindVisitor23HandleIntegralOrEnumTypeEPKNS_4TypeE", _ => pure .unit
  | "__assert_fail", _ => pure .unit
  | _, _ => fault s!"unmodeled void ext: {name} / {args.length}"

/-- The `Args.push_back(E)` boundary: record what the generated code appends. -/
def voidCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | Fn.«llvm::SmallVectorTemplateBase<clang::Expr *>::push_back(ValueParamT)» => do
      event "push" args
      pure .unit
  | .ext name => voidExt name args
  | _ => fault s!"unmodeled void call: {repr f}"

/-- Run the generated `VisitBuiltinType` for a `void` or `float` builtin type.  Return the
`InterfaceKind` (0 is `NoAlloc`), the number of appended expressions, and their addresses. -/
def voidRun (kind : String) : Option (Int × Nat × List Int) :=
  let go : M (Int × Nat × List Int) := do
    let this ← alloc 24 "InterfaceKindVisitor"
    memset this 0 24
    let argsBuf ← alloc 64 "SmallVector"
    memset argsBuf 0 64
    store (← ptrAdd this 8) .ptr (.ptr 0 0x9000)
    store (← ptrAdd this 16) .ptr argsBuf
    let tyCell ← alloc 8 "Type*"
    store tyCell .ptr (.ptr 0 0x7000)
    let r ← Gen.«clang::InterfaceKindVisitor::VisitBuiltinType(const BuiltinType *)»
      voidCall 2000 [this, tyCell]
    let es := (← get).events.toList.filter (fun e => e.what == "push")
    let vals ← es.mapM fun e => match e.args with
      | [_, v] => v.toInt
      | _ => pure (-1)
    pure ((← r.toInt), es.length, vals)
  let w : World := { ({} : World) with extState := [("voidKind", .fn kind)] }
  match ((go.run).run w).1 with
  | .ok r => some r
  | .error _ => none

#eval voidRun "void"
#eval voidRun "float"

/-- **C96 on the generated visitor**: a `void` builtin type returns `NoAlloc` without appending
the expression to `Args`, so the expression is not evaluated by the synthesized value call. -/
theorem gen_visitBuiltin_void_drops_expr :
    voidRun "void" = some (0, 0, []) := by
  decide +kernel

/-- The control: a floating builtin type appends `E` (address `0x9000`) before returning
`NoAlloc`. -/
theorem gen_visitBuiltin_float_keeps_expr :
    voidRun "float" = some (0, 1, [0x9000]) := by
  decide +kernel

end Diff
