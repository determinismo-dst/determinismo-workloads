import ClangRepl.Driver

/-!
# C41: a top-level member-template lambda argument crashes the Itanium mangler

Passing a lambda to a **member** function template in a top-level statement

```
struct S { template<typename F> int call(F f){ return f(); } };
S{}.call([]{ return 7; })
```

SIGSEGVs. The stack is not runtime code; it is the Itanium mangler:

```
CXXNameMangler::mangleUnqualifiedName(...)
CXXNameMangler::mangleTemplateArg(...)
CXXNameMangler::mangleFunctionEncoding(...)
ItaniumMangleContextImpl::mangleCXXName(...)
CodeGenModule::getMangledName(...)
```

The lambda argument has no enclosing function context at namespace/top level, so mangling the
member-template specialization dereferences a missing enclosing context. A **free** function
template with the same lambda works, a function argument works, and the same member-template
call inside a real function body works.

Native clang++ compiles and runs `int x = S{}.call([]{ return 7; });` (exit 0).
-/

namespace ClangRepl.MemberLambdaMangle

/-- The callee form. -/
inductive Callee where
  | freeTemplate
  | memberTemplate
  deriving Repr, DecidableEq

/-- The template argument. -/
inductive Arg where
  | lambda
  | function
  deriving Repr, DecidableEq

/-- Where the call appears. -/
inductive Ctx where
  | topLevel
  | functionBody
  deriving Repr, DecidableEq

/-- The lambda's enclosing mangling context: a real function body has one; the top-level
synthetic `__stmts__` context does not. -/
def enclosingCtx : Ctx → Option String
  | .topLevel => none
  | .functionBody => some "g"

/-- The mangler result. -/
inductive Result where
  | ok
  | crash
  deriving Repr, DecidableEq

/-- A member-template specialization with a context-less lambda crashes in
`mangleUnqualifiedName`; every other combination mangles. -/
def mangle (c : Callee) (a : Arg) (ctx : Ctx) : Result :=
  match c, a, enclosingCtx ctx with
  | .memberTemplate, .lambda, none => .crash
  | _, _, _ => .ok

/-- A top-level member-template lambda argument crashes the mangler. -/
theorem member_template_lambda_top_crashes :
    mangle .memberTemplate .lambda .topLevel = .crash := rfl

/-- A free function template with a lambda mangles. -/
theorem free_template_lambda_ok :
    mangle .freeTemplate .lambda .topLevel = .ok := rfl

/-- A function argument to a member template mangles. -/
theorem member_template_function_ok :
    mangle .memberTemplate .function .topLevel = .ok := rfl

/-- The same member-template call inside a real function body has an enclosing context. -/
theorem member_template_lambda_in_function_ok :
    mangle .memberTemplate .lambda .functionBody = .ok := rfl

/-- The driver hands the top-level call to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "S{}.call([]{ return 7; })".toList =
      .act (.parseAndExecute "S{}.call([]{ return 7; })".toList) := by
  decide

end ClangRepl.MemberLambdaMangle
