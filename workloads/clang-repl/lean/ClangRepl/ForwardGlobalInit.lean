import ClangRepl.Driver

/-!
# C55: a global dynamic initializer cannot use a later PTU's definition

```
int f();
int a = f();
int f(){ return 7; }
a
1
```

`a`'s initializer is materialized when its own PTU is added, before `f` is defined. The JIT
reports `Symbols not found: [ __Z1fv ]`, fails to materialize the initializer and `a`, and
defining `f` afterwards does not retry them; the later `a` line reports `Failed to materialize
symbols: { (main, { _a }) }`. Native clang++ (one TU) prints 7.

Defining `f` before `a` works, declaring and defining `f` in the same PTU as `a` works, and a
pointer to a later-defined `f` works because its initializer needs no call. A function-local
`static` whose initializer calls a later definition also works, because the function body runs
only after the definition exists.
-/

namespace ClangRepl.ForwardGlobalInit

/-- When the called function is defined relative to the initializer's PTU. -/
inductive Order where
  | definedBefore
  | definedAfter
  deriving Repr, DecidableEq

/-- Whether the global variable is initialized and usable. -/
inductive VarState where
  | ready (n : Nat)
  | failed
  deriving Repr, DecidableEq

/-- Materializing a global whose initializer calls a not-yet-defined function. -/
def initState : Order → VarState
  | .definedBefore => .ready 7
  | .definedAfter => .failed

/-- A later definition does not retry the failed initializer. -/
def afterLaterDefinition : VarState → VarState
  | .failed => .failed
  | .ready n => .ready n

/-- A pointer initializer needs no call and works even when `f` is defined later. -/
def pointerState (_ : Order) : VarState := .ready 7

/-- A function-local `static` is initialized on the first call, after the definition exists. -/
def lazyStaticState : VarState := .ready 9

/-- A forward-declared callee fails the global initializer. -/
theorem forward_init_fails : initState .definedAfter = .failed := rfl

/-- A callee defined before the initializer works. -/
theorem defined_before_ok : initState .definedBefore = .ready 7 := rfl

/-- Defining the callee later does not recover the failed initializer. -/
theorem later_definition_does_not_recover :
    afterLaterDefinition (initState .definedAfter) = .failed := rfl

/-- A pointer to a later-defined function initializes fine. -/
theorem pointer_init_ok : pointerState .definedAfter = .ready 7 := rfl

/-- A function-local static initialized from a later definition works on first call. -/
theorem lazy_static_ok : lazyStaticState = .ready 9 := rfl

/-- The driver hands the use to `ParseAndExecute`. -/
theorem use_line_action :
    ClangRepl.step [] "a".toList = .act (.parseAndExecute "a".toList) := by
  decide

end ClangRepl.ForwardGlobalInit
