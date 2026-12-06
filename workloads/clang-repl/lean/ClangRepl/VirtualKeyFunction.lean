import ClangRepl.Driver

/-!
# C60: a global polymorphic object before its key function misses the vtable

```
struct B { virtual int f(); virtual ~B(){} };
B obj;
int B::f(){ return 7; }
obj.f()
1
```

With an inline virtual destructor, `f` is the key function, so `B`'s vtable is emitted where
`int B::f` is defined. A global `B obj;` in an earlier PTU needs the vtable and fails with
`Symbols not found: [ __ZTV1B ]`; the object never materializes, and defining `f` later does not
recover it (`obj.f()` still reports `Failed to materialize symbols: { (main, { _obj }) }`). A
heap `new B()` before the definition fails the same way. Defining `f` first works, and a class
whose implicit destructor leaves the vtable emitted in the object's PTU also works. Native
clang++ builds the one-TU program and prints 7.
-/

namespace ClangRepl.VirtualKeyFunction

/-- Whether the key function is defined before the object. -/
inductive Order where
  | definedBefore
  | definedAfter
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missingVtable
  deriving Repr, DecidableEq

/-- A global object with an inline virtual destructor; `f` is the out-of-line key function. -/
def globalObject : Order → Outcome
  | .definedBefore => .value 7
  | .definedAfter => .missingVtable

/-- A later definition does not recover the failed global object. -/
def afterLaterDefinition : Outcome → Outcome
  | .missingVtable => .missingVtable
  | .value n => .value n

/-- An implicit (non-virtual) destructor leaves the vtable emitted in the object's PTU. -/
def implicitDtor (_ : Order) : Outcome := .value 7

/-- A heap object before the key function fails the same way. -/
def heapObject : Order → Outcome
  | .definedBefore => .value 7
  | .definedAfter => .missingVtable

/-- Native one-TU compilation works. -/
def nativeResult : Outcome := .value 7

/-- A global object before the key function misses `__ZTV1B`. -/
theorem key_after_missing : globalObject .definedAfter = .missingVtable := rfl

/-- Defining the key function first works. -/
theorem key_before_ok : globalObject .definedBefore = .value 7 := rfl

/-- Defining the key function later does not recover the object. -/
theorem later_does_not_recover :
    afterLaterDefinition (globalObject .definedAfter) = .missingVtable := rfl

/-- An implicit destructor avoids the key-function ordering. -/
theorem implicit_dtor_ok : implicitDtor .definedAfter = .value 7 := rfl

/-- A heap object before the key function also misses the vtable. -/
theorem heap_after_missing : heapObject .definedAfter = .missingVtable := rfl

/-- The native result. -/
theorem native_ok : nativeResult = .value 7 := rfl

/-- The driver hands the call to `ParseAndExecute`. -/
theorem use_line_action :
    ClangRepl.step [] "obj.f()".toList = .act (.parseAndExecute "obj.f()".toList) := by
  decide

end ClangRepl.VirtualKeyFunction
