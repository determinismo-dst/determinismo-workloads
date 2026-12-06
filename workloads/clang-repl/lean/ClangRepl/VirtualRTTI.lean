import ClangRepl.Driver

/-!
# C59: a global derived object re-emits the polymorphic base's RTTI

```
struct B { virtual ~B(); int b = 1; };
B::~B(){}
struct D : B { int d = 2; };
D obj;
obj.d
1
```

`B`'s virtual destructor is its key function, so defining `B::~B` in an earlier PTU emits
`B`'s RTTI there. Defining a global `D obj;` in a later PTU re-emits the base RTTI and the JIT
reports `duplicate definition of symbol '__ZTI1B'` (or `__ZTS1B`); the `_obj` initializer then
fails to materialize, and `obj.d` (and even the following input) prints nothing. A base whose
key function is inline, or defining the base, key function, derived class, and object in one
PTU, works; defining `D` alone or only a `D*` pointer does not trigger it. Native clang++ runs
the same sequence and prints `d=2 b=1`.
-/

namespace ClangRepl.VirtualRTTI

/-- Where the polymorphic base's key function is defined. -/
inductive BaseKey where
  | inlineKey
  | outOfLineEarlier
  | outOfLineSamePtu
  deriving Repr, DecidableEq

inductive Outcome where
  | ok (n : Nat)
  | duplicate (sym : String)
  deriving Repr, DecidableEq

/-- A global `D obj;` with data members. -/
def globalDerived : BaseKey → Outcome
  | .inlineKey => .ok 2
  | .outOfLineEarlier => .duplicate "__ZTI1B"
  | .outOfLineSamePtu => .ok 2

/-- Defining `D` alone does not emit the duplicate. -/
def classOnly (_ : BaseKey) : Outcome := .ok 0

/-- A `D*` pointer does not need the object/vtable emission. -/
def pointerOnly (_ : BaseKey) : Outcome := .ok 0

/-- Native one-TU compilation works. -/
def nativeResult : Outcome := .ok 2

/-- An earlier out-of-line key function makes the global object duplicate the base RTTI. -/
theorem out_of_line_earlier_duplicate :
    globalDerived .outOfLineEarlier = .duplicate "__ZTI1B" := rfl

/-- An inline key function works. -/
theorem inline_key_ok : globalDerived .inlineKey = .ok 2 := rfl

/-- Defining everything in one PTU works. -/
theorem same_ptu_ok : globalDerived .outOfLineSamePtu = .ok 2 := rfl

/-- A class definition alone works. -/
theorem class_only_ok : classOnly .outOfLineEarlier = .ok 0 := rfl

/-- A pointer alone works. -/
theorem pointer_only_ok : pointerOnly .outOfLineEarlier = .ok 0 := rfl

/-- The duplicate differs from the same-PTU success. -/
theorem duplicate_differs :
    globalDerived .outOfLineEarlier ≠ globalDerived .outOfLineSamePtu := by
  decide

/-- The native result. -/
theorem native_ok : nativeResult = .ok 2 := rfl

/-- The driver hands the global object definition to `ParseAndExecute`. -/
theorem object_line_action :
    ClangRepl.step [] "D obj;".toList = .act (.parseAndExecute "D obj;".toList) := by
  decide

/-- A direct `typeid(B) == typeid(B)` comparison. -/
def typeidUse : BaseKey → Outcome
  | .inlineKey => .ok 1
  | .outOfLineEarlier => .duplicate "__ZTI1B"
  | .outOfLineSamePtu => .ok 1

/-- Native one-TU `typeid` use works. -/
def typeidNative : Outcome := .ok 1

/-- A direct typeid use duplicates the base RTTI too. -/
theorem typeid_out_of_line_duplicate :
    typeidUse .outOfLineEarlier = .duplicate "__ZTI1B" := rfl

/-- An inline key function keeps typeid working. -/
theorem typeid_inline_ok : typeidUse .inlineKey = .ok 1 := rfl

/-- Defining the key function and using typeid in one PTU works. -/
theorem typeid_same_ptu_ok : typeidUse .outOfLineSamePtu = .ok 1 := rfl

/-- The typeid duplicate differs from the inline success. -/
theorem typeid_duplicate_differs :
    typeidUse .outOfLineEarlier ≠ typeidUse .inlineKey := by
  decide

/-- Native one-TU typeid works. -/
theorem typeid_native_ok : typeidNative = .ok 1 := rfl

/-- The driver hands the typeid comparison to `ParseAndExecute`. -/
theorem typeid_line_action :
    ClangRepl.step [] "typeid(B) == typeid(B)".toList =
      .act (.parseAndExecute "typeid(B) == typeid(B)".toList) := by
  decide

end ClangRepl.VirtualRTTI
