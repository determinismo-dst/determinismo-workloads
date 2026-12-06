import ClangRepl.Driver

/-!
# C45: a global template specialization with a lambda argument loses pushes across PTUs

```
#include <queue>
#include <vector>
auto cmp = [](int a, int b){ return a > b; };
std::priority_queue<int, std::vector<int>, decltype(cmp)> q(cmp);
q.push(1); q.push(3); q.push(2);
q.size()
```

returns `(unsigned long) 0`, not 3. The pushes went to a different `q`: each PTU gives the
global specialization a different symbol because the lambda comparator's type identity is not
stable across PTUs. A later `q.top()` then crashes on the empty duplicate. A named functor,
a function-pointer comparator, and the same lambda within one PTU keep one object:

```
struct C { bool operator()(int a,int b){ return a > b; } };
priority_queue<int, vector<int>, C> q;    pushes; q.size() -> 3
int (*cmp)(int,int); ...                 pushes; q.size() -> 3
auto cmp = [...]; q(cmp); pushes; q.size() on one line -> 3
```

Native clang++/libc++ runs the lambda case (size 3).
-/

namespace ClangRepl.LambdaGlobalTemplate

/-- The comparator kind. -/
inductive Cmp where
  | lambda
  | functor
  | fnptr
  deriving Repr, DecidableEq

/-- Whether the comparator type has a stable identity across PTUs. -/
def stableIdentity : Cmp → Bool
  | .lambda => false
  | .functor => true
  | .fnptr => true

/-- The queue size after three pushes in an earlier PTU. A lambda specialization gets a
different global object per PTU, so the pushes are lost. -/
def sizeAfterPush : Cmp → Nat
  | .lambda => 0
  | .functor => 3
  | .fnptr => 3

/-- The same pushes and `size()` within one PTU see one object. -/
def sizeSamePtu (_ : Cmp) : Nat := 3

/-- A later `top()`; the lambda duplication leaves an empty queue. -/
inductive TopResult where
  | value (n : Nat)
  | crash
  deriving Repr, DecidableEq

def topAfterPush : Cmp → TopResult
  | .lambda => .crash
  | .functor => .value 1
  | .fnptr => .value 1

/-- A lambda-comparator global loses its pushes across PTUs. -/
theorem lambda_loses_pushes : sizeAfterPush .lambda = 0 := rfl

/-- A named functor keeps them. -/
theorem functor_keeps_pushes : sizeAfterPush .functor = 3 := rfl

/-- A function pointer keeps them. -/
theorem fnptr_keeps_pushes : sizeAfterPush .fnptr = 3 := rfl

/-- Within one PTU the lambda specialization works. -/
theorem lambda_same_ptu_ok : sizeSamePtu .lambda = 3 := rfl

/-- The later `top()` on the duplicate empty queue crashes. -/
theorem lambda_top_after_push_crashes : topAfterPush .lambda = .crash := rfl

/-- The driver hands `q.size()` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "q.size()".toList = .act (.parseAndExecute "q.size()".toList) := by
  decide

end ClangRepl.LambdaGlobalTemplate
