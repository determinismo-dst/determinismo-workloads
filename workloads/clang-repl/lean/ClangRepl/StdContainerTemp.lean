import ClangRepl.Driver

/-!
# C53: temporary standard containers miss libc++ helpers at top level

```
#include <list>
std::list<int>{1,2,3}.size()
```

fails to materialize libc++ node/allocator helpers (`__list_node`, `__compressed_pair`,
`__is_overaligned_for_new`, ...). Named containers work:

```
std::list<int> l{1,2,3}; l.size()      -> 3
std::deque<int> d{1,2,3}; d.size()     -> 3
std::stack<int> s; s.size()            -> 0
```

The same failure hits temporary `deque`, `multiset`, `multimap`, `unordered_multiset`,
`priority_queue`, `stack`, and `queue`. This is the C44 temporary-helper family for the node and
adaptor containers; native clang++/libc++ runs the temporary list/deque sizes (3, 3).
-/

namespace ClangRepl.StdContainerTemp

/-- A container and whether it is a temporary or a named object. -/
inductive Use where
  | tempList
  | namedList
  | tempDeque
  | namedDeque
  | tempStack
  | namedStack
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing
  deriving Repr, DecidableEq

/-- Temporaries miss the helpers; named containers work. -/
def result : Use → Outcome
  | .tempList => .missing
  | .namedList => .value 3
  | .tempDeque => .missing
  | .namedDeque => .value 3
  | .tempStack => .missing
  | .namedStack => .value 0

/-- The temporary list misses the helpers. -/
theorem temp_list_missing : result .tempList = .missing := rfl

/-- A named list works. -/
theorem list_ok : result .namedList = .value 3 := rfl

/-- The temporary deque misses them. -/
theorem temp_deque_missing : result .tempDeque = .missing := rfl

/-- A named deque works. -/
theorem deque_ok : result .namedDeque = .value 3 := rfl

/-- The temporary stack misses them. -/
theorem temp_stack_missing : result .tempStack = .missing := rfl

/-- A named stack works. -/
theorem stack_ok : result .namedStack = .value 0 := rfl

/-- The driver hands the temporary list expression to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "std::list<int>{1,2,3}.size()".toList =
      .act (.parseAndExecute "std::list<int>{1,2,3}.size()".toList) := by
  decide

end ClangRepl.StdContainerTemp
