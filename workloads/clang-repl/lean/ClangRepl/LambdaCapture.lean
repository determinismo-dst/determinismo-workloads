import ClangRepl.Driver

/-!
# C34: a direct top-level call to a lambda with a dynamic by-value init-capture reads zero

A namespace-scope lambda with an init capture

```
int a = 1;
auto l = [x = a + 1](){ return x; };
l()
```

returns `(int) 0`, not `(int) 2`. The closure itself is initialized correctly: calling the same
lambda through a function (`int g(){ return l(); }`, then `g()`) returns `(int) 2`. The same
PTU (`... ; l()` on one line) also returns 2.

The direct top-level call zeroes **all by-value captures** whenever at least one by-value
initializer is non-constant:

```
[x = 2]                 -> 2       (all constant; folded)
[x = 2, y = 3]          -> 5       (all constant)
[x = 2, y = a + 1]      -> 0       (dynamic y zeroes x too)
[x = a + 1, y = 3]      -> 0
[x = a + 1, &r = a]     -> 1       (reference capture still reads a)
[&r = a]                -> 1
a mutable [x = a + 1]   -> 1, 1    (zero closure each call; function path gives 3, 4)
```

A plain function object with the same dynamic member is also correct (`F f{a + 1}; f()` -> 2),
so this is specific to lambda by-value captures on the direct top-level call path.
-/

namespace ClangRepl.LambdaCapture

/-- A capture in a lambda closure. `isConst` is true when the initializer is a constant
expression (the only case the top-level path folds). -/
inductive Capture where
  | byValue (n : Nat) (isConst : Bool)
  | byRef (n : Nat)
  deriving Repr, DecidableEq

structure Closure where
  caps : List Capture := []
  deriving Repr, DecidableEq

/-- The real value in the closure; a function body reads this. -/
def val : Capture → Nat
  | .byValue n _ => n
  | .byRef n => n

def fnSum (c : Closure) : Nat := (c.caps.map val).sum

/-- The top-level path folds the whole closure only when every by-value capture is constant.
A reference capture does not prevent folding. -/
def allByValueConst (caps : List Capture) : Bool :=
  caps.all (fun c =>
    match c with
    | .byValue _ k => k
    | .byRef _ => true)

/-- On the direct top-level call, a non-constant by-value capture is read as zero (and so are
the constant by-value captures with it); reference captures still read their referent. -/
def topVal (fold : Bool) : Capture → Nat
  | .byValue n _ => if fold then n else 0
  | .byRef n => n

def topSum (c : Closure) : Nat :=
  let fold := allByValueConst c.caps
  (c.caps.map (topVal fold)).sum

/-- A single dynamic by-value capture reads zero at top level. -/
theorem top_dynamic_zero : topSum ⟨[.byValue 2 false]⟩ = 0 := rfl

/-- A single constant capture is kept. -/
theorem top_const_two : topSum ⟨[.byValue 2 true]⟩ = 2 := rfl

/-- Two constant captures are kept. -/
theorem top_const_five : topSum ⟨[.byValue 2 true, .byValue 3 true]⟩ = 5 := rfl

/-- One dynamic capture zeroes the constant by-value capture too. -/
theorem top_mixed_zero : topSum ⟨[.byValue 2 true, .byValue 2 false]⟩ = 0 := rfl

/-- A reference capture is still read. -/
theorem top_ref_kept : topSum ⟨[.byRef 1]⟩ = 1 := rfl

/-- A dynamic by-value capture is zero, but the reference capture next to it is 1. -/
theorem top_dynamic_ref : topSum ⟨[.byValue 2 false, .byRef 1]⟩ = 1 := rfl

/-- A function body reads the real capture. -/
theorem fn_dynamic_two : fnSum ⟨[.byValue 2 false]⟩ = 2 := rfl

/-- The two call paths differ observably. -/
theorem top_differs_from_fn :
    topSum ⟨[.byValue 2 false]⟩ ≠ fnSum ⟨[.byValue 2 false]⟩ := by
  decide

/-- The driver hands `l()` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "l()".toList = .act (.parseAndExecute "l()".toList) := by
  decide

end ClangRepl.LambdaCapture
