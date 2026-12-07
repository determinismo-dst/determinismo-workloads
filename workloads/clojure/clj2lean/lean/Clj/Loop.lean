import Clj.Rt

/-! A total, kernel-reducible model of Lean's `while`/`for` loop.

The standard `Lean.Loop` `ForIn` instance is backed by `repeatM`, whose computational core
is a private `partial def`; the kernel therefore cannot unfold translated `while` loops.  The
generated Java back end uses `while` for many parser loops, which blocks semantic proofs even
though the enclosing generated functions are total.

This module supplies a higher-priority `ForIn` instance for `Lean.Loop` that runs the loop
body with a decreasing fuel argument.  The fuel is a fixed, very large constant; each actual
iteration consumes one unit, so ordinary loops reduce exactly as before in the kernel, while
the definition remains total.  A loop that exceeds the bound stops with its current state, an
explicit model boundary rather than an opaque partial recursion.
-/

namespace Clj

/-- Run a `ForIn`-shaped loop body until it reports `done`, using a structural fuel measure. -/
def loopForInFuel {m : Type u → Type v} [Monad m] {β : Type u} :
    Nat → β → (Unit → β → m (ForInStep β)) → m β
  | 0, init, _ => pure init
  | n + 1, init, f => do
      match ← f () init with
      | .done b => pure b
      | .yield b => loopForInFuel n b f

/-- Zero-fuel equation for the total loop body. -/
theorem loopForInFuel_zero {m : Type u → Type v} [Monad m] {β : Type u}
    (init : β) (f : Unit → β → m (ForInStep β)) :
    loopForInFuel 0 init f = pure init := rfl

/-- Successor equation for the total loop body. -/
theorem loopForInFuel_succ {m : Type u → Type v} [Monad m] {β : Type u}
    (n : Nat) (init : β) (f : Unit → β → m (ForInStep β)) :
    loopForInFuel (n + 1) init f =
      (do
        match ← f () init with
        | .done b => pure b
        | .yield b => loopForInFuel n b f) := rfl

/-- A high-priority replacement for the opaque `repeatM`-backed `Loop` instance.  The fuel
constant is large enough for every modeled parser loop; it is consumed one unit per actual
iteration, not eagerly. -/
instance (priority := high) [Monad m] : ForIn m Lean.Loop Unit where
  forIn := fun _ init f => loopForInFuel 1000000000000 init f

#print axioms loopForInFuel_zero
#print axioms loopForInFuel_succ

end Clj
