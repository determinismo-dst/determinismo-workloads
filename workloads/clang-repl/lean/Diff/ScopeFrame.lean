import Diff.ValueRefinement

/-!
# `Cpp.scope` frames for `block` and `Val.toInt`

The generated `ValueStorage::Release` evaluates under `Cpp.scope`, which prepends a scope frame.
These lemmas show that `Cpp.block` and `Val.toInt` only rewrite the scope field of the result
world, which is what the later `Release` proof needs.
-/

namespace Diff

open Cpp

/-- `Cpp.block` commutes with a scope-frame update: only the `scopes` field of the returned world
is replaced. -/
theorem eval_block_scopes (w : World) (s : List (List Cleanup)) (p : Val) (n : Nat) (why : String) :
    Eval (Cpp.block p n why) { w with scopes := s } =
      (match Eval (Cpp.block p n why) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  cases p <;> simp only [Cpp.block] <;>
    repeat' (first | split | simp_all [eval_bind, eval_get, eval_pure])

/-- `Val.toInt` commutes with a scope-frame update. -/
theorem eval_toInt_scopes (w : World) (s : List (List Cleanup)) (v : Val) :
    Eval (Cpp.Val.toInt v) { w with scopes := s } =
      (match Eval (Cpp.Val.toInt v) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  cases v with
  | int i => simp [Cpp.Val.toInt]
  | flt f => simp [Cpp.Val.toInt]
  | ptr b off =>
    by_cases hb : b = 0
    · subst b; simp [Cpp.Val.toInt]
    · simp [Cpp.Val.toInt]
  | fn n => simp [Cpp.Val.toInt]
  | vt c => simp [Cpp.Val.toInt]
  | undef => simp [Cpp.Val.toInt]
  | unit => simp [Cpp.Val.toInt]

/-- The expanded `Val.toInt` match, for goals where the definition has already unfolded. -/
theorem eval_toInt_match_scopes (w : World) (s : List (List Cleanup)) (v : Val) :
    Eval (match v with
      | Val.int v => pure v
      | Val.ptr 0 v => pure v
      | Val.ptr b off => pure (↑b * 4294967296 + off)
      | Val.undef => pure 0
      | v => fault (toString "not an integer: " ++ toString (repr v))) { w with scopes := s } =
      (match Eval (match v with
        | Val.int v => pure v
        | Val.ptr 0 v => pure v
        | Val.ptr b off => pure (↑b * 4294967296 + off)
        | Val.undef => pure 0
        | v => fault (toString "not an integer: " ++ toString (repr v))) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  change Eval (Cpp.Val.toInt v) { w with scopes := s } =
    (match Eval (Cpp.Val.toInt v) w with
     | (.ok a, w') => (.ok a, { w' with scopes := s })
     | (.error e, w') => (.error e, { w' with scopes := s }))
  exact eval_toInt_scopes w s v


theorem eval_map_scopes {α β : Type} (f : α → β) (m : M α) (w : World) (s : List (List Cleanup))
    (h : Eval m { w with scopes := s } =
      (match Eval m w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s }))) :
    Eval (f <$> m) { w with scopes := s } =
      (match Eval (f <$> m) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  change Eval (m >>= fun a => pure (f a)) { w with scopes := s } =
    (match Eval (m >>= fun a => pure (f a)) w with
     | (.ok a, w') => (.ok a, { w' with scopes := s })
     | (.error e, w') => (.error e, { w' with scopes := s }))
  rw [eval_bind]
  cases hm : Eval m w with
  | mk r w' =>
    cases r with
    | ok a =>
      have h' := h
      rw [hm] at h'
      rw [h']
      simp [hm, eval_pure]
    | error e =>
      have h' := h
      rw [hm] at h'
      rw [h']
      simp [hm]
/-- The `Val.int <$> Val.toInt` continuation used by the integer load path. -/
theorem eval_int_toInt_scopes (w : World) (s : List (List Cleanup)) (v : Val) :
    Eval (Val.int <$> Cpp.Val.toInt v) { w with scopes := s } =
      (match Eval (Val.int <$> Cpp.Val.toInt v) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  cases v with
  | int i => simp [Cpp.Val.toInt]
  | flt f => simp [Cpp.Val.toInt]
  | ptr b off =>
    by_cases hb : b = 0
    · subst b; simp [Cpp.Val.toInt]
    · simp [Cpp.Val.toInt]
  | fn n => simp [Cpp.Val.toInt]
  | vt c => simp [Cpp.Val.toInt]
  | undef => simp [Cpp.Val.toInt]
  | unit => simp [Cpp.Val.toInt]

end Diff
