import Diff.UndoRefine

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

/-- `Cpp.load` commutes with a scope-frame update. -/
theorem eval_load_scopes (w : World) (s : List (List Cleanup)) (p : Val) (t : Ty) :
    Eval (Cpp.load p t) { w with scopes := s } =
      (match Eval (Cpp.load p t) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  simp only [Cpp.load]
  simp only [eval_bind, eval_block_scopes]
  cases hb : Eval (Cpp.block p t.size "load") w with
  | mk r w' =>
    cases r with
    | error e =>
      simp only [hb]
    | ok a =>
      simp only [hb]
      obtain ⟨b, off, bl⟩ := a
      cases t with
      | int sz sg =>
        dsimp only
        cases hdec : Cpp.decode (bl.cells.extract off (off + (Ty.int sz sg).size)).toList with
        | some n => simp [hdec]
        | none =>
          simp only [hdec]
          cases hcs : (bl.cells.extract off (off + (Ty.int sz sg).size)).toList with
          | nil => simp [hcs]
          | cons c rest =>
            cases c with
            | frag v i n =>
              by_cases hi : i = 0 <;> by_cases hn : n = 8
              · subst hi
                subst hn
                by_cases hsz : (sz == 8) = true
                · simp only [hsz, ite_true]
                  change Eval (Val.int <$> Cpp.Val.toInt v) { w' with scopes := s } =
                    (match Eval (Val.int <$> Cpp.Val.toInt v) w' with
                     | (.ok a, w'') => (.ok a, { w'' with scopes := s })
                     | (.error e, w'') => (.error e, { w'' with scopes := s }))
                  exact eval_int_toInt_scopes w' s v
                · simp [hsz]
              · simp [hi, hn]
              · simp [hi, hn]
              · simp [hi, hn]
            | byte x => simp [hcs]
            | undef => simp [hcs]
      | bool =>
        dsimp only
        cases hdec : Cpp.decode (bl.cells.extract off (off + Ty.bool.size)).toList <;> simp [hdec]
      | ptr =>
        dsimp only
        cases hcs : (bl.cells.extract off (off + Ty.ptr.size)).toList with
        | nil => cases hdec : Cpp.decode [] <;> simp [hcs, hdec]
        | cons c rest =>
          cases c with
          | frag v i n =>
            by_cases hi : i = 0 <;> by_cases hn : n = 8
            · subst hi
              subst hn
              change Eval
                  (if (rest.length == 7 &&
                      (rest.zipIdx.all fun x => match x.fst with
                        | Cell.frag _ j 8 => j == x.snd + 1
                        | _ => false)) = true then
                    pure v
                  else pure Val.undef) { w' with scopes := s } =
                (match Eval
                    (if (rest.length == 7 &&
                        (rest.zipIdx.all fun x => match x.fst with
                          | Cell.frag _ j 8 => j == x.snd + 1
                          | _ => false)) = true then
                      pure v
                    else pure Val.undef) w' with
                 | (.ok a, w'') => (.ok a, { w'' with scopes := s })
                 | (.error e, w'') => (.error e, { w'' with scopes := s }))
              by_cases hcond :
                  (rest.length == 7 &&
                    (rest.zipIdx.all fun x => match x.fst with
                      | Cell.frag _ j 8 => j == x.snd + 1
                      | _ => false)) = true <;> simp [hcond, eval_pure]
            · subst hi
              simp [hn]
              cases hdec : Cpp.decode (Cell.frag v 0 n :: rest) <;> simp [hdec, eval_pure]
            · subst hn
              simp [hi]
              cases hdec : Cpp.decode (Cell.frag v i 8 :: rest) <;> simp [hdec, eval_pure]
            · simp [hi, hn]
              cases hdec : Cpp.decode (Cell.frag v i n :: rest) <;> simp [hdec, eval_pure]
          | byte x =>
            cases hdec : Cpp.decode (Cell.byte x :: rest) <;> simp [hdec, eval_pure]
          | undef =>
            cases hdec : Cpp.decode (Cell.undef :: rest) <;> simp [hdec, eval_pure]
      | flt sz =>
        dsimp only
        cases hcs : (bl.cells.extract off (off + (Ty.flt sz).size)).toList with
        | nil => simp [hcs, eval_pure]
        | cons c rest =>
          cases c with
          | frag v i n =>
            by_cases hi : i = 0
            · subst hi
              change Eval (pure v) { w' with scopes := s } =
                (match Eval (pure v) w' with
                 | (.ok a, w'') => (.ok a, { w'' with scopes := s })
                 | (.error e, w'') => (.error e, { w'' with scopes := s }))
              simp [eval_pure]
            · simp [hi, eval_pure]
          | byte x => simp [hcs, eval_pure]
          | undef => simp [hcs, eval_pure]
      | bytes =>
        dsimp only
        simp [eval_pure]
      | void =>
        dsimp only
        simp [eval_pure]

/-- The generated 4-byte integer load under a scope frame. -/
theorem eval_load_int4_scopes (w : World) (s : List (List Cleanup)) (p : Val) :
    Eval (Cpp.load p (.int 4 false)) { w with scopes := s } =
      (match Eval (Cpp.load p (.int 4 false)) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) :=
  eval_load_scopes w s p (.int 4 false)

/-- The generated pointer load under a scope frame. -/
theorem eval_load_ptr_scopes (w : World) (s : List (List Cleanup)) (p : Val) :
    Eval (Cpp.load p .ptr) { w with scopes := s } =
      (match Eval (Cpp.load p .ptr) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) :=
  eval_load_scopes w s p .ptr

/-- The generated boolean load under a scope frame. -/
theorem eval_load_bool_scopes (w : World) (s : List (List Cleanup)) (p : Val) :
    Eval (Cpp.load p .bool) { w with scopes := s } =
      (match Eval (Cpp.load p .bool) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) :=
  eval_load_scopes w s p .bool

/-- A true condition runs the body and increment once, then the remaining loop. -/
theorem eval_loop_step_true (fuel : Nat) (cond : M Bool) (b inc : M Unit)
    (w w1 w2 : World)
    (hcond : Eval cond w = (.ok true, w))
    (hb : Eval b w = (.ok (), w1))
    (hinc : Eval inc w1 = (.ok (), w2)) :
    Eval (Cpp.loop (fuel + 1) cond b inc) w =
      Eval (Cpp.loop fuel cond b inc) w2 := by
  unfold Cpp.loop
  rw [Cpp.loop.go.eq_2]
  simp [hcond, hb, hinc, eval_bind, eval_tryCatch]
  have hfirst : Cpp.loop.go cond b inc false fuel false =
      Cpp.loop.go cond b inc false fuel true := by
    induction fuel with
    | zero => rw [Cpp.loop.go.eq_1, Cpp.loop.go.eq_1]
    | succ n ih =>
      rw [Cpp.loop.go.eq_2, Cpp.loop.go.eq_2]
      simp [ih]
  rw [hfirst]

/-- A non-zero loop with a false condition returns immediately. -/
theorem eval_loop_cond_false (fuel : Nat) (cond : M Bool) (b inc : M Unit) (w : World)
    (h : Eval cond w = (.ok false, w)) :
    Eval (Cpp.loop (fuel + 1) cond b inc) w = (.ok (), w) := by
  unfold Cpp.loop
  rw [Cpp.loop.go.eq_2]
  simp [h]

/-- The loop with zero fuel stops with a fuel signal. -/
theorem eval_loop_zero (cond : M Bool) (b inc : M Unit) (w : World) :
    Eval (Cpp.loop 0 cond b inc) w = (.error .fuel, w) := rfl


/-- A loop run through a traced sequence of worlds: `n` true iterations followed by a final
false condition. -/
theorem eval_loop_trace (n : Nat) (cond : M Bool) (body inc : M Unit)
    (w u : Nat → World)
    (hcond : ∀ i, i < n → Eval cond (w i) = (.ok true, w i))
    (hbody : ∀ i, i < n → Eval body (w i) = (.ok (), u i))
    (hinc : ∀ i, i < n → Eval inc (u i) = (.ok (), w (i + 1)))
    (hfinal : Eval cond (w n) = (.ok false, w n)) :
    Eval (Cpp.loop (n + 1) cond body inc) (w 0) = (.ok (), w n) := by
  induction n generalizing w u with
  | zero =>
    simpa using eval_loop_cond_false 0 cond body inc (w 0) hfinal
  | succ n ih =>
    have h0c := hcond 0 (by omega)
    have h0b := hbody 0 (by omega)
    have h0i := hinc 0 (by omega)
    rw [eval_loop_step_true (fuel := n + 1) cond body inc (w 0) (u 0) (w 1) h0c h0b h0i]
    exact ih (fun i => w (i + 1)) (fun i => u (i + 1))
      (fun i hi => hcond (i + 1) (by omega))
      (fun i hi => hbody (i + 1) (by omega))
      (fun i hi => by simpa [Nat.add_assoc] using hinc (i + 1) (by omega))
      (by simpa using hfinal)

/-- The traced loop run at an arbitrary fuel budget. -/
theorem eval_loop_trace_fuel (fuel n : Nat) (cond : M Bool) (body inc : M Unit)
    (w u : Nat → World) (hn : n < fuel)
    (hcond : ∀ i, i < n → Eval cond (w i) = (.ok true, w i))
    (hbody : ∀ i, i < n → Eval body (w i) = (.ok (), u i))
    (hinc : ∀ i, i < n → Eval inc (u i) = (.ok (), w (i + 1)))
    (hfinal : Eval cond (w n) = (.ok false, w n)) :
    Eval (Cpp.loop fuel cond body inc) (w 0) = (.ok (), w n) := by
  induction fuel generalizing n w u with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => simpa using eval_loop_cond_false f cond body inc (w 0) hfinal
    | succ m =>
      have hm : m < f := by omega
      have h0c := hcond 0 (by omega)
      have h0b := hbody 0 (by omega)
      have h0i := hinc 0 (by omega)
      rw [eval_loop_step_true (fuel := f) cond body inc (w 0) (u 0) (w 1) h0c h0b h0i]
      exact ih (n := m) (w := fun i => w (i + 1)) (u := fun i => u (i + 1)) hm
        (fun i hi => hcond (i + 1) (by omega))
        (fun i hi => hbody (i + 1) (by omega))
        (fun i hi => by simpa [Nat.add_assoc] using hinc (i + 1) (by omega))
        (by simpa using hfinal)

end Diff
