import ClangRepl.Interp

namespace ClangRepl.Interp

/-- The parse loop never registers a PTU; only `RegisterPTU` appends to `PTUs`. -/
theorem parseItems_ptus (t : Nat) (s : State α) (sc : List (Item α)) :
    (parseItems t s sc).1.ptus = s.ptus := by
  induction sc generalizing s with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | decl n f eff =>
      by_cases h : s.errorOccurred
      · simp [parseItems, h, ih]
      · simp [parseItems, h, ih]
    | stmt eff =>
      by_cases h : s.errorOccurred
      · simp [parseItems, h, ih]
      · simp [parseItems, h, ih]
    | value v =>
      by_cases h : s.errorOccurred
      · simp [parseItems, h, ih]
      · simp [parseItems, h, ih]
    | reject =>
      by_cases h : s.errorOccurred
      · simp [parseItems, h, ih]
      · simp [parseItems, h]
    | error =>
      simp [parseItems, ih]


/-- A failed parse does not register a PTU. -/
theorem parse_error_ptus (s s' : State α) (sc : List (Item α)) (e : String)
    (h : parse s sc = (s', .error e)) : s'.ptus = s.ptus := by
  unfold parse at h
  split at h
  · rename_i s1 heq
    simp at h
    obtain ⟨rfl, _⟩ := h
    have hp := parseItems_ptus s.nextTU (openTU s) sc
    simp only [openTU_ptus] at hp
    rw [heq] at hp
    exact hp
  · split at h
    · rename_i s1 heq he
      simp [he] at h
      obtain ⟨rfl, _⟩ := h
      have hp := parseItems_ptus s.nextTU (openTU s) sc
      simp only [openTU_ptus] at hp
      rw [heq] at hp
      rw [cleanUpPTU_ptus]
      exact hp
    · simp at h

/-- `Interpreter::Parse`'s error path registers no PTU. -/
theorem iparse_error_ptus (s s' : State α) (sc : List (Item α)) (e : String)
    (h : iparse s sc = (s', .error e)) : s'.ptus = s.ptus := by
  unfold iparse at h
  split at h
  · rename_i s1 e1 heq
    simp at h
    obtain ⟨rfl, _⟩ := h
    exact parse_error_ptus s s1 sc e1 heq
  · simp at h



/-- `Undo(1)` on a state with a user PTU removes the last PTU. -/
theorem undo_one_ptus (s : State α) (h : effective s > 0) :
    (undo s 1).1.ptus = s.ptus.dropLast := by
  unfold undo
  have he : effective s ≠ 0 := by omega
  simp [he]
  unfold undo.undoN
  split
  · simp_all
  · simp [undo.undoN, cleanUpPTU]

/-- **A failed input registers no PTU, so `Undo(1)` after it removes the previous successful
unit**: C13's mechanism for every failed input, not only the searched sequence. -/
theorem undo_after_error_ptus (s s' : State α) (sc : List (Item α)) (e : String)
    (h : iparse s sc = (s', .error e)) (hne : effective s' > 0) :
    (undo s' 1).1.ptus = s.ptus.dropLast := by
  rw [undo_one_ptus s' hne]
  rw [iparse_error_ptus s s' sc e h]



/-- `undoN` (the loop in `Undo`) never touches `pending`. -/
theorem undoN_pending (s : State α) (n : Nat) :
    (undo.undoN s n).pending = s.pending := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold undo.undoN
    split
    · rfl
    · simp [cleanUpPTU, ih]

/-- `Undo` never touches `pending`: C14's mechanism, for every input and every `N`. -/
theorem undo_pending (s : State α) (n : Nat) : (undo s n).1.pending = s.pending := by
  unfold undo
  by_cases h0 : effective s = 0
  · simp [h0]
  · by_cases hn : n > effective s
    · simp [h0, hn]
    · simp [h0, hn, undoN_pending]



@[simp] theorem cleanUpPTU_pending (s : State α) (t : Nat) :
    (cleanUpPTU s t).pending = s.pending := rfl

/-- A statement before a parse error is already in `pending`; the failed input did not run it. -/
theorem parseItems_stmt_error_pending (t : Nat) (s : State α) (eff : List String)
    (h : s.errorOccurred = false) :
    (parseItems t s [.stmt eff, .error]).1.pending =
      s.pending ++ [Init.mk t eff false none] := by
  simp [parseItems, h]

/-- A failed parse preserves the `pending` items the parser had already handed to CodeGen. -/
theorem parse_error_pending (s s' : State α) (sc : List (Item α)) (e : String)
    (h : parse s sc = (s', .error e)) :
    s'.pending = (parseItems s.nextTU (openTU s) sc).1.pending := by
  unfold parse at h
  split at h
  · rename_i s1 heq
    simp at h
    obtain ⟨rfl, _⟩ := h
    rw [heq]
  · split at h
    · rename_i s1 heq he
      simp [he] at h
      obtain ⟨rfl, _⟩ := h
      rw [heq]
    · simp at h

/-- `Interpreter::Parse`'s error path preserves `pending`. -/
theorem iparse_error_pending (s s' : State α) (sc : List (Item α)) (e : String)
    (h : iparse s sc = (s', .error e)) :
    s'.pending = (parseItems s.nextTU (openTU s) sc).1.pending := by
  unfold iparse at h
  split at h
  · rename_i st e1 heq
    simp at h
    obtain ⟨rfl, _⟩ := h
    exact parse_error_pending s st sc e1 heq
  · simp at h



/-- **C14's mechanism for every failed input with a statement**: after the failed input and any
`Undo`, the next input's PTU is built from `pending`, which still contains the failed statement's
initializer; that next module runs it. -/
theorem next_input_runs_failed_stmt (t : Nat) (s : State α) (eff : List String)
    (h : s.errorOccurred = false) (n : Nat) (t' : Nat) :
    (registerPTU ((undo (parseItems t s [.stmt eff, .error]).1 n).1) t').ptus.getLast? =
      some (PTU.mk t' (s.pending ++ [Init.mk t eff false none])) := by
  simp [undo_pending, parseItems_stmt_error_pending t s eff h, registerPTU]



/-- Taking at most `length - 1` elements does not see whether the last one was dropped. -/
theorem take_dropLast_eq {α : Type} (l : List α) (n : Nat) (h : n ≤ l.length - 1) :
    l.dropLast.take n = l.take n := by
  induction l generalizing n with
  | nil => simp at h; subst n; rfl
  | cons a l ih =>
    cases l with
    | nil => simp at h; subst n; rfl
    | cons b rest =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest), List.take_succ_cons]
        rw [ih n (by simp at h ⊢; omega)]

/-- `undoN` removes exactly `n` PTUs from the end, for every `n` (if there are fewer than `n`,
the list is empty). -/
theorem undoN_ptus (s : State α) (n : Nat) :
    (undo.undoN s n).ptus = s.ptus.take (s.ptus.length - n) := by
  induction n generalizing s with
  | zero => simp [undo.undoN]
  | succ k ih =>
    unfold undo.undoN
    split
    · rename_i hnone
      have hnil : s.ptus = [] := List.getLast?_eq_none_iff.mp hnone
      rw [hnil]
      simp
    · rename_i p hp
      rw [ih]
      have hlen : s.ptus.dropLast.length = s.ptus.length - 1 := List.length_dropLast
      rw [hlen]
      have hk : s.ptus.length - 1 - k = s.ptus.length - (k + 1) := by omega
      rw [hk]
      exact take_dropLast_eq s.ptus (s.ptus.length - (k + 1)) (by omega)

/-- **`Interpreter::Undo(n)` removes exactly the last `n` PTUs** when `n` is within the effective
size; the remaining list is the prefix of that length. -/
theorem undo_ptus (s : State α) (n : Nat) (h : n ≤ effective s) :
    (undo s n).1.ptus = s.ptus.take (s.ptus.length - n) := by
  unfold undo
  by_cases h0 : effective s = 0
  · simp [h0]
    have : n = 0 := by omega
    subst this
    simp
  · rw [if_neg h0]
    by_cases hn : n > effective s
    · omega
    · rw [if_neg hn]
      exact undoN_ptus s n

end ClangRepl.Interp
