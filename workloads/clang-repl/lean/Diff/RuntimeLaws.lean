import Diff.RuntimeModels

/-!
# General laws of the explicit runtime models

These are the algebraic laws of the line editor, the libc stdout buffer, and the
libc++abi termination model, independent of any particular bug case.
-/

namespace Diff.Runtime

/-! ## Line editor -/

@[simp] theorem LineEditor.run_nil : LineEditor.run [] = {} := rfl

@[simp] theorem LineEditor.readLines_nil : LineEditor.readLines [] = [] := rfl

@[simp] theorem LineEditor.step_text (s : LineEditor) (t : String) :
    LineEditor.step s (.text t) = { s with pending := s.pending ++ t } := by
  cases s
  rfl

@[simp] theorem LineEditor.step_ctrlC (s : LineEditor) :
    LineEditor.step s .ctrlC = s := by
  cases s
  rfl

@[simp] theorem LineEditor.step_ctrlU (s : LineEditor) :
    LineEditor.step s .ctrlU = { s with pending := "" } := by
  cases s
  rfl

@[simp] theorem LineEditor.step_quit (s : LineEditor) :
    LineEditor.step s .quit = { s with lines := s.lines ++ ["%quit"], done := true } := by
  cases s
  rfl

theorem LineEditor.step_enter_blank (s : LineEditor) (h : s.pending.isEmpty) :
    LineEditor.step s .enter = s := by
  cases s
  simp [LineEditor.step, h]

theorem LineEditor.step_enter_nonempty (s : LineEditor) (h : ¬ s.pending.isEmpty) :
    LineEditor.step s .enter =
      { s with lines := s.lines ++ [s.pending], pending := "" } := by
  cases s
  simp [LineEditor.step, h]

@[simp] theorem LineEditor.readLines_quit : LineEditor.readLines [.quit] = ["%quit"] := rfl

theorem LineEditor.readLines_text_enter (t : String) (h : t ≠ "") :
    LineEditor.readLines [.text t, .enter] = [t] := by
  have hne : ¬ (t.isEmpty) := by simpa using h
  simp [LineEditor.readLines, LineEditor.run, LineEditor.step_enter_nonempty, hne]

theorem LineEditor.ctrlC_keeps (s : LineEditor) (t : String) :
    (LineEditor.step (LineEditor.step s (.text t)) .ctrlC).pending = s.pending ++ t := rfl

theorem LineEditor.ctrlU_clears (s : LineEditor) (t : String) :
    (LineEditor.step (LineEditor.step s (.text t)) .ctrlU).pending = "" := rfl

theorem LineEditor.run_append (ks ks' : List Key) :
    LineEditor.run (ks ++ ks') = ks'.foldl LineEditor.step (LineEditor.run ks) := by
  simp [LineEditor.run, List.foldl_append]

/-! ## libc stdout -/

@[simp] theorem Stdout.flush_pending (s : Stdout) : s.flush.pending = [] := rfl

@[simp] theorem Stdout.flush_shown (s : Stdout) : s.flush.shown = s.shown ++ s.pending := rfl

theorem Stdout.flush_idem (s : Stdout) : s.flush.flush = s.flush := by
  simp [Stdout.flush]

theorem Stdout.exit_flush (s : Stdout) : s.flush.exit = s.shown ++ s.pending := by
  simp [Stdout.exit, Stdout.flush]

theorem Stdout.effect_value_comm (s : Stdout) (x y : String) :
    (s.effect x).value y = (s.value y).effect x := by
  simp [Stdout.effect, Stdout.value]

theorem Stdout.flush_effect (s : Stdout) (x : String) :
    (s.effect x).flush = s.flush.value x := by
  simp [Stdout.effect, Stdout.flush, Stdout.value, List.append_assoc]

theorem Stdout.effect_flush (s : Stdout) (x : String) :
    (s.effect x).flush =
      { s with shown := s.shown ++ s.pending ++ [x], pending := [] } := by
  simp [Stdout.effect, Stdout.flush, List.append_assoc]

theorem Stdout.value_effect_exit (s : Stdout) (x y : String) :
    ((s.effect x).value y).exit = s.shown ++ [y] ++ s.pending ++ [x] := by
  simp [Stdout.effect, Stdout.value, Stdout.exit, List.append_assoc]

/-! ## libc++abi termination -/

@[simp] theorem evalInput_uncaught : evalInput .uncaughtThrow = .terminated := rfl

@[simp] theorem evalInput_caught : evalInput .caughtThrow = .value 2 := rfl

theorem evalInput_total (k : InputKind) :
    evalInput k = .terminated ∨ ∃ n, evalInput k = .value n := by
  cases k <;> simp

end Diff.Runtime
