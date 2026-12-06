import ClangRepl.Driver
import ClangRepl.Interp
import ClangRepl.Session

/-!
# General laws of the driver and the interpreter

These are structural laws that hold for every input, not properties of a particular bug case.
-/

namespace ClangRepl

/-! ## The driver loop -/

theorem run_nil (input : Str) : run input [] = [] := rfl

theorem run_act (input line : Str) (rest : List Str) (a : Action)
    (h : step input line = .act a) :
    run input (line :: rest) = a :: run [] rest := by
  simp [run, h]

theorem run_cont (input line input' : Str) (rest : List Str)
    (h : step input line = .cont input') :
    run input (line :: rest) = run input' rest := by
  simp [run, h]

theorem run_quit (input line : Str) (rest : List Str)
    (h : step input line = .quit) :
    run input (line :: rest) = [] := by
  simp [run, h]

@[simp] theorem step_quit : step [] "%quit".toList = .quit := by decide

@[simp] theorem step_undo : step [] "%undo".toList = .act .undo := by decide

@[simp] theorem step_help : step [] "%help".toList = .act .help := by decide

@[simp] theorem step_lib_noarg : step [] "%lib".toList = .act .libNoArg := by decide

@[simp] theorem actions_nil : actions [] = [] := rfl

@[simp] theorem actions_quit : actions ["%quit"] = [] := by decide

@[simp] theorem actions_blank : actions [""] = [.parseAndExecute []] := by decide

@[simp] theorem actions_undo : actions ["%undo"] = [.undo] := by decide

end ClangRepl

namespace ClangRepl.Interp

/-! ## Undo -/

theorem undo_zero (s : State α) : (undo s 0).1 = s := by
  unfold undo
  by_cases h : effective s = 0
  · simp [h]
  · simp [h, undo.undoN]

theorem undo_too_many (s : State α) (n : Nat) (h : n > effective s) :
    (undo s n).1 = s := by
  unfold undo
  by_cases h0 : effective s = 0
  · simp [h0]
  · simp [h0, h]

theorem undo_no_input (s : State α) (n : Nat) (h : effective s = 0) :
    (undo s n).1 = s ∧
      (undo s n).2 = .error "Operation failed. No input left to undo" := by
  simp [undo, h]

/-! ## PTU registration -/

theorem registerPTU_ptus (s : State α) (t : Nat) :
    (registerPTU s t).ptus = s.ptus ++ [PTU.mk t s.pending] := rfl

theorem registerPTU_pending (s : State α) (t : Nat) :
    (registerPTU s t).pending = [] := rfl

/-! ## Cleanup -/

theorem cleanUpPTU_lookup_idem (s : State α) (t : Nat) :
    (cleanUpPTU (cleanUpPTU s t) t).lookup = (cleanUpPTU s t).lookup := by
  simp [cleanUpPTU, List.filter_filter]

end ClangRepl.Interp

namespace ClangRepl.Session

/-! ## Sessions -/

@[simp] theorem session_nil : session [] = { interp := start } := rfl

theorem session_append (o : Oracle) (xs ys : List String) :
    session (xs ++ ys) o = (ys.foldl (feed o) (session xs o)) := by
  simp [session, List.foldl_append]

@[simp] theorem outputs_nil : outputs [] = [] := rfl

end ClangRepl.Session

namespace ClangRepl.Interp

/-! ## Frame laws -/

theorem cleanUpPTU_pending (s : State α) (t : Nat) :
    (cleanUpPTU s t).pending = s.pending := rfl

theorem cleanUpPTU_errorOccurred (s : State α) (t : Nat) :
    (cleanUpPTU s t).errorOccurred = s.errorOccurred := rfl

theorem cleanUpPTU_inputCount (s : State α) (t : Nat) :
    (cleanUpPTU s t).inputCount = s.inputCount := rfl

theorem cleanUpPTU_nextTU (s : State α) (t : Nat) :
    (cleanUpPTU s t).nextTU = s.nextTU := rfl

theorem registerPTU_lookup (s : State α) (t : Nat) :
    (registerPTU s t).lookup = s.lookup := rfl

theorem registerPTU_errorOccurred (s : State α) (t : Nat) :
    (registerPTU s t).errorOccurred = s.errorOccurred := rfl

theorem execute_ptus (s : State α) (p : PTU α) :
    (execute s p).1.ptus = s.ptus := rfl

theorem execute_lookup (s : State α) (p : PTU α) :
    (execute s p).1.lookup = s.lookup := rfl

theorem execute_pending (s : State α) (p : PTU α) :
    (execute s p).1.pending = s.pending := rfl

theorem execute_tus (s : State α) (p : PTU α) :
    (execute s p).1.tus = s.tus := rfl

theorem execute_inputCount (s : State α) (p : PTU α) :
    (execute s p).1.inputCount = s.inputCount := rfl

theorem execute_nextTU (s : State α) (p : PTU α) :
    (execute s p).1.nextTU = s.nextTU := rfl

theorem execute_initPTUSize (s : State α) (p : PTU α) :
    (execute s p).1.initPTUSize = s.initPTUSize := rfl

theorem cleanUpPTU_trackers (s : State α) (t : Nat) :
    (cleanUpPTU s t).trackers = s.trackers := rfl

theorem cleanUpPTU_lastValue (s : State α) (t : Nat) :
    (cleanUpPTU s t).lastValue = s.lastValue := rfl

end ClangRepl.Interp
