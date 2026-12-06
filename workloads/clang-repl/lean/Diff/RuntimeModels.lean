namespace Diff.Runtime

/-!
# Explicit external runtime models shared by the runtime cases

The line editor, libc stdout buffer, and libc++abi termination behavior are outside the translated
C++.  They are modeled here explicitly so the generated driver/`Execute` proofs compose with one
shared statement of each boundary.
-/

/-! ## Line editor -/

inductive Key where
  | text (s : String)
  | ctrlC
  | ctrlU
  | enter
  | quit
  deriving Repr, DecidableEq

structure LineEditor where
  pending : String := ""
  lines : List String := []
  done : Bool := false
  deriving Repr, DecidableEq

/-- Ctrl-C is unbound and leaves the pending line; Ctrl-U kills it.  Enter submits the pending
line; `quit` produces the `%quit` line. -/
def LineEditor.step : LineEditor → Key → LineEditor
  | s, .text t => { s with pending := s.pending ++ t }
  | s, .ctrlC => s
  | s, .ctrlU => { s with pending := "" }
  | s, .enter => if s.pending.isEmpty then s
                 else { s with lines := s.lines ++ [s.pending], pending := "" }
  | s, .quit => { s with lines := s.lines ++ ["%quit"], done := true }

def LineEditor.run (ks : List Key) : LineEditor :=
  ks.foldl LineEditor.step {}

/-- The lines the generated driver loop reads. -/
def LineEditor.readLines (ks : List Key) : List String :=
  (LineEditor.run ks).lines

/-! ## libc stdout -/

structure Stdout where
  pending : List String := []
  shown : List String := []
  deriving Repr, DecidableEq

def Stdout.effect (s : Stdout) (x : String) : Stdout :=
  { s with pending := s.pending ++ [x] }

def Stdout.value (s : Stdout) (x : String) : Stdout :=
  { s with shown := s.shown ++ [x] }

def Stdout.flush (s : Stdout) : Stdout :=
  { s with shown := s.shown ++ s.pending, pending := [] }

def Stdout.exit (s : Stdout) : List String := s.shown ++ s.pending

/-! ## libc++abi termination -/

inductive InputKind where
  | uncaughtThrow
  | caughtThrow
  deriving Repr, DecidableEq

inductive Termination where
  | terminated
  | value (n : Nat)
  deriving Repr, DecidableEq

/-- An uncaught throw reaches libc++abi's terminate; a caught throw produces a value. -/
def evalInput : InputKind → Termination
  | .uncaughtThrow => .terminated
  | .caughtThrow => .value 2

end Diff.Runtime
