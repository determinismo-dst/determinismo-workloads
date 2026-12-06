import ClangRepl.Driver
import ClangRepl.Interp
import ClangRepl.Print

/-!
# A clang-repl session: the driver, the interpreter and the printer together

`ClangRepl.cpp`'s loop (`Driver.step`) hands each complete input to an action; a code input goes
to `Interpreter::ParseAndExecute` (`Interp.parseAndExecute`), whose printed value goes through
`Value::print` (`Print.print`); `%undo` to `Interpreter::Undo` (`Interp.undo`, one input); errors
are written by `llvm::logAllUnhandledErrors` with the prefix `"error: "` (ClangRepl.cpp 390-418).

What Clang makes of an input's text is the oracle (`Interp.Item`): a table for the inputs below,
which depends on the names in the translation unit's lookup table, as Sema does (a use of an
undeclared name is an error, a second definition is a redefinition error).
-/

namespace ClangRepl.Session

open Interp

/-- A captured value: its type's text and its data. -/
abbrev V := String × Print.PV

/-- What clang-repl writes. -/
inductive Line where
  /-- On stdout: a program's own output, or a printed value. -/
  | out (s : String)
  /-- On stderr: an error. -/
  | err (s : String)
  /-- The process died (a value printer read memory that is not there). -/
  | crash
  deriving Repr, DecidableEq

/-- The session: the driver's pending input, the interpreter, what was written. -/
structure S where
  input : Str := []
  interp : State V
  out : List Line := []
  /-- `%quit` read, or the process crashed. -/
  done : Bool := false

/-- What Clang makes of an input: the oracle. -/
abbrev Oracle := List Decl → String → List (Item V)

/-- The names in the lookup table. -/
def names (l : List Decl) : List String := l.map (·.name)

/-! ## The inputs of the searched world -/

def declPrintf := "extern \"C\" int printf(const char *, ...);"
def declA := "int a = 1;"
def useA := "a"
def blank := ""
def undoCmd := "%undo"
/-- A statement, then an error in the same input (fail.cpp's `1aap = 42;`). -/
def stmtThenError := "printf(\"A\\n\"); 1aap = 42;"
/-- A declaration whose initializer prints `A`, then a value the consumer rejects in the same
input.  The consumer-rejection branch returns before `CleanUpPTU`, so the declaration and its
pending initializer can survive. -/
def declThenReject := "int y = printf(\"A\\n\"); static_cast<NC &&>(nc)"
def stmtB := "printf(\"B\\n\");"
/-- A class that cannot be moved or copied, and an object of it. -/
def declNC := "struct NC { NC() = default; NC(NC &&) = delete; }; NC nc;"
/-- An xvalue of it without a semicolon: value printing would move-construct a copy
(`new (...) NC(static_cast<NC &&>(nc))`, InterpreterValuePrinter.cpp 600-610), which is deleted. -/
def printNC := "static_cast<NC &&>(nc)"

def alphabet : List String :=
  [declPrintf, declA, useA, blank, undoCmd, stmtThenError, declThenReject, stmtB, declNC, printNC]

/-- The oracle for the alphabet: Sema's verdict on each input given the declared names. -/
def oracle : Oracle := fun l code =>
  let n := names l
  if code == declPrintf then [.decl "printf"]
  else if code == declA then (if n.contains "a" then [.error] else [.decl "a"])
  else if code == useA then (if n.contains "a" then [.value ("int", .int 1)] else [.error])
  else if code == "" then []
  else if code == stmtThenError then (if n.contains "printf" then [.stmt ["A\n"], .error] else [.error])
  else if code == declThenReject then
    (if n.contains "printf" && n.contains "nc" then
      [Interp.Item.decl "y" false ["A\n"], Interp.Item.reject]
     else [Interp.Item.error])
  else if code == stmtB then (if n.contains "printf" then [.stmt ["B\n"]] else [.error])
  else if code == declNC then (if n.contains "NC" || n.contains "nc" then [.error] else [.decl "NC", .decl "nc"])
  else if code == printNC then (if n.contains "nc" then [.reject] else [.error])
  else if code == "int a = 1; a" then (if n.contains "a" then [.error] else [.decl "a", .value ("int", .int 1)])
  else [.error]

/-- The interpreter as `Interpreter::create` leaves it: the runtime prelude parsed and run
(`input_line_0`), then `markUserCodeStart`. The prelude's declarations are not names the inputs
above use. -/
def start : State V := create [.decl "__clang_Interpreter_SetValueNoAlloc"]

/-- One output of `ParseAndExecute`, as it is written. -/
def render : Out V → List Line
  | .effect s => [.out s]
  | .printed (ty, v) =>
    match Print.print ty v with
    | .text t => [.out t]
    | .garbage => [.out ("(" ++ ty ++ ") <garbage>\n")]
    | .crash => [.crash]
    | .silent => []
  | .error e => [.err ("error: " ++ e)]

/-- One action of the driver (ClangRepl.cpp 390-418). -/
def act (o : Oracle) (s : S) : ClangRepl.Action → S
  | .parseAndExecute code =>
    let (i, outs) := parseAndExecute s.interp (o s.interp.lookup (String.ofList code))
    let ls := outs.flatMap render
    { s with interp := i, out := s.out ++ ls, done := ls.contains .crash }
  | .undo =>
    match undo s.interp 1 with
    | (i, .ok ()) => { s with interp := i }
    | (i, .error e) => { s with interp := i, out := s.out ++ [.err ("error: " ++ e)] }
  | .help => { s with out := s.out ++ [.out "%help\t\tlist clang-repl %commands\n%undo\t\tundo the previous input\n%lib\t<path>\tlink a dynamic library\n%quit\t\texit clang-repl\n"] }
  | .libNoArg => { s with out := s.out ++ [.err "error: %lib expects 1 argument: the path to a dynamic library\n"] }
  | .lib _ => s
  | .badPercent i => { s with out := s.out ++ [.err ("error: Invalid % command \"" ++ String.ofList i ++ "\", use \"%help\" to list commands\n")] }

/-- One line read (ClangRepl.cpp 375-421). -/
def feed (o : Oracle) (s : S) (line : String) : S :=
  if s.done then s
  else
    match ClangRepl.step s.input line.toList with
    | .cont i => { s with input := i }
    | .quit => { s with input := [], done := true }
    | .act a => { act o s a with input := [] }

/-- A session: lines typed (or piped) one after another. -/
def session (lines : List String) (o : Oracle := oracle) : S :=
  lines.foldl (feed o) { interp := start }

def outputs (lines : List String) : List Line := (session lines).out

/-! ## The documented behavior, and where the replica departs from it -/

/-- ClangRepl.rst's `%undo` example, as documented: `int a = 1; a` prints `(int) 1`; after
`%undo`, `a` is an error (`use of undeclared identifier 'a'`, then `error: Parsing failed.`). -/
theorem undo_documented :
    outputs ["int a = 1; a", "%undo", "a"] = [.out "(int) 1\n", .err "error: Parsing failed."] := by
  decide

/-- `%help` writes the four documented command lines (ClangRepl.cpp 396-400). -/
theorem help_documented :
    outputs ["%help"] =
      [.out "%help\t\tlist clang-repl %commands\n%undo\t\tundo the previous input\n%lib\t<path>\tlink a dynamic library\n%quit\t\texit clang-repl\n"] := by
  decide

/-- A bare `%lib` prints the documented one-argument error (ClangRepl.cpp 401-405). -/
theorem lib_noarg_documented :
    outputs ["%lib"] =
      [.err "error: %lib expects 1 argument: the path to a dynamic library\n"] := by
  decide

/-- An unknown `%` command prints the invalid-command error with the input quoted
(ClangRepl.cpp 409-415). -/
theorem bad_percent_documented :
    outputs ["%nope"] =
      [.err "error: Invalid % command \"%nope\", use \"%help\" to list commands\n"] := by
  decide

/-- `%help` does not disturb the interpreter: a declaration before it is still usable after it. -/
theorem help_keeps_declarations :
    outputs [declA, "%help", useA] =
      [.out "%help\t\tlist clang-repl %commands\n%undo\t\tundo the previous input\n%lib\t<path>\tlink a dynamic library\n%quit\t\texit clang-repl\n",
       .out "(int) 1\n"] := by
  decide

/-- **A blank line before `%undo` makes it undo the blank line**: an empty input is parsed into an
empty partial translation unit and registered like any other (ClangRepl.cpp 387-418 sends it to
`ParseAndExecute`; nothing in `Interpreter::Parse` skips it), so `%undo` removes that one and `a`
is still declared. -/
theorem undo_after_blank_line :
    outputs ["int a = 1; a", "", "%undo", "a"] = [.out "(int) 1\n", .out "(int) 1\n"] := by
  decide

/-- clang/test/Interpreter/fail.cpp: in `1aap = 42; i = 5;` the statement after the error never
runs. -/
theorem fail_documented :
    outputs [declPrintf, "printf(\"B\\n\"); 1aap = 42;", stmtB] = [.err "error: Parsing failed.", .out "B\n"] := by
  decide

/-- **A statement before the error runs at the next input**: CodeGen took it before the error
(IncrementalAction.cpp 140-155 passes declarations on until an error has occurred), the failed
input's cleanup (`CleanUpPTU`, `Diags.Reset`) does not touch CodeGen's module, and the next
successful input's `GenModule` releases it with that input's own code. -/
theorem stmt_before_error_runs_later :
    outputs [declPrintf, stmtThenError, stmtB] = [.err "error: Parsing failed.", .out "A\n", .out "B\n"] := by
  decide

/-- **A failed value conversion makes the next input fail too**: the consumer rejects the
declaration (IncrementalAction.cpp 145-151) and `ParseOrWrapTopLevelDecl` returns at once
(IncrementalParser.cpp 80-83), without `Diags.Reset`; the next input sees the error still set, so
its declarations are not handed on and it fails with no diagnostic of its own. -/
theorem reject_fails_next :
    outputs [declNC, printNC, declA, useA] =
      [.err "error: Parsing failed. The consumer rejected a decl", .err "error: Parsing failed.",
       .err "error: Parsing failed."] := by
  decide

/-- The control: without the rejected input, the same declaration and use work. -/
theorem reject_control : outputs [declNC, declA, useA] = [.out "(int) 1\n"] := by decide

/-- **A multi-line `#define` ends at its first line**: the driver replaces a directive line's
trailing `\` by a newline (ClangRepl.cpp 378-384: "If it is a preprocessor directive, new lines
matter"), and a newline ends a directive, so the next line is ordinary code. -/
theorem define_continuation : ClangRepl.actions ["#define TWO \\", "2"] = [.parseAndExecute "#define TWO \n2".toList] := by
  decide

end ClangRepl.Session

namespace ClangRepl.Session

/-! ## A failed input is not a PTU -/

/-- **A failed input changes nothing, but `%undo` after it removes the previous successful input**
(ClangRepl.rst: "%undo undoes the previous input"). The failed input is not registered as a PTU,
so `Undo(1)` takes the `printf` declaration away; the next `printf` is undeclared. Found by the
Lean search (`Props.check`, property `undo-error`, shortest at length 3 after 113 timelines). -/
theorem undo_after_failed_input :
    outputs [declPrintf, useA, undoCmd, stmtB] =
      [.err "error: Parsing failed.", .err "error: Parsing failed."] := by
  decide

end ClangRepl.Session

namespace ClangRepl.Session

/-- **`%undo` does not clear the statement a failed input already gave CodeGen**: the failed
input's `printf("A\n");` is in `pending` when the parse error returns; `Undo` removes the previous
PTU but not `pending`, so the next input's module runs it (`atomic`'s C2 with an `%undo` between).
Found by the Lean search (`Props`, property `undo-pending`, length 4 after 1,261 timelines). -/
theorem undo_does_not_clear_pending :
    outputs [declPrintf, stmtThenError, undoCmd, declPrintf] =
      [.err "error: Parsing failed.", .out "A\n"] := by
  decide

end ClangRepl.Session

namespace ClangRepl.Session

/-- **A consumer-rejected input leaves the declaration before the rejected value**: the
rejection branch (`IncrementalParser.cpp:80-83`) returns before `CleanUpPTU`, so `y` remains in
the lookup table after the failed input.  A later input can then use `y` although the input that
declared it was rejected.  Hypothesized from the rejection branch and the
`parseItems`/`cleanUpPTU` model; the `reject-cleanup` search confirms the seeded input at length
3 after 197 timelines.  The input shape was added to the alphabet by hand, so this is
source-guided, not an independent search discovery. -/
theorem reject_decl_leak :
    outputs [declPrintf, declNC, declThenReject] =
      [.err "error: Parsing failed. The consumer rejected a decl"] ∧
    names (session [declPrintf, declNC, declThenReject]).interp.lookup =
      ["__clang_Interpreter_SetValueNoAlloc", "printf", "NC", "nc", "y"] := by
  constructor <;> decide

end ClangRepl.Session
