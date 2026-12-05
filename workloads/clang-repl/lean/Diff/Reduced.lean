import GenReduced.Run
import Diff.Print
import ClangRepl.Driver

/-!
# The reduced driver, proved

`GenReduced` is `cpp2lean`'s translation of `ReducedDriver.cpp`, a reduced copy of
`ClangRepl.cpp` 375-423: trim, backslash continuation, `%quit`/`%undo`/`%help`/`%lib`/bad-`%`,
and the `ParseAndExecute` call, on char buffers. `rd_readline` and `rd_log` are the only
externals; the real `main`'s line editor and interpreter calls are modeled the same way in
`Diff/Driver.lean`.

The three theorems at the end are the driver behaviors the full-main harness proves with
`native_decide`; here they are kernel checks of a translation of the same control flow.
-/

namespace Diff

open Cpp

/-- Split on a separator, structurally over `List Char` (kernel-reducible). -/
def rdSplit (sep : Char) : List Char → List String
  | [] => []
  | cs =>
    let rec go (acc : List Char) : List Char → List String
      | [] => [String.ofList acc.reverse]
      | c :: rest =>
        if c == sep then String.ofList acc.reverse :: go [] rest
        else go (c :: acc) rest
    go [] cs

/-- Join with a separator, structurally over `List Char` (kernel-reducible). -/
def rdJoin (sep : Char) : List String → List Char
  | [] => []
  | [s] => s.toList
  | s :: rest => s.toList ++ [sep] ++ rdJoin sep rest

/-- The lines the reduced driver's `rd_readline` has not returned yet. -/
def rdPopLine : M (Option String) := do
  let w ← get
  match w.extState.lookup "lines" with
  | some (.fn s) =>
    match rdSplit '\n' s.toList with
    | [] => pure none
    | l :: rest =>
      set { w with extState := ("lines", .fn (String.ofList (rdJoin '\n' rest))) ::
        w.extState.filter (fun p => p.1 != "lines") }
      pure (some l)
  | _ => pure none

def rdSetLines (lines : List String) : M Unit := do
  let w ← get
  let rest := w.extState.filter (fun p => p.1 != "lines" && p.1 != "log")
  set { w with extState := ("lines", .fn (String.ofList (rdJoin '\n' lines))) :: rest }

def rdAppendLog (s : String) : M Unit := do
  let w ← get
  let old := match w.extState.lookup "log" with
    | some (.fn x) => x
    | _ => ""
  let new := String.ofList (old.toList ++ s.toList ++ ['\x1f'])
  set { w with extState := ("log", .fn new) :: w.extState.filter (fun p => p.1 != "log") }

def rdReadLog (w : World) : List String :=
  match w.extState.lookup "log" with
  | some (.fn s) => (rdSplit '\x1f' s.toList).filter (· != "")
  | _ => []

/-- `rd_readline(char *, int)`: copy the next line and return 1, or return 0 at end. -/
def rdReadLine (out : Val) : M Val := do
  match ← rdPopLine with
  | none =>
    store out (.int 1 true) (.int 0)
    pure (.int 0)
  | some s =>
    writeBytes out (s.toUTF8.toList.map fun c => UInt8.ofNat c.toNat)
    pure (.int 1)

/-- The reduced driver's external calls. -/
def reducedExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  recordExt name
  match name, args with
  | "rd_readline", [out, _] => rdReadLine out
  | "rd_log", [s] => do rdAppendLog (← readCString s); pure .unit
  | _, _ =>
    match ReducedGen.Fn.ofName name with
    | .ext _ => fault s!"reduced external without a model: {name}"
    | _ => call name args

/-- Run the translated reduced driver on `lines`; return the log. -/
def reducedRun (lines : List String) : Option (List String) :=
  let go : M Unit := do
    rdSetLines lines
    let _ ← ReducedGen.run reducedExt 4000 ReducedGen.Fn.«main()» []
    pure ()
  let (r, w) := (go.run).run {}
  match r with
  | .ok _ => some (rdReadLog w)
  | .error (.fault m) => some [s!"fault: {m}"]
  | .error .fuel => some ["fuel"]
  | .error _ => none

#eval reducedRun [" ", "%quit"]
#eval reducedRun ["%undo", "%quit"]
#eval reducedRun ["#define TWO \\", "2", "%quit"]

/-- A blank line reaches `ParseAndExecute` as the empty input. -/
theorem reduced_blank : reducedRun [" ", "%quit"] = some ["run:"] := by
  decide +kernel

/-- `%undo` becomes `Interpreter::Undo(1)` (the reduced driver logs `undo`). -/
theorem reduced_undo : reducedRun ["%undo", "%quit"] = some ["undo"] := by
  decide +kernel

/-- A continued `#define`: the backslash is dropped, a newline is added because the line starts
with `#`, and the next line is part of the same input. -/
theorem reduced_define_continuation :
    reducedRun ["#define TWO \\", "2", "%quit"] = some ["run:#define TWO \n2"] := by
  decide +kernel

/-- Map the reduced driver's log back to the driver's `Action`s (the `run:` entries carry the
input after the prefix). -/
def logActions : List String → List ClangRepl.Action
  | [] => []
  | l :: ls =>
    let cs := l.toList
    if cs == ['u', 'n', 'd', 'o'] then ClangRepl.Action.undo :: logActions ls
    else if cs == ['h', 'e', 'l', 'p'] then ClangRepl.Action.help :: logActions ls
    else if cs == ['l', 'i', 'b', '-', 'n', 'o', 'a', 'r', 'g'] then
      ClangRepl.Action.libNoArg :: logActions ls
    else if cs.take 4 == ['r', 'u', 'n', ':'] then
      ClangRepl.Action.parseAndExecute (cs.drop 4) :: logActions ls
    else logActions ls

/-- The reduced driver's actions for a blank line are exactly the hand driver's `actions`. -/
theorem reduced_refines_blank :
    logActions ((reducedRun [" ", "%quit"]).getD []) = ClangRepl.actions [" ", "%quit"] := by
  decide +kernel

/-- The reduced driver's actions for `%undo` are exactly the hand driver's `actions`. -/
theorem reduced_refines_undo :
    logActions ((reducedRun ["%undo", "%quit"]).getD []) =
      ClangRepl.actions ["%undo", "%quit"] := by
  decide +kernel

/-- The reduced driver's actions for the two-line `#define` are exactly the hand driver's
`actions`. -/
theorem reduced_refines_define :
    logActions ((reducedRun ["#define TWO \\", "2", "%quit"]).getD []) =
      ClangRepl.actions ["#define TWO \\", "2", "%quit"] := by
  decide +kernel

/-- `%help` is recognized as a command (the reduced driver logs `help`). -/
theorem reduced_help : reducedRun ["%help", "%quit"] = some ["help"] := by
  decide +kernel

/-- A bare `%lib` is recognized as the no-argument form. -/
theorem reduced_lib_noarg : reducedRun ["%lib", "%quit"] = some ["lib-noarg"] := by
  decide +kernel

/-- A `%` command that is not one of the known ones is rejected. -/
theorem reduced_bad_percent : reducedRun ["%nope", "%quit"] = some ["bad"] := by
  decide +kernel

end Diff
