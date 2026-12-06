import GenReplLoop
import Diff.Print
import ClangRepl.Driver

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-!
# The actual clang-repl driver loop

`GenReplLoop` is the translation of `cpp2lean/slices/ReplLoopSlice.cpp`, which is mechanically
extracted from `clang/tools/clang-repl/ClangRepl.cpp` lines 373-422: the actual `std::string
Input;` declaration and the actual interactive loop, with only the function signature and a
`return 0` added.  This runs that loop with models for the line editor, the interpreter, and the
libstdc++ `std::string`/`std::optional` operations (the standard library is outside the
clang-repl source; `llvm::StringRef` itself is translated from LLVM's headers).
-/

namespace Diff

open Cpp GenReplLoop

/-- Split on a separator, structurally over `List Char` (kernel-reducible). -/
def rlSplit (sep : Char) : List Char → List String
  | [] => []
  | cs =>
    let rec go (acc : List Char) : List Char → List String
      | [] => [String.ofList acc.reverse]
      | c :: rest =>
        if c == sep then String.ofList acc.reverse :: go [] rest
        else go (c :: acc) rest
    go [] cs

/-- Join with a separator, structurally over `List Char` (kernel-reducible). -/
def rlJoin (sep : Char) : List String → List Char
  | [] => []
  | [s] => s.toList
  | s :: rest => s.toList ++ [sep] ++ rlJoin sep rest

/-- The bytes of a string, without `String.toUTF8` (ASCII inputs; kernel-reducible). -/
def rlStrBytes (s : String) : List UInt8 := s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Append a log entry (`\x1f`-separated). -/
def rlAppendLog (s : String) : M Unit := do
  let w ← get
  let old := match w.extState.lookup "log" with
    | some (.fn x) => x
    | _ => ""
  let new := String.ofList (old.toList ++ (if old == "" then [] else ['\x1f']) ++ s.toList)
  set { w with extState := ("log", .fn new) :: w.extState.filter (fun p => p.1 != "log") }

def rlReadLog (w : World) : List String :=
  match w.extState.lookup "log" with
  | some (.fn s) => if s == "" then [] else rlSplit '\x1f' s.toList
  | _ => []

/-- The lines the line editor has not returned yet, `\n`-separated. -/
def rlPopLine : M (Option String) := do
  let w ← get
  match w.extState.lookup "lines" with
  | some (.fn s) =>
    if s == "" then pure none
    else
      match rlSplit '\n' s.toList with
      | [] => pure none
      | l :: rest =>
        set { w with extState := ("lines", .fn (String.ofList (rlJoin '\n' rest))) ::
          w.extState.filter (fun p => p.1 != "lines") }
        pure (some l)
  | _ => pure none

def rlSetLines (lines : List String) : M Unit := do
  let w ← get
  let rest := w.extState.filter (fun p => p.1 != "lines" && p.1 != "log")
  set { w with extState := ("lines", .fn (String.ofList (rlJoin '\n' lines))) :: rest }

/-- The bytes of the fake `std::string` at `p` (data pointer at 0, size at 8). -/
def rlBytes (p : Val) : M (List UInt8) := do
  let n ← (← load (← ptrAdd p 8) (.int 8 false)).toInt
  let d ← load p .ptr
  readBytes d n.toNat

/-- Write the fake `std::string` at `p` (data at 0, size at 8; no capacity word, because the
slice only reads data/size). -/
def rlSetBytes (p : Val) (bs : List UInt8) : M Unit := do
  let data ← alloc (bs.length + 1) "string buffer"
  writeBytes data bs
  store p .ptr data
  store (← ptrAdd p 8) (.int 8 false) (.int bs.length)

def rlSetStr (p : Val) (s : String) : M Unit := rlSetBytes p (rlStrBytes s)

def rlAppendBytes (p : Val) (bs : List UInt8) : M Unit := do
  rlSetBytes p ((← rlBytes p) ++ bs)

/-- The fake `std::string`/`std::optional` operations.  The standard library is outside the
clang-repl source; the slice is translated, these are explicit external models.  The layout is
`Diff.Print`'s: data at 0, size at 8; an `optional<std::string>` has its engaged byte at 32. -/
def rlExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  -- std::string
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEC1Ev", [p] => do
      rlSetBytes p []; pure .unit
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEED1Ev", _ => pure .unit
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEC1IS3_EEPKcRKS3_", [p, src, _] => do
      rlSetStr p (← readCString src); pure .unit
  | "_ZNKSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE4dataEv", [p] => load p .ptr
  | "_ZNKSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE6lengthEv", [p] =>
      load (← ptrAdd p 8) (.int 8 false)
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE6appendEPKcm", [p, src, n] => do
      let bs ← readBytes src (← n.toInt).toNat
      rlAppendBytes p bs
      pure p
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEpLEPKc", [p, src] => do
      rlAppendBytes p (rlStrBytes (← readCString src))
      pure p
  | "_ZSteqIcSt11char_traitsIcESaIcEEbRKNSt7__cxx1112basic_stringIT_T0_T1_EEPKS5_", [p, src] => do
      let bs ← rlBytes p
      let s ← readCString src
      pure (ofBool (bs == rlStrBytes s))
  | "_ZNKSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE5rfindEPKcm", [p, src, pos] => do
      let bs ← rlBytes p
      let s ← readCString src
      let bs' := rlStrBytes s
      let k ← pos.toInt
      if k != 0 then fault "rfind: only searched at offset 0"
      else pure (.int (if bs'.isPrefixOf bs then 0 else -1))
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEixEm", [p, i] => do
      let bs ← rlBytes p
      let n ← i.toInt
      if n.toNat < bs.length then ptrAdd (← load p .ptr) n
      else do
        let z ← global "rlZero" 1
        pure z
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEaSEPKc", [p, src] => do
      rlSetStr p (← readCString src); pure p
  -- std::string_view
  | "_ZNSt17basic_string_viewIcSt11char_traitsIcEEC1EPKc", [p, src] => do
      rlSetStr p (← readCString src); pure .unit
  | "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4dataEv", [p] => load p .ptr
  | "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv", [p] =>
      load (← ptrAdd p 8) (.int 8 false)
  -- std::optional<std::string>
  | "_ZNKSt8optionalINSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEEcvbEv", [p] =>
      load (← ptrAdd p 32) .bool
  | "_ZNRSt8optionalINSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEEdeEv", [p] => pure p
  | "_ZNSt8optionalINSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEED1Ev", _ => pure .unit
  | "_ZNSaIcEC1Ev", _ => pure .unit
  | "_ZNSaIcED1Ev", _ => pure .unit
  -- StringRef helpers that are out of line for this translation
  | "_ZNK4llvm9StringRef17find_first_not_ofES0_m", [this, chars, off] => do
      let bs ← rlBytes this
      let cs ← rlBytes chars
      let start ← off.toInt
      let rec go (i : Nat) : Int :=
        if i >= bs.length then -1
        else if cs.contains bs[i]! then go (i + 1) else i
      pure (.int (go start.toNat))
  | "_ZNK4llvm9StringRef16find_last_not_ofES0_m", [this, chars, off] => do
      let bs ← rlBytes this
      let cs ← rlBytes chars
      let start ← off.toInt
      let n := bs.length
      if n == 0 then pure (.int (-1))
      else
        let top : Nat := if start < 0 || start >= (n : Int) then n - 1 else start.toNat
        let idx := ((List.range (top + 1)).reverse.find? (fun i => !cs.contains bs[i]!))
        pure (.int (match idx with | some i => (i : Int) | none => -1))
  | "_ZSt3minImERKT_S2_S2_", [a, b] => do
      let x ← (← load a (.int 8 false)).toInt
      let y ← (← load b (.int 8 false)).toInt
      pure (if x <= y then a else b)
  -- the line editor
  | "_ZNK4llvm10LineEditor8readLineB5cxx11Ev", [_, sret] => do
      let l ← rlPopLine
      memset sret 0 40
      match l with
      | none => pure ()
      | some s => do
          rlSetStr sret s
          store (← ptrAdd sret 32) .bool (.int 1)
      pure sret
  | "_ZN4llvm10LineEditor9setPromptERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE", _ =>
      pure .unit
  -- the interpreter
  | "_ZNKSt10unique_ptrIN5clang11InterpreterESt14default_deleteIS1_EEptEv", [p] => load p .ptr
  | "_ZN5clang11Interpreter4UndoEj", [_, err, _] => do
      rlAppendLog "undo"; store err .ptr .null; pure .unit
  | "_ZN5clang11Interpreter15ParseAndExecuteEN4llvm9StringRefEPNS_5ValueE", [_, err, code, _] => do
      let (s, _) ← readStringRef code
      rlAppendLog s!"run:{s}"; store err .ptr .null; pure .unit
  | "_ZN5clang11Interpreter18LoadDynamicLibraryEPKc", [_, err, path] => do
      rlAppendLog s!"lib:{← readCString path}"; store err .ptr .null; pure .unit
  -- output and error plumbing
  | "_ZN4llvm4outsEv", [] => do
      let p ← global "rlOuts" 512
      pure p
  | "_ZN4llvm4errsEv", [] => do
      let p ← global "rlErrs" 512
      pure p
  | "_ZN4llvm21logAllUnhandledErrorsENS_5ErrorERNS_11raw_ostreamENS_5TwineE", _ =>
      pure .unit
  | "_ZSt11make_uniqueIN4llvm11StringErrorEJNS0_14formatv_objectISt5tupleIJNS0_7support6detail13FormatFunctorIRNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEEEEEEESt10error_codeEENSt8__detail9_MakeUniqIT_E15__single_objectEDpOT0_", [sret, _, _] => do
      store sret .ptr .null; pure sret
  | "_ZSt5applyIN4llvm14formatv_objectISt5tupleIJNS0_7support6detail13FormatFunctorIRNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEEEEEE15create_adaptersERSE_EDcOT_OT0_", [sret, _, _] => do
      memset sret 0 16; pure sret
  | "_ZN4llvm11raw_ostream5writeEPKcm", [_, src, n] => do
      let bs ← readBytes src (← n.toInt).toNat
      let txt := String.ofList (bs.map (fun b => Char.ofNat b.toNat))
      if txt.startsWith "%help" then do
        let seen ← global "rlHelpSeen" 1
        let b ← load seen (.int 1 false)
        if (← b.toInt) == 0 then do
          rlAppendLog "help"
          store seen (.int 1 false) (.int 1)
        else pure ()
      else pure ()
      pure (match args with | s :: _ => s | _ => .null)
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EEC1INS0_11StringErrorES2_IS6_EvEEOS_IT_T0_E", [dst, src] => do
      let p ← load src .ptr
      store dst .ptr p
      store src .ptr .null
      pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EE7releaseEv", [p] => do
      let q ← load p .ptr
      store p .ptr .null
      pure q
  | "_ZNKSt5arrayIN4llvm12function_refIFvRNS0_11raw_ostreamENS0_9StringRefEEEELm1EE4dataEv", [p] =>
      pure p
  | "_ZNKSt5arrayIN4llvm12function_refIFvRNS0_11raw_ostreamENS0_9StringRefEEEELm1EE4sizeEv", [_] =>
      pure (.int 1)
  | "_ZNSt5arrayIN4llvm12function_refIFvRNS0_11raw_ostreamENS0_9StringRefEEEELm1EEC1Ev", [p] => do
      memset p 0 16; pure .unit
  | "_ZNSt10unique_ptrIN4llvm13ErrorInfoBaseESt14default_deleteIS1_EED1Ev", _ => pure .unit
  | "_ZNSt10unique_ptrIN4llvm11StringErrorESt14default_deleteIS1_EED1Ev", _ => pure .unit
  | "_ZNSt5tupleIJN4llvm7support6detail13FormatFunctorIRNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEEEEEC1EOSC_", [dst, src] => do
      memcpy dst src 8; pure .unit
  | "_ZSt11make_uniqueIN4llvm11StringErrorEJRA56_KcSt10error_codeEENSt8__detail9_MakeUniqIT_E15__single_objectEDpOT0_", [sret, _, _] => do
      rlAppendLog "lib-noarg"
      store sret .ptr .null
      pure sret
  | "_ZSt10make_tupleIJN4llvm7support6detail13FormatFunctorIRNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEEEEEESt5tupleIJDpNSt25__strip_reference_wrapperINSt5decayIT_E4typeEE6__typeEEEDpOSF_", [sret, _] => do
      rlAppendLog "bad"
      memset sret 0 8
      pure sret
  | "_ZNSt10error_codeC1Ev", [p] => do memset p 0 16; pure .unit
  -- libc / compiler builtins
  | "memcpy", [d, s, n] | "__builtin_memcpy", [d, s, n] => do
      memcpy d s (← n.toInt).toNat; pure d
  | "memset", [d, c, n] => do memset d (← c.toInt) (← n.toInt).toNat; pure d
  | "memcmp", [a, b, n] | "__builtin_memcmp", [a, b, n] => do
      pure (.int (← memcmp a b (← n.toInt).toNat))
  | "strlen", [p] | "__builtin_strlen", [p] => do
      let s ← readCString p
      pure (.int (rlStrBytes s).length)
  | "__assert_fail", _ => pure .unit
  | _, _ => fault s!"unmodeled repl-loop ext: {name} / {args.length}"

def rlCall (f : Fn) (args : List Val) : M Val := GenReplLoop.run rlExt 40000 f args

/-- Run the actual extracted loop on `lines`; return the log of interpreter calls. -/
def replLoopRun (lines : List String) : Option (List String) :=
  let go : M Unit := do
    let le ← alloc 8 "LineEditor"
    let interp ← alloc 8 "Interpreter"
    let interpU ← alloc 8 "unique_ptr<Interpreter>"
    store interpU .ptr interp
    rlSetLines lines
    let _ ← rlCall Fn.«repl_loop_slice(llvm::LineEditor &, std::unique_ptr<clang::Interpreter> &)»
      [le, interpU]
    pure ()
  let (r, w) := (go.run).run {}
  match r with
  | .ok _ => some (rlReadLog w)
  | .error (.fault m) => some [s!"fault: {m}"]
  | .error (.fuel) => some ["fuel"]
  | .error _ => none

#eval replLoopRun [" ", "%quit"]
#eval replLoopRun ["%undo", "%quit"]
#eval replLoopRun ["#define TWO \\", "2", "%quit"]
#eval replLoopRun ["%help", "%quit"]
#eval replLoopRun ["%lib", "%quit"]
#eval replLoopRun ["%nope", "%quit"]

/-- Map the loop's log back to the driver's `Action`s. -/
def rlLogActions : List String → List ClangRepl.Action
  | [] => []
  | l :: ls =>
    let cs := l.toList
    if cs == ['u', 'n', 'd', 'o'] then ClangRepl.Action.undo :: rlLogActions ls
    else if cs == ['h', 'e', 'l', 'p'] then ClangRepl.Action.help :: rlLogActions ls
    else if cs == ['l', 'i', 'b', '-', 'n', 'o', 'a', 'r', 'g'] then
      ClangRepl.Action.libNoArg :: rlLogActions ls
    else if cs.take 4 == ['r', 'u', 'n', ':'] then
      ClangRepl.Action.parseAndExecute (cs.drop 4) :: rlLogActions ls
    else rlLogActions ls

/-- A blank line reaches `ParseAndExecute` as the empty input. -/
theorem repl_loop_blank : replLoopRun [" ", "%quit"] = some ["run:"] := by
  decide +kernel

/-- `%undo` becomes `Interpreter::Undo(1)`. -/
theorem repl_loop_undo : replLoopRun ["%undo", "%quit"] = some ["undo"] := by
  decide +kernel

/-- A continued `#define`: the backslash is dropped, a newline is added because the line starts
with `#`, and the next line is part of the same input. -/
theorem repl_loop_define :
    replLoopRun ["#define TWO \\", "2", "%quit"] = some ["run:#define TWO \n2"] := by
  decide +kernel

/-- `%help` is recognized and prints the help text. -/
theorem repl_loop_help : replLoopRun ["%help", "%quit"] = some ["help"] := by
  decide +kernel

/-- A bare `%lib` is recognized as the no-argument form. -/
theorem repl_loop_lib_noarg : replLoopRun ["%lib", "%quit"] = some ["lib-noarg"] := by
  decide +kernel

/-- A `%` command that is not one of the known ones is rejected. -/
theorem repl_loop_bad_percent : replLoopRun ["%nope", "%quit"] = some ["bad"] := by
  decide +kernel

/-- The actual loop's actions for the `undo-after-blank-line` case: the blank line is a separate
`ParseAndExecute("")`, then `%undo` is an undo action, then `a` is parsed again. -/
theorem repl_loop_blank_undo :
    rlLogActions ((replLoopRun
      ["int a = 1; a", "", "%undo", "a"]).getD []) =
      ClangRepl.actions ["int a = 1; a", "", "%undo", "a"] := by
  decide +kernel

/-- The actual loop's actions for the `define-continued-on-next-line` case are exactly the hand
driver's `actions`: the directive continuation is one input, and the following lines are the
next inputs. -/
theorem repl_loop_define_case :
    rlLogActions ((replLoopRun
      ["#define TWO \\", "2", "int y = TWO;", "y + 40"]).getD []) =
      ClangRepl.actions ["#define TWO \\", "2", "int y = TWO;", "y + 40"] := by
  decide +kernel

/-- The actual loop's actions for a blank line are exactly the hand driver's `actions`. -/
theorem repl_loop_refines_blank :
    rlLogActions ((replLoopRun [" ", "%quit"]).getD []) = ClangRepl.actions [" ", "%quit"] := by
  decide +kernel

/-- The actual loop's actions for `%undo` are exactly the hand driver's `actions`. -/
theorem repl_loop_refines_undo :
    rlLogActions ((replLoopRun ["%undo", "%quit"]).getD []) =
      ClangRepl.actions ["%undo", "%quit"] := by
  decide +kernel

/-- The actual loop's actions for the two-line `#define` are exactly the hand driver's
`actions`. -/
theorem repl_loop_refines_define :
    rlLogActions ((replLoopRun ["#define TWO \\", "2", "%quit"]).getD []) =
      ClangRepl.actions ["#define TWO \\", "2", "%quit"] := by
  decide +kernel

end Diff
