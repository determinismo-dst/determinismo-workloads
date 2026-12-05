import Diff.Print

/-!
# The translated clang-repl driver

`Gen.«main(int, const char **)»` is `clang/tools/clang-repl/ClangRepl.cpp`'s `main`, translated.
This runs it with models for what is outside the translated code: LLVM's command line, the line
editor, and Clang's compiler/interpreter construction. `Interpreter::ParseAndExecute` and `Undo`
are modeled too (what Clang makes of an input is the oracle); the driver's line handling,
continuation, `%` commands and error reporting are the translated code.

`runScript` feeds a list of lines to the translated loop and records the calls it makes:
`ParseAndExecute` with the code, `Undo`, and `LoadDynamicLibrary`.
-/

namespace Diff

open Cpp Gen

/-- Record a line in the run's log (`\x1f` separates entries). -/
def appendLog (s : String) : M Unit := do
  let w ← get
  let old := match w.extState.lookup "log" with
    | some (.fn x) => x
    | _ => ""
  let new := if old == "" then s else old ++ "\x1f" ++ s
  set { w with extState := ("log", .fn new) :: w.extState.filter (fun p => p.1 != "log") }

def readLog (w : World) : List String :=
  match w.extState.lookup "log" with
  | some (.fn s) => if s == "" then [] else s.splitOn "\x1f"
  | _ => []

/-- The lines the line editor has not returned yet, `\n`-separated. -/
def popLine : M (Option String) := do
  let w ← get
  match w.extState.lookup "lines" with
  | some (.fn s) =>
    if s == "" then pure none
    else
      match s.splitOn "\n" with
      | [] => pure none
      | l :: rest =>
        set { w with extState := ("lines", .fn (String.intercalate "\n" rest)) ::
          w.extState.filter (fun p => p.1 != "lines") }
        pure (some l)
  | _ => pure none

/-- Set the line editor's script. -/
def setLines (lines : List String) : M Unit := do
  let w ← get
  let rest := w.extState.filter (fun p => p.1 != "lines" && p.1 != "log")
  set { w with extState := ("lines", .fn (String.intercalate "\n" lines)) :: rest }

/-- A `std::optional<std::string>` holding `line` (or empty, for end of input). -/
def writeOptionalLine (p : Val) (line : Option String) : M Unit := do
  memset p 0 40
  match line with
  | none => pure ()
  | some s =>
    let data ← alloc (s.length + 1) "line"
    writeBytes data (s.toList.map fun c => UInt8.ofNat c.toNat)
    store p .ptr data
    store (← ptrAdd p 8) (.int 8 false) (.int s.length)
    store (← ptrAdd p 16) (.int 8 false) (.int s.length)
    store (← ptrAdd p 32) .bool (.int 1)

/-- The external calls `main` makes. -/
def driverExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  recordExt name
  match name, args with
  -- process and command-line setup
  | "_ZN4llvm3sys28PrintStackTraceOnErrorSignalENS_9StringRefEb", _ => pure .unit
  | "_ZN4llvm2cl23ParseCommandLineOptionsEiPKPKcNS_9StringRefEPNS_11raw_ostreamEPNS_3vfs10FileSystemES2_b", _ => pure (.int 0)
  | "_ZN4llvm21InitializeAllTargetInfosEv", _ => pure .unit
  | "_ZN4llvm21InitializeAllTargetsEv", _ => pure .unit
  | "_ZN4llvm21InitializeAllTargetMCsEv", _ => pure .unit
  | "_ZN4llvm21InitializeAllAsmPrintersEv", _ => pure .unit
  | "_ZN4llvm21InitializeAllAsmParsersEv", _ => pure .unit
  | "_ZN4llvm27install_fatal_error_handlerEPFvPvPKcbES0_", _ => pure .unit
  | "_ZN4llvm26remove_fatal_error_handlerEv", _ => pure .unit
  | "_ZN4llvm13llvm_shutdownEv", _ => pure .unit
  | "_ZN4llvm21logAllUnhandledErrorsENS_5ErrorERNS_11raw_ostreamENS_5TwineE", _ => pure .unit
  | "_ZN4llvm4outsEv", _ => pure (.ptr 200 0)
  | "_ZN4llvm4errsEv", _ => pure (.ptr 201 0)
  | "_ZN4llvm8ExpectedIjEUt_D1Ev", _ => pure .unit
  | "_ZN4llvm6TripleC1EONSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE", _ => pure .unit
  | "_ZN4llvm6TripleC1ERKS0_", _ => pure .unit
  | "_ZN4llvm6TripleD1Ev", _ => pure .unit
  | "_ZN4llvm6TripleD2Ev", _ => pure .unit
  | "_ZNK4llvm6Triple16isOSBinFormatELFEv", _ => pure (.int 1)
  | "_ZNK4llvm6Triple16isOSBinFormatMachOEv", _ => pure (.int 0)
  | "_ZN4llvm3sys16getProcessTripleB5cxx11Ev", [sret] => do
      let s := "x86_64-unknown-linux-gnu"
      let p ← alloc (s.length + 1) "process triple"
      writeBytes p (s.toList.map fun c => UInt8.ofNat c.toNat)
      store sret .ptr p
      store (← ptrAdd sret 8) (.int 8 false) (.int s.length)
      store (← ptrAdd sret 16) (.int 8 false) (.int s.length)
      pure sret
  -- the line editor
  | "_ZN4llvm10LineEditorC1ENS_9StringRefES1_P8_IO_FILES3_S3_", _ => pure .unit
  | "_ZN4llvm10LineEditorD1Ev", _ => pure .unit
  | "_ZN4llvm10LineEditor16setListCompleterI17ReplListCompleterEEvT_", _ => pure .unit
  | "_ZN4llvm10LineEditor9setPromptERKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE", _ => pure .unit
  | "_ZNK4llvm10LineEditor8readLineB5cxx11Ev", [_, sret] => do
      let l ← popLine
      writeOptionalLine sret l
      pure sret
  -- Clang objects this run would create
  | "_ZN5clang26IncrementalCompilerBuilder9CreateCppEv", [_, sret]
  | "_ZN5clang26IncrementalCompilerBuilder14CreateCppEv", [_, sret] => do
      let ci ← alloc 64 "CompilerInstance"
      store sret .ptr ci
      store (← ptrAdd sret 8) .bool (.int 0)
      pure sret
  | "_ZN5clang11Interpreter6createESt10unique_ptrINS_16CompilerInstanceESt14default_deleteIS2_EES1_INS_26IncrementalExecutorBuilderES3_IS6_EE",
      [sret, _, _] => do
      let interp ← alloc 96 "Interpreter"
      store sret .ptr interp
      store (← ptrAdd sret 8) .bool (.int 0)
      pure sret
  | "_ZN5clang11Interpreter15ParseAndExecuteEN4llvm9StringRefEPNS_5ValueE", [_, err, code, _] => do
      let (s, _) ← readStringRef code
      appendLog s!"run:{s}"
      store err .ptr .null
      pure .unit
  | "_ZN5clang11Interpreter4UndoEj", [_, err, _] => do
      appendLog "undo"
      store err .ptr .null
      pure .unit
  | "_ZN5clang11Interpreter18LoadDynamicLibraryEPKc", [_, err, path] => do
      appendLog s!"lib:{← readCString path}"
      store err .ptr .null
      pure .unit
  | "_ZN5clang26IncrementalExecutorBuilderD1Ev", _ => pure .unit
  | "_ZN5clang26IncrementalExecutorBuilder22UpdateOrcRuntimePathCBMUlRKNS_6driver11CompilationEE_D1Ev", _ => pure .unit
  | "_ZN5clang26IncrementalCompilerBuilderD1Ev", _ => pure .unit
  | "_ZN5clang16CompilerInstanceD1Ev", _ => pure .unit
  | "_ZN5clang16CompilerInstance20LoadRequestedPluginsEv", _ => pure .unit
  | "_ZN5clang16CompilerInstance14getDiagnosticsEv", _ => pure (.ptr 202 0)
  | "_ZNK5clang16CompilerInstance14getDiagnosticsEv", _ => pure (.ptr 202 0)
  | "_ZN5clang11Interpreter19getCompilerInstanceEv", _ => pure (.ptr 100 0)
  | "_ZNK5clang11Interpreter19getCompilerInstanceEv", _ => pure (.ptr 100 0)
  | "_ZNK5clang18DiagnosticConsumer12getNumErrorsEv", _ => pure (.int 0)
  | "_ZN5clang17DiagnosticsEngine9getClientEv", _ => pure (.ptr 203 0)
  | "_ZNK5clang16CompilerInstance17getDiagnosticOptsEv", _ => do
      let p ← alloc 16 "DiagnosticOpts"
      memset p 0 16
      pure p
  | "_ZNK5clang16CompilerInstance11getLangOptsEv", _ => do
      let p ← alloc 16 "LangOptions"
      memset p 0 16
      pure p
  | "_ZNK5clang16CompilerInstance15getPreprocessorEv", _ => pure (.ptr 204 0)
  | _, _ =>
    if name.startsWith "_ZN5clang" && (name.endsWith "D1Ev" || name.endsWith "D2Ev") then pure .unit
    else if name.startsWith "_ZN4llvm" && (name.endsWith "D1Ev" || name.endsWith "D2Ev") then pure .unit
    else if name.startsWith "_ZN4llvm8Expected" && name.endsWith "Ut_D1Ev" then pure .unit
    else if name.startsWith "_ZN4llvm2cl" then pure .unit
    else if name.startsWith "LLVMInitialize" then pure .unit
    else if name.startsWith "_ZNK4llvm9StringRef" || name.startsWith "_ZN4llvm9StringRef" then
      printExt call name args
    else if name.startsWith "__builtin" || name.startsWith "mem" || name == "strlen" ||
        name.startsWith "_ZNSt7__cxx1112basic_string" ||
        name.startsWith "_ZNKSt7__cxx1112basic_string" ||
        name.startsWith "_ZN4llvm11raw_ostream" ||
        name == "_Znwm" || name == "_Znam" || name.startsWith "_Zdl" || name.startsWith "_Zda" ||
        name == "__assert_fail" || name.startsWith "_ZSt" then
      printExt call name args
    else
      fault s!"driver external without a model: {name}"

/-- Run the full translated `main` with `lines` on the line editor; return the calls the driver
made. This is an executable cross-check for the reduced, kernel-proved driver in `Diff/Reduced.lean`. -/
def runScriptFull (lines : List String) : Option (List String) :=
  let go : M Unit := do
    let argv0 ← alloc 16 "argv0"
    writeBytes argv0 ("clang-repl".toList.map fun c => UInt8.ofNat c.toNat)
    let argv ← alloc 16 "argv"
    store argv .ptr argv0
    setLines lines
    let _ ← run driverExt 200000 Fn.«main(int, const char **)» [.int 1, argv]
    pure ()
  let (r, w) := (go.run).run {}
  match r with
  | .ok _ => some (readLog w)
  | .error (.fault m) => some [s!"fault: {m}"]
  | .error .fuel => some ["fuel"]
  | .error _ => none

end Diff
