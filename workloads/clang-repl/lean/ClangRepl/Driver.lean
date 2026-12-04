/-!
# clang-repl's driver: the line loop (clang/tools/clang-repl/ClangRepl.cpp)

Replicated from llvm-project `llvmorg-23.1.0` (ea7d852a70e8), `clang/tools/clang-repl/ClangRepl.cpp`
lines 370-422: the interactive loop that reads lines from `llvm::LineEditor`, joins continued
lines (a trailing `\`), recognizes the `%` commands, and hands everything else to
`Interpreter::ParseAndExecute`.

Strings are `llvm::StringRef`/`std::string` byte strings there; here lists of characters
(`Str`), so the proofs can use `List`'s lemmas. Only ASCII matters to the code: `StringRef::trim`
strips `" \t\n\v\f\r"` (llvm/ADT/StringRef.h, `trim(StringRef Chars = " \t\n\v\f\r")`).
-/

namespace ClangRepl

/-- A byte string, as `std::string` and `llvm::StringRef` hold it. -/
abbrev Str := List Char

/-- `StringRef::trim`'s default set: `" \t\n\v\f\r"`. -/
def isTrimSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0b' || c == '\x0c' || c == '\r'

/-- `StringRef::ltrim()`. -/
def ltrim (s : Str) : Str := s.dropWhile isTrimSpace

/-- `StringRef::rtrim()`. -/
def rtrim (s : Str) : Str := (s.reverse.dropWhile isTrimSpace).reverse

/-- `StringRef::trim()`: `ltrim().rtrim()`. -/
def trim (s : Str) : Str := rtrim (ltrim s)

/-- `StringRef::ends_with`. -/
def endsWith (s suffix : Str) : Bool := suffix.isSuffixOf s

/-- `StringRef::starts_with`. -/
def startsWith (s pre : Str) : Bool := pre.isPrefixOf s

/-- `StringRef::drop_back(n)`. -/
def dropBack (s : Str) (n : Nat) : Str := s.take (s.length - n)

/-- `Input[0]` for a `std::string`: since C++11, `s[s.size()]` is the terminating `'\0'`, so an
empty input reads `'\0'` (ClangRepl.cpp 409). -/
def at0 (s : Str) : Char := s.headD '\x00'

/-- What one complete input makes the driver do (ClangRepl.cpp 390-418). -/
inductive Action where
  /-- `Interp->ParseAndExecute(Input)` (416). -/
  | parseAndExecute (code : Str)
  /-- `%undo`: `Interp->Undo()` (393-395). -/
  | undo
  /-- `%help`: the four lines (396-400). -/
  | help
  /-- `%lib` alone: "%lib expects 1 argument: the path to a dynamic library" (401-405). -/
  | libNoArg
  /-- `%lib <path>`: `Interp->LoadDynamicLibrary(Input.data() + 5)` (406-408). -/
  | lib (path : Str)
  /-- Any other input starting with `%` (409-415). -/
  | badPercent (input : Str)
  deriving Repr, DecidableEq

/-- What a line does to the loop (375-422): continue the input, end the loop on `%quit`, or act. -/
inductive Step where
  /-- A line ending in `\`: its text (without the `\`) is appended, and a newline after it if it
  starts with `#` (378-385). -/
  | cont (input : Str)
  /-- `%quit` (390-392): `break`. -/
  | quit
  /-- A complete input: the action, then `Input = ""` (420). -/
  | act (a : Action)
  deriving Repr, DecidableEq

/-- **One line of the loop** (ClangRepl.cpp 376-421), from the input accumulated so far. -/
def step (input : Str) (line : Str) : Step :=
  let L := trim line
  if endsWith L ['\\'] then
    -- 379-384: `Input += L.drop_back(1); if (L.starts_with('#')) Input += "\n";`
    .cont (input ++ dropBack L 1 ++ (if startsWith L ['#'] then ['\n'] else []))
  else
    let input := input ++ L
    if input == "%quit".toList then .quit
    else if input == "%undo".toList then .act .undo
    else if input == "%help".toList then .act .help
    else if input == "%lib".toList then .act .libNoArg
    else if startsWith input "%lib ".toList then .act (.lib (input.drop 5))
    else if at0 input == '%' then .act (.badPercent input)
    else .act (.parseAndExecute input)

/-- **The loop** (375-423): the actions of a sequence of lines, in order, until `%quit` or the
end of the lines (`readLine` returning `std::nullopt`). An input still being continued at the end
is dropped. -/
def run : Str → List Str → List Action
  | _, [] => []
  | input, line :: rest =>
    match step input line with
    | .cont input' => run input' rest
    | .quit => []
    | .act a => a :: run [] rest

/-- The driver's actions for a session's lines. -/
def actions (lines : List String) : List Action := run [] (lines.map String.toList)

/-! ## Theorems about the loop -/

theorem trim_nil : trim [] = [] := rfl

theorem dropWhile_all (p : Char → Bool) : ∀ s : Str, (∀ c ∈ s, p c = true) → s.dropWhile p = []
  | [], _ => rfl
  | c :: s, h => by
    rw [List.dropWhile_cons_of_pos (h c List.mem_cons_self)]
    exact dropWhile_all p s (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A line of spaces is empty after `trim`. -/
theorem trim_spaces (s : Str) (h : ∀ c ∈ s, isTrimSpace c = true) : trim s = [] := by
  unfold trim ltrim
  rw [dropWhile_all isTrimSpace s h]
  rfl

/-- **An empty line is an input** (ClangRepl.cpp 387-418). A line of whitespace, outside a
continuation, is handed to `ParseAndExecute` as the empty string: it is not skipped, so the
interpreter parses it, and it becomes a partial translation unit of its own (`Interp`'s
`parseAndExecute_empty`). -/
theorem step_blank (s : Str) (h : ∀ c ∈ s, isTrimSpace c = true) :
    step [] s = .act (.parseAndExecute []) := by
  unfold step
  rw [trim_spaces s h]
  decide

/-- The loop runs on after a blank line, with the empty input as an action. -/
theorem run_blank (s : Str) (h : ∀ c ∈ s, isTrimSpace c = true) (rest : List Str) :
    run [] (s :: rest) = .parseAndExecute [] :: run [] rest := by
  simp only [run, step_blank s h]

/-- `trim` of a line that has a non-space character at both ends is the line. -/
theorem trim_of_ends {s : Str} {a b : Char} {m : Str} (hs : s = a :: m ++ [b]) (ha : isTrimSpace a = false)
    (hb : isTrimSpace b = false) : trim s = s := by
  subst hs
  unfold trim ltrim rtrim
  have h1 : (a :: m ++ [b]).dropWhile isTrimSpace = a :: m ++ [b] := by
    rw [List.cons_append, List.dropWhile_cons_of_neg (by simp [ha])]
  rw [h1]
  have h2 : (a :: m ++ [b]).reverse = b :: (a :: m).reverse := by simp
  rw [h2, List.dropWhile_cons_of_neg (by simp [hb])]
  simp

/-- **A continued preprocessor directive ends at the line break.** A line that starts with `#`
and ends with `\` (and has no spaces at its ends) contributes its text without the `\` and then a
newline (ClangRepl.cpp 378-382). In C and C++ a backslash before the line break continues the
directive onto the next line (phase 2, [lex.phases]); here the newline ends it, so the next
line's text is outside the directive. -/
theorem step_directive_cont (d : Str) :
    step [] ('#' :: d ++ ['\\']) = .cont ('#' :: d ++ ['\n']) := by
  have ht : trim ('#' :: d ++ ['\\']) = '#' :: d ++ ['\\'] :=
    trim_of_ends (m := d) rfl (by decide) (by decide)
  unfold step
  rw [ht]
  have he : endsWith ('#' :: d ++ ['\\']) ['\\'] = true := by
    unfold endsWith; simp [List.isSuffixOf_iff_suffix]
  have hs : startsWith ('#' :: d ++ ['\\']) ['#'] = true := by
    unfold startsWith; simp
  simp only [he, hs, ↓reduceIte]
  congr 1
  unfold dropBack
  simp

/-- So a two-line `#define` is a directive and then a separate input line: the code handed to
`ParseAndExecute` is the directive's text, a newline, and the body as the next line. -/
theorem run_define_two_lines (d body : Str)
    (hbody : step ('#' :: d ++ ['\n']) body = .act (.parseAndExecute ('#' :: d ++ ['\n'] ++ trim body))) :
    run [] [('#' :: d ++ ['\\']), body] = [.parseAndExecute ('#' :: d ++ ['\n'] ++ trim body)] := by
  simp only [run, step_directive_cont d, hbody]

end ClangRepl
