import Determinismo
import ClangRepl.Session
import ClangRepl.Value

/-!
# Properties, and the searches that break them

Each property quotes the documentation it checks:
- `recover`: clang/test/Interpreter/fail.cpp, "In interactive (REPL) mode, we can have errors but
  we should exit with success because errors in the input code are part of the interactive use."
  An input Clang accepts runs, whatever failed before it.
- `atomic`: fail.cpp, `1aap = 42; i = 5;` then `printf("i = %d\n", i)` with `// CHECK: i = 42`:
  an input with an error runs nothing; what an input prints comes from that input.
- `undo`: ClangRepl.rst, "The ``%undo`` command undoes the previous input." After `%undo`, the
  declared names are those declared before the previous input (blank lines are not inputs).
- `undo-error`: a failed input ran nothing and declared nothing, so `%undo` right after it must
  leave the lookup names as they were; it must not remove an earlier successful input.
- `undo-pending`: a statement before an error is part of the failed input (`atomic`); `%undo`
  must clear it too, so a later input must not run that failed statement.
- `refcount`: ClangRepl.rst, "In case of objects, the ``Value`` class provides reference-counted
  memory management." No `Value` operation touches freed storage.

A timeline is a list of inputs drawn from `Session.alphabet` (one decision per line,
`repl.line`), or of `Value` operations on two values (`value.op`). Searches are exhaustive, by
length: the first length with a counterexample gives a shortest one.
-/

namespace ClangRepl.Props

open Determinismo Session

abbrev W := EStateM Stop Decisions

def genLines (alpha : List String) (n : Nat) : W (List String) := do
  let mut ls : List String := []
  for _ in [0:n] do
    let k ← decide "repl.line" alpha.length
    ls := ls ++ [alpha[k]!]
  return ls

/-- The effects an input's own items print, and the values it prints. -/
def ownOutput (items : List (Interp.Item V)) : List String :=
  items.flatMap fun
    | .decl _ _ eff => eff
    | .stmt eff => eff
    | .value (ty, v) => match Print.print ty v with | .text t => [t] | _ => []
    | _ => []

def isErr : Line → Bool
  | .err _ => true
  | _ => false

/-- The session checked input by input; `only`: the property checked. -/
def check (only : String) (lines : List String) : Option (String × String) := Id.run do
  let mut s : S := { interp := start }
  let mut lastBefore : Option (List String) := none
  let mut prevFailed := false
  let mut namesBeforePrev := names s.interp.lookup
  let mut failedEffects : List String := []
  let mut undidFailed := false
  for l in lines do
    let before := s.out.length
    let items := oracle s.interp.lookup l
    let isCode := l != undoCmd
    let beforeNames := names s.interp.lookup
    let s' := feed oracle s l
    let new := s'.out.drop before
    let failed := new.any isErr
    let rejected := items.any fun
      | .reject => true
      | _ => false
    if only == "reject-cleanup" && rejected &&
        names s'.interp.lookup != beforeNames then
      return some ("reject-cleanup",
        s!"a consumer-rejected input left declarations: {beforeNames} became {names s'.interp.lookup}")
    if only == "undo-error" && l == undoCmd && prevFailed &&
        names s'.interp.lookup != namesBeforePrev then
      return some ("undo-error",
        s!"after a failed input, %undo changed the declarations from {namesBeforePrev} to {names s'.interp.lookup}")
    if isCode && only == "recover" && Interp.noReject items && !Interp.hasError items && failed then
      return some ("recover", s!"`{l}` is accepted by Clang but failed")
    if isCode && only == "atomic" then
      for o in new do
        if let .out t := o then
          if !(ownOutput items).contains t then
            return some ("atomic", s!"`{l}` printed {repr t}, which is not its own")
    if isCode && only == "undo-pending" && !failed && undidFailed then
      for o in new do
        if let .out t := o then
          if failedEffects.contains t then
            return some ("undo-pending",
              s!"`{l}` printed {repr t}, from a previous failed input after %undo")
    if l == undoCmd then
      if !failed then
        if let some before := lastBefore then
          if only == "undo" && names s'.interp.lookup != before then
            return some ("undo", s!"after %undo, {names s'.interp.lookup} declared, not {before}")
      lastBefore := none
    else if l != "" && !failed then
      lastBefore := some (names s.interp.lookup)
    prevFailed := failed
    namesBeforePrev := beforeNames
    if l == undoCmd then
      if !failedEffects.isEmpty then undidFailed := true
    else if failed then
      failedEffects := ownOutput items
      undidFailed := false
    else if isCode then
      failedEffects := []
      undidFailed := false
    s := s'
  return none

def runLines (only : String) (alpha : List String := alphabet) (n : Nat) (src : Source) : Ended :=
  match (genLines alpha n).run { source := src } with
  | .ok ls d => { taken := d.taken, violation := check only ls }
  | .error _ d => { taken := d.taken, violation := none }

/-- The lines a counterexample's decisions name. -/
def linesOf (c : Counterexample) (alpha : List String := alphabet) : List String :=
  c.taken.toList.map fun t => alpha[t.value]!

/-! ## The `Value` machine on two values -/

/-- The operations searched: an object value, or a builtin, into either slot; copies and moves
both ways and onto themselves; clear and destroy. -/
def valueOps : List Value.Op :=
  [.create 0 true (some 1) 8 1, .create 1 true (some 1) 8 1, .create 0 false none 4 1,
   .construct 0 [(0, 1)], .construct 1 [(0, 1)],
   .copyCtor 1 0, .copyCtor 0 1, .moveCtor 1 0, .moveCtor 0 1,
   .copyAssign 1 0, .copyAssign 0 1, .copyAssign 0 0, .copyAssign 1 1,
   .moveAssign 1 0, .moveAssign 0 1, .moveAssign 0 0,
   .clear 0, .clear 1, .destroy 0, .destroy 1]

def genOps (ops : List Value.Op) (n : Nat) : W (List Value.Op) := do
  let mut os : List Value.Op := []
  for _ in [0:n] do
    let k ← decide "value.op" ops.length
    os := os ++ [ops.getD k (.clear 0)]
  return os

def checkOps (ops : List Value.Op) : Option (String × String) :=
  let m := Value.run (Value.empty 2) ops
  if m.events.any Value.Event.isUAF then some ("refcount", s!"{repr ops}: Retain or Release on freed storage")
  else none

def runOps (ops : List Value.Op := valueOps) (n : Nat) (src : Source) : Ended :=
  match (genOps ops n).run { source := src } with
  | .ok os d => { taken := d.taken, violation := checkOps os }
  | .error _ d => { taken := d.taken, violation := none }

/-! ## Searching -/

/-- An exhaustive search by length, from 1 to `maxLen`: the first counterexample, its length,
and the timelines run in all. -/
def byLength (run : Nat → Source → Ended) (maxLen : Nat) : Option (Counterexample × Nat) × Nat := Id.run do
  let mut total := 0
  for n in List.range' 1 maxLen do
    match exhaust (run n) 1000000 with
    | .found c => return (some (c, n), total + c.runs)
    | .complete r => total := total + r
    | .stopped r => total := total + r
  return (none, total)

end ClangRepl.Props
