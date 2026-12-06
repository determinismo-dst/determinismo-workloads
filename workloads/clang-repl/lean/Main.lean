import ClangRepl

open ClangRepl ClangRepl.Props Determinismo

/-- Runs every search and prints each property's shortest counterexample, as lines to feed to
clang-repl and as determinismo's decisions. -/
def main : IO Unit := do
  for p in ["recover", "atomic", "undo", "undo-error", "undo-pending", "reject-cleanup"] do
    let (r, total) := byLength (runLines p Session.alphabet) 4
    match r with
    | some (c, n) =>
      IO.println s!"== {p}: broken at length {n} after {total} timelines: {c.detail}"
      for l in linesOf c do IO.println s!"  clang-repl> {l}"
      for l in (Session.outputs (linesOf c)) do IO.println s!"    {repr l}"
      IO.println (tape c.taken)
    | none => IO.println s!"== {p}: holds over {total} timelines"
  -- Without the line each counterexample needs, the property holds over every session of up to
  -- four lines.
  for (p, culprit) in [("recover", Session.printNC), ("atomic", Session.stmtThenError), ("undo", Session.blank)] do
    let alpha := Session.alphabet.filter (· != culprit)
    let (r, total) := byLength (runLines p alpha) 4
    match r with
    | some (c, _) => IO.println s!"== {p} without {repr culprit}: still broken: {linesOf c alpha}"
    | none => IO.println s!"== {p} without {repr culprit}: holds over {total} timelines"
  let (r, total) := byLength (runOps valueOps) 3
  match r with
  | some (c, n) =>
    IO.println s!"== refcount: broken at length {n} after {total} timelines: {c.detail}"
    IO.println (tape c.taken)
  | none => IO.println s!"== refcount: holds over {total} timelines"
  let noSelf := valueOps.filter (fun o => o != .copyAssign 0 0 && o != .copyAssign 1 1)
  let (r, total) := byLength (runOps noSelf) 3
  match r with
  | some (c, _) => IO.println s!"== refcount without self copy-assignment: still broken: {c.detail}"
  | none => IO.println s!"== refcount without self copy-assignment: holds over {total} timelines (refcount_sound: all)"
