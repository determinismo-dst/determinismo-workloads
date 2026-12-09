import JGenTests

open Clj

def classes : List String := ["Arith", "Arrays1", "Control", "Inner", "Objects1", "Strings"]

/-- A result as Java's `String.valueOf` shows it. -/
def shown : Value → String
  | .str s => s
  | .long n => toString n
  | .bool b => if b then "true" else "false"
  | .nil => "null"
  | v => render v

def main : IO Unit := do
  for c in classes do
    match JGenTests.methodId c "run()" with
    | some id =>
      let call := JGenTests.call 100000000
      match (Java.runSolo call ({ threads := [] } : W) (call (Value.closure id []) []) 100000000).2 with
      | .ok v => IO.println s!"{c} => {shown v}"
      | .error e =>
        match e.exception with
        | some (cls, v, true) =>
          IO.println s!"{c} => THROWS {cls}"
          IO.eprintln s!"{c}: {repr v}"
        | _ => IO.println s!"{c} => ERROR {e.brief}"
    | none => IO.println s!"{c} => ERROR no run()"
