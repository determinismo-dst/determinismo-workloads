import Clj.Bytecode
import CompilerAnalyzeGen
import Clj.Reader

open Clj

/-- End-to-end: read a form, run the translated `Compiler.analyze`, then assemble real bytecode. -/
def analyzedLit (src : String) : Option Lit :=
  let call := CompilerAnalyzeGen.javaCall 1000
  match Clj.readString src with
  | .ok form =>
      match ARun.run (CompilerAnalyzeGen.Compiler_analyze_2 call [Value.kw "EVAL", form]) with
      | .ok e => litOfExpr e
      | .error _ => none
  | .error _ => none

def hexByte (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length == 1 then "0" ++ s else s

def hex (xs : List UInt8) : String := String.join (xs.map hexByte)

def emitAnalyzed (label src : String) : IO Unit :=
  match analyzedLit src with
  | some lit => IO.println (label ++ " " ++ hex (classBytes lit))
  | none => IO.println (label ++ " ERR")

def main : IO Unit := do
  IO.println ("nil " ++ hex (classBytes .nil))
  IO.println ("long " ++ hex (classBytes (.long 42)))
  IO.println ("str " ++ hex (classBytes (.str "hi")))
  IO.println ("emoji " ++ hex (classBytes (.str "😀")))
  IO.println ("nul " ++ hex (classBytes (.str "\u0000")))
  IO.println ("big-long " ++ hex (classBytes (.long 4294967296)))
  emitAnalyzed "analyzed-nil" "nil"
  emitAnalyzed "analyzed-long" "42"
  emitAnalyzed "analyzed-string" "\"hi\""
  emitAnalyzed "analyzed-emoji" "\"😀\""
  emitAnalyzed "analyzed-big-long" "4294967296"
  IO.println ("fn-identity " ++ hex fnIdentityClassBytes)
