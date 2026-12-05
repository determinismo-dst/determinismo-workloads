import Clj.Bytecode

open Clj

def hexByte (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length == 1 then "0" ++ s else s

def hex (xs : List UInt8) : String := String.join (xs.map hexByte)

def main : IO Unit := do
  IO.println ("nil " ++ hex (classBytes .nil))
  IO.println ("long " ++ hex (classBytes (.long 42)))
  IO.println ("str " ++ hex (classBytes (.str "hi")))
