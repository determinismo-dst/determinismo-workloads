import ReaderMacrosGen
import SymbolGen
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error e => "ERR " ++ (repr e).pretty

def bindV (r : Run Value) (f : Value → Run Value) : Run Value := match r with
  | .ok v => f v
  | .error e => .error e

def row (label : String) (r : Run Value) : IO Unit :=
  IO.println (label ++ " => " ++ run1 r)

def main : IO Unit := do
  let call := ReaderMacrosGen.javaCall 100
  let sc := SymbolGen.javaCall 100
  let quoteSym := SymbolGen.Symbol_intern_1 sc [Value.str "quote"]
  let readerX := Value.jobj "java.io.PushbackReader" [("text", Value.str "x")]
  let w := bindV quoteSym (fun s => ReaderMacrosGen.WrappingReader_new call [s])
  row "wrapping-quote" (bindV w (fun w => call w "invoke" [readerX, Value.nil, Value.nil, Value.nil]))
  let readerVec := Value.jobj "java.io.PushbackReader" [("text", Value.str "1 2]")]
  let v := ReaderMacrosGen.VectorReader_new call []
  row "vector-reader" (bindV v (fun v => call v "invoke" [readerVec, Value.nil, Value.nil, Value.nil]))
