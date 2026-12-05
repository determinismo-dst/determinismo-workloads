import ReaderMacrosGen
import SymbolGen
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error _ => "ERR"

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
  let readerList := Value.jobj "java.io.PushbackReader" [("text", Value.str "a b)")]
  let lr := ReaderMacrosGen.ListReader_new call []
  row "list-reader" (bindV lr (fun l => call l "invoke" [readerList, Value.nil, Value.nil, Value.nil]))
  let readerMap := Value.jobj "java.io.PushbackReader" [("text", Value.str ":a 1}")]
  let mr := ReaderMacrosGen.MapReader_new call []
  row "map-reader" (bindV mr (fun m => call m "invoke" [readerMap, Value.nil, Value.nil, Value.nil]))
  let readerSet := Value.jobj "java.io.PushbackReader" [("text", Value.str "1}")]
  let sr := ReaderMacrosGen.SetReader_new call []
  row "set-reader" (bindV sr (fun s => call s "invoke" [readerSet, Value.nil, Value.nil, Value.nil]))
  let readerVar := Value.jobj "java.io.PushbackReader" [("text", Value.str "x")]
  let vr := ReaderMacrosGen.VarReader_new call []
  row "var-reader" (bindV vr (fun v => call v "invoke" [readerVar, Value.nil, Value.nil, Value.nil]))
  let ur := ReaderMacrosGen.UnreadableReader_new call []
  row "unreadable" (bindV ur (fun u => call u "invoke" [readerVar, Value.nil, Value.nil, Value.nil]))
  let udr := ReaderMacrosGen.UnmatchedDelimiterReader_new call []
  row "unmatched" (bindV udr (fun u => call u "invoke" [readerVar, Value.long 41, Value.nil, Value.nil]))
