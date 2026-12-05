import Clj.Reader
import Clj.Render

open Clj

def runE (r : Except Err Value) : String := match r with
  | .ok v => render v
  | .error _ => "ERR"

def main : IO Unit := do
  IO.println ("string => " ++ runE (runOn "hello\"" (stringReaderMacro [])))
  IO.println ("string-escapes => " ++ runE (runOn "a\\nb\\tc\\\"d\\\\e\"" (stringReaderMacro [])))
  IO.println ("string-unicode => " ++ runE (runOn "\\u0041\"" (stringReaderMacro [])))
  IO.println ("string-octal => " ++ runE (runOn "\\101\"" (stringReaderMacro [])))
  IO.println ("string-bad-unicode => " ++ runE (runOn "\\u00\"" (stringReaderMacro [])))
  IO.println ("string-bad-escape => " ++ runE (runOn "\\q\"" (stringReaderMacro [])))
  IO.println ("comment => " ++ runE (runOn ";comment\nx" (do commentReaderMacro; readForm)))
  IO.println ("comment-eof => " ++ runE (runOn ";comment" (do commentReaderMacro; readFormOrNil)))
  IO.println ("meta => " ++ runE (runOn ":foo [1]" metaReaderMacro))
  IO.println ("meta-invalid => " ++ runE (runOn "1 x" metaReaderMacro))
