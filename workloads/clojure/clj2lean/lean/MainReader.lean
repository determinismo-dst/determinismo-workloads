import Clj.Reader
import Clj.Render

open Clj

def main : IO Unit := do
  let txt ← IO.FS.readFile "tests/reader_corpus.txt"
  for line in txt.splitOn "\n" do
    if line.isEmpty then continue
    match readString line with
    | .ok v => IO.println (render v)
    | .error e => IO.println ("ERR " ++ (repr e).pretty)
