import Clj.ReaderIO
import Clj.Render

open Clj

def row (label : String) (s : String) : IO Unit := IO.println (label ++ " => " ++ s)

def main : IO Unit := do
  let st0 := RStream.mkFrom "a\nb" |>.captureString
  row "initial" s!"{st0.line}/{st0.col}/{st0.atStart}"
  let (c1, st1) := st0.read
  row "read-a" s!"{c1} {st1.line}/{st1.col}/{st1.atStart}"
  let (c2, st2) := st1.read
  row "read-newline" s!"{c2} {st2.line}/{st2.col}/{st2.atStart}"
  let st3 := st2.unread c2
  row "unread-newline" s!"{st3.line}/{st3.col}/{st3.atStart}"
  let (c3, st4) := st3.read
  row "read-newline-2" s!"{c3} {st4.line}/{st4.col}/{st4.atStart}"
  let (c4, st5) := st4.read
  row "read-b" s!"{c4} {st5.line}/{st5.col}/{st5.atStart}"
  let (cap, _) := st5.getString
  row "capture" (render (.str cap))
