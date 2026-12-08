import Clj.Rt

/-! A model of `clojure.lang.LineNumberingPushbackReader`'s character stream: read/unread, the
line and column counters, `_atLineStart`/`_prev`, and the capture buffer. It mirrors
LineNumberingPushbackReader.java's `read`, `unread`, `captureString`, `getString`,
`getLineNumber`, `getColumnNumber` and `atLineStart` over a fixed string. -/
namespace Clj

structure RStream where
  chars : List Char
  pos : Nat := 0
  line : Int := 1
  col : Int := 1
  atStart : Bool := true
  prev : Bool := true
  pushed : Bool := false
  capture : Option String := none
  deriving Inhabited

def RStream.mkFrom (s : String) : RStream := { chars := s.toList }

def RStream.captureString (st : RStream) : RStream := { st with capture := some "" }

def RStream.getString (st : RStream) : String × RStream :=
  match st.capture with
  | some s => (s, { st with capture := none })
  | none => ("", st)

def RStream.read (st : RStream) : Int × RStream :=
  match st.chars.drop st.pos |>.head? with
  | none => (-1, { st with atStart := true, col := 1 })
  | some ch =>
      let c := ch.toNat
      let isNl := c == 10
      let counted := isNl && !st.pushed
      let st' :=
        { st with
          pos := st.pos + 1
          prev := st.atStart
          atStart := isNl
          pushed := false
          col := if isNl then 1 else st.col + 1
          line := if counted then st.line + 1 else st.line
          capture := st.capture.map (fun s => s ++ ch.toString) }
      (c, st')

def RStream.unread (st : RStream) (c : Int) : RStream :=
  let cap := st.capture.map (fun s =>
    let cs := s.toList
    let shorter := match cs.reverse with
      | [] => []
      | _ :: rest => rest.reverse
    String.ofList shorter)
  { st with
    pos := st.pos - 1
    atStart := st.prev
    pushed := true
    col := st.col - 1
    capture := cap }

def RStream.readV (st : RStream) : Run (Value × RStream) :=
  let (c, st') := st.read
  pure (.long c, st')

end Clj
