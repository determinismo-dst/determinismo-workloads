import Clj.Rt

/-! A first model of `clojure.lang.LispReader`'s syntax: whitespace and `;` comments, strings with
the common escapes, integers, symbols, keywords, lists, vectors, maps, sets, quote, deref, `#_`
discard, and metadata (consumed). Reader conditionals, syntax quote, regex, characters and
ratios are not modelled yet; those are refused rather than guessed.

This is the reader's form layer, written against the same `Value` collections the Java translation
produces; the source lines it mirrors are LispReader.java's `read`, `read1`, `readDelimitedList`,
`readToken`, `matchSymbol`, `readString` and the reader-macro table. -/
namespace Clj

structure RState where
  chars : List Char
  pos : Nat
  deriving Inhabited

abbrev RM := StateT RState (Except Err)

def rpeek : RM (Option Char) := do
  let s ← get
  pure ((s.chars.drop s.pos).head?)

def rbump : RM Unit := do
  let s ← get
  set { s with pos := s.pos + 1 }

def rthrow (what : String) : RM α := throw (.external s!"reader: {what}")

partial def skipLine : RM Unit := do
  let c ← rpeek
  match c with
  | none => pure ()
  | some ch =>
      if ch == '\n' then pure ()
      else
        rbump
        skipLine

partial def skipWs : RM Unit := do
  let c ← rpeek
  match c with
  | none => pure ()
  | some ch =>
      if ch.isWhitespace || ch == ',' then
        rbump
        skipWs
      else if ch == ';' then do
        skipLine
        skipWs
      else pure ()

def isDelim : Char → Bool
  | ' ' | '\n' | '\t' | '\r' | ',' | '(' | ')' | '[' | ']' | '{' | '}' | '"' | ';' => true
  | _ => false

partial def readToken (acc : List Char) : RM String := do
  let c ← rpeek
  match c with
  | none => pure (String.ofList acc.reverse)
  | some ch =>
      if isDelim ch then pure (String.ofList acc.reverse)
      else do
        rbump
        readToken (ch :: acc)

def hexDigit (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 <= n && n <= 57 then some (n - 48)
  else if 97 <= n && n <= 102 then some (n - 87)
  else if 65 <= n && n <= 70 then some (n - 55)
  else none

def parseHex (s : String) : Option Nat :=
  s.toList.foldl (fun acc c =>
    match acc, hexDigit c with
    | some a, some d => some (a * 16 + d)
    | _, _ => none) (some 0)

def charValue (n : Int) : Value :=
  .jobj "java.lang.Character" [("value", .long n)]

def parseCharToken (tok : String) : RM Value :=
  match tok with
  | "newline" => pure (charValue 10)
  | "space" => pure (charValue 32)
  | "tab" => pure (charValue 9)
  | "return" => pure (charValue 13)
  | "backspace" => pure (charValue 8)
  | "formfeed" => pure (charValue 12)
  | _ =>
      if tok.length == 1 then
        pure (charValue ((tok.toList.head?.getD '?').toNat : Int))
      else if tok.startsWith "u" && tok.length == 5 then
        match parseHex ((tok.drop 1).toString) with
        | some n => pure (charValue (n : Int))
        | none => rthrow "bad unicode character"
      else rthrow s!"unsupported character literal \\{tok}"

def parseRatio? (s : String) : Option Value :=
  match s.splitOn "/" with
  | [a, b] =>
      match String.toInt? a, String.toInt? b with
      | some n, some d =>
          if d == 0 then none
          else
            let (n, d) := if d < 0 then (-n, -d) else (n, d)
            some (.jobj "clojure.lang.Ratio" [("n", .long n), ("d", .long d)])
      | _, _ => none
  | _ => none

def parseDouble? (s : String) : Option Float :=
  let (neg, body) :=
    if s.startsWith "-" then (true, (s.drop 1).toString)
    else if s.startsWith "+" then (false, (s.drop 1).toString)
    else (false, s)
  match body.splitOn "." with
  | [a, b] =>
      match String.toNat? a, String.toNat? b with
      | some i, some f =>
          let den := Float.ofNat (10 ^ b.length)
          let v := Float.ofNat i + Float.ofNat f / den
          some (if neg then -v else v)
      | _, _ => none
  | _ => none

def parseNumber? (s : String) : Option Value :=
  match String.toInt? s with
  | some n => some (.long n)
  | none =>
      match parseDouble? s with
      | some f => some (.double f)
      | none => none

def parseAtom (s : String) : RM Value := do
  if s.isEmpty then rthrow "empty token"
  else if s == "nil" then pure .nil
  else if s == "true" then pure (.bool true)
  else if s == "false" then pure (.bool false)
  else if s.startsWith ":" then
    if s.length == 1 then rthrow "empty keyword" else pure (.kw (String.drop s 1).toString)
  else
    match parseRatio? s with
    | some v => pure v
    | none =>
      match parseNumber? s with
      | some v => pure v
      | none => pure (.sym s)

partial def readStringLit (acc : List Char) : RM Value := do
  let c ← rpeek
  match c with
  | none => rthrow "EOF in string"
  | some '"' => do
      rbump
      pure (.str (String.ofList acc.reverse))
  | some '\\' => do
      rbump
      let e ← rpeek
      match e with
      | none => rthrow "EOF in string escape"
      | some ch => do
          rbump
          let decoded :=
            match ch with
            | 'n' => '\n' | 't' => '\t' | 'r' => '\r'
            | '"' => '"' | '\\' => '\\'
            | _ => ch
          readStringLit (decoded :: acc)
  | some ch => do
      rbump
      readStringLit (ch :: acc)

mutual
  partial def readSequence (close : Char) : RM (List Value) := do
    skipWs
    let c ← rpeek
    match c with
    | none => rthrow s!"EOF in sequence, expected {close}"
    | some ch =>
        if ch == close then do
          rbump
          pure []
        else do
          let v ← readForm
          let rest ← readSequence close
          pure (v :: rest)

  partial def readForm : RM Value := do
    skipWs
    let c ← rpeek
    match c with
    | none => rthrow "EOF"
    | some '"' => do rbump; readStringLit []
    | some '(' => do rbump; pure (.lst (← readSequence ')'))
    | some '[' => do rbump; pure (.vec (← readSequence ']'))
    | some '{' => do
        rbump
        let xs ← readSequence '}'
        if xs.length % 2 != 0 then rthrow "map with odd number of forms"
        else
          let rec pair (xs : List Value) : List (Value × Value) :=
            match xs with
            | k :: v :: rest => (k, v) :: pair rest
            | _ => []
          pure (.mapv (pair xs))
    | some '\\' => do
        rbump
        let c ← rpeek
        match c with
        | some ch =>
            if isDelim ch then
              rbump
              pure (charValue (ch.toNat : Int))
            else do
              let tok ← readToken []
              parseCharToken tok
        | none => rthrow "EOF after character literal"
    | some '\'' => do
        rbump
        let v ← readForm
        pure (.lst [.sym "quote", v])
    | some '@' => do
        rbump
        let v ← readForm
        pure (.lst [.sym "clojure.core/deref", v])
    | some '^' => do
        rbump
        let _ ← readForm
        readForm
    | some '#' => do
        rbump
        let d ← rpeek
        match d with
        | some '{' => do
            rbump
            pure (.setv (← readSequence '}'))
        | some '"' => do
            rbump
            let v ← readStringLit []
            match v with
            | .str s => pure (.jobj "java.util.regex.Pattern" [("pattern", .str s)])
            | _ => rthrow "bad regex"
        | some '\'' => do
            rbump
            let v ← readForm
            pure (.lst [.sym "var", v])
        | some ':' => do
            rbump
            let nsName ← readToken []
            let keyNs := if nsName.isEmpty then "user" else nsName
            let qualifyKey (k : Value) : Value :=
              match k with
              | .kw s =>
                  if s.startsWith "_" then .kw (s.drop 1).toString
                  else if s.contains '/' then .kw s
                  else .kw (keyNs ++ "/" ++ s)
              | .sym s =>
                  if s.startsWith "_" then .sym (s.drop 1).toString
                  else if s.contains '/' then .sym s
                  else .sym (keyNs ++ "/" ++ s)
              | _ => k
            let d2 ← rpeek
            match d2 with
            | some '{' => do
                rbump
                let xs ← readSequence '}'
                if xs.length % 2 != 0 then rthrow "namespaced map with odd number of forms"
                else
                  let rec pairNs (xs : List Value) : List (Value × Value) :=
                    match xs with
                    | k :: v :: rest => (qualifyKey k, v) :: pairNs rest
                    | _ => []
                  pure (.mapv (pairNs xs))
            | _ => rthrow "namespaced map without a map"
        | some '_' => do
            rbump
            let _ ← readForm
            readForm
        | some '!' => do
            skipLine
            readForm
        | _ => rthrow "unsupported dispatch macro"
    | some _ => do
        let tok ← readToken []
        parseAtom tok


end

def readString (s : String) : Except Err Value := do
  let (v, _) ← readForm.run { chars := s.toList, pos := 0 }
  pure v

partial def commentReaderMacro : RM Unit := do
  let c ← rpeek
  match c with
  | none => pure ()
  | some ch =>
      if ch == '\n' || ch == '\r' then do
        rbump
        pure ()
      else do
        rbump
        commentReaderMacro

def digitVal? (ch : Char) (base : Nat) : Option Nat :=
  let d := ch.toNat
  if d >= 48 && d <= 57 then
    let v := d - 48
    if v < base then some v else none
  else if d >= 97 && d <= 122 then
    let v := d - 97 + 10
    if v < base then some v else none
  else if d >= 65 && d <= 90 then
    let v := d - 65 + 10
    if v < base then some v else none
  else none

def isMacroChar (ch : Char) : Bool :=
  match ch with
  | '"' | ';' | '\'' | '@' | '^' | '`' | '~' | '(' | ')' | '[' | ']'
  | '{' | '}' | '\\' | '%' | '#' => true
  | _ => false

def runread : RM Unit := do
  let s ← get
  if s.pos > 0 then set { s with pos := s.pos - 1 }

partial def readUnicodeChar (uc : Nat) (base : Nat) (length : Nat) (exact : Bool) (i : Nat) : RM Nat := do
  if i >= length then pure uc
  else
    let c ← rpeek
    match c with
    | none => do
        if exact then rthrow "Invalid character length" else pure uc
    | some ch =>
        if ch.isWhitespace || isMacroChar ch then do
          if exact then rthrow "Invalid character length"
          else pure uc
        else
          match digitVal? ch base with
          | none => rthrow "Invalid digit"
          | some d => do
              rbump
              readUnicodeChar (uc * base + d) base length exact (i + 1)

partial def stringReaderMacro (acc : List Char) : RM Value := do
  let c ← rpeek
  match c with
  | none => rthrow "EOF while reading string"
  | some '"' => do
      rbump
      pure (.str (String.ofList acc.reverse))
  | some '\\' => do
      rbump
      let e ← rpeek
      match e with
      | none => rthrow "EOF while reading string"
      | some 'u' => do
          rbump
          let d ← rpeek
          match d with
          | none => rthrow "Invalid unicode escape"
          | some dc =>
              match digitVal? dc 16 with
              | none => rthrow "Invalid unicode escape"
              | some n => do
                  rbump
                  let uc ← readUnicodeChar n 16 4 true 1
                  stringReaderMacro (Char.ofNat uc :: acc)
      | some ch => do
          rbump
          match ch with
          | 'n' => stringReaderMacro ('\n' :: acc)
          | 't' => stringReaderMacro ('\t' :: acc)
          | 'r' => stringReaderMacro ('\r' :: acc)
          | '"' => stringReaderMacro ('"' :: acc)
          | '\\' => stringReaderMacro ('\\' :: acc)
          | 'b' => stringReaderMacro (Char.ofNat 8 :: acc)
          | 'f' => stringReaderMacro (Char.ofNat 12 :: acc)
          | _ =>
              match digitVal? ch 8 with
              | none => rthrow s!"Unsupported escape character: \\{ch}"
              | some n => do
                  let uc ← readUnicodeChar n 8 3 false 1
                  if uc > 255 then rthrow "Octal escape sequence must be in range [0, 377]."
                  else stringReaderMacro (Char.ofNat uc :: acc)
  | some ch => do
      rbump
      stringReaderMacro (ch :: acc)

partial def readFormsAux (acc : List Value) : RM (List Value) := do
  skipWs
  let c ← rpeek
  match c with
  | none => pure acc.reverse
  | some _ => do
      let v ← readForm
      readFormsAux (v :: acc)

def readForms (s : String) : Except Err (List Value) := do
  let (vs, _) ← (readFormsAux []).run { chars := s.toList, pos := 0 }
  pure vs

def readFormOrNil : RM Value := do
  skipWs
  let c ← rpeek
  match c with
  | none => pure .nil
  | some _ => readForm

def metaReaderMacro : RM Value := do
  let m ← readForm
  let ok := match m with
    | .sym _ | .str _ | .kw _ | .vec _ | .mapv _ => true
    | _ => false
  if !ok then rthrow "Metadata must be Symbol,Keyword,String,Vector or Map"
  readForm

def runOn (s : String) (m : RM Value) : Except Err Value := do
  let (v, _) ← m.run { chars := s.toList, pos := 0 }
  pure v

def readerText? (r : Value) : Option String :=
  match jget? r "text" with
  | some (.str s) => some s
  | _ => none

def readerReadOne (r : Value) : Run Value :=
  match readerText? r with
  | some s => readString s
  | none => .error (.type "reader object without text")

def readerReadDelimited (r : Value) (close : Value) : Run Value :=
  match readerText? r, close with
  | some s, .long c =>
      match (readSequence (Char.ofNat c.toNat)).run { chars := s.toList, pos := 0 } with
      | .ok (xs, _) => pure (.lst xs)
      | .error e => .error e
  | _, _ => .error (.type "reader readDelimitedList")

def listV (xs : List Value) : Run Value := pure (.lst xs)

def vecFrom (v : Value) : Run Value := do
  let xs ← seqList v
  pure (.vec xs)

def listFromValue (v : Value) : Run Value := do
  let xs ← seqList v
  pure (.lst xs)

def listEmpty? (v : Value) : Run Bool := do
  let xs ← seqList v
  pure xs.isEmpty

def listEmptyV (v : Value) : Run Value := do
  let b ← listEmpty? v
  pure (.bool b)

def toArrayV (v : Value) : Run Value := do
  let xs ← seqList v
  pure (.jarray xs)

def mapFromArray (v : Value) : Run Value :=
  match v with
  | .jarray xs =>
      if xs.length % 2 != 0 then .error (.external "map literal must contain an even number of forms")
      else
        let rec pair (xs : List Value) : List (Value × Value) :=
          match xs with
          | k :: v :: rest => (k, v) :: pair rest
          | _ => []
        pure (.mapv (pair xs))
  | _ => .error (.type "map from non-array")

def setFromList (v : Value) : Run Value := do
  let xs ← seqList v
  let out := xs.foldl (fun acc x => if acc.any (fun y => equiv x y) then acc else acc ++ [x]) []
  pure (.setv out)

end Clj
