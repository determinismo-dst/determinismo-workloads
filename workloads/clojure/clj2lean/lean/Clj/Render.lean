import Clj.Rt

/-! Rendering values the way `pr-str` does for the first slice's observable values. Strings are
escaped; vectors, lists, sets and maps use Clojure's delimiters. Maps are printed in their stored
order, which is not Clojure's hash order; the differential cases avoid maps until the runtime's
map ordering is modeled. -/
namespace Clj

def escapeString (s : String) : String :=
  s.toList.foldl (fun acc c =>
    acc ++ (match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\t' => "\\t"
      | '\r' => "\\r"
      | _ => c.toString)) ""

def charText (n : Int) : String :=
  match n with
  | 10 => "\\newline"
  | 32 => "\\space"
  | 9 => "\\tab"
  | 13 => "\\return"
  | 8 => "\\backspace"
  | 12 => "\\formfeed"
  | _ =>
      let c := Char.ofNat n.toNat
      if 33 <= n && n <= 126 then "\\" ++ c.toString
      else "\\u" ++ String.ofList (Nat.toDigits 16 n.toNat)

def renderDouble (f : Float) : String :=
  let s := toString f
  if !s.toList.any (fun c => c == '.') then s
  else
    let stripped := String.ofList ((s.toList.reverse.dropWhile (fun c => c == '0')).reverse)
    if stripped.endsWith "." then stripped ++ "0" else stripped

partial def render : Value → String
  | .nil => "nil"
  | .bool b => if b then "true" else "false"
  | .long n => toString n
  | .double f => renderDouble f
  | .str s => "\"" ++ escapeString s ++ "\""
  | .kw k => ":" ++ k
  | .sym s => s
  | .vec xs => "[" ++ String.intercalate " " (xs.map render) ++ "]"
  | .lst xs => "(" ++ String.intercalate " " (xs.map render) ++ ")"
  | .setv xs => "#{" ++ String.intercalate " " (xs.map render) ++ "}"
  | .mapv xs =>
      "{" ++ String.intercalate ", "
        (xs.map (fun (k, v) => render k ++ " " ++ render v)) ++ "}"
  | .closure id _ => "#<fn " ++ toString id ++ ">"
  | .jobj "clojure.lang.MapEntry" fs =>
      match fs.find? (fun (n, _) => n == "_key"),
            fs.find? (fun (n, _) => n == "_val") with
      | some (_, k), some (_, v) => "[" ++ render k ++ " " ++ render v ++ "]"
      | _, _ => "#<MapEntry>"
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs =>
          "{" ++ String.intercalate ", "
            (xs.map (fun (k, v) => render k ++ " " ++ render v)) ++ "}"
      | none => "#<PersistentArrayMap>"
  | .jobj "clojure.lang.Symbol" fs =>
      let ns := match (fs.find? (fun (n, _) => n == "ns")).map (fun (_, v) => v) with
        | some (Value.str x) => some x
        | _ => none
      let name := match (fs.find? (fun (n, _) => n == "name")).map (fun (_, v) => v) with
        | some (Value.str x) => x
        | _ => "?"
      match ns with | some x => x ++ "/" ++ name | none => name
  | .jobj "java.lang.Character" fs =>
      match (fs.find? (fun (n, _) => n == "value")).map (fun (_, v) => v) with
      | some (Value.long n) => charText n
      | _ => "#<Character>"
  | .jobj "clojure.lang.Ratio" fs =>
      let get (k : String) :=
        match (fs.find? (fun (n, _) => n == k)).map (fun (_, v) => v) with
        | some (Value.long n) => toString n
        | _ => "?"
      get "n" ++ "/" ++ get "d"
  | .jobj "java.lang.Class" fs =>
      match (fs.find? (fun (n, _) => n == "name")).map (fun (_, v) => v) with
      | some (Value.str s) => s
      | _ => "#<Class>"
  | .jobj "java.util.regex.Pattern" fs =>
      match (fs.find? (fun (n, _) => n == "pattern")).map (fun (_, v) => v) with
      | some (Value.str s) => "#\"" ++ escapeString s ++ "\""
      | _ => "#<Pattern>"
  | .jobj cls fs =>
      if isRecordFields fs then
        -- a record: #ns.R{:f v, ...}, its extmap's entries after its fields
        let own := (fs.filter (fun (n, _) => !n.startsWith "__")).map (fun (n, v) => ":" ++ n ++ " " ++ render v)
        let ext := match fs.lookup "__extmap" with
          | some (.mapv xs) => xs.map (fun (k, v) => render k ++ " " ++ render v)
          | _ => []
        "#" ++ cls ++ "{" ++ String.intercalate ", " (own ++ ext) ++ "}"
      else "#<" ++ cls ++ ">"
  | .jarray xs => "#array[" ++ String.intercalate " " (xs.map render) ++ "]"

end Clj
