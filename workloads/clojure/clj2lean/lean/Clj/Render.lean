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

partial def render : Value → String
  | .nil => "nil"
  | .bool b => if b then "true" else "false"
  | .long n => toString n
  | .double f => toString f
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
  | .jobj cls _ => "#<" ++ cls ++ ">"
  | .jarray xs => "#array[" ++ String.intercalate " " (xs.map render) ++ "]"

end Clj
