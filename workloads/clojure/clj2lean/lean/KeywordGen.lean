import Clj
import UtilGen
import SymbolGen

set_option linter.unusedVariables false

namespace KeywordGen

open Clj

def Keyword__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Keyword/<init>" args.length)
  else
    let sym := args.getD 0 Value.nil
    do
      let _ ← (pure this)
      do
        let this ← (do
          let v ← (pure sym)
          Clj.jset this "sym" v)
        do
          let this ← (do
            let v ← (do
              let a0 ← (do
                let r ← (pure sym)
                call r "hasheq" [])
              let a1 ← (pure (Value.long (-1640531527)))
              Clj.intAdd a0 a1)
            Clj.jset this "hasheq" v)
          pure this

def Keyword_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Keyword" [("sym", Value.nil), ("hasheq", Value.long 0), ("_str", Value.nil)]
  let this ← Keyword__init_ call this args
  pure this

def Keyword_hashCode (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Keyword/hashCode" args.length)
  else
    do
      let a0 ← (do
        let r ← (Clj.jfield this "sym")
        call r "hashCode" [])
      let a1 ← (pure (Value.long (-1640531527)))
      Clj.intAdd a0 a1

def Keyword_hasheq (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Keyword/hasheq" args.length)
  else
    Clj.jfield this "hasheq"

def Keyword_toString (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Keyword/toString" args.length)
  else
    do
      let c ← (do
        let a0 ← (Clj.jfield this "_str")
        let a1 ← (pure Value.nil)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let b ← Clj.asBool c
      if b then
        do
          let this ← (do
            let v ← (do
              let a0 ← (pure (Value.str ":"))
              let a1 ← (Clj.jfield this "sym")
              let x := a0
              let y := a1
              let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
              let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
              Clj.strConcat xs ys)
            Clj.jset this "_str" v)
          Clj.jfield this "_str"
      else
        Clj.jfield this "_str"

def Keyword_getNamespace (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Keyword/getNamespace" args.length)
  else
    do
      let r ← (Clj.jfield this "sym")
      call r "getNamespace" []

def Keyword_getName (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Keyword/getName" args.length)
  else
    do
      let r ← (Clj.jfield this "sym")
      call r "getName" []

def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : Run Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
      let call := javaCall n
      match recv with
      | .jobj "clojure.lang.Symbol" _ => SymbolGen.javaCall fuel recv name args
      | .jobj cls _ =>
          match cls, name with
          | "clojure.lang.Keyword", "hashCode" => Keyword_hashCode call recv args
          | "clojure.lang.Keyword", "hasheq" => Keyword_hasheq call recv args
          | "clojure.lang.Keyword", "toString" => Keyword_toString call recv args
          | "clojure.lang.Keyword", "getNamespace" => Keyword_getNamespace call recv args
          | "clojure.lang.Keyword", "getName" => Keyword_getName call recv args
          | _, "equals" =>
              match args with
              | [x] => pure (Value.bool (equiv recv x))
              | _ => .error (.arity "Object.equals" args.length)
          | _, "hashCode" => pure (Value.long 0)
          | _, _ => .error (.external s!"unmodeled Java method {cls}/{name}")
      | .str s =>
          match name, args with
          | "equals", [x] => pure (Value.bool (equiv (Value.str s) x))
          | "hashCode", [] => pure (Value.long (stringHash s))
          | "length", [] => pure (Value.long s.length)
          | "toString", [] => pure (Value.str s)
          | "indexOf", [Value.str sub] => pure (Value.long (stringIndexOf s sub))
          | "indexOf", [Value.long c] => pure (Value.long (stringIndexOf s (String.ofList [Char.ofNat c.toNat])))
          | "substring", [Value.long a] => pure (Value.str (strSubstring s (some a) none))
          | "substring", [Value.long a, Value.long b] => pure (Value.str (strSubstring s (some a) (some b)))
          | _, _ => .error (.external s!"unmodeled Java String method {name}")
      | .long n =>
          match name, args with
          | "equals", [x] => pure (Value.bool (identicalV (Value.long n) x))
          | "hashCode", [] => pure (Value.long (longHash n))
          | "intValue", [] => pure (Value.long n)
          | "longValue", [] => pure (Value.long n)
          | "toString", [] => pure (Value.str (toString n))
          | _, _ => .error (.external s!"unmodeled Java Long method {name}")
      | .bool b =>
          match name, args with
          | "equals", [x] => pure (Value.bool (identicalV (Value.bool b) x))
          | "hashCode", [] => pure (Value.long (if b then 1231 else 1237))
          | "booleanValue", [] => pure (Value.bool b)
          | _, _ => .error (.external s!"unmodeled Java Boolean method {name}")
      | .nil => .error (.type "Java method call on null")
      | _ => .error (.type "Java call on an unsupported value")

end KeywordGen
