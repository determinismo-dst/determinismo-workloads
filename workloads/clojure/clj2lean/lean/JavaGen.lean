import Clj

set_option linter.unusedVariables false

namespace JavaGen

open Clj

def MapEntry__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.MapEntry/<init>" args.length)
  else
    let key := args.getD 0 Value.nil
    let val := args.getD 1 Value.nil
    do
      let _ ← (pure this)
      do
        let this ← (do
          let v ← (pure key)
          Clj.jset this "_key" v)
        do
          let this ← (do
            let v ← (pure val)
            Clj.jset this "_val" v)
          pure this

def MapEntry_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.MapEntry" [("_key", Value.nil), ("_val", Value.nil)]
  let this ← MapEntry__init_ call this args
  pure this

def MapEntry_create (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.MapEntry/create" args.length)
  else
    let key := args.getD 0 Value.nil
    let val := args.getD 1 Value.nil
    do
      let a0 ← (pure key)
      let a1 ← (pure val)
      MapEntry_new call [a0, a1]

def MapEntry_key (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.MapEntry/key" args.length)
  else
    Clj.jfield this "_key"

def MapEntry_val (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.MapEntry/val" args.length)
  else
    Clj.jfield this "_val"

def MapEntry_getKey (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.MapEntry/getKey" args.length)
  else
    do
      let r ← (pure this)
      call r "key" []

def MapEntry_getValue (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.MapEntry/getValue" args.length)
  else
    do
      let r ← (pure this)
      call r "val" []

def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : Run Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
      let call := javaCall n
      match recv with
      | .jobj cls _ =>
          match cls, name with
          | "clojure.lang.MapEntry", "key" => MapEntry_key call recv args
          | "clojure.lang.MapEntry", "val" => MapEntry_val call recv args
          | "clojure.lang.MapEntry", "getKey" => MapEntry_getKey call recv args
          | "clojure.lang.MapEntry", "getValue" => MapEntry_getValue call recv args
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

end JavaGen
