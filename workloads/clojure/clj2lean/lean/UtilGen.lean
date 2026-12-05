import Clj

set_option linter.unusedVariables false

namespace UtilGen

open Clj

def Util_equals (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Util/equals" args.length)
  else
    let k1 := args.getD 0 Value.nil
    let k2 := args.getD 1 Value.nil
    do
      let c ← (do
        let a0 ← (pure k1)
        let a1 ← (pure k2)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let b ← Clj.asBool c
      if b then
        pure (Value.bool true)
      else
        (do
          let x ← (do
          let a0 ← (pure k1)
          let a1 ← (pure Value.nil)
          pure (Value.bool ((!Clj.identicalV a0 a1))))
          let p ← Clj.asBool x
          if p then
            (do
              let y ← (do
          let r ← (pure k1)
          let a0 ← (pure k2)
          call r "equals" [a0])
              let q ← Clj.asBool y
              pure (Value.bool q))
          else pure (Value.bool false))

def Util_identical (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Util/identical" args.length)
  else
    let k1 := args.getD 0 Value.nil
    let k2 := args.getD 1 Value.nil
    do
      let a0 ← (pure k1)
      let a1 ← (pure k2)
      pure (Value.bool (Clj.identicalV a0 a1))

def Util_hash (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Util/hash" args.length)
  else
    let o := args.getD 0 Value.nil
    do
      let c ← (do
        let a0 ← (pure o)
        let a1 ← (pure Value.nil)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let b ← Clj.asBool c
      if b then
        pure (Value.long 0)
      else
        do
          let r ← (pure o)
          call r "hashCode" []

def Util_hashCombine (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Util/hashCombine" args.length)
  else
    let seed := args.getD 0 Value.nil
    let hash := args.getD 1 Value.nil
    do
      do
        let v ← (do
          let a0 ← (do
            let a0 ← (do
              let a0 ← (pure hash)
              let a1 ← (pure (Value.long (-1640531527)))
              Clj.intAdd a0 a1)
            let a1 ← (do
              let a0 ← (pure seed)
              let a1 ← (pure (Value.long 6))
              Clj.intShl a0 a1)
            Clj.intAdd a0 a1)
          let a1 ← (do
            let a0 ← (pure seed)
            let a1 ← (pure (Value.long 2))
            Clj.intShr a0 a1)
          Clj.intAdd a0 a1)
        let seed ← (Clj.intXor seed v)
      pure seed

def Util_isInteger (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Util/isInteger" args.length)
  else
    let x := args.getD 0 Value.nil
    (do
      let x ← ((do
      let x ← ((do
      let x ← (do
      let x ← (pure x)
      let b ← Clj.isInstance x "java.lang.Long"
      pure (Value.bool b))
      let p ← Clj.asBool x
      if p then
        pure (Value.bool true)
      else
        (do
          let y ← (do
      let x ← (pure x)
      let b ← Clj.isInstance x "java.lang.Integer"
      pure (Value.bool b))
          let q ← Clj.asBool y
          pure (Value.bool q))))
      let p ← Clj.asBool x
      if p then
        pure (Value.bool true)
      else
        (do
          let y ← (do
      let x ← (pure x)
      let b ← Clj.isInstance x "clojure.lang.BigInt"
      pure (Value.bool b))
          let q ← Clj.asBool y
          pure (Value.bool q))))
      let p ← Clj.asBool x
      if p then
        pure (Value.bool true)
      else
        (do
          let y ← (do
      let x ← (pure x)
      let b ← Clj.isInstance x "java.math.BigInteger"
      pure (Value.bool b))
          let q ← Clj.asBool y
          pure (Value.bool q)))

def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : Run Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
      let call := javaCall n
      match recv with
      | .jobj cls _ =>
          match cls, name with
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

end UtilGen
