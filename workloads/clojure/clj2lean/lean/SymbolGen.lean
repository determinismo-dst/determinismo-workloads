import Clj
import UtilGen

set_option linter.unusedVariables false

namespace SymbolGen

open Clj

def Symbol__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Symbol/<init>" args.length)
  else
    let ns_interned := args.getD 0 Value.nil
    let name_interned := args.getD 1 Value.nil
    do
      let _ ← (pure this)
      do
        let this ← (do
          let v ← (pure name_interned)
          Clj.jset this "name" v)
        do
          let this ← (do
            let v ← (pure ns_interned)
            Clj.jset this "ns" v)
          do
            let this ← (do
              let v ← (pure Value.nil)
              Clj.jset this "_meta" v)
            pure this

def Symbol_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.nil), ("_hasheq", Value.long 0), ("_meta", Value.nil), ("_str", Value.nil)]
  let this ← Symbol__init_ call this args
  pure this

def Symbol_toString (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Symbol/toString" args.length)
  else
    do
      let c ← (do
        let a0 ← (Clj.jfield this "_str")
        let a1 ← (pure Value.nil)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let b ← Clj.asBool c
      if b then
        do
          let c ← (do
            let a0 ← (Clj.jfield this "ns")
            let a1 ← (pure Value.nil)
            pure (Value.bool ((!Clj.identicalV a0 a1))))
          let b ← Clj.asBool c
          if b then
            do
              let this ← (do
                let v ← (do
                  let a0 ← (do
                    let a0 ← (Clj.jfield this "ns")
                    let a1 ← (pure (Value.str "/"))
                    let x := a0
                    let y := a1
                    let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                    let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                    Clj.strConcat xs ys)
                  let a1 ← (Clj.jfield this "name")
                  let x := a0
                  let y := a1
                  let xs ← (match x with | Value.str _ => pure x | .jobj _ _ => call x "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure x)
                  let ys ← (match y with | Value.str _ => pure y | .jobj _ _ => call y "toString" [] | Value.long n => pure (Value.str (toString n)) | Value.bool bb => pure (Value.str (if bb then "true" else "false")) | Value.nil => pure (Value.str "null") | _ => pure y)
                  Clj.strConcat xs ys)
                Clj.jset this "_str" v)
              Clj.jfield this "_str"
          else
            do
              let this ← (do
                let v ← (Clj.jfield this "name")
                Clj.jset this "_str" v)
              Clj.jfield this "_str"
      else
        Clj.jfield this "_str"

def Symbol_getNamespace (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Symbol/getNamespace" args.length)
  else
    Clj.jfield this "ns"

def Symbol_getName (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Symbol/getName" args.length)
  else
    Clj.jfield this "name"

def Symbol_intern_2 (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Symbol/intern" args.length)
  else
    let ns := args.getD 0 Value.nil
    let name := args.getD 1 Value.nil
    do
      let a0 ← (pure ns)
      let a1 ← (pure name)
      Symbol_new call [a0, a1]

def Symbol_intern_1 (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Symbol/intern" args.length)
  else
    let nsname := args.getD 0 Value.nil
    do
      let i ← (do
        let r ← (pure nsname)
        let a0 ← (pure (Value.long 47))
        call r "indexOf" [a0])
      do
        let c ← ((do
          let x ← (do
          let a0 ← (pure i)
          let a1 ← (pure (Value.long (-1)))
          pure (Value.bool (Clj.identicalV a0 a1)))
          let p ← Clj.asBool x
          if p then
            pure (Value.bool true)
          else
            (do
              let y ← (do
          let r ← (pure nsname)
          let a0 ← (pure (Value.str "/"))
          call r "equals" [a0])
              let q ← Clj.asBool y
              pure (Value.bool q))))
        let b ← Clj.asBool c
        if b then
          do
            let a0 ← (pure Value.nil)
            let a1 ← (pure nsname)
            Symbol_new call [a0, a1]
        else
          do
            let a0 ← (do
              let r ← (pure nsname)
              let a0 ← (pure (Value.long 0))
              let a1 ← (pure i)
              call r "substring" [a0, a1])
            let a1 ← (do
              let r ← (pure nsname)
              let a0 ← (do
                let a0 ← (pure i)
                let a1 ← (pure (Value.long 1))
                Clj.intAdd a0 a1)
              call r "substring" [a0])
            Symbol_new call [a0, a1]

def Symbol_equals (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Symbol/equals" args.length)
  else
    let o := args.getD 0 Value.nil
    do
      let c ← (do
        let a0 ← (pure this)
        let a1 ← (pure o)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let b ← Clj.asBool c
      if b then
        pure (Value.bool true)
      else
        do
          let c ← (do
            let x ← (do
              let x ← (pure o)
              let b ← Clj.isInstance x "clojure.lang.Symbol"
              pure (Value.bool b))
            let b ← Clj.asBool x
            pure (Value.bool (!b)))
          let b ← Clj.asBool c
          if b then
            pure (Value.bool false)
          else
            do
              let symbol ← (pure o)
              (do
                let x ← (do
                let a0 ← (Clj.jfield this "ns")
                let a1 ← (do
                  let o ← (pure symbol)
                  Clj.jfield o "ns")
                UtilGen.Util_equals call [a0, a1])
                let p ← Clj.asBool x
                if p then
                  (do
                    let y ← (do
                let r ← (Clj.jfield this "name")
                let a0 ← (do
                  let o ← (pure symbol)
                  Clj.jfield o "name")
                call r "equals" [a0])
                    let q ← Clj.asBool y
                    pure (Value.bool q))
                else pure (Value.bool false))

def Symbol_hashCode (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Symbol/hashCode" args.length)
  else
    do
      let a0 ← (do
        let r ← (Clj.jfield this "name")
        call r "hashCode" [])
      let a1 ← (do
        let a0 ← (Clj.jfield this "ns")
        UtilGen.Util_hash call [a0])
      UtilGen.Util_hashCombine call [a0, a1]

def Symbol_hasheq (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Symbol/hasheq" args.length)
  else
    do
      let c ← (do
        let a0 ← (Clj.jfield this "_hasheq")
        let a1 ← (pure (Value.long 0))
        pure (Value.bool (Clj.identicalV a0 a1)))
      let b ← Clj.asBool c
      if b then
        do
          let this ← (do
            let v ← (do
              let a0 ← (do
                let a0 ← (Clj.jfield this "name")
                Clj.murmurHashUnencodedCharsV a0)
              let a1 ← (do
                let a0 ← (Clj.jfield this "ns")
                UtilGen.Util_hash call [a0])
              UtilGen.Util_hashCombine call [a0, a1])
            Clj.jset this "_hasheq" v)
          Clj.jfield this "_hasheq"
      else
        Clj.jfield this "_hasheq"

def Symbol_meta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Symbol/meta" args.length)
  else
    Clj.jfield this "_meta"

def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : Run Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
      let call := javaCall n
      match recv with
      | .jobj cls _ =>
          match cls, name with
          | "clojure.lang.Symbol", "toString" => Symbol_toString call recv args
          | "clojure.lang.Symbol", "getNamespace" => Symbol_getNamespace call recv args
          | "clojure.lang.Symbol", "getName" => Symbol_getName call recv args
          | "clojure.lang.Symbol", "equals" => Symbol_equals call recv args
          | "clojure.lang.Symbol", "hashCode" => Symbol_hashCode call recv args
          | "clojure.lang.Symbol", "hasheq" => Symbol_hasheq call recv args
          | "clojure.lang.Symbol", "meta" => Symbol_meta call recv args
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

end SymbolGen
