import Clj

set_option linter.unusedVariables false

namespace MapGen

open Clj

def PersistentArrayMap_EMPTY : Value := Value.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray []), ("_meta", Value.nil)]

def PersistentArrayMap__init__1 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentArrayMap/<init>" args.length)
  else
    let init := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure init)
          Clj.jset this "array" v)
        do
          let this ← (do
            let v ← (pure Value.nil)
            Clj.jset this "_meta" v)
          pure this

def PersistentArrayMap__init__2 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.PersistentArrayMap/<init>" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    let init := args.getD 1 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure meta_)
          Clj.jset this "_meta" v)
        do
          let this ← (do
            let v ← (pure init)
            Clj.jset this "array" v)
          pure this

def PersistentArrayMap_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.PersistentArrayMap" [("array", Value.jarray []), ("_meta", Value.nil)]
  match args.length with
  | 1 => PersistentArrayMap__init__1 call this args
  | 2 => PersistentArrayMap__init__2 call this args
  | _ => pure this

def PersistentArrayMap_withMeta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentArrayMap/withMeta" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let c ← (do
        let a0 ← (do
          let r ← (pure this)
          call r "meta" [])
        let a1 ← (pure meta_)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let b ← Clj.asBool c
      if b then
        pure this
      else
        do
          let a0 ← (pure meta_)
          let a1 ← (Clj.jfield this "array")
          PersistentArrayMap_new call [a0, a1]

def PersistentArrayMap_count (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentArrayMap/count" args.length)
  else
    do
      let a0 ← (do
        let o ← (Clj.jfield this "array")
        Clj.jarrayLength o)
      let a1 ← (pure (Value.long 2))
      Clj.intDiv a0 a1

def PersistentArrayMap_containsKey (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentArrayMap/containsKey" args.length)
  else
    let key := args.getD 0 Value.nil
    do
      let a0 ← (do
        let r ← (pure this)
        let a0 ← (pure key)
        call r "indexOf" [a0])
      let a1 ← (pure (Value.long 0))
      Clj.gte a0 a1

def PersistentArrayMap_assoc (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.PersistentArrayMap/assoc" args.length)
  else
    let key := args.getD 0 Value.nil
    let val := args.getD 1 Value.nil
    do
      let i ← (do
        let r ← (pure this)
        let a0 ← (pure key)
        call r "indexOf" [a0])
      do
        let mut newArray := Value.jarray []
        do
          let c ← (do
            let a0 ← (pure i)
            let a1 ← (pure (Value.long 0))
            Clj.gte a0 a1)
          let b ← Clj.asBool c
          if b then
            do
              let c ← (do
                let a0 ← (do
                  let a ← (Clj.jfield this "array")
                  let i ← (do
                    let a0 ← (pure i)
                    let a1 ← (pure (Value.long 1))
                    Clj.intAdd a0 a1)
                  Clj.jarrayGet a i)
                let a1 ← (pure val)
                pure (Value.bool (Clj.identicalV a0 a1)))
              let b ← Clj.asBool c
              if b then
                pure this
              else
                do
                  newArray := (← (do
                    let r ← (Clj.jfield this "array")
                    Clj.jarrayClone r))
                  do
                    newArray := (← (do
                      let a ← (pure newArray)
                      let i ← (do
                        let a0 ← (pure i)
                        let a1 ← (pure (Value.long 1))
                        Clj.intAdd a0 a1)
                      let v ← (pure val)
                      Clj.jarraySet a i v))
                    do
                      let r ← (pure this)
                      let a0 ← (pure newArray)
                      call r "create" [a0]
          else
            do
              let isKW ← (do
                let x ← (pure key)
                let b ← Clj.isInstance x "clojure.lang.Keyword"
                pure (Value.bool b))
              do
                let c ← ((do
                  let x ← ((do
                  let x ← (pure isKW)
                  let p ← Clj.asBool x
                  if p then
                    (do
                      let y ← (do
                  let a0 ← (do
                    let o ← (Clj.jfield this "array")
                    Clj.jarrayLength o)
                  let a1 ← (pure (Value.long 128))
                  Clj.gte a0 a1)
                      let q ← Clj.asBool y
                      pure (Value.bool q))
                  else pure (Value.bool false)))
                  let p ← Clj.asBool x
                  if p then
                    pure (Value.bool true)
                  else
                    (do
                      let y ← ((do
                  let x ← (do
                  let x ← (pure isKW)
                  let b ← Clj.asBool x
                  pure (Value.bool (!b)))
                  let p ← Clj.asBool x
                  if p then
                    (do
                      let y ← (do
                  let a0 ← (do
                    let o ← (Clj.jfield this "array")
                    Clj.jarrayLength o)
                  let a1 ← (pure (Value.long 16))
                  Clj.gte a0 a1)
                      let q ← Clj.asBool y
                      pure (Value.bool q))
                  else pure (Value.bool false)))
                      let q ← Clj.asBool y
                      pure (Value.bool q))))
                let b ← Clj.asBool c
                if b then
                  do
                    let r ← (do
                      let r ← (pure this)
                      let a0 ← (Clj.jfield this "array")
                      call r "createHT" [a0])
                    let a0 ← (pure key)
                    let a1 ← (pure val)
                    call r "assoc" [a0, a1]
                else
                  do
                    newArray := (← (do
                      let n ← (do
                        let a0 ← (do
                          let o ← (Clj.jfield this "array")
                          Clj.jarrayLength o)
                        let a1 ← (pure (Value.long 2))
                        Clj.intAdd a0 a1)
                      let i ← Clj.asLong n
                      pure (Clj.jarrayNew i.toNat)))
                    do
                      let c ← (do
                        let a0 ← (do
                          let o ← (Clj.jfield this "array")
                          Clj.jarrayLength o)
                        let a1 ← (pure (Value.long 0))
                        Clj.gt a0 a1)
                      let b ← Clj.asBool c
                      if b then
                        do
                          do
                            let a0 ← (Clj.jfield this "array")
                            let a1 ← (pure (Value.long 0))
                            let a2 ← (pure newArray)
                            let a3 ← (pure (Value.long 0))
                            let a4 ← (do
                              let o ← (Clj.jfield this "array")
                              Clj.jarrayLength o)
                            let sp ← Clj.asLong a1
                            let dp ← Clj.asLong a3
                            let ln ← Clj.asLong a4
                            newArray := (← (Clj.arraycopy a0 sp a2 dp ln))
                          do
                            newArray := (← (do
                              let a ← (pure newArray)
                              let i ← (do
                                let a0 ← (do
                                  let o ← (pure newArray)
                                  Clj.jarrayLength o)
                                let a1 ← (pure (Value.long 2))
                                Clj.intSub a0 a1)
                              let v ← (pure key)
                              Clj.jarraySet a i v))
                            do
                              newArray := (← (do
                                let a ← (pure newArray)
                                let i ← (do
                                  let a0 ← (do
                                    let o ← (pure newArray)
                                    Clj.jarrayLength o)
                                  let a1 ← (pure (Value.long 1))
                                  Clj.intSub a0 a1)
                                let v ← (pure val)
                                Clj.jarraySet a i v))
                              do
                                let r ← (pure this)
                                let a0 ← (pure newArray)
                                call r "create" [a0]
                      else
                        do
                          newArray := (← (do
                            let a ← (pure newArray)
                            let i ← (do
                              let a0 ← (do
                                let o ← (pure newArray)
                                Clj.jarrayLength o)
                              let a1 ← (pure (Value.long 2))
                              Clj.intSub a0 a1)
                            let v ← (pure key)
                            Clj.jarraySet a i v))
                          do
                            newArray := (← (do
                              let a ← (pure newArray)
                              let i ← (do
                                let a0 ← (do
                                  let o ← (pure newArray)
                                  Clj.jarrayLength o)
                                let a1 ← (pure (Value.long 1))
                                Clj.intSub a0 a1)
                              let v ← (pure val)
                              Clj.jarraySet a i v))
                            do
                              let r ← (pure this)
                              let a0 ← (pure newArray)
                              call r "create" [a0]

def PersistentArrayMap_valAt_2 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.PersistentArrayMap/valAt" args.length)
  else
    let key := args.getD 0 Value.nil
    let notFound := args.getD 1 Value.nil
    do
      let i ← (do
        let r ← (pure this)
        let a0 ← (pure key)
        call r "indexOf" [a0])
      do
        let c ← (do
          let a0 ← (pure i)
          let a1 ← (pure (Value.long 0))
          Clj.gte a0 a1)
        let b ← Clj.asBool c
        if b then
          do
            let a ← (Clj.jfield this "array")
            let i ← (do
              let a0 ← (pure i)
              let a1 ← (pure (Value.long 1))
              Clj.intAdd a0 a1)
            Clj.jarrayGet a i
        else
          pure notFound

def PersistentArrayMap_valAt_1 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentArrayMap/valAt" args.length)
  else
    let key := args.getD 0 Value.nil
    do
      let r ← (pure this)
      let a0 ← (pure key)
      let a1 ← (pure Value.nil)
      call r "valAt" [a0, a1]

def PersistentArrayMap_meta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentArrayMap/meta" args.length)
  else
    Clj.jfield this "_meta"

def staticField (key : String) : Option Value :=
  match key with
  | "clojure.lang.PersistentArrayMap/EMPTY" => some PersistentArrayMap_EMPTY
  | "clojure.lang.PersistentArrayMap/serialVersionUID" => some (Value.long (-2074065891090893601))
  | "clojure.lang.PersistentArrayMap/HASHTABLE_THRESHOLD" => some (Value.long 16)
  | "clojure.lang.PersistentArrayMap/KW_HASHTABLE_THRESHOLD" => some (Value.long 128)
  | _ => none

def superOf : String → Option String
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
  | "clojure.lang.PersistentArrayMap", "withMeta" => some (PersistentArrayMap_withMeta call recv args)
  | "clojure.lang.PersistentArrayMap", "count" => some (PersistentArrayMap_count call recv args)
  | "clojure.lang.PersistentArrayMap", "containsKey" => some (PersistentArrayMap_containsKey call recv args)
  | "clojure.lang.PersistentArrayMap", "assoc" => some (PersistentArrayMap_assoc call recv args)
  | "clojure.lang.PersistentArrayMap", "valAt" =>
      match args.length with
      | 2 => some (PersistentArrayMap_valAt_2 call recv args)
      | 1 => some (PersistentArrayMap_valAt_1 call recv args)
      | _ => none
  | "clojure.lang.PersistentArrayMap", "meta" => some (PersistentArrayMap_meta call recv args)
  | "clojure.lang.PersistentArrayMap", "indexOf" =>
      match args with
      | [k] => some (Clj.pamIndexOf recv k)
      | _ => none
  | "clojure.lang.PersistentArrayMap", "create" => some (PersistentArrayMap_new call args)
  | _, _ =>
      match superOf cls with
      | some s => javaCallAt call s recv name args
      | none => none

def javaCall (fuel : Nat) (recv : Value) (name : String) (args : List Value) : Run Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
      let call := javaCall n
      match recv with
      | .jobj cls _ =>
          match javaCallAt call cls recv name args with
          | some r => r
          | none => .error (.external s!"unmodeled Java method {cls}/{name}")
      | _ => .error (.type "Java call on a non-object")

end MapGen
