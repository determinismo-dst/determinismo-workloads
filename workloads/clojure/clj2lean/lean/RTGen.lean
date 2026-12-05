import Clj

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace RTGen

open Clj

def RT_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.RT" []
  match args.length with
  | _ => pure this

mutual
  partial def RT_seq (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 1 then
      .error (.arity "clojure.lang.RT/seq" args.length)
    else
      let coll := args.getD 0 Value.nil
      do
        let condv1 ← (do
          let x ← (pure coll)
          let b ← Clj.isInstance x "clojure.lang.ASeq"
          pure (Value.bool b))
        let condb2 ← Clj.asBool condv1
        if condb2 then
          pure coll
        else
          do
            let condv3 ← (do
              let x ← (pure coll)
              let b ← Clj.isInstance x "clojure.lang.LazySeq"
              pure (Value.bool b))
            let condb4 ← Clj.asBool condv3
            if condb4 then
              do
                let r ← (pure coll)
                Clj.seqV r
            else
              do
                let a0 ← (pure coll)
                RT_seqFrom call [a0]
  partial def RT_seqFrom (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 1 then
      .error (.arity "clojure.lang.RT/seqFrom" args.length)
    else
      let coll := args.getD 0 Value.nil
      do
        let condv5 ← (do
          let x ← (pure coll)
          let b ← Clj.isInstance x "clojure.lang.Seqable"
          pure (Value.bool b))
        let condb6 ← Clj.asBool condv5
        if condb6 then
          do
            let r ← (pure coll)
            Clj.seqV r
        else
          do
            let condv7 ← (do
              let a0 ← (pure coll)
              let a1 ← (pure Value.nil)
              pure (Value.bool (Clj.identicalV a0 a1)))
            let condb8 ← Clj.asBool condv7
            if condb8 then
              pure Value.nil
            else
              do
                let condv9 ← (do
                  let x ← (pure coll)
                  let b ← Clj.isInstance x "java.lang.Iterable"
                  pure (Value.bool b))
                let condb10 ← Clj.asBool condv9
                if condb10 then
                  do
                    let a0 ← (do
                      let r ← (pure coll)
                      call r "iterator" [])
                    Clj.externalV "unmodeled static: clojure.lang.RT/chunkIteratorSeq"
                else
                  do
                    let condv11 ← (pure (Value.bool false))
                    let condb12 ← Clj.asBool condv11
                    if condb12 then
                      do
                        let a0 ← (pure coll)
                        Clj.seqV a0
                    else
                      do
                        let condv13 ← (do
                          let x ← (pure coll)
                          let b ← Clj.isInstance x "java.lang.CharSequence"
                          pure (Value.bool b))
                        let condb14 ← Clj.asBool condv13
                        if condb14 then
                          do
                            let a0 ← (pure coll)
                            Clj.seqV a0
                        else
                          do
                            let condv15 ← (do
                              let x ← (pure coll)
                              let b ← Clj.isInstance x "java.util.Map"
                              pure (Value.bool b))
                            let condb16 ← Clj.asBool condv15
                            if condb16 then
                              do
                                let a0 ← (do
                                  let r ← (pure coll)
                                  call r "entrySet" [])
                                Clj.seqV a0
                            else
                              do
                                let c ← (do
                                  let r ← (pure coll)
                                  pure (Clj.classOfV r))
                                do
                                  let sc ← (do
                                    let r ← (pure c)
                                    call r "getSuperclass" [])
                                  Clj.externalV "Java throw at line None"
  partial def RT_count (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 1 then
      .error (.arity "clojure.lang.RT/count" args.length)
    else
      let mut o := args.getD 0 Value.nil
      do
        let condv17 ← (do
          let x ← (pure o)
          let b ← Clj.isInstance x "clojure.lang.Counted"
          pure (Value.bool b))
        let condb18 ← Clj.asBool condv17
        if condb18 then
          do
            let r ← (pure o)
            Clj.javaCountV r
        else
          do
            let a0 ← (do
              let a0 ← (pure o)
              pure a0)
            RT_countFrom call [a0]
  partial def RT_countFrom (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
    if args.length != 1 then
      .error (.arity "clojure.lang.RT/countFrom" args.length)
    else
      let mut o := args.getD 0 Value.nil
      do
        let condv19 ← (do
          let a0 ← (pure o)
          let a1 ← (pure Value.nil)
          pure (Value.bool (Clj.identicalV a0 a1)))
        let condb20 ← Clj.asBool condv19
        if condb20 then
          pure (Value.long 0)
        else
          do
            let condv21 ← (do
              let x ← (pure o)
              let b ← Clj.isInstance x "clojure.lang.IPersistentCollection"
              pure (Value.bool b))
            let condb22 ← Clj.asBool condv21
            if condb22 then
              do
                let mut s := (← (do
                  let a0 ← (pure o)
                  Clj.seqV a0))
                do
                  o := (← (pure Value.nil))
                  do
                    let i ← (pure (Value.long 0))
                    do
                      do
                        let mut done1 := false
                        while !done1 do
                          do
                            let condv25 ← (do
                              let a0 ← (pure s)
                              let a1 ← (pure Value.nil)
                              pure (Value.bool ((!Clj.identicalV a0 a1))))
                            let condb26 ← Clj.asBool condv25
                            if condb26 then
                              do
                                let condv23 ← (do
                                  let x ← (pure s)
                                  let b ← Clj.isInstance x "clojure.lang.Counted"
                                  pure (Value.bool b))
                                let condb24 ← Clj.asBool condv23
                                if condb24 then
                                  do
                                    let _ ← (Clj.externalV "Java return inside loop")
                                else
                                  do
                                    let _ ← (pure Value.nil)
                                    do
                                      s := (← (do
                                        let r ← (pure s)
                                        Clj.nextV r))
                                      pure ()
                            else
                              done1 := true
                      pure i
            else
              do
                let condv27 ← (do
                  let x ← (pure o)
                  let b ← Clj.isInstance x "java.lang.CharSequence"
                  pure (Value.bool b))
                let condb28 ← Clj.asBool condv27
                if condb28 then
                  do
                    let r ← (pure o)
                    Clj.javaCountV r
                else
                  do
                    let condv29 ← (do
                      let x ← (pure o)
                      let b ← Clj.isInstance x "java.util.Collection"
                      pure (Value.bool b))
                    let condb30 ← Clj.asBool condv29
                    if condb30 then
                      do
                        let r ← (pure o)
                        Clj.javaCountV r
                    else
                      do
                        let condv31 ← (do
                          let x ← (pure o)
                          let b ← Clj.isInstance x "java.util.Map"
                          pure (Value.bool b))
                        let condb32 ← Clj.asBool condv31
                        if condb32 then
                          do
                            let r ← (pure o)
                            Clj.javaCountV r
                        else
                          do
                            let condv33 ← (do
                              let x ← (pure o)
                              let b ← Clj.isInstance x "java.util.Map.Entry"
                              pure (Value.bool b))
                            let condb34 ← Clj.asBool condv33
                            if condb34 then
                              pure (Value.long 2)
                            else
                              do
                                let condv35 ← (pure (Value.bool false))
                                let condb36 ← Clj.asBool condv35
                                if condb36 then
                                  do
                                    let a0 ← (pure o)
                                    Clj.externalV "unmodeled static: java.lang.reflect.Array/getLength"
                                else
                                  Clj.externalV "Java throw at line None"
end

def staticField (key : String) : Option Value :=
  match key with
  | "clojure.lang.RT/CHUNK_SIZE" => some (Value.long 32)
  | _ => none

def superOf : String → Option String
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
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
      | _ => .error (.type s!"Java call on non-object: {repr recv} / {name}")

end RTGen
