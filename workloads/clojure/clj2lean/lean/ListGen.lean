import Clj

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace ListGen

open Clj

def PersistentList_EMPTY : Value := Value.jobj "clojure.lang.PersistentList.EmptyList" [("_meta", Value.nil)]

def Obj__init__1 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Obj/<init>" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure meta_)
          Clj.jset this "_meta" v)
        pure this

def Obj__init__0 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Obj/<init>" args.length)
  else
    do
      let this ← (pure this)
      do
        let this ← (do
          let v ← (pure Value.nil)
          Clj.jset this "_meta" v)
        pure this

def Obj_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Obj" [("_meta", Value.nil)]
  match args.length with
  | 1 => Obj__init__1 call this args
  | 0 => Obj__init__0 call this args
  | _ => pure this

def ASeq__init__1 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.ASeq/<init>" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let this ← (do
        let a0 ← (pure meta_)
        Obj__init__1 call this [a0])
      pure this

def ASeq__init__0 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.ASeq/<init>" args.length)
  else
    do
      let this ← (do
        Obj__init__0 call this [])
      pure this

def ASeq_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.ASeq" [("_meta", Value.nil), ("_hash", Value.long 0), ("_hasheq", Value.long 0)]
  match args.length with
  | 1 => ASeq__init__1 call this args
  | 0 => ASeq__init__0 call this args
  | _ => pure this

def Cons__init__2 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 2 then
    .error (.arity "clojure.lang.Cons/<init>" args.length)
  else
    let first := args.getD 0 Value.nil
    let _more := args.getD 1 Value.nil
    do
      let this ← (do
        ASeq__init__0 call this [])
      do
        let this ← (do
          let v ← (pure first)
          Clj.jset this "_first" v)
        do
          let this ← (do
            let v ← (pure _more)
            Clj.jset this "_more" v)
          pure this

def Cons__init__3 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 3 then
    .error (.arity "clojure.lang.Cons/<init>" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    let _first := args.getD 1 Value.nil
    let _more := args.getD 2 Value.nil
    do
      let this ← (do
        let a0 ← (pure meta_)
        ASeq__init__1 call this [a0])
      do
        let this ← (do
          let v ← (pure _first)
          Clj.jset this "_first" v)
        do
          let this ← (do
            let v ← (pure _more)
            Clj.jset this "_more" v)
          pure this

def Cons_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.Cons" [("_meta", Value.nil), ("_hash", Value.long 0), ("_hasheq", Value.long 0), ("_first", Value.nil), ("_more", Value.nil)]
  match args.length with
  | 2 => Cons__init__2 call this args
  | 3 => Cons__init__3 call this args
  | _ => pure this

def EmptyList__init_ (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/<init>" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let this ← (do
        let a0 ← (pure meta_)
        Obj__init__1 call this [a0])
      pure this

def EmptyList_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.PersistentList.EmptyList" [("_meta", Value.nil)]
  match args.length with
  | 1 => EmptyList__init_ call this args
  | _ => pure this

def PersistentList__init__1 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentList/<init>" args.length)
  else
    let first := args.getD 0 Value.nil
    do
      let this ← (do
        ASeq__init__0 call this [])
      do
        let this ← (do
          let v ← (pure first)
          Clj.jset this "_first" v)
        do
          let this ← (do
            let v ← (pure Value.nil)
            Clj.jset this "_rest" v)
          do
            let this ← (do
              let v ← (pure (Value.long 1))
              Clj.jset this "_count" v)
            pure this

def PersistentList__init__4 (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 4 then
    .error (.arity "clojure.lang.PersistentList/<init>" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    let _first := args.getD 1 Value.nil
    let _rest := args.getD 2 Value.nil
    let _count := args.getD 3 Value.nil
    do
      let this ← (do
        let a0 ← (pure meta_)
        ASeq__init__1 call this [a0])
      do
        let this ← (do
          let v ← (pure _first)
          Clj.jset this "_first" v)
        do
          let this ← (do
            let v ← (pure _rest)
            Clj.jset this "_rest" v)
          do
            let this ← (do
              let v ← (pure _count)
              Clj.jset this "_count" v)
            pure this

def PersistentList_new (call : Value → String → List Value → Run Value) (args : List Value) : Run Value := do
  let this := Value.jobj "clojure.lang.PersistentList" [("_meta", Value.nil), ("_hash", Value.long 0), ("_hasheq", Value.long 0), ("_first", Value.nil), ("_rest", Value.nil), ("_count", Value.long 0)]
  match args.length with
  | 1 => PersistentList__init__1 call this args
  | 4 => PersistentList__init__4 call this args
  | _ => pure this

def Obj_meta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Obj/meta" args.length)
  else
    Clj.jfield this "_meta"

def ASeq_cons (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.ASeq/cons" args.length)
  else
    let o := args.getD 0 Value.nil
    do
      let a0 ← (pure o)
      let a1 ← (pure this)
      Cons_new call [a0, a1]

def ASeq_empty (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.ASeq/empty" args.length)
  else
    pure ListGen.PersistentList_EMPTY

def ASeq_seq (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.ASeq/seq" args.length)
  else
    pure this

def ASeq_more (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.ASeq/more" args.length)
  else
    do
      let s ← (do
        let r ← (pure this)
        Clj.nextV r)
      do
        let condv1 ← (do
          let a0 ← (pure s)
          let a1 ← (pure Value.nil)
          pure (Value.bool (Clj.identicalV a0 a1)))
        let condb2 ← Clj.asBool condv1
        if condb2 then
          pure ListGen.PersistentList_EMPTY
        else
          pure s

def Cons_withMeta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.Cons/withMeta" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let condv3 ← (do
        let a0 ← (do
          let r ← (pure this)
          pure Value.nil)
        let a1 ← (pure meta_)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let condb4 ← Clj.asBool condv3
      if condb4 then
        pure this
      else
        do
          let a0 ← (pure meta_)
          let a1 ← (Clj.jfield this "_first")
          let a2 ← (Clj.jfield this "_more")
          Cons_new call [a0, a1, a2]

def Cons_first (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Cons/first" args.length)
  else
    Clj.jfield this "_first"

def Cons_next (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Cons/next" args.length)
  else
    do
      let r ← (do
        let r ← (pure this)
        call r "more" [])
      call r "seq" []

def Cons_more (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Cons/more" args.length)
  else
    do
      let condv5 ← (do
        let a0 ← (Clj.jfield this "_more")
        let a1 ← (pure Value.nil)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let condb6 ← Clj.asBool condv5
      if condb6 then
        pure ListGen.PersistentList_EMPTY
      else
        Clj.jfield this "_more"

def Cons_count (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.Cons/count" args.length)
  else
    do
      let a0 ← (pure (Value.long 1))
      let a1 ← (do
        let a0 ← (Clj.jfield this "_more")
        Clj.javaCountV a0)
      Clj.intAdd a0 a1

def EmptyList_cons (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/cons" args.length)
  else
    let o := args.getD 0 Value.nil
    do
      let a0 ← (do
        let r ← (pure this)
        pure Value.nil)
      let a1 ← (pure o)
      let a2 ← (pure Value.nil)
      let a3 ← (pure (Value.long 1))
      PersistentList_new call [a0, a1, a2, a3]

def EmptyList_withMeta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/withMeta" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let condv7 ← (do
        let a0 ← (pure meta_)
        let a1 ← (do
          let r ← (pure this)
          pure Value.nil)
        pure (Value.bool ((!Clj.identicalV a0 a1))))
      let condb8 ← Clj.asBool condv7
      if condb8 then
        do
          let a0 ← (pure meta_)
          EmptyList_new call [a0]
      else
        pure this

def EmptyList_first (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/first" args.length)
  else
    pure Value.nil

def EmptyList_next (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/next" args.length)
  else
    pure Value.nil

def EmptyList_more (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/more" args.length)
  else
    pure this

def EmptyList_empty (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/empty" args.length)
  else
    pure this

def EmptyList_peek (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/peek" args.length)
  else
    pure Value.nil

def EmptyList_pop (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/pop" args.length)
  else
    Clj.externalV "Java throw at line None"

def EmptyList_count (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/count" args.length)
  else
    pure (Value.long 0)

def EmptyList_seq (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList.EmptyList/seq" args.length)
  else
    pure Value.nil

def PersistentList_cons (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentList/cons" args.length)
  else
    let o := args.getD 0 Value.nil
    do
      let a0 ← (do
        let r ← (pure this)
        pure Value.nil)
      let a1 ← (pure o)
      let a2 ← (pure this)
      let a3 ← (do
        let a0 ← (Clj.jfield this "_count")
        let a1 ← (pure (Value.long 1))
        Clj.intAdd a0 a1)
      PersistentList_new call [a0, a1, a2, a3]

def PersistentList_withMeta (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 1 then
    .error (.arity "clojure.lang.PersistentList/withMeta" args.length)
  else
    let meta_ := args.getD 0 Value.nil
    do
      let condv9 ← (do
        let a0 ← (pure meta_)
        let a1 ← (Clj.jfield this "_meta")
        pure (Value.bool ((!Clj.identicalV a0 a1))))
      let condb10 ← Clj.asBool condv9
      if condb10 then
        do
          let a0 ← (pure meta_)
          let a1 ← (Clj.jfield this "_first")
          let a2 ← (Clj.jfield this "_rest")
          let a3 ← (Clj.jfield this "_count")
          PersistentList_new call [a0, a1, a2, a3]
      else
        pure this

def PersistentList_first (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList/first" args.length)
  else
    Clj.jfield this "_first"

def PersistentList_next (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList/next" args.length)
  else
    do
      let condv11 ← (do
        let a0 ← (Clj.jfield this "_count")
        let a1 ← (pure (Value.long 1))
        pure (Value.bool (Clj.identicalV a0 a1)))
      let condb12 ← Clj.asBool condv11
      if condb12 then
        pure Value.nil
      else
        Clj.jfield this "_rest"

def PersistentList_peek (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList/peek" args.length)
  else
    do
      let r ← (pure this)
      Clj.firstV r

def PersistentList_pop (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList/pop" args.length)
  else
    do
      let condv13 ← (do
        let a0 ← (Clj.jfield this "_rest")
        let a1 ← (pure Value.nil)
        pure (Value.bool (Clj.identicalV a0 a1)))
      let condb14 ← Clj.asBool condv13
      if condb14 then
        do
          let r ← (pure ListGen.PersistentList_EMPTY)
          let a0 ← (Clj.jfield this "_meta")
          call r "withMeta" [a0]
      else
        Clj.jfield this "_rest"

def PersistentList_count (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList/count" args.length)
  else
    Clj.jfield this "_count"

def PersistentList_empty (call : Value → String → List Value → Run Value) (this : Value) (args : List Value) : Run Value := do
  if args.length != 0 then
    .error (.arity "clojure.lang.PersistentList/empty" args.length)
  else
    do
      let r ← (pure ListGen.PersistentList_EMPTY)
      let a0 ← (do
        let r ← (pure this)
        pure Value.nil)
      call r "withMeta" [a0]

def staticField (key : String) : Option Value :=
  match key with
  | "clojure.lang.PersistentList/EMPTY" => some PersistentList_EMPTY
  | "clojure.lang.Obj/serialVersionUID" => some (Value.long 802029099426284526)
  | "clojure.lang.ASeq/serialVersionUID" => some (Value.long 4748650717905139299)
  | "clojure.lang.Cons/serialVersionUID" => some (Value.long 6682587018567831263)
  | "clojure.lang.PersistentList/serialVersionUID" => some (Value.long (-8833289659955219995))
  | _ => none

def superOf : String → Option String
  | "clojure.lang.ASeq" => some "clojure.lang.Obj"
  | "clojure.lang.Cons" => some "clojure.lang.ASeq"
  | "clojure.lang.PersistentList" => some "clojure.lang.ASeq"
  | "clojure.lang.PersistentList.EmptyList" => some "clojure.lang.Obj"
  | _ => none

partial def javaCallAt (call : Value → String → List Value → Run Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) : Option (Run Value) :=
  match cls, name with
  | "clojure.lang.Obj", "meta" => some (Obj_meta call recv args)
  | "clojure.lang.ASeq", "empty" => some (ASeq_empty call recv args)
  | "clojure.lang.ASeq", "seq" => some (ASeq_seq call recv args)
  | "clojure.lang.ASeq", "cons" => some (ASeq_cons call recv args)
  | "clojure.lang.ASeq", "more" => some (ASeq_more call recv args)
  | "clojure.lang.Cons", "first" => some (Cons_first call recv args)
  | "clojure.lang.Cons", "next" => some (Cons_next call recv args)
  | "clojure.lang.Cons", "more" => some (Cons_more call recv args)
  | "clojure.lang.Cons", "count" => some (Cons_count call recv args)
  | "clojure.lang.Cons", "withMeta" => some (Cons_withMeta call recv args)
  | "clojure.lang.PersistentList", "first" => some (PersistentList_first call recv args)
  | "clojure.lang.PersistentList", "next" => some (PersistentList_next call recv args)
  | "clojure.lang.PersistentList", "peek" => some (PersistentList_peek call recv args)
  | "clojure.lang.PersistentList", "pop" => some (PersistentList_pop call recv args)
  | "clojure.lang.PersistentList", "count" => some (PersistentList_count call recv args)
  | "clojure.lang.PersistentList", "cons" => some (PersistentList_cons call recv args)
  | "clojure.lang.PersistentList", "empty" => some (PersistentList_empty call recv args)
  | "clojure.lang.PersistentList", "withMeta" => some (PersistentList_withMeta call recv args)
  | "clojure.lang.PersistentList.EmptyList", "first" => some (EmptyList_first call recv args)
  | "clojure.lang.PersistentList.EmptyList", "next" => some (EmptyList_next call recv args)
  | "clojure.lang.PersistentList.EmptyList", "more" => some (EmptyList_more call recv args)
  | "clojure.lang.PersistentList.EmptyList", "cons" => some (EmptyList_cons call recv args)
  | "clojure.lang.PersistentList.EmptyList", "empty" => some (EmptyList_empty call recv args)
  | "clojure.lang.PersistentList.EmptyList", "withMeta" => some (EmptyList_withMeta call recv args)
  | "clojure.lang.PersistentList.EmptyList", "peek" => some (EmptyList_peek call recv args)
  | "clojure.lang.PersistentList.EmptyList", "pop" => some (EmptyList_pop call recv args)
  | "clojure.lang.PersistentList.EmptyList", "count" => some (EmptyList_count call recv args)
  | "clojure.lang.PersistentList.EmptyList", "seq" => some (EmptyList_seq call recv args)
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

end ListGen
