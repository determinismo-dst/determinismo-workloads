import Clj

set_option linter.unusedVariables false

namespace GenTotal

open Clj

/-- Each deftype's class: its interfaces, transitively, and `Object` (the analyzer's). -/
def typeSupers (cls : String) : Option (List String) :=
  match cls with
  | _ => none

/-- A value's classes, most specific first, for protocol dispatch (`find-protocol-impl`):
a deftype's instance's class, then its interfaces, then `Object`; else the runtime's. -/
def chainT (x : Value) : List String :=
  match x with
  | .jobj c [("@", _), ("type", _)] =>
    match typeSupers c with
    | some ss => c :: (ss.filter (· != "java.lang.Object")) ++ ["java.lang.Object"]
    | none => Clj.classChain x
  | _ => Clj.classChain x

/-- Id 95: a deftype's instance's supertypes, `nil` for another value. -/
def typeSupersV (args : List Value) : Value :=
  match args with
  | [.jobj c [("@", _), ("type", _)]] =>
    match typeSupers c with
    | some ss => .vec (ss.map .str)
    | none => .nil
  | _ => .nil

def fn_100_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (pure x0)
    Clj.reduceM call a0 a1 a2

def fn_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_100_m0 call env args
  | _ => .error (.arity "total/sum" args.length)

def fn_102_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure x1)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.multiply a0r a1r)

def fn_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_102_m0 call env args
  | _ => .error (.arity "total$sum_squares$fn" args.length)

def fn_101_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (do
      let a0 ← (pure (Value.closure 102 []))
      let a1 ← (pure x0)
      let a1r ← Clj.realizeColl call a1
      Clj.mapV call a0 a1r)
    Clj.reduceM call a0 a1 a2

def fn_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_101_m0 call env args
  | _ => .error (.arity "total/sum-squares" args.length)

def fn_104_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (pure x1)
    let a1 ← (pure (Value.long 0))
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.gt a0r a1r)

def fn_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_104_m0 call env args
  | _ => .error (.arity "total$count_positives$fn" args.length)

def fn_103_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure (Value.closure 104 []))
      let a1 ← (pure x0)
      let a1r ← Clj.realizeColl call a1
      Clj.filterV call a0 a1r)
    Clj.countM call a0

def fn_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_103_m0 call env args
  | _ => .error (.arity "total/count-positives" args.length)

def fn_105_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  let x2 := args.getD 2 Value.nil
  (do
    let t ← (pure x0)
    if truthy t then
      do
        let a0 ← (pure x1)
        let a1 ← (pure x2)
        let a0r ← Clj.realize call a0
        let a1r ← Clj.realize call a1
        liftRun (Clj.add a0r a1r)
    else
      pure x1
  )

def fn_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 3 => fn_105_m0 call env args
  | _ => .error (.arity "total/add-if" args.length)

def fn_106_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let x1 ← (do
      let a0 ← (pure x0)
      let a1 ← (pure (Value.long 1))
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.minus a0r a1r))
    do
      let a0 ← (pure x1)
      let a1 ← (pure x1)
      let a0r ← Clj.realize call a0
      let a1r ← Clj.realize call a1
      liftRun (Clj.multiply a0r a1r)

def fn_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_106_m0 call env args
  | _ => .error (.arity "total/normalize" args.length)

def fn_107_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  let x1 := args.getD 1 Value.nil
  do
    let a0 ← (pure x0)
    let a1 ← (pure x1)
    pure (Value.vec [a0, a1])

def fn_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 2 => fn_107_m0 call env args
  | _ => .error (.arity "total/pair" args.length)

def fn_109_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x1 := args.getD 0 Value.nil
  do
    let a0 ← (do
      let a0 ← (pure x1)
      Clj.firstM call a0)
    let a1 ← (do
      let a0 ← (pure x1)
      Clj.secondM call a0)
    let a0r ← Clj.realize call a0
    let a1r ← Clj.realize call a1
    liftRun (Clj.add a0r a1r)

def fn_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_109_m0 call env args
  | _ => .error (.arity "total$sum_pairs$fn" args.length)

def fn_108_m0 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value := do
  let x0 := args.getD 0 Value.nil
  do
    let a0 ← (pure (Value.closure 0 []))
    let a1 ← (pure (Value.long 0))
    let a2 ← (do
      let a0 ← (pure (Value.closure 109 []))
      let a1 ← (pure x0)
      let a1r ← Clj.realizeColl call a1
      Clj.mapV call a0 a1r)
    Clj.reduceM call a0 a1 a2

def fn_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  match args.length with
  | 1 => fn_108_m0 call env args
  | _ => .error (.arity "total/sum-pairs" args.length)

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  match id with
  | 100 => some (fn_100 call env args)
  | 102 => some (fn_102 call env args)
  | 101 => some (fn_101 call env args)
  | 104 => some (fn_104 call env args)
  | 103 => some (fn_103 call env args)
  | 105 => some (fn_105 call env args)
  | 106 => some (fn_106 call env args)
  | 107 => some (fn_107 call env args)
  | 109 => some (fn_109 call env args)
  | 108 => some (fn_108 call env args)
  | _ => none

/-- A deftype's method by class, name and arity (after `this`). -/
def cljMethod (cls name : String) (arity : Nat) : Option Nat :=
  match cls, name, arity with
  | _, _, _ => none

/-- Id 96: a deftype's instance's method by name and arity, `nil` if it has none. -/
def typeMethodV (env args : List Value) : Value :=
  match env, args with
  | [.str name, .long n], [.jobj c [("@", _), ("type", _)]] =>
    match cljMethod c name n.toNat with
    | some i => .closure i []
    | none => .nil
  | _, _ => .nil

/-- Java's call of `owner.sig` on a value the Java translation did not make. -/
def foreign (call : Value → List Value → M Value) (args : List Value) : M Value :=
  match args with
  | recv :: .str owner :: .str sig :: rest =>
    let name := (Java.sigShape sig).1
    match recv with
    | .closure _ _ =>
      if name == "compare" then do
        -- AFunction.compare: a boolean answer is "less than"; else a number's int value
        match ← call recv rest with
        | .bool true => pure (.long (-1))
        | .bool false =>
          match rest with
          | [a, b] => do
            match ← call recv [b, a] with
            | .bool true => pure (.long 1)
            | _ => pure (.long 0)
          | _ => pure (.long 0)
        | v => pure (Java.convert "int" v)
      else match Clj.cljInterop call recv name rest with
        | some r => r
        | none => Jdk.invoke call recv owner sig rest
    | .jobj c fs =>
      match fs.lookup "__reify" with
      | some (.mapv ms) =>
        match ms.find? (fun (k, _) => match k with
            | .str k' => k' == owner ++ "/" ++ name || k'.endsWith ("/" ++ name)
            | _ => false) with
        | some (_, f) => call f (recv :: rest)
        | none => Jdk.invoke call recv owner sig rest
      | _ =>
        match cljMethod c name rest.length with
        | some i => call (Value.closure i []) (recv :: rest)
        | none =>
          if owner != "java.lang.Object" && ((typeSupers c).getD []).contains owner then
            -- a deftype compiles no body for an interface method it does not define
            .error (.thrown (Clj.exceptionV "java.lang.AbstractMethodError"
              (.str s!"{c}.{name} is abstract")))
          else
          match Clj.cljInterop call recv name rest with
          | some r => r
          | none => Jdk.invoke call recv owner sig rest
    | _ =>
      match Clj.cljInterop call recv name rest with
      | some r => r
      | none => Jdk.invoke call recv owner sig rest
  | _ => .error (.unsupported "foreign call")

def call (fuel : Nat) (f : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
    match f with
    | .closure id env =>
        -- a deftype's supertypes and methods for the runtime (95, 96), Java-style calls on
        -- Clojure's objects (97, 99), the runtime's, this one's
        if id == 95 then pure (typeSupersV args)
        else if id == 96 then pure (typeMethodV env args)
        else if id == 97 || id == 99 then foreign (call n) args
        else
        match Clj.applyCore (call n) id (env ++ args) with
        | some r => r
        | none =>
            match applyGenerated (call n) id env args with
            | some r => r
            | none => .error (.external s!"no generated function with id {id}")
    | f@(.jobj c [("@", _), ("type", _)]) =>
        -- a deftype's instance as a fn: its IFn invoke
        match cljMethod c "invoke" args.length with
        | some i => call n (.closure i []) (f :: args)
        | none => .error (.type "apply on a non-function")
    | f =>
        match Clj.applyValue f args with
        | some r => r
        | none => .error (.type "apply on a non-function")

def defNames : List (String × Nat) := [("total/add-if", 105), ("total/count-positives", 103), ("total/normalize", 106), ("total/pair", 107), ("total/sum", 100), ("total/sum-pairs", 108), ("total/sum-squares", 101)]

def lookup (name : String) : Option Nat :=
  (defNames.find? (fun (n, _) => n == name)).map (fun (_, id) => id)

end GenTotal
