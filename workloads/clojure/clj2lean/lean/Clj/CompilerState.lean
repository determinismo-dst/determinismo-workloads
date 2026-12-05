import Clj.Rt

/-! A model of the compiler's local-frame state, the piece `FnExpr`/`LetExpr` need before they
can be translated mechanically.

`Compiler.java` keeps locals in the dynamic `LOCAL_ENV` var (symbol -> `LocalBinding`), a
`NEXT_LOCAL_NUM` counter, and per-method `ObjMethod`/`FnMethod` frames. This file models that
state as an explicit value: an ordered local list (later registrations shadow earlier ones),
the next slot index, and the method/loop depth. `registerLocal` mirrors `Compiler.registerLocal`
(assign the next slot, mark whether it is an argument), and `lookup` mirrors `LOCAL_ENV.deref()`
lookups. -/
namespace Clj

structure LocalBinding where
  sym : String
  idx : Nat
  isArg : Bool := false
  isUsed : Bool := false
  tag : Option String := none
  primitive : Option String := none
  init : Value := .nil
  deriving Repr, Inhabited

structure CState where
  locals : List LocalBinding := []
  nextLocal : Nat := 0
  methodDepth : Nat := 0
  loopDepth : Nat := 0
  deriving Repr, Inhabited

def CState.empty : CState := {}

def CState.registerLocal (st : CState) (sym : String) (isArg : Bool)
    (tag : Option String := none) (primitive : Option String := none) (init : Value := .nil) :
    LocalBinding × CState :=
  let lb : LocalBinding :=
    { sym := sym, idx := st.nextLocal, isArg := isArg, tag := tag,
      primitive := primitive, init := init }
  (lb, { st with locals := st.locals ++ [lb], nextLocal := st.nextLocal + 1 })

def CState.lookup (st : CState) (sym : String) : Option LocalBinding :=
  st.locals.reverse.find? (fun b => b.sym == sym)

def CState.pushMethod (st : CState) : CState :=
  { st with methodDepth := st.methodDepth + 1 }

def CState.popMethod (st : CState) : CState :=
  { st with methodDepth := st.methodDepth - 1 }

def CState.pushLoop (st : CState) : CState :=
  { st with loopDepth := st.loopDepth + 1 }

def CState.popLoop (st : CState) : CState :=
  { st with loopDepth := st.loopDepth - 1 }

abbrev ARun (α : Type) := StateT CState Run α

instance : Coe (Run α) (ARun α) := ⟨fun r => StateT.lift r⟩

def ARun.err (e : Err) : ARun α := StateT.lift (.error e)

def ARun.liftRun (r : Run α) : ARun α := StateT.lift r

def ARun.run (m : ARun α) (st : CState := {}) : Run α :=
  Prod.fst <$> StateT.run m st

def ARun.registerLocal (sym : String) (isArg : Bool)
    (tag : Option String := none) (primitive : Option String := none) (init : Value := .nil) :
    ARun LocalBinding := do
  let st ← get
  let (lb, st') := st.registerLocal sym isArg tag primitive init
  set st'
  pure lb

def ARun.lookupLocal (sym : String) : ARun (Option LocalBinding) := do
  let st ← get
  pure (st.lookup sym)

theorem lookup_empty (sym : String) : CState.empty.lookup sym = none := by
  simp [CState.empty, CState.lookup]

theorem lookup_register_same (st : CState) (sym : String) (isArg : Bool)
    (tag : Option String) (primitive : Option String) (init : Value) :
    (st.registerLocal sym isArg tag primitive init).2.lookup sym =
      some (st.registerLocal sym isArg tag primitive init).1 := by
  simp [CState.registerLocal, CState.lookup, List.find?_append]

end Clj
