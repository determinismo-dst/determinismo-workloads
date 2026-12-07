import Clj.Rt
import Clj.World
import Clj.Loop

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
  localFrames : List (List LocalBinding × Nat) := []
  loadedResources : List String := []
  nextMultiFn : Nat := 0
  multiMethods : List (Nat × List (Value × Value)) := []
  protocolImpls : List (Value × Value × Value) := []
  methodDepth : Nat := 0
  loopDepth : Nat := 0
  method : Value := .nil
  loopLocals : Value := .nil
  loopLocalsStack : List Value := []
  noRecur : Value := .nil
  clearRoot : Value := .nil
  asmCalls : List String := []
  asmTrace : List String := []
  nextLabel : Nat := 0
  labelsOn : Bool := false
  staticEmit : Bool := false
  staticOwner : String := ""
  staticDesc : String := ""
  loopLabel : Value := .nil
  constants : List Value := []
  keywords : Value := .nil
  compilerVars : Value := .nil
  keywordCallsites : Value := .nil
  protocolCallsites : Value := .nil
  methodReturnContext : Value := .nil
  inCatchFinally : Value := .nil
  nsMappings : List (String × Value) := []
  classVisits : List String := []
  classMethods : List String := []
  world : World := {}
  currentNSName : String := "user"
  deriving Repr, Inhabited

def CState.empty : CState := {}

def CState.registerLocal (st : CState) (sym : String) (isArg : Bool)
    (tag : Option String := none) (primitive : Option String := none) (init : Value := .nil) :
    LocalBinding × CState :=
  let lb : LocalBinding :=
    { sym := sym, idx := st.nextLocal, isArg := isArg, tag := tag,
      primitive := primitive, init := init }
  (lb, { st with locals := st.locals ++ [lb], nextLocal := st.nextLocal + 1 })

def LocalBinding.toValue (lb : LocalBinding) : Value :=
  .jobj "clojure.lang.Compiler.LocalBinding"
    [("idx", .long lb.idx), ("sym", .sym lb.sym), ("name", .str lb.sym),
     ("tag", match lb.tag with | some t => .sym t | none => .nil),
     ("init", lb.init), ("isArg", .bool lb.isArg), ("used", .bool lb.isUsed),
     ("canBeCleared", .bool false), ("recurMismatch", .bool false)]

def symNameV : Value → String
  | .sym s => s
  | .jobj "clojure.lang.Symbol" fs =>
      match (fs.find? (fun (n, _) => n == "name")).map (fun (_, v) => v) with
      | some v => match v with | .str s => s | _ => ""
      | none => ""
  | _ => ""

def boolV : Value → Bool
  | .bool b => b
  | _ => false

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

def ARun.registerLocalV (sym tag init isArg : Value) : ARun Value := do
  let st ← get
  let name := symNameV sym
  let arg := boolV isArg
  let lb : LocalBinding :=
    { sym := name, idx := st.nextLocal, isArg := arg, init := init }
  set { st with locals := st.locals ++ [lb], nextLocal := st.nextLocal + 1 }
  pure lb.toValue

def ARun.getAndIncLocalNum : ARun Value := do
  let st ← get
  set { st with nextLocal := st.nextLocal + 1 }
  pure (.long st.nextLocal)

def ARun.referenceLocalV (sym : Value) : ARun Value := do
  let st ← get
  match st.lookup (symNameV sym) with
  | some lb => pure lb.toValue
  | none => pure .nil

def ARun.getMethod : ARun Value := do
  let st ← get
  pure st.method

def ARun.getLoopLabel : ARun Value := do
  let st ← get
  pure st.loopLabel

def ARun.setMethod (v : Value) : ARun Value := do
  let st ← get
  set { st with method := v }
  pure .nil

def ARun.getNextLocal : ARun Value := do
  let st ← get
  pure (.long st.nextLocal)

def ARun.setNextLocal (v : Value) : ARun Value := do
  let st ← get
  match v with
  | .long n => set { st with nextLocal := n.toNat }
  | _ => pure ()
  pure .nil

def ARun.getLocalEnv : ARun Value := do
  let st ← get
  pure (.mapv (st.locals.map (fun lb => (.sym lb.sym, lb.toValue))))

def ARun.hasLocals : ARun Value := do
  let st ← get
  pure (.bool (!st.locals.isEmpty))

def argString : Value → String
  | .str s => s
  | .long n => toString n
  | .kw k => k
  | .sym s => s
  | .bool b => if b then "true" else "false"
  | .nil => "nil"
  | .jobj "clojure.asm.commons.Method" fs =>
      match fs.find? (fun (k, _) => k == "name") with
      | some (_, .str s) => s
      | some (_, .nil) => "nil"
      | _ => "?"
  | _ => "?"

/-- JVM descriptor for a type spelling: `void` and the primitives map to their one-letter
codes, class names to `L...;`, and already-descriptor-shaped strings pass through. -/
def namedTypeDescriptor (s : String) : String :=
  if s.startsWith "(" || s.startsWith "[" then s.replace "." "/"
  else "L" ++ s.replace "." "/" ++ ";"

/-- JVM field descriptor for a modeled ASM `Type`. Nested field types default to
`Ljava/lang/Object;` because the current model stores absent types as nil. -/
def typeDescriptor : Value → String
  | .str "void" => "V"
  | .str "boolean" => "Z"
  | .str "byte" => "B"
  | .str "char" => "C"
  | .str "short" => "S"
  | .str "int" => "I"
  | .str "long" => "J"
  | .str "float" => "F"
  | .str "double" => "D"
  | .str s => namedTypeDescriptor s
  | .nil => "Ljava/lang/Object;"
  | .jobj "java.lang.Class" fs =>
      match fs.find? (fun (k, _) => k == "name") with
      | some (_, .str s) => namedTypeDescriptor s
      | _ => "Ljava/lang/Object;"
  | _ => "Ljava/lang/Object;"

/-- The descriptor of `clojure.asm.commons.Method`, computed from its return and argument
`Type`s exactly as ASM does. `nil` is the model's absent type and becomes `Object`, which is the
shape of the reflect-derived overrideables the analyzer stubs supply. -/
def methodDescriptor (name : Value) (ret : Value) (args : Value) : String :=
  match ret with
  | .str s => if s.startsWith "(" then s else
      let argDescs := match args with
        | .jarray xs => xs.map typeDescriptor
        | .vec xs => xs.map typeDescriptor
        | .lst xs => xs.map typeDescriptor
        | _ => []
      "(" ++ String.join argDescs ++ ")" ++ typeDescriptor ret
  | _ =>
      let argDescs := match args with
        | .jarray xs => xs.map typeDescriptor
        | .vec xs => xs.map typeDescriptor
        | .lst xs => xs.map typeDescriptor
        | _ => []
      "(" ++ String.join argDescs ++ ")" ++ typeDescriptor ret

/-- The modeled ASM `Method` value: its name plus the descriptor computed from the return and
argument `Type`s. -/
def methodValue (name ret args : Value) : Value :=
  .jobj "clojure.asm.commons.Method"
    [("name", name), ("desc", .str (methodDescriptor name ret args))]

/-- Construct a modeled ASM `Method` from a name, return `Type`, and argument `Type`s. -/
def ARun.asmMethod (name ret args : Value) : ARun Value := do
  pure (methodValue name ret args)

/-- Descriptor recorded on a modeled ASM `Method`, including `Method.getMethod` declaration
strings of the form `ret name (args)`. -/
def methodDescOf (v : Value) : String :=
  match v with
  | .jobj "clojure.asm.commons.Method" fs =>
      ((fs.find? (fun (k, _) => k == "desc")).map (fun (_, d) => argString d)).getD "()V"
  | .str s =>
      let parts := s.splitOn "("
      match parts with
      | decl :: _ :: argParts =>
          let words := (decl.splitOn " ").filter (fun x => !x.isEmpty)
          let ret := words.headD "void"
          let argText := "(" ++ String.intercalate "(" argParts
          let inner := ((argText.drop 1).dropRight 1).toString
          let argTypes := inner.splitOn ","
          let showArg (a : String) : String :=
            if a.isEmpty then "" else typeDescriptor (.str a)
          "(" ++ String.join (argTypes.map showArg) ++ ")" ++ typeDescriptor (.str ret)
      | _ => "()V"
  | _ => "()V"

def ARun.asmInvoke (op : String) (args : List Value) : ARun Value := do
  let st ← get
  let call := op ++ (if args.isEmpty then "" else " " ++ String.intercalate " " (args.map argString))
  if st.staticEmit && op == "endMethod" then
    let desc := st.staticDesc
    let owner := st.staticOwner
    let load := if desc.startsWith "()" then [] else ["loadArg 0"]
    let wrapper := ["visitMethod ACC_PUBLIC invoke" ++ desc, "visitCode"] ++ load ++
      ["invokeStatic " ++ owner ++ " invokeStatic", "returnValue", "endMethod"]
    set { st with asmCalls := st.asmCalls ++ [call] ++ wrapper, asmTrace := st.asmTrace ++ [""] ++ wrapper.map (fun _ => ""), staticEmit := false }
  else
    set { st with asmCalls := st.asmCalls ++ [call], asmTrace := st.asmTrace ++ [""] }
  pure .nil

/-- Allocate a fresh ASM label id and record `op L<id>`. -/
def ARun.asmFreshLabel (op : String) : ARun Value := do
  let st ← get
  if st.labelsOn then
    let id := st.nextLabel
    set { st with nextLabel := id + 1, asmCalls := st.asmCalls ++ [s!"{op} L{id}"], asmTrace := st.asmTrace ++ [s!"{op} L{id}"] }
    pure (.long id)
  else
    set { st with asmCalls := st.asmCalls ++ [op], asmTrace := st.asmTrace ++ [""] }
    pure .nil

def ARun.asmNewLabel : ARun Value := ARun.asmFreshLabel "newLabel"
def ARun.asmMarkNew : ARun Value := ARun.asmFreshLabel "mark"

def ARun.asmLabelCall (op : String) (label : Value) : ARun Value := do
  let st ← get
  if st.labelsOn && !identicalV label .nil then
    set { st with asmCalls := st.asmCalls ++ [s!"{op} L{argString label}"], asmTrace := st.asmTrace ++ [s!"{op} L{argString label}"] }
  else
    set { st with asmCalls := st.asmCalls ++ [op], asmTrace := st.asmTrace ++ [""] }
  pure .nil

def ARun.asmMark (label : Value) : ARun Value := ARun.asmLabelCall "mark" label
def ARun.asmIfNull (label : Value) : ARun Value := ARun.asmLabelCall "ifNull" label
def ARun.asmGoTo (label : Value) : ARun Value := ARun.asmLabelCall "goTo" label

def ARun.asmJump (op label : Value) : ARun Value := do
  let st ← get
  if st.labelsOn && !identicalV label .nil then
    set { st with asmCalls := st.asmCalls ++ [s!"visitJumpInsn {argString op} L{argString label}"], asmTrace := st.asmTrace ++ [s!"visitJumpInsn {argString op} L{argString label}"] }
  else
    set { st with asmCalls := st.asmCalls ++ [s!"visitJumpInsn {argString op}"], asmTrace := st.asmTrace ++ [""] }
  pure .nil

def ARun.asmCalls : ARun (List String) := do
  let st ← get
  pure st.asmCalls

def ARun.asmTrace : ARun (List String) := do
  let st ← get
  pure st.asmTrace

/-- `Compiler.registerConstant`: intern by identity and return the index. -/
def ARun.registerConstantV (v : Value) : ARun Value := do
  let st ← get
  match st.constants.findIdx? (fun x => identicalV x v) with
  | some i => pure (.long i)
  | none =>
      set { st with constants := st.constants ++ [v] }
      pure (.long st.constants.length)

def ARun.getConstants : ARun Value := do
  let st ← get
  pure (.vec st.constants)

def methodNameOf (v : Value) : String :=
  let s := argString v
  let before := (s.splitOn "(").headD s
  let parts := before.splitOn " "
  match parts.reverse.find? (fun p => !p.isEmpty) with
  | some name => name
  | none => before

/-- Record a `ClassVisitor.visitMethod` header from a `GeneratorAdapter` construction,
including the descriptor carried by the modeled `Method`. -/
def ARun.asmMethodHeader (access m : Value) : ARun Value := do
  let name := methodNameOf m
  let desc := methodDescOf m
  let st ← get
  if st.staticEmit then
    set { st with staticDesc := desc }
    ARun.asmInvoke "visitMethod" [Value.str "ACC_PUBLIC+ACC_STATIC", Value.str ("invokeStatic" ++ desc)]
  else
    ARun.asmInvoke "visitMethod" [access, Value.str (name ++ desc)]

def ARun.classVisit (version access name sig super interfaces : Value) : ARun Value := do
  let st ← get
  let line := "CLASS " ++ argString name ++ " " ++ argString super
  set { st with classVisits := st.classVisits ++ [line] }
  pure .nil

def ARun.classVisitField (access name desc sig value : Value) : ARun Value := do
  let st ← get
  set { st with classVisits := st.classVisits ++ ["FIELD " ++ argString name] }
  pure .nil

def ARun.classVisitEnd : ARun Value := pure .nil

def ARun.classMethod (m : Value) : ARun Value := do
  let st ← get
  set { st with classMethods := st.classMethods ++ ["METHOD " ++ methodNameOf m] }
  pure .nil

def ARun.classVisits : ARun (List String) := do
  let st ← get
  pure st.classVisits

def ARun.classMethods : ARun (List String) := do
  let st ← get
  pure st.classMethods

def ARun.getKeywords : ARun Value := do
  let st ← get
  pure st.keywords

def ARun.getCompilerVars : ARun Value := do
  let st ← get
  pure st.compilerVars

def ARun.getKeywordCallsites : ARun Value := do
  let st ← get
  pure st.keywordCallsites

def ARun.getProtocolCallsites : ARun Value := do
  let st ← get
  pure st.protocolCallsites

def ARun.getMethodReturnContext : ARun Value := do
  let st ← get
  pure st.methodReturnContext

def ARun.getInCatchFinally : ARun Value := do
  let st ← get
  pure st.inCatchFinally

def bindingKey (v : Value) : Option String :=
  match v with
  | .kw k => some k
  | .jobj _ _ =>
      match jget? v "bindingKey" with
      | some (.kw k) => some k
      | _ => none
  | _ => none

def LocalBinding.ofValue (v : Value) : Option LocalBinding :=
  match v with
  | .jobj "clojure.lang.Compiler.LocalBinding" fs =>
      let get (n : String) : Value :=
        (fs.find? (fun (k, _) => k == n)).map (fun (_, x) => x) |>.getD .nil
      let idx := match get "idx" with | .long n => n.toNat | _ => 0
      let sym := symNameV (get "sym")
      let name := match get "name" with | .str s => s | _ => sym
      let isArg := match get "isArg" with | .bool b => b | _ => false
      let used := match get "used" with | .bool b => b | _ => false
      let tag := match get "tag" with
        | .sym t => some t
        | .str t => some t
        | _ => none
      some { sym := if name.isEmpty then sym else name, idx := idx, isArg := isArg,
             isUsed := used, tag := tag, init := get "init" }
  | _ => none

def localsOfMap (v : Value) : List LocalBinding :=
  match v with
  | .mapv xs => xs.filterMap (fun (_, lv) => LocalBinding.ofValue lv)
  | _ => []

def ARun.pushBindingsV (m : Value) : ARun Value := do
  let pairs := match m with
    | .mapv xs => xs
    | _ => []
  let st ← get
  let saved := (st.locals, st.nextLocal)
  let find (key : String) := pairs.find? (fun (k, _) => bindingKey k == some key)
  match find "LOCAL_ENV" with
  | some (_, v) =>
      let ls := localsOfMap v
      if !ls.isEmpty then set { (← get) with locals := ls } else pure ()
  | none => pure ()
  match find "NEXT_LOCAL_NUM" with
  | some (_, .long n) => set { (← get) with nextLocal := n.toNat }
  | _ => pure ()
  match find "METHOD" with
  | some (_, v) => set { (← get) with method := v }
  | none => pure ()
  match find "LOOP_LABEL" with
  | some (_, v) => set { (← get) with loopLabel := v }
  | none => pure ()
  match find "LOOP_LOCALS" with
  | some (_, v) =>
      let cur ← get
      set { cur with loopLocalsStack := cur.loopLocals :: cur.loopLocalsStack }
      set { (← get) with loopLocals := v }
  | none => pure ()
  match find "NO_RECUR" with
  | some (_, v) => set { (← get) with noRecur := v }
  | none => pure ()
  match find "CLEAR_ROOT" with
  | some (_, v) => set { (← get) with clearRoot := v }
  | none => pure ()
  match find "KEYWORDS" with
  | some (_, v) => set { (← get) with keywords := v }
  | none => pure ()
  match find "VARS" with
  | some (_, v) => set { (← get) with compilerVars := v }
  | none => pure ()
  match find "KEYWORD_CALLSITES" with
  | some (_, v) => set { (← get) with keywordCallsites := v }
  | none => pure ()
  match find "PROTOCOL_CALLSITES" with
  | some (_, v) => set { (← get) with protocolCallsites := v }
  | none => pure ()
  match find "METHOD_RETURN_CONTEXT" with
  | some (_, v) => set { (← get) with methodReturnContext := v }
  | none => pure ()
  match find "IN_CATCH_FINALLY" with
  | some (_, v) => set { (← get) with inCatchFinally := v }
  | none => pure ()
  let cur ← get
  set { cur with localFrames := saved :: cur.localFrames }
  pure .nil

/-- Restore the local frame after a top-level analysis call. The translated analyzer leaks
locals when a `finally` pop is skipped by an early return; a top-level form must not change the
frame seen by the next form. -/
def ARun.withSavedLocals (m : ARun α) : ARun α := fun st =>
  match m st with
  | .ok (a, st') => .ok (a, { st' with locals := st.locals, nextLocal := st.nextLocal })
  | .error e => .error e

def ARun.popBindingsV : ARun Value := do
  let st ← get
  let st1 := match st.localFrames with
    | (ls, nl) :: rest => { st with locals := ls, nextLocal := nl, localFrames := rest }
    | [] => st
  match st1.loopLocalsStack with
  | prev :: rest => set { st1 with loopLocals := prev, loopLocalsStack := rest }
  | [] => set st1
  pure .nil

def valueLen : Value → Nat
  | .vec xs => xs.length
  | .lst xs => xs.length
  | _ => 0

/-- Filter synthetic overrideables by method name/arity for `NewInstanceMethod.parse`. -/
def ARun.findMethodsV (name arity mm : Value) : ARun Value := do
  match mm with
  | .mapv xs =>
      let wantName := valueString name
      let wantArity := match arity with | .long n => n.toNat | _ => 0
      let keep := xs.filter (fun (_, m) =>
        let mn := valueString ((jget? m "name").getD .nil)
        let an := match jget? m "parameterTypes" with
          | some (.jarray ys) => ys.length
          | _ => 0
        mn == wantName && an == wantArity)
      if !keep.isEmpty then pure (.mapv keep)
      else
        let cls := Value.jobj "java.lang.Class" [("name", .str "java.lang.Object")]
        let meth := Value.jobj "java.lang.reflect.Method"
          [("name", .str wantName), ("parameterTypes", Value.jarray (List.replicate wantArity cls)),
           ("returnType", cls), ("exceptionTypes", Value.jarray [])]
        pure (.mapv [(Value.vec [name], meth)])
  | _ => pure (.mapv [])

/-- Model `Namespace.importClass`: add the simple class name to the current namespace mappings. -/
def ARun.importClass (simpleName fullName : String) : ARun Unit := do
  let st ← get
  let map := (wfind? st.nsMappings st.currentNSName).getD (.mapv [])
  let cls := Value.jobj "java.lang.Class" [("name", .str fullName)]
  let map' ← Clj.assocV map (symbolNew none simpleName) cls
  set { st with nsMappings := wassoc st.nsMappings st.currentNSName map' }

/-- Split a `deftype*` form into the arguments expected by `NewInstanceExpr.build`. -/
def ARun.deftypeParts (form : Value) : ARun Value := do
  match form with
  | .lst (_ :: tag :: cls :: .vec fields :: rest) =>
      let rec scan : List Value → List (Value × Value) → List Value × List (Value × Value)
        | .kw k :: v :: xs, opts => scan xs (opts ++ [(.kw k, v)])
        | xs, opts => (xs, opts)
      let (methods, opts) := scan rest []
      let findOpt (k : String) : Value :=
        (opts.find? (fun (k', _) => identicalV k' (.kw k))).map (fun (_, v) => v) |>.getD .nil
      let full := valueString cls
      let simple := (full.splitOn ".").getLastD full
      ARun.importClass simple full
      pure (.jobj "clj.lean.DeftypeParts"
        [("ifaces", findOpt "implements"), ("fields", .vec fields),
         ("tagName", .str (valueString (symbolField tag "name"))), ("className", cls),
         ("typeTag", findOpt "tag"), ("methods", .lst methods), ("opts", .mapv opts)])
  | _ => StateT.lift (.error (.type "deftype* form"))

/-- Synthetic overrideables for the host method parser: one `java.lang.reflect.Method` per
method form, with the visible arity and Object parameter/return types. -/
partial def ARun.instanceOverrideables (forms : List Value) : ARun Value := do
  let mut pairs : List (Value × Value) := []
  for m in forms do
    match m with
    | .lst (name :: .vec params :: _) =>
        let ps := params.drop 1
        let cls := Value.jobj "java.lang.Class" [("name", .str "java.lang.Object")]
        let ptypes := Value.jarray (ps.map (fun _ => cls))
        let meth := Value.jobj "java.lang.reflect.Method"
          [("name", name), ("parameterTypes", ptypes), ("returnType", cls),
           ("exceptionTypes", Value.jarray [])]
        pairs := pairs ++ [(Value.vec [name], meth)]
    | _ => pure ()
  pure (Value.mapv pairs)

/-- Analyze `reify*`/`deftype*` method bodies by reusing the translated `FnMethod` parser:
turn each `(name [params] body...)` into `(fn* [params] body...)`, analyze it, and keep the
resulting `FnExpr` plus the method name. This is the analysis half of `NewInstanceMethod.parse`;
reflection/emit remain host slices. -/
partial def ARun.analyzeInstanceMethods (analyze : Value → ARun Value) (forms : List Value) : ARun Value := do
  let mut out : List Value := []
  for m in forms do
    match m with
    | .lst (name :: params :: body) =>
        let fnForm := Value.lst (Value.sym "fn*" :: params :: body)
        let fe ← analyze fnForm
        out := out ++ [.jobj "clj.lean.NewInstanceMethod" [("name", name), ("fn", fe)]]
    | _ => pure ()
  pure (.vec out)

/-- Select the innermost saved loop-local frame with the requested arity. Nested function
bodies currently replace `loopLocals` without a matching restore; this recovers the frame the
recur belongs to. -/
def ARun.recurLoopLocalsFor (n : Nat) : ARun Value := do
  let st ← get
  let frames := st.loopLocals :: st.loopLocalsStack
  pure ((frames.find? (fun v => valueLen v == n)).getD st.loopLocals)

def ARun.setLoopLocals (v : Value) : ARun Value := do
  let st ← get
  set { st with loopLocals := v }
  pure .nil

def ARun.setNoRecur (v : Value) : ARun Value := do
  let st ← get
  set { st with noRecur := v }
  pure .nil

def ARun.setClearRoot (v : Value) : ARun Value := do
  let st ← get
  set { st with clearRoot := v }
  pure .nil

def ARun.getLoopLocals : ARun Value := do
  let st ← get
  pure st.loopLocals

def ARun.getNoRecur : ARun Value := do
  let st ← get
  pure st.noRecur

def ARun.getClearRoot : ARun Value := do
  let st ← get
  pure st.clearRoot

/-- Persist an updated `Var` value in both the explicit namespace mappings and the world's Var
table. Real `Var` mutation changes a shared object; the model keeps the same binding visible from
the analyzer's `Namespace.findInternedVar` path and from the world. -/
def ARun.storeVar (v : Value) : ARun Value := do
  let st ← get
  let key := (varKey? v).getD ""
  let parts := key.splitOn "/"
  let nsName := parts.headD ""
  let symName := parts.getLastD key
  let map := (wfind? st.nsMappings nsName).getD (.mapv [])
  let mapKey := Value.jobj "clojure.lang.Symbol" [("ns", Value.nil), ("name", Value.str symName)]
  let map' ← Clj.assocV map mapKey v
  let st' := { st with nsMappings := wassoc st.nsMappings nsName map' }
  set { st' with world := { st'.world with vars := wassoc st'.world.vars key v } }
  pure v

/-- `Var.bindRoot`: set the root and publish the updated Var. -/
def ARun.bindRoot (v : Value) (root : Value) : ARun Value := do
  let v' ← jset v "root" root
  ARun.storeVar v'

/-- `(. (var m) (setMacro))`: mark the Var as macro and make its expansion the current root,
which is the model's representation of `Var.getRawRoot` for macro invocation. -/
def ARun.markMacroVar (v : Value) : ARun Value := do
  let st ← get
  let key := (varKey? v).getD ""
  let cur := (wfind? st.world.vars key).getD v
  let root := (jget? cur "root").getD .nil
  let v' ← jset cur "macro" (.bool true)
  let v'' ← jset v' "expansion" root
  ARun.storeVar v''

/-- Add the symbol being resolved to external errors, without changing success behavior. -/
def ARun.withValueContext (label : String) (v : Value) (m : ARun α) : ARun α := fun st =>
  match m st with
  | .ok (a, st') => .ok (a, st')
  | .error e =>
      match e with
      | .external s => .error (.external (label ++ " " ++ valueString v ++ ": " ++ s))
      | .type s => .error (.type (label ++ " " ++ valueString v ++ ": " ++ s))
      | e => .error e

/-- Minimal host-interop slice for the analyzer's `.` special form. It keeps the target and
member (or method arguments) as host-expression data; this is enough for analysis of core.clj's
static field/method accesses, while evaluation/emission of host calls stays external. -/
def isClassSymbol (v : Value) : Bool :=
  let s := match v with
    | .sym x => x
    | .jobj "clojure.lang.Symbol" _ =>
        match jget? v "name" with
        | some (.str x) => x
        | _ => ""
    | _ => ""
  s.contains '.' || (match s.toList with | c :: _ => c.isUpper | _ => false)

/-- `HostExpr.maybeClass`: class values, strings when allowed, and class-like symbols. -/
def ARun.maybeClassV (form strOk : Value) : ARun Value := do
  match form with
  | .jobj "java.lang.Class" _ => pure form
  | .str s => pure (if truthy strOk then .jobj "java.lang.Class" [("name", .str s)] else .nil)
  | _ =>
      let name := valueString (symbolField form "name")
      if name.contains '.' || name.startsWith "[" || (match name.toList with | c :: _ => c.isUpper | _ => false) then
        pure (.jobj "java.lang.Class" [("name", .str name)])
      else pure .nil

/-- `HostExpr.maybeArrayClass`: symbols such as `String/1` denote array classes. -/
def ARun.maybeArrayClassV (sym : Value) : ARun Value := do
  let ns := symbolField sym "ns"
  let nm := symbolField sym "name"
  match ns, nm with
  | .str n, .str d =>
      if d.length == 1 && d >= "1" && d <= "9" then
        pure (.jobj "java.lang.Class" [("name", .str ("[" ++ n))])
      else pure .nil
  | _, _ => pure .nil

/-- Host representation of `InvokeExpr.toHostExpr` for a qualified static method. -/
def ARun.hostStaticExpr (qm args : Value) : ARun Value := do
  let c := (jget? qm "c").getD .nil
  let sym := (jget? qm "sym").getD .nil
  let meth := valueString (symbolField sym "name")
  pure (.jobj "clojure.lang.Compiler.StaticMethodExpr"
    [("c", c), ("methodName", .str meth), ("args", args)])

/-- The classes imported by `clojure.core`'s `ns` bootstrap. -/
def ARun.importJavaLang : ARun Unit := do
  let names := ["Object", "String", "Character", "Boolean", "Byte", "Short", "Integer", "Long",
                "Float", "Double", "Number", "Math", "System", "Class", "Throwable", "Exception",
                "RuntimeException", "Iterable", "Comparable", "CharSequence", "StringBuilder",
                "Thread", "Void", "Package", "Cloneable", "AutoCloseable", "StackTraceElement"]
  for n in names do
    ARun.importClass n ("java.lang." ++ n)

partial def ARun.hostParse (analyze : Value → ARun Value) (form : Value) : ARun Value := do
  let op ← StateT.lift (Clj.firstV form)
  if identicalV op (.sym "new") then
    let cls ← StateT.lift (Clj.secondV form)
    let rest ← StateT.lift (Clj.nextV (← StateT.lift (Clj.nextV form)))
    let args ← StateT.lift (Clj.seqList rest)
    let ae ← args.mapM analyze
    pure (.jobj "clojure.lang.Compiler.NewExpr"
      [("c", cls), ("args", .vec ae), ("line", .long 0), ("column", .long 0)])
  else
    let target ← StateT.lift (Clj.secondV form)
    let member ← StateT.lift (Clj.thirdV form)
    let staticT := isClassSymbol target
    let targetExpr ← if staticT then pure target else analyze target
    match member with
    | .lst (m :: args) =>
        let ae ← args.mapM analyze
        pure (.jobj "clj.lean.HostMethod"
          [("target", targetExpr), ("static", .bool staticT), ("member", m), ("args", .vec ae)])
    | _ =>
        let mname := valueString (symbolField member "name")
        if mname == "alterMeta" || mname == "alterRoot" || mname == "startsWith" ||
           mname == "substring" || mname == "getResourceAsStream" || mname == "shiftLeft" ||
           mname == "addMethod" || mname == "setMeta" || mname == "getResources" ||
           mname == "contains" then
          let rest ← StateT.lift (Clj.nextV (← StateT.lift (Clj.nextV (← StateT.lift (Clj.nextV form)))))
          let args ← StateT.lift (Clj.seqList rest)
          let ae ← args.mapM analyze
          pure (.jobj "clj.lean.HostMethod"
            [("target", targetExpr), ("static", .bool staticT), ("member", member), ("args", .vec ae)])
        else
          pure (.jobj "clj.lean.HostMember"
            [("target", targetExpr), ("static", .bool staticT), ("member", member)])

def ARun.findNamespace (sym : Value) : ARun Value := do
  let st ← get
  match symKey? sym with
  | some k => pure ((wfind? st.world.namespaces k).getD .nil)
  | none => pure .nil

def ARun.getCurrentNS : ARun Value := do
  let st ← get
  match wfind? st.world.namespaces st.currentNSName with
  | some ns => pure ns
  | none =>
      let ns := namespaceNew (symbolNew none st.currentNSName)
      let st' := { st with nsMappings := st.nsMappings ++ [(st.currentNSName, Value.mapv [])] }
      set { st' with world := { st'.world with
        namespaces := st'.world.namespaces ++ [(st.currentNSName, ns)] } }
      pure ns

/-- Namespace lookup over both the namespace object's mapping reference and the compiler's
authoritative `nsMappings` table. This lets classes and Vars share one visible mapping even
while the two storage representations are being reconciled. -/
def ARun.namespaceGetMappingV (ns sym : Value) : ARun Value := do
  let ref0 := (jget? ns "mappings").getD .nil
  let cur := (jget? ref0 "value").getD .nil
  let r ← Clj.getV cur sym
  if !identicalV r .nil then pure r
  else
    let st ← get
    let n := (namespaceNameOf ns).getD ""
    match wfind? st.nsMappings n with
    | some m => Clj.getV m sym
    | none => pure .nil

def ARun.namespaceFindInternedV (ns sym : Value) : ARun Value := do
  let r ← ARun.namespaceGetMappingV ns sym
  match r with
  | .jobj "clojure.lang.Var" _ => pure r
  | _ => pure .nil

def ARun.defineVar (symName : String) (root : Value) : ARun Value := do
  let nsV ← ARun.getCurrentNS
  let symV := symbolNew none symName
  let v0 := varNew nsV symV
  let v1 ← jset v0 "root" root
  ARun.storeVar v1

/-- Intern a Var in an arbitrary namespace, creating the namespace if needed. -/
def ARun.defineVarIn (nsName symName : String) (root : Value) : ARun Value := do
  let st ← get
  set { st with currentNSName := nsName }
  let _ ← ARun.getCurrentNS
  let v ← ARun.defineVar symName root
  let st' ← get
  set { st' with currentNSName := st.currentNSName }
  pure v

def ARun.installHostStubs : ARun Unit := do
  for n in ["print-sequential", "print-object", "pr-on", "print-ctor", "print-dup",
            "print-integer", "print-ratio", "print-bigint", "print-bigdec",
            "print-prefix-map", "print-map", "extend", "assert-same-protocol",
            "-reset-methods"] do
    let root := if n == "extend" || n == "assert-same-protocol" || n == "-reset-methods" then
      Value.jobj "clj.lean.HostBoundaryFn" [("name", .str n)]
    else .nil
    let _ ← ARun.defineVar n root
    pure ()

/-- The bootstrap `in-ns`/thread-binding form is host initialization, not ordinary core
evaluation. Model it explicitly and record the boundary instead of pretending to execute the
locking/thread-binding host code. -/
def ARun.bootstrapHost : ARun Unit := do
  let st ← get
  set { st with currentNSName := "clojure.core", loadedResources := st.loadedResources ++ ["host:core-bootstrap"] }

/-- Static state that `RT.init` installs before `core.clj` is loaded. -/
def ARun.bootstrapRT : ARun Unit := do
  let _ ← ARun.defineVar "*unchecked-math*" (.bool false)
  let _ ← ARun.defineVar "*warn-on-reflection*" (.bool false)
  let _ ← ARun.defineVar "*assert*" (.bool true)
  let _ ← ARun.defineVar "*read-eval*" (.bool true)
  let _ ← ARun.defineVar "*allow-unresolved-vars*" (.bool false)
  let _ ← ARun.defineVar "*compile-files*" (.bool false)
  let _ ← ARun.defineVar "*print-readably*" (.bool true)
  let nsV ← ARun.getCurrentNS
  let _ ← ARun.defineVar "*ns*" nsV
  let _ ← ARun.defineVar "*in*" (.jobj "java.io.Reader" [])
  let _ ← ARun.defineVar "*out*" (.jobj "java.io.Writer" [])
  let _ ← ARun.defineVar "*err*" (.jobj "java.io.Writer" [])
  let _ ← ARun.defineVar "*file*" (.str "NO_SOURCE_FILE")
  let _ ← ARun.defineVar "*1" .nil
  let _ ← ARun.defineVar "*2" .nil
  let _ ← ARun.defineVar "*3" .nil
  let _ ← ARun.defineVar "*e" .nil
  let _ ← ARun.defineVar "*print-length*" .nil
  let _ ← ARun.defineVar "*print-level*" .nil
  let _ ← ARun.defineVar "*print-meta*" (.bool false)
  let _ ← ARun.defineVar "*print-dup*" (.bool false)
  let _ ← ARun.defineVar "*agent*" .nil
  let _ ← ARun.defineVar "*flush-on-newline*" (.bool true)
  let _ ← ARun.defineVar "*command-line-args*" .nil
  let _ ← ARun.defineVar "*compile-path*" (.str "classes")
  let _ ← ARun.defineVar "*compiler-options*" (.mapv [])
  let _ ← ARun.defineVar "*data-readers*" (.mapv [])
  let _ ← ARun.defineVar "*default-data-reader-fn*" .nil
  let _ ← ARun.defineVar "*source-path*" (.str "NO_SOURCE_PATH")
  let _ ← ARun.defineVar "*use-context-classloader*" (.bool true)
  let _ ← ARun.defineVar "*loaded-libs*" (.setv [])
  let _ ← ARun.defineVar "*loading-verbose*" (.bool true)
  let _ ← ARun.defineVar "*deserialize-code*" .nil
  let _ ← ARun.defineVar "load-file" .nil
  let _ ← ARun.defineVar "extend" .nil
  let _ ← ARun.defineVar "satisfies?" .nil
  let _ ← ARun.defineVar "inst-ms*" .nil
  let _ ← ARun.defineVar "assert-same-protocol" .nil
  let _ ← ARun.defineVar "-cache-protocol-fn" .nil
  let _ ← ARun.defineVar "-reset-methods" .nil
  let _ ← ARun.defineVar "in-ns" .nil
  let _ ← ARun.defineVarIn "jio" "reader" .nil
  let _ ← ARun.defineVarIn "jio" "writer" .nil
  let _ ← ARun.defineVarIn "jio" "copy" .nil
  let _ ← ARun.defineVarIn "clojure.instant" "read-instant-date" .nil
  let _ ← ARun.defineVarIn "clojure.uuid" "default-uuid-reader" .nil
  ARun.importClass "BigInteger" "java.math.BigInteger"
  ARun.importClass "BigDecimal" "java.math.BigDecimal"
  for n in ["ISeq", "IPersistentMap", "IPersistentVector", "IPersistentSet",
            "IPersistentCollection", "IObj", "IFn", "Associative", "Counted", "Indexed",
            "MapEntry", "IExceptionInfo", "RT", "Compiler"] do
    ARun.importClass n ("clojure.lang." ++ n)
  for n in ["BlockingQueue", "ExecutorService", "Future", "TimeUnit", "ConcurrentHashMap",
            "AtomicReference", "AtomicLong", "AtomicInteger"] do
    ARun.importClass n ("java.util.concurrent." ++ n)

def cellOwner (cell : Value) : String :=
  match jget? cell "owner" with
  | some (.str s) => s
  | _ => ""

def ARun.atomicGet (cell : Value) : ARun Value := do
  let st ← get
  pure ((wfind? st.nsMappings (cellOwner cell)).getD (.mapv []))

def ARun.atomicSet (cell v : Value) : ARun Value := do
  let st ← get
  let key := cellOwner cell
  set { st with nsMappings := wassoc st.nsMappings key v }
  pure .nil

def ARun.atomicCompareAndSet (cell expected new : Value) : ARun Value := do
  let st ← get
  let key := cellOwner cell
  let cur := (wfind? st.nsMappings key).getD (.mapv [])
  if equiv cur expected then
    set { st with nsMappings := wassoc st.nsMappings key new }
    pure (.bool true)
  else pure (.bool false)

def ARun.addMacro (name : String) (expansion : Value) : ARun Value := do
  let nsV := (← ARun.getCurrentNS)
  let st ← get
  let symV := symbolNew none name
  let v0 := varNew nsV symV
  let v1 ← jset v0 "macro" (.bool true)
  let v2 ← jset v1 "isPublic" (.bool true)
  let v3 ← jset v2 "expansion" expansion
  let v4 ← jset v3 "root" expansion
  let key := st.currentNSName ++ "/" ++ name
  let map := namespaceMappings nsV
  let map' ← Clj.assocV map symV v4
  let cell ← jset nsV "mappings"
    (.jobj "java.util.concurrent.atomic.AtomicReference"
      [("value", map'), ("owner", .str st.currentNSName)])
  let st' := { st with nsMappings := wassoc st.nsMappings st.currentNSName map' }
  set { st' with world := { st'.world with
    vars := wassoc st'.world.vars key v4
    namespaces := wassoc st'.world.namespaces st.currentNSName cell } }
  pure v4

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
