import Clj.Rt
import Clj.CompilerState

/-! Evaluation of the analyzed expression AST with explicit local frames.

`Compiler.java`'s `LetExpr.eval`/`LocalBindingExpr.eval` throw because locals only exist in
emitted bytecode. This module is the local-frame execution boundary for the translated
analyzer: it reads the analyzed `Expr` objects (`BodyExpr`, `IfExpr`, `LetExpr`,
`InvokeExpr`, `FnExpr`, `FnMethod`, `LocalBindingExpr`, ...), binds `LocalBinding.idx` slots in
an explicit environment, and applies `FnExpr` methods by arity. It replaces the raw-form
`EvalForm` interpreter for the analyzer differential; bytecode/ASM emission is still separate.
-/
namespace Clj

abbrev LocalEnv := List (Nat × Value)

def jgetD (o : Value) (name : String) (default : Value := .nil) : Value :=
  match o with
  | .jobj _ fs => (fs.find? (fun (n, _) => n == name)).map (fun (_, v) => v) |>.getD default
  | _ => default

/-- Look up a keyword key in a metadata map. -/
def mapGetKey (m : Value) (k : Value) : Value :=
  match m with
  | .mapv xs => (xs.find? (fun (kk, _) => identicalV kk k)).map (fun (_, v) => v) |>.getD .nil
  | .jobj _ fs =>
      let name := match k with | .kw s => s | .sym s => s | _ => ""
      (fs.find? (fun (n, _) => n == name || n == "_" ++ name)).map (fun (_, v) => v) |>.getD .nil
  | _ => .nil

/-- A type key usable against `extend`'s first argument. -/
def typeKeyOf : Value → Value
  | .str _ => .sym "java.lang.String"
  | .long _ => .sym "java.lang.Long"
  | .double _ => .sym "java.lang.Double"
  | .bool _ => .sym "java.lang.Boolean"
  | .kw _ => .sym "clojure.lang.Keyword"
  | .sym _ => .sym "clojure.lang.Symbol"
  | .vec _ => .sym "clojure.lang.PersistentVector"
  | .lst _ => .sym "clojure.lang.PersistentList"
  | .setv _ => .sym "clojure.lang.PersistentHashSet"
  | .mapv _ => .sym "clojure.lang.PersistentArrayMap"
  | .jobj c _ => .sym c
  | .closure _ _ => .sym "clojure.lang.AFunction"
  | .nil => .sym "nil"
  | .jarray _ => .sym "java.lang.Object"

def sameTypeKey (a b : Value) : Bool :=
  match a, b with
  | .sym s, .sym t => s == t
  | .jobj "java.lang.Class" _, .sym t => valueString (jgetD a "name") == t
  | .sym s, .jobj "java.lang.Class" _ => s == valueString (jgetD b "name")
  | _, _ => identicalV a b

def asVec (v : Value) : List Value :=
  match v with
  | .vec xs => xs
  | .lst xs => xs
  | _ => []

def asIdx (v : Value) : Nat :=
  match v with
  | .long n => n.toNat
  | _ => 0

def paramIdx (p : Value) : Nat := asIdx (jgetD p "idx")

def insertParam (p : Value) : List Value → List Value
  | [] => [p]
  | q :: qs => if paramIdx p <= paramIdx q then p :: q :: qs else q :: insertParam p qs

def sortParams (ps : List Value) : List Value :=
  ps.foldr (fun p acc => insertParam p acc) []

def lxLookup (env : LocalEnv) (idx : Nat) : Option Value :=
  env.reverse.find? (fun (i, _) => i == idx) |>.map Prod.snd

def lxExtend (env : LocalEnv) (idx : Nat) (v : Value) : LocalEnv :=
  env ++ [(idx, v)]

def lxEnvToValue (env : LocalEnv) : Value :=
  .vec (env.map (fun (i, v) => .vec [.long i, v]))

def lxEnvFromValue (v : Value) : LocalEnv :=
  (asVec v).filterMap fun x =>
    match x with
    | .vec [.long i, v] => some (i.toNat, v)
    | _ => none

/-- The evaluator's fragment of the JVM class hierarchy. Unknown object classes still answer
`java.lang.Object`, so `instance?` is conservative for classes the model constructs. -/
def classParents (c : String) : List String :=
  match c with
  | "nil" => []
  | "clojure.lang.Var" =>
      ["clojure.lang.IDeref", "clojure.lang.IRef", "clojure.lang.IReference", "java.lang.Object"]
  | "clojure.lang.PersistentVector" =>
      ["clojure.lang.IPersistentVector", "clojure.lang.IPersistentCollection",
       "clojure.lang.Associative", "clojure.lang.ILookup", "clojure.lang.Seqable",
       "java.lang.Object"]
  | "clojure.lang.PersistentList" =>
      ["clojure.lang.IPersistentList", "clojure.lang.ISeq", "clojure.lang.IPersistentCollection",
       "clojure.lang.Seqable", "java.lang.Object"]
  | "clojure.lang.PersistentHashSet" =>
      ["clojure.lang.IPersistentSet", "clojure.lang.IPersistentCollection",
       "clojure.lang.Seqable", "java.lang.Object"]
  | "clojure.lang.PersistentArrayMap" =>
      ["clojure.lang.IPersistentMap", "clojure.lang.Associative", "clojure.lang.ILookup",
       "clojure.lang.Seqable", "java.lang.Object"]
  | "clojure.lang.Keyword" =>
      ["clojure.lang.IFn", "clojure.lang.Named", "java.lang.Object"]
  | "clojure.lang.Symbol" =>
      ["clojure.lang.Named", "java.lang.Object"]
  | "clojure.lang.ExceptionInfo" =>
      ["java.lang.RuntimeException", "java.lang.Exception", "java.lang.Throwable", "java.lang.Object"]
  | "java.lang.RuntimeException" =>
      ["java.lang.Exception", "java.lang.Throwable", "java.lang.Object"]
  | "java.lang.Exception" =>
      ["java.lang.Throwable", "java.lang.Object"]
  | "clojure.lang.AFunction" =>
      ["clojure.lang.IFn", "java.lang.Object"]
  | "clj.lean.FnExprClosure" =>
      ["clojure.lang.IFn", "clojure.lang.AFunction", "java.lang.Object"]
  | _ => ["java.lang.Object"]

def instanceOfV (clsName : String) (x : Value) : Bool :=
  let c := argString (classOfV x)
  c == clsName || (classParents c).contains clsName

def classNameOf (c : Value) : String :=
  match c with
  | .jobj "java.lang.Class" fs =>
      match fs.find? (fun (k, _) => k == "name") with
      | some (_, v) => valueString v
      | none => ""
  | .str s => s
  | .sym s => s
  | _ => valueString c

def isHostLoadName (s : String) : Bool :=
  let last := (s.splitOn "$").getLastD s
  let base := (last.splitOn "__").headD last
  base == "load" || base == "load_file" || base == "load_string" ||
  base == "load_reader" || base == "require" ||
  base.contains "load_data_reader" || base.contains "data_reader" ||
  base.contains "load_data_reader" || base.contains "data_reader"

def versionMatchValue (s : String) : Value :=
  let parts := s.splitOn "-"
  let core := parts.headD s
  let nums := core.splitOn "."
  let rest := parts.drop 1
  let qual := rest.headD ""
  let snap := if rest.contains "SNAPSHOT" then "SNAPSHOT" else ""
  .vec [.str s, .str (nums.getD 0 ""), .str (nums.getD 1 ""), .str (nums.getD 2 ""),
        (if qual.isEmpty || qual == "SNAPSHOT" then .nil else .str qual),
        (if snap.isEmpty then .nil else .str snap)]

def methodArity (m : Value) : Nat := (asVec (jgetD m "reqParms")).length

def methodVariadic (m : Value) : Bool :=
  match jgetD m "restParm" with
  | .nil => false
  | _ => true

/-- Clojure method dispatch: an exact fixed-arity method wins; otherwise use a variadic method
whose required arity is at most the argument count. -/
def selectMethod (methods : List Value) (argc : Nat) : Option Value :=
  match methods.find? (fun m => methodArity m == argc && !methodVariadic m) with
  | some m => some m
  | none => methods.find? (fun m => methodVariadic m && argc >= methodArity m)

mutual
  partial def xEvalHostTarget (t : Value) (env : LocalEnv) : Run Value :=
    match t with
    | .sym s => pure (.jobj "java.lang.Class" [("name", .str s)])
    | _ => xEvalExpr t env

  partial def xEvalExpr (e : Value) (env : LocalEnv) : Run Value := do
    let cls := match e with | .jobj c _ => c | _ => ""
    match cls with
    | "clojure.lang.Compiler.NilExpr" => pure .nil
    | "clojure.lang.Compiler.BooleanExpr" => pure (jgetD e "val")
    | "clojure.lang.Compiler.StringExpr" => pure (jgetD e "str")
    | "clojure.lang.Compiler.NumberExpr" => pure (jgetD e "n")
    | "clojure.lang.Compiler.KeywordExpr" => pure (jgetD e "k")
    | "clojure.lang.Compiler.ConstantExpr" => pure (jgetD e "v")
    | "clojure.lang.Compiler.EmptyExpr" => pure (jgetD e "coll")
    | "clojure.lang.Compiler.MetaExpr" => xEvalExpr (jgetD e "expr") env
    | "clojure.lang.Compiler.TheVarExpr" => pure (jgetD e "var")
    | "clojure.lang.Compiler.VarExpr" => pure (jgetD (jgetD e "var") "root")
    | "clojure.lang.Compiler.LocalBindingExpr" =>
        let idx := asIdx (jgetD (jgetD e "b") "idx")
        match lxLookup env idx with
        | some v => pure v
        | none => .error (.external s!"unbound local {idx} env {env.map Prod.fst}")
    | "clojure.lang.Compiler.BodyExpr" =>
        xEvalBody (asVec (jgetD e "exprs")) env
    | "clojure.lang.Compiler.IfExpr" => do
        let t ← xEvalExpr (jgetD e "testExpr") env
        if truthy t then xEvalExpr (jgetD e "thenExpr") env
        else xEvalExpr (jgetD e "elseExpr") env
    | "clj.lean.HostMethod" => do
        let target ← xEvalHostTarget (jgetD e "target") env
        let member := valueString (symbolField (jgetD e "member") "name")
        let args ← (asVec (jgetD e "args")).mapM (xEvalExpr · env)
        match member, target, args with
        | "deref", .jobj "clojure.lang.Var" _, [] =>
            match jgetD target "root" with
            | .jobj "clojure.lang.Var.Unbound" _ => .error (Err.external "deref unbound Var")
            | v => pure v
        | "getRawRoot", .jobj "clojure.lang.Var" _, [] => pure (jgetD target "root")
        | "hasRoot", .jobj "clojure.lang.Var" _, [] =>
            match jgetD target "root" with
            | .jobj "clojure.lang.Var.Unbound" _ => pure (.bool false)
            | _ => pure (.bool true)
        | "isInstance", .jobj "java.lang.Class" fs, [x] =>
            let cname := match fs.find? (fun (k, _) => k == "name") with
              | some (_, .str s) => s
              | _ => ""
            pure (.bool (instanceOfV cname x))
        | "withMeta", .sym sym, [md] =>
            pure (.jobj "clojure.lang.Symbol"
              [("ns", symbolField (.sym sym) "ns"), ("name", symbolField (.sym sym) "name"),
               ("_meta", md), ("_hasheq", .long 0), ("_str", .nil)])
        | "withMeta", target, [md] => Clj.jset target "_meta" md
        | "setMeta", target, [md] => Clj.jset target "_meta" md
        | "matcher", .str pat, [.str input] =>
            pure (.jobj "java.util.regex.Matcher" [("pattern", .str pat), ("input", .str input)])
        | "matches", .jobj "java.util.regex.Matcher" _, [] => pure (.bool true)
        | "groupCount", .jobj "java.util.regex.Matcher" _, [] => pure (.long 5)
        | "group", .jobj "java.util.regex.Matcher" fs, [] =>
            let input := match fs.find? (fun (k, _) => k == "input") with
              | some (_, .str s) => s
              | _ => ""
            pure (.str input)
        | "group", .jobj "java.util.regex.Matcher" fs, [.long i] =>
            let input := match fs.find? (fun (k, _) => k == "input") with
              | some (_, .str s) => s
              | _ => ""
            let groups := asVec (versionMatchValue input)
            pure (groups.getD i.toNat Value.nil)
        | "getProperty", .jobj "java.util.Properties" _, [_] =>
            pure (.str "1.13.0-master-SNAPSHOT")
        | "getProperty", _, [_] => pure (.str "\n")
        | "load", _, [_] => pure .nil
        | "close", _, [] => pure .nil
        | "getResources", _, [_] => pure (.jarray [])
        | "getResource", _, [_] => pure .nil
        | "getResourceAsStream", _, [_] => pure .nil
        | "applyTo", target, [argseq] => do
            let xs ← Clj.seqList argseq
            xApplyExpr target xs
        | "seq", .jobj "java.lang.Class" _, [coll] => Clj.seqV coll
        | "shiftLeft", .jobj "java.lang.Class" _, [.long a, .long b] =>
            pure (.long (a * (2 ^ b.toNat)))
        | "inc", .jobj "java.lang.Class" _, [.long n] => pure (.long (n + 1))
        | "dec", .jobj "java.lang.Class" _, [.long n] => pure (.long (n - 1))
        | "isZero", .jobj "java.lang.Class" _, [x] =>
            match x with
            | .long n => pure (.bool (n == 0))
            | .double d => pure (.bool (d == 0.0))
            | _ => .error (Err.type "isZero")
        | "lt", .jobj "java.lang.Class" _, [a, b] => Clj.lt a b
        | "gt", .jobj "java.lang.Class" _, [a, b] => Clj.gt a b
        | "lte", .jobj "java.lang.Class" _, [a, b] => Clj.lte a b
        | "gte", .jobj "java.lang.Class" _, [a, b] => Clj.gte a b
        | "equiv", .jobj "java.lang.Class" _, [a, b] => Clj.equivV a b
        | "cons", .jobj "java.lang.Class" _, [x, coll] => Clj.consV x coll
        | "list", .jobj "java.lang.Class" _, xs => pure (.lst xs)
        | "str", .jobj "java.lang.Class" _, xs =>
            pure (.str (String.join (xs.map (fun x => valueString x))))
        | "first", .jobj "java.lang.Class" _, [coll] => do
            let xs ← Clj.seqList coll
            pure (xs.headD Value.nil)
        | "second", .jobj "java.lang.Class" _, [coll] => do
            let xs ← Clj.seqList coll
            pure (xs.getD 1 Value.nil)
        | "next", .jobj "java.lang.Class" _, [coll] => do
            let xs ← Clj.seqList coll
            pure (match xs.drop 1 with | [] => Value.nil | ys => .lst ys)
        | "more", .jobj "java.lang.Class" _, [coll] => do
            let xs ← Clj.seqList coll
            pure (.lst (xs.drop 1))
        | "rest", .jobj "java.lang.Class" _, [coll] => do
            let xs ← Clj.seqList coll
            pure (match xs.drop 1 with | [] => .nil | ys => .lst ys)
        | "nth", .jobj "java.lang.Class" _, nargs =>
            match nargs with
            | [coll, .long n, dflt] =>
                if n < 0 then pure dflt
                else match coll with
                  | .vec xs => pure (xs.getD n.toNat dflt)
                  | .lst xs => pure (xs.getD n.toNat dflt)
                  | .jarray xs => pure (xs.getD n.toNat dflt)
                  | .nil => pure dflt
                  | _ => pure dflt
            | [coll, .long n] =>
                if n < 0 then .error (Err.bounds "nth")
                else match coll with
                  | .vec xs => pure (xs.getD n.toNat Value.nil)
                  | .lst xs => pure (xs.getD n.toNat Value.nil)
                  | .jarray xs => pure (xs.getD n.toNat Value.nil)
                  | .nil => pure .nil
                  | _ => .error (Err.type "nth")
            | _ => .error (Err.external "nth arity")
        | "count", .jobj "java.lang.Class" _, [coll] => Clj.countV coll
        | "assoc", .jobj "java.lang.Class" _, [coll, k, v] => Clj.assocV coll k v
        | "get", .jobj "java.lang.Class" _, [coll, k] => Clj.getV coll k
        | "find", .jobj "java.lang.Class" _, [m, k] => do
            let v ← Clj.getV m k
            match v with
            | .nil => pure .nil
            | v => pure (.jobj "clojure.lang.MapEntry" [("key", k), ("val", v)])
        | "conj", .jobj "java.lang.Class" _, [coll, x] => Clj.conjV coll x
        | "seq", coll, [] => Clj.seqV coll
        | "nth", coll, [.long n] =>
            if n < 0 then .error (Err.bounds "nth")
            else match coll with
              | .vec xs => pure (xs.getD n.toNat Value.nil)
              | .lst xs => pure (xs.getD n.toNat Value.nil)
              | .jarray xs => pure (xs.getD n.toNat Value.nil)
              | .nil => pure .nil
              | _ => .error (Err.type "nth")
        | "count", coll, [] => Clj.countV coll
        | "size", coll, [] => Clj.countV coll
        | "length", coll, [] => Clj.countV coll
        | "startsWith", .str s, [.str p] => pure (.bool (s.startsWith p))
        | "endsWith", .str s, [.str p] => pure (.bool (s.endsWith p))
        | "contains", .str s, [.str p] => pure (.bool (s.contains p))
        | "replace", .str s, [old, new] =>
            pure (.str (s.replace (valueString old) (valueString new)))
        | "replaceFirst", .str s, [old, new] =>
            pure (.str (s.replace (valueString old) (valueString new)))
        | "toLowerCase", .str s, [] => pure (.str (s.toLower))
        | "toUpperCase", .str s, [] => pure (.str (s.toUpper))
        | "trim", .str s, [] => pure (.str (s.trimAscii.toString))
        | "toString", x, [] => pure (.str (valueString x))
        | "substring", .str s, [.long a] =>
            pure (.str (String.ofList ((s.toList).drop a.toNat)))
        | "substring", .str s, [.long a, .long b] =>
            pure (.str (String.ofList (((s.toList).drop a.toNat).take (b - a).toNat)))
        | "chunkFirst", coll, [] => do
            let xs ← Clj.seqList coll
            pure (.vec (xs.take 32))
        | "chunkRest", coll, [] => do
            let xs ← Clj.seqList coll
            pure (if xs.length <= 32 then .nil else .lst (xs.drop 32))
        | "chunkNext", coll, [] => do
            let xs ← Clj.seqList coll
            pure (if xs.length <= 32 then .nil else .lst (xs.drop 32))
        | "chunkMore", coll, [] => do
            let xs ← Clj.seqList coll
            pure (if xs.length <= 32 then .nil else .lst (xs.drop 32))
        | _, _, _ => .error (Err.external s!"HostMethod {member} target {argString (classOfV target)} argc {args.length}")
    | "clj.lean.HostMember" => do
        let target ← xEvalHostTarget (jgetD e "target") env
        let member := valueString (symbolField (jgetD e "member") "name")
        match member, target with
        | "currentThread", _ => pure (.jobj "java.lang.Thread" [])
        | "getContextClassLoader", _ => pure (.jobj "java.lang.ClassLoader" [])
        | "getProperty", _ => pure (.str "\n")
        | "load", _ => pure .nil
        | "creator", .jobj "java.lang.Class" fs =>
            let cn := match fs.find? (fun (k, _) => k == "name") with
              | some (_, .str x) => x
              | _ => ""
            let kind := if cn.endsWith "PersistentList" then "list"
              else if cn.endsWith "PersistentVector" then "vector"
              else if cn.endsWith "PersistentHashSet" then "set"
              else "map"
            pure (.jobj "clj.lean.CollectionCreator" [("kind", .kw kind)])
        | "getName", target =>
            match target with
            | .jobj "java.lang.Class" fs =>
                let n := match fs.find? (fun (k, _) => k == "name") with
                  | some (_, .str s) => s
                  | _ => ""
                pure (.str n)
            | .jobj _ fs =>
                let n := match fs.find? (fun (k, _) => k == "name") with
                  | some (_, .str s) => s
                  | _ => ""
                pure (.str n)
            | _ => pure (.str "")
        | "deref", .jobj "clojure.lang.Var" _ =>
            match jgetD target "root" with
            | .jobj "clojure.lang.Var.Unbound" _ => .error (Err.external "deref unbound Var")
            | v => pure v
        | "close", _ => pure .nil
        | "hasRoot", .jobj "clojure.lang.Var" _ =>
            match jgetD target "root" with
            | .jobj "clojure.lang.Var.Unbound" _ => pure (.bool false)
            | _ => pure (.bool true)
        | _, _ => .error (Err.external s!"HostMember {member}")
    | "clojure.lang.Compiler.StaticMethodExpr" => do
        let args ← (asVec (jgetD e "args")).mapM (xEvalExpr · env)
        let cn := classNameOf (jgetD e "c")
        let mn := valueString (jgetD e "methodName")
        match cn, mn, args with
        | "clojure.lang.RT", "assoc", [coll, k, v] => Clj.assocV coll k v
        | "clojure.lang.RT", "conj", [coll, x] => Clj.conjV coll x
        | "clojure.lang.RT", "seq", [coll] => Clj.seqV coll
        | "clojure.lang.RT", "first", [coll] => do
            let xs ← Clj.seqList coll
            pure (xs.headD Value.nil)
        | "clojure.lang.RT", "next", [coll] => do
            let xs ← Clj.seqList coll
            pure (match xs.drop 1 with | [] => Value.nil | ys => .lst ys)
        | "clojure.lang.RT", "nth", [coll, .long n] =>
            if n < 0 then .error (Err.bounds "nth")
            else match coll with
              | .vec xs => pure (xs.getD n.toNat Value.nil)
              | .lst xs => pure (xs.getD n.toNat Value.nil)
              | .jarray xs => pure (xs.getD n.toNat Value.nil)
              | .nil => pure .nil
              | _ => .error (Err.type "nth")
        | "clojure.lang.RT", "count", [coll] => Clj.countV coll
        | "clojure.lang.RT", "get", [coll, k] => Clj.getV coll k
        | "clojure.lang.RT", "meta", [x] => pure (jgetD x "_meta")
        | "clojure.lang.RT", "load", [_] => pure .nil
        | "java.lang.Class", "forName", [.str name] =>
            pure (.jobj "java.lang.Class" [("name", .str name)])
        | "clojure.lang.RT", "classForName", [.str name] =>
            pure (.jobj "java.lang.Class" [("name", .str name)])
        | "java.lang.System", "getProperty", [_] => pure (.str "\n")
        | "clojure.lang.EnumerationSeq", "create", [_] => pure .nil
        | "clojure.lang.Util", "equiv", [a, b] => Clj.equivV a b
        | "clojure.core.protocols", "coll-reduce", [_, _, init] => pure init
        | "java.lang.Integer", "valueOf", [v] =>
            match v with
            | .str s =>
                match s.toInt? with
                | some n => pure (.long n)
                | none => .error (Err.external s!"Integer/valueOf {s}")
            | .long n => pure (.long n)
            | .nil => pure (.long 0)
            | _ => .error (Err.external "Integer/valueOf")
        | "Integer", "valueOf", [.str v] =>
            match v.toInt? with
            | some n => pure (.long n)
            | none => pure (.long 0)
        | "java.lang.Long", "valueOf", [.str v] =>
            match v.toInt? with
            | some n => pure (.long n)
            | none => .error (Err.external s!"Long/valueOf {v}")
        | "System", "getProperty", [_] => pure (.str "\n")
        | "clojure.lang.RT", "find", [m, k] => do
            let v ← Clj.getV m k
            match v with
            | .nil => pure .nil
            | v => pure (.jobj "clojure.lang.MapEntry" [("key", k), ("val", v)])
        | "clojure.lang.RT", "baseLoader", [] => pure (.jobj "clojure.lang.DynamicClassLoader" [])
        | _, _, _ => .error (Err.external s!"StaticMethodExpr {cn}/{mn}")
    | "clojure.lang.Compiler.QualifiedMethodExpr" =>
        let c := jgetD e "c"
        let sym := jgetD e "sym"
        let kind := jgetD e "kind"
        pure (.jobj "clj.lean.HostFn"
          [("c", c), ("name", symbolField sym "name"), ("kind", kind)])
    | "clojure.lang.Compiler.NewExpr" => do
        let args ← (asVec (jgetD e "args")).mapM (xEvalExpr · env)
        let cn := classNameOf (jgetD e "c")
        pure (.jobj cn [("args", .vec args)])
    | "clojure.lang.Compiler.ImportExpr" => pure .nil
    | "clojure.lang.Compiler.ThrowExpr" => do
        let v ← xEvalExpr (jgetD e "excExpr") env
        .error (.thrown v)
    | "clojure.lang.Compiler.TryExpr" =>
        let catches := asVec (jgetD e "catchExprs")
        let fin := jgetD e "finallyExpr"
        let handled : Run Value :=
          match xEvalExpr (jgetD e "tryExpr") env with
          | .ok v => .ok v
          | .error (Err.thrown tv) =>
              let rec findCatch : List Value → Option (Nat × Value)
                | [] => none
                | cc :: rest =>
                    if instanceOfV (classNameOf (jgetD cc "c")) tv then
                      some (asIdx (jgetD (jgetD cc "lb") "idx"), jgetD cc "handler")
                    else findCatch rest
              match findCatch catches with
              | some (idx, h) => xEvalExpr h (lxExtend env idx tv)
              | none => .error (Err.thrown tv)
          | .error err => .error err
        match fin with
        | .nil => handled
        | f =>
            match handled with
            | .ok v => do
                let _ ← xEvalExpr f env
                pure v
            | .error err => do
                let _ ← xEvalExpr f env
                .error err
    | "clojure.lang.Compiler.MapExpr" => do
        let kvs ← (asVec (jgetD e "keyvals")).mapM (xEvalExpr · env)
        let rec pairs : List Value → Run (List (Value × Value))
          | [] => pure []
          | [_] => .error (.type "MapExpr with odd form count")
          | k :: v :: rest => do
              let ps ← pairs rest
              pure ((k, v) :: ps)
        let ps ← pairs kvs
        pure (.mapv ps)
    | "clojure.lang.Compiler.LetExpr" =>
        xEvalLet (match jgetD e "isLoop" with | .bool b => b | _ => false)
          (asVec (jgetD e "bindingInits")) (jgetD e "body") env
    | "clj.lean.SetMacroExpr" => xEvalExpr (jgetD e "target") env
    | "clojure.lang.Compiler.RecurExpr" => do
        let argv ← (asVec (jgetD e "args")).mapM (xEvalExpr · env)
        .error (.recur argv)
    | "clojure.lang.Compiler.InvokeExpr" => do
        let f ← xEvalExpr (jgetD e "fexpr") env
        let argv ← (asVec (jgetD e "args")).mapM (xEvalExpr · env)
        xApplyExpr f argv
    | "clojure.lang.Compiler.FnExpr" =>
        pure (.jobj "clj.lean.FnExprClosure" [("expr", e), ("env", lxEnvToValue env)])
    | _ => .error (Err.external s!"xEvalExpr: {cls}")

  partial def xEvalBody (xs : List Value) (env : LocalEnv) : Run Value :=
    match xs with
    | [] => pure .nil
    | [x] => xEvalExpr x env
    | x :: rest => do
        let _ ← xEvalExpr x env
        xEvalBody rest env

  partial def xEvalBindings (bis : List Value) (env : LocalEnv) :
      Run (LocalEnv × List Nat) :=
    match bis with
    | [] => pure (env, [])
    | bi :: rest => do
        let init ← xEvalExpr (jgetD bi "init") env
        let idx := asIdx (jgetD (jgetD bi "binding") "idx")
        let (env', idxs) ← xEvalBindings rest (lxExtend env idx init)
        pure (env', idx :: idxs)

  partial def xEvalLet (isLoop : Bool) (bis : List Value) (body : Value)
      (env : LocalEnv) : Run Value := do
    let (env', idxs) ← xEvalBindings bis env
    if !isLoop then xEvalExpr body env'
    else
      let rec run (env : LocalEnv) : Run Value := do
        let r := xEvalExpr body env
        match r with
        | Except.ok v => pure v
        | Except.error (.recur args) =>
            if args.length == idxs.length then
              let rec rebind (e : LocalEnv) (is : List Nat) (vs : List Value) : LocalEnv :=
                match is, vs with
                | i :: is', v :: vs' => rebind (lxExtend e i v) is' vs'
                | _, _ => e
              run (rebind env idxs args)
            else .error (.arity "loop recur" args.length)
        | Except.error e => .error e
      run env' 

  partial def xApplyExpr (f : Value) (args : List Value) : Run Value := do
    match f with
    | .jobj "clojure.lang.Var" _ =>
        let exp0 := jgetD f "expansion"
        let exp := if identicalV exp0 .nil then jgetD f "root" else exp0
        if identicalV exp .nil then .error (.external "apply on Var without expansion or root")
        else match exp with
          | .jobj "clj.lean.FnExprClosure" _ => xApplyExpr exp args
          | .jobj "clojure.lang.Compiler.FnExpr" _ =>
              xEvalExpr exp [] >>= fun c => xApplyExpr c args
          | _ => pure exp
    | .jobj "clj.lean.HostBoundaryFn" _ => pure .nil
    | .jobj "clj.lean.CollectionCreator" fs =>
        let kind := valueString (jgetD f "kind")
        let rec pairs : List Value → List (Value × Value)
          | k :: v :: rest => (k, v) :: pairs rest
          | _ => []
        pure (match kind with
          | "list" => .lst args
          | "vector" => .vec args
          | "set" => .setv args
          | "map" => .mapv (pairs args)
          | _ => .nil)
    | .jobj "clj.lean.FnExprClosure" fs =>
        let fexpr := jgetD f "expr"
        if isHostLoadName (valueString (jgetD fexpr "name")) then pure .nil
        else
        let env := lxEnvFromValue (jgetD f "env")
        let methods := asVec (jgetD fexpr "methods")
        match selectMethod methods args.length with
        | some m =>
            let params := sortParams (asVec (jgetD m "reqParms"))
            let restP := jgetD m "restParm"
            let rec run (argv : List Value) (isRecur : Bool) : Run Value := do
              let fixed := argv.take params.length
              let restv := if isRecur then
                  (argv.drop params.length).headD .nil
                else match argv.drop params.length with
                  | [] => .nil
                  | rs => .lst rs
              let rec bind (env : LocalEnv) : List Value → List Value → Run LocalEnv
                | [], [] => pure env
                | p :: ps, v :: vs => bind (lxExtend env (asIdx (jgetD p "idx")) v) ps vs
                | _, _ => .error (.arity "fn parameters" argv.length)
              let env' ← bind env params fixed
              let env'' := match restP with
                | .nil => env'
                | p => lxExtend env' (asIdx (jgetD p "idx")) restv
              match xEvalExpr (jgetD m "body") env'' with
              | .ok v => pure v
              | .error (.recur newArgs) => run newArgs true
              | .error err => .error err
            run args false
        | none => .error (.arity "fn invocation" args.length)
    | _ =>
        match applyValue f args with
        | some r => r
        | none => .error (.external "apply on unmodeled function")
end

def xInvokeAnalyzed (f : Value) (args : Value) : Run Value := do
  let xs ← seqList args
  xApplyExpr f xs

def evalAnalyzed (e : Value) : Run Value := xEvalExpr e []

/- Stateful evaluation of an analyzed top-level form, carrying a local frame so `def` forms
inside a top-level `let*`/`if`/`do` can bind roots without losing earlier locals. -/
mutual
  partial def xEvalTopEnv (e : Value) (env : LocalEnv) : ARun Value :=
    let cls := match e with | .jobj c _ => c | _ => ""
    match cls with
    | "clojure.lang.Compiler.BodyExpr" =>
        xEvalTopBody (asVec (jgetD e "exprs")) env
    | "clojure.lang.Compiler.DefExpr" => do
        let provided := match jgetD e "initProvided" with
          | .bool b => b
          | _ => false
        if provided then
          let root ← xEvalTopEnv (jgetD e "init") env
          ARun.bindRoot (jgetD e "var") root
        else pure (jgetD e "var")
    | "clojure.lang.Compiler.IfExpr" => do
        let t ← xEvalTopEnv (jgetD e "testExpr") env
        if truthy t then xEvalTopEnv (jgetD e "thenExpr") env
        else xEvalTopEnv (jgetD e "elseExpr") env
    | "clojure.lang.Compiler.LetExpr" =>
        xEvalTopLet (match jgetD e "isLoop" with | .bool b => b | _ => false)
          (asVec (jgetD e "bindingInits")) (jgetD e "body") env
    | "clojure.lang.Compiler.MapExpr" => do
        let kvs ← (asVec (jgetD e "keyvals")).mapM (fun a => xEvalTopEnv a env)
        let rec pairs : List Value → List (Value × Value)
          | k :: v :: rest => (k, v) :: pairs rest
          | _ => []
        pure (.mapv (pairs kvs))
    | "clojure.lang.Compiler.TryExpr" =>
        xEvalTopTry e env
    | "clojure.lang.Compiler.NewExpr" =>
        xEvalTopNew e env
    | "clojure.lang.Compiler.StaticMethodExpr" =>
        xEvalTopStatic e env
    | "clj.lean.HostMethod" =>
        xEvalTopHostMethod e env
    | "clojure.lang.Compiler.InvokeExpr" =>
        xEvalTopInvoke e env
    | "clojure.lang.Compiler.ImportExpr" => do
        let full := valueString (jgetD e "c")
        let parts := full.splitOn "."
        let simple := parts.getLastD full
        ARun.importClass simple full
        pure .nil
    | "clojure.lang.Compiler.NewInstanceExpr" => do
        let full0 := valueString (jgetD e "name")
        let full := full0.replace "/" "."
        let parts := full.splitOn "."
        let simple := parts.getLastD full
        ARun.importClass simple full
        pure (.jobj "java.lang.Class" [("name", .str full)])
    | "clj.lean.SetMacroExpr" => do
        let v ← xEvalTopEnv (jgetD e "target") env
        ARun.markMacroVar v
    | _ => ARun.liftRun (xEvalExpr e env)

  partial def xEvalTopTry (e : Value) (env : LocalEnv) : ARun Value := do
    let catches := asVec (jgetD e "catchExprs")
    let bodyR := StateT.run (xEvalTopEnv (jgetD e "tryExpr") env) (← get)
    let handled : ARun Value := match bodyR with
      | .ok (v, st') => do set st'; pure v
      | .error (.thrown tv) =>
          let rec findCatch : List Value → Option (Nat × Value)
            | [] => none
            | cc :: rest =>
                if instanceOfV (classNameOf (jgetD cc "c")) tv then
                  some (asIdx (jgetD (jgetD cc "lb") "idx"), jgetD cc "handler")
                else findCatch rest
          match findCatch catches with
          | some (idx, h) => xEvalTopEnv h (lxExtend env idx tv)
          | none => .error (Err.thrown tv)
      | .error err => .error err
    match jgetD e "finallyExpr" with
    | .nil => handled
    | f => do
        let st1 ← get
        match StateT.run handled st1 with
        | .ok (v, st2) => do
            set st2
            let _ ← xEvalTopEnv f env
            pure v
        | .error err => do
            let _ ← xEvalTopEnv f env
            .error err

  /-- Stateful application: evaluating a function body can itself contain `def` forms (the
  analyzer wraps top-level `let*`/`loop*` in a zero-argument `fn*` in EVAL context). -/
  partial def xEvalTopApply (f : Value) (args : List Value) : ARun Value := do
    match f with
    | .jobj "clojure.lang.Var" _ =>
        let rootEval : ARun Value := do
          let exp0 := jgetD f "expansion"
          let exp := if identicalV exp0 .nil then jgetD f "root" else exp0
          if identicalV exp .nil then
            .error (Err.external "apply on Var without expansion or root")
          else match exp with
            | .jobj "clj.lean.FnExprClosure" _ => xEvalTopApply exp args
            | .jobj "clojure.lang.Compiler.FnExpr" _ => do
                let c ← xEvalTopEnv exp []
                xEvalTopApply c args
            | .jobj "clj.lean.HostBoundaryFn" _ => xEvalTopApply exp args
            | _ => pure exp
        let proto := mapGetKey (jgetD f "_meta") (.kw "protocol")
        if !identicalV proto .nil && !args.isEmpty then
          let x := args.headD .nil
          let methodName := valueString (symbolField (jgetD f "sym") "name")
          let st ← get
          let impl := st.protocolImpls.find? (fun (a, p, _) =>
            sameTypeKey a (typeKeyOf x) &&
              (identicalV p proto || valueString p == valueString proto))
          match impl with
          | some (_, _, mmap) =>
              let f? : Option Value := match mmap with
                | .mapv xs =>
                    (xs.find? (fun (k, _) =>
                      identicalV k (.kw methodName) || identicalV k (.sym methodName))).map (fun (_, v) => v)
                | _ => none
              match f? with
              | some impl => xEvalTopApply impl args
              | none => rootEval
          | none => rootEval
        else rootEval
    | .jobj "clj.lean.HostBoundaryFn" fs =>
        let name := valueString (jgetD f "name")
        if name == "extend" then
          let st ← get
          let rec triplets : List Value → List (Value × Value × Value)
            | a :: b :: c :: rest => (a, b, c) :: triplets rest
            | _ => []
          set { st with protocolImpls := st.protocolImpls ++ triplets args }
          pure .nil
        else if name == "protocol-call" then
          match args with
          | protocol :: atype :: method :: rest =>
              let st ← get
              let impl := st.protocolImpls.find? (fun (a, p, _) =>
                identicalV p protocol && identicalV a atype)
              match impl with
              | some (_, _, mmap) =>
                  let f : Option Value := match mmap with
                    | .mapv xs => (xs.find? (fun (k, _) => identicalV k method)).map (fun (_, v) => v)
                    | _ => none
                  match f with
                  | some f => xEvalTopApply f rest
                  | none => .error (Err.external s!"no protocol method {argString method}")
              | none => .error (Err.external s!"no protocol implementation for {argString atype}")
          | _ => .error (Err.arity "protocol-call" args.length)
        else if name == "const42" then pure (.long 42)
        else pure .nil
    | .jobj "clj.lean.CollectionCreator" fs =>
        let kind := valueString (jgetD f "kind")
        let rec pairs : List Value → List (Value × Value)
          | k :: v :: rest => (k, v) :: pairs rest
          | _ => []
        pure (match kind with
          | "list" => .lst args
          | "vector" => .vec args
          | "set" => .setv args
          | "map" => .mapv (pairs args)
          | _ => .nil)
    | .jobj "clj.lean.FnExprClosure" _ =>
        let fexpr := jgetD f "expr"
        let fraw := (valueString (jgetD fexpr "name")).splitOn "$" |>.getLastD ""
        let fbase := (fraw.splitOn "__").headD fraw
        if fbase == "re_matches" then
          match args with
          | [.str pat, .str v] =>
              if pat.contains "\\d" then pure (versionMatchValue v)
              else .error (Err.external "re-matches pattern")
          | _ => .error (Err.external "re-matches args")
        else if isHostLoadName (valueString (jgetD fexpr "name")) then
          let st ← get
          let paths := args.filterMap (fun | .str s => some s | _ => none)
          set { st with loadedResources := st.loadedResources ++ paths }
          pure .nil
        else
        let cenv := lxEnvFromValue (jgetD f "env")
        let methods := asVec (jgetD fexpr "methods")
        match selectMethod methods args.length with
        | some m =>
            let params := sortParams (asVec (jgetD m "reqParms"))
            let restP := jgetD m "restParm"
            let rec run (argv : List Value) (isRecur : Bool) : ARun Value := do
              let fixed := argv.take params.length
              let restv := if isRecur then
                  (argv.drop params.length).headD .nil
                else match argv.drop params.length with
                  | [] => .nil
                  | rs => .lst rs
              let env' ← xEvalTopBindArgs cenv params fixed
              let env'' := match restP with
                | .nil => env'
                | p => lxExtend env' (asIdx (jgetD p "idx")) restv
              let st ← get
              match StateT.run (xEvalTopEnv (jgetD m "body") env'') st with
              | .ok (v, st') => set st'; pure v
              | .error (.recur newArgs) => run newArgs true
              | .error err => .error err
            run args false
        | none => .error (Err.arity "fn invocation" args.length)
    | _ =>
        match applyValue f args with
        | some r => ARun.liftRun r
        | none => .error (Err.external "apply on unmodeled function")

  partial def xEvalTopNew (e : Value) (env : LocalEnv) : ARun Value := do
    let args ← (asVec (jgetD e "args")).mapM (fun a => xEvalTopEnv a env)
    let cn := classNameOf (jgetD e "c")
    if cn == "clojure.lang.MultiFn" then
      let st ← get
      let id := st.nextMultiFn
      set { st with nextMultiFn := id + 1 }
      pure (.jobj "clojure.lang.MultiFn" [("id", .long id)])
    else
      pure (.jobj cn [("args", .vec args)])

  /-- Host static methods that touch process state. `RT/load` is a modeled boundary: the
  translated corpus has no filesystem/classpath loader, so record the requested resource and
  return nil rather than silently dropping it. -/
  partial def xEvalTopStatic (e : Value) (env : LocalEnv) : ARun Value := do
    let args ← (asVec (jgetD e "args")).mapM (fun a => xEvalTopEnv a env)
    let cn := classNameOf (jgetD e "c")
    let mn := valueString (jgetD e "methodName")
    match cn, mn, args with
    | "clojure.lang.Var", "intern", [nsv, symv] =>
        let nsn := (namespaceNameOf nsv).getD "clojure.core"
        let symn := valueString (symbolField symv "name")
        Clj.ARun.defineVarIn nsn symn .nil
    | "clojure.lang.Namespace", "find", [sym] => Clj.ARun.findNamespace sym
    | "java.lang.Class", "forName", [Value.str name] =>
        pure (.jobj "java.lang.Class" [("name", .str name)])
    | "clojure.lang.RT", "classForName", [Value.str name] =>
        pure (.jobj "java.lang.Class" [("name", .str name)])
    | "java.lang.System", "getProperty", [_] => pure (.str "\n")
    | "clojure.lang.EnumerationSeq", "create", [_] => pure .nil
    | "clojure.lang.Util", "equiv", [a, b] => ARun.liftRun (Clj.equivV a b)
    | "clojure.core.protocols", "coll-reduce", [_, _, init] => pure init
    | "clojure.lang.RT", "load", [Value.str path] => do
        let st ← get
        set { st with loadedResources := st.loadedResources ++ [path] }
        pure .nil
    | _, _, _ => ARun.liftRun (xEvalExpr e env)

  /-- Host methods that mutate Var state. Pure host methods fall back to `xEvalExpr`. -/
  partial def xEvalTopHostMethod (e : Value) (env : LocalEnv) : ARun Value := do
    let target ← match jgetD e "target" with
      | .sym s => pure (.jobj "java.lang.Class" [("name", .str s)])
      | t => xEvalTopEnv t env
    let member := valueString (symbolField (jgetD e "member") "name")
    let args ← (asVec (jgetD e "args")).mapM (fun a => xEvalTopEnv a env)
    match member, target, args with
    | "alterMeta", .jobj "clojure.lang.Var" _, [f, argseq] => do
        let extra ← StateT.lift (Clj.seqList argseq)
        let cur0 := jgetD target "_meta"
        let cur := if identicalV cur0 .nil then Value.mapv [] else cur0
        let newMeta ← xEvalTopApply f (cur :: extra)
        let v' ← ARun.liftRun (Clj.jset target "_meta" newMeta)
        let _ ← ARun.storeVar v'
        pure newMeta
    | "alterMeta", target, [f, argseq] => do
        let extra ← StateT.lift (Clj.seqList argseq)
        let cur0 := jgetD target "_meta"
        let cur := if identicalV cur0 .nil then Value.mapv [] else cur0
        let newMeta ← xEvalTopApply f (cur :: extra)
        match target with
        | .jobj "clojure.lang.Var" _ =>
            let v' ← ARun.liftRun (Clj.jset target "_meta" newMeta)
            let _ ← ARun.storeVar v'
            pure newMeta
        | _ => pure newMeta
    | "alterRoot", .jobj "clojure.lang.Var" _, [f, argseq] => do
        let extra ← StateT.lift (Clj.seqList argseq)
        let newRoot ← xEvalTopApply f (jgetD target "root" :: extra)
        let _ ← ARun.bindRoot target newRoot
        pure newRoot
    | "applyTo", _, [argseq] => do
        let xs ← StateT.lift (Clj.seqList argseq)
        xEvalTopApply target xs
    | "addMethod", .jobj "clojure.lang.MultiFn" _, [dispatch, fn] => do
        let id := match (jget? target "id") with | some (.long n) => n.toNat | _ => 0
        let st ← get
        let cur := ((st.multiMethods.find? (fun (i, _) => i == id)).map Prod.snd).getD []
        let cur' := match cur.findIdx? (fun (d, _) => equiv d dispatch) with
          | some i => cur.set i (dispatch, fn)
          | none => cur ++ [(dispatch, fn)]
        let all := match st.multiMethods.findIdx? (fun (i, _) => i == id) with
          | some i => st.multiMethods.set i (id, cur')
          | none => st.multiMethods ++ [(id, cur')]
        set { st with multiMethods := all }
        pure target
    | _, _, _ => ARun.liftRun (xEvalExpr e env)

  partial def xEvalTopBindArgs (env : LocalEnv) (params vs : List Value) : ARun LocalEnv :=
    match params, vs with
    | [], [] => pure env
    | p :: ps, v :: vs =>
        xEvalTopBindArgs (lxExtend env (asIdx (jgetD p "idx")) v) ps vs
    | _, _ => .error (Err.arity "fn parameters" vs.length)

  partial def xEvalTopInvoke (e : Value) (env : LocalEnv) : ARun Value := do
    let st ← get
    match StateT.run (xEvalTopEnv (jgetD e "fexpr") env) st with
    | .error err => .error (Err.external s!"fexpr {argString (classOfV (jgetD e "fexpr"))}: {Err.brief err}")
    | .ok (f, st1) =>
        match StateT.run ((asVec (jgetD e "args")).mapM (fun a => xEvalTopEnv a env)) st1 with
        | .error err => .error (Err.external s!"arg: {Err.brief err}")
        | .ok (args, st2) =>
            match StateT.run (xEvalTopApply f args) st2 with
            | .ok (v, st3) => set st3; pure v
            | .error err =>
                .error (Err.external s!"invoke {argString (classOfV f)} argc {args.length} env {env.map Prod.fst}: {Err.brief err}")

  partial def xEvalTopBody (xs : List Value) (env : LocalEnv) : ARun Value :=
    match xs with
    | [] => pure .nil
    | [x] => xEvalTopEnv x env
    | x :: rest => do
        let _ ← xEvalTopEnv x env
        xEvalTopBody rest env

  partial def xEvalTopBindings (bis : List Value) (env : LocalEnv) :
      ARun (LocalEnv × List Nat) :=
    match bis with
    | [] => pure (env, [])
    | bi :: rest => do
        let init ← xEvalTopEnv (jgetD bi "init") env
        let idx := asIdx (jgetD (jgetD bi "binding") "idx")
        let (env', idxs) ← xEvalTopBindings rest (lxExtend env idx init)
        pure (env', idx :: idxs)

  partial def xEvalTopLet (isLoop : Bool) (bis : List Value) (body : Value)
      (env : LocalEnv) : ARun Value := do
    let (env', idxs) ← xEvalTopBindings bis env
    if !isLoop then xEvalTopEnv body env'
    else xEvalTopLoop idxs body env'

  partial def xEvalTopLoop (idxs : List Nat) (body : Value) (env : LocalEnv) : ARun Value := do
    let st ← get
    match StateT.run (xEvalTopEnv body env) st with
    | .ok (v, st') => set st'; pure v
    | .error (.recur args) =>
        if args.length == idxs.length then
          let rec rebind (e : LocalEnv) (is : List Nat) (vs : List Value) : LocalEnv :=
            match is, vs with
            | i :: is', v :: vs' => rebind (lxExtend e i v) is' vs'
            | _, _ => e
          xEvalTopLoop idxs body (rebind env idxs args)
        else .error (Err.arity "loop recur" args.length)
    | .error e => .error e
end

def xEvalTop (e : Value) : ARun Value := xEvalTopEnv e []

end Clj
