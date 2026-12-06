import Clj.Rt

/-! The mutable world Clojure's static state lives in: the namespace table, the interned vars, their
roots, the active thread bindings, and Var.rev. The read-only Var/Namespace methods are translated
from Java in `java2lean`; this module is the state they mutate, written here as the runtime's
static-state model (the analogue of the hand-modelled collections).

Keys are the qualified symbol strings. A Var object still carries its fields; the world carries
the current root/bindings so a mutation is visible to later reads, which is what the Java object
graph gives for free. -/
namespace Clj

structure World where
  namespaces : List (String × Value) := []
  vars : List (String × Value) := []
  roots : List (String × Value) := []
  bindings : List (String × Value) := []
  /-- Previous `bindings` frames; `popBindings` restores the most recent one. -/
  bindingStack : List (List (String × Value)) := []
  rev : Int := 0
  deriving Repr, Inhabited

def wfind? (xs : List (String × Value)) (k : String) : Option Value :=
  (xs.find? (fun (k', _) => k' == k)).map (fun (_, v) => v)

def wassoc (xs : List (String × Value)) (k : String) (v : Value) : List (String × Value) :=
  match xs.findIdx? (fun (k', _) => k' == k) with
  | some i => xs.set i (k, v)
  | none => xs ++ [(k, v)]

def valueStr? : Value → Option String
  | .str s => some s
  | _ => none

def symKey? (s : Value) : Option String :=
  match s with
  | .sym x => some x
  | .jobj _ _ =>
      let ns := (jget? s "ns").bind valueStr?
      let name := (jget? s "name").bind valueStr?
      match name with
      | some n => some (match ns with | some x => x ++ "/" ++ n | none => n)
      | none => none
  | _ => none

def nsKey? (ns : Value) : Option String :=
  match jget? ns "name" with
  | some s => symKey? s
  | none => none

def varKey? (v : Value) : Option String :=
  match jget? v "ns", jget? v "sym" with
  | some ns, some sym =>
      match nsKey? ns, symKey? sym with
      | some a, some b => some (a ++ "/" ++ b)
      | _, _ => none
  | _, _ => none

def namespaceNew (name : Value) : Value :=
  let key := (symKey? name).getD ""
  .jobj "clojure.lang.Namespace"
    [("name", name),
     ("mappings", .jobj "java.util.concurrent.atomic.AtomicReference"
        [("value", .mapv []), ("owner", .str key)]),
     ("aliases", .mapv [])]

def namespaceMappings (ns : Value) : Value :=
  match jget? ns "mappings" with
  | some (.jobj _ fs) => (fs.find? (fun (n, _) => n == "value")).map (fun (_, v) => v) |>.getD (.mapv [])
  | some m => m
  | none => .mapv []

def varNew (ns sym : Value) : Value :=
  .jobj "clojure.lang.Var"
    [("ns", ns), ("sym", sym),
     ("root", .jobj "clojure.lang.Var.Unbound" [("v", .nil)]),
     ("dynamic", .bool false), ("threadBound", .bool false), ("_meta", .mapv [])]

def symbolNew (ns : Option String) (name : String) : Value :=
  .jobj "clojure.lang.Symbol"
    [("ns", match ns with | some x => .str x | none => .nil),
     ("name", .str name), ("_hasheq", .long 0), ("_meta", .nil), ("_str", .nil)]

def namespaceFindOrCreate (w : World) (name : Value) : Run (Value × World) := do
  let key ← match symKey? name with
    | some k => pure k
    | none => .error (.type "namespace name is not a symbol")
  match wfind? w.namespaces key with
  | some ns => pure (ns, w)
  | none =>
      let ns := namespaceNew name
      pure (ns, { w with namespaces := w.namespaces ++ [(key, ns)] })

def namespaceIntern (w : World) (ns sym : Value) : Run (Value × World) := do
  let nsk ← match nsKey? ns with
    | some k => pure k
    | none => .error (.type "namespace without a name")
  let symk ← match symKey? sym with
    | some k => pure k
    | none => .error (.type "interned name is not a symbol")
  let key := nsk ++ "/" ++ symk
  match wfind? w.vars key with
  | some v => pure (v, w)
  | none =>
      let v := varNew ns sym
      pure (v, { w with vars := w.vars ++ [(key, v)] })

def varBindRoot (w : World) (v root : Value) : Run (Value × World) := do
  let key ← match varKey? v with
    | some k => pure k
    | none => .error (.type "Var without ns/sym")
  let v' ← jset v "root" root
  pure (v', { w with roots := wassoc w.roots key root, rev := w.rev + 1 })

def varGetRoot (w : World) (v : Value) : Run Value :=
  match varKey? v with
  | some k => match wfind? w.roots k with
      | some r => pure r
      | none => match jget? v "root" with
          | some r => pure r
          | none => .error (.type "Var without root")
  | none => .error (.type "Var without ns/sym")

def varGet (w : World) (v : Value) : Run Value :=
  match varKey? v with
  | some k => match wfind? w.bindings k with
      | some r => pure r
      | none => varGetRoot w v
  | none => .error (.type "Var without ns/sym")

def varHasRoot (w : World) (v : Value) : Run Bool := do
  let r ← varGetRoot w v
  match r with
  | .jobj cls _ => pure (cls != "clojure.lang.Var.Unbound")
  | _ => pure true

def varByString (w : World) (nsName name : String) : Run (Value × World) := do
  let (ns, w1) ← namespaceFindOrCreate w (symbolNew none nsName)
  namespaceIntern w1 ns (symbolNew none name)

def varByStringInit (w : World) (nsName name : String) (root : Value) : Run (Value × World) := do
  let (v, w1) ← varByString w nsName name
  varBindRoot w1 v root

def varIntern (w : World) (ns sym root : Value) : Run (Value × World) := do
  let (v, w) ← namespaceIntern w ns sym
  varBindRoot w v root

def varSetDynamic (w : World) (v : Value) : Run (Value × World) := do
  let v' ← jset v "dynamic" (.bool true)
  pure (v', w)

/-- Push a dynamic-binding frame, remembering the previous frame so `popBindings` can restore it. -/
def pushBindings (w : World) (pairs : List (String × Value)) : World :=
  { w with bindingStack := w.bindings :: w.bindingStack, bindings := pairs }

/-- Pop the current dynamic-binding frame and restore the previous one. -/
def popBindings (w : World) : World :=
  match w.bindingStack with
  | prev :: rest => { w with bindings := prev, bindingStack := rest }
  | [] => w

end Clj
