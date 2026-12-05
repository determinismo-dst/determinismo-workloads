import SymbolGen
import Clj.World
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error e => "ERR " ++ (repr e).pretty

def main : IO Unit := do
  let sc := SymbolGen.javaCall 100
  let program : Run (List (String × Value)) := do
    let nsSym ← SymbolGen.Symbol_intern_1 sc [Value.str "my.ns"]
    let (ns, w1) ← namespaceFindOrCreate {} nsSym
    let varSym ← SymbolGen.Symbol_intern_1 sc [Value.str "x"]
    let (v, w2) ← namespaceIntern w1 ns varSym
    let (v1, w3) ← varBindRoot w2 v (Value.long 1)
    let r1 ← varGet w3 v1
    let (v2, w4) ← varBindRoot w3 v1 (Value.long 2)
    let r2 ← varGet w4 v2
    let hr ← varHasRoot w4 v2
    let key ← match varKey? v2 with
      | some k => pure k
      | none => .error (.type "no var key")
    let (vd, w5a) ← varSetDynamic w4 v2
    let w5 := pushBindings w5a [(key, Value.long 9)]
    let rb ← varGet w5 vd
    let w6 := popBindings w5
    let r3 ← varGet w6 v2
    let (v3, w7) ← namespaceIntern w6 ns varSym
    let r4 ← varGet w7 v3
    let (rx, wx) ← varByStringInit w7 "rt.ns" "x" (.long 5)
    let r5 ← varGetRoot wx rx
    let (rx2, wx2) ← varByString wx "rt.ns" "x"
    let r6 ← varGetRoot wx2 rx2
    let (ry, wy) ← varByString wx2 "rt.ns" "y"
    let hy ← varHasRoot wy ry
    pure [("root1", r1), ("root2", r2), ("bound", rb), ("after-pop", r3),
          ("hasRoot", .bool hr), ("intern-same-root", r4),
          ("rt-var-root", r5), ("rt-var-same-root", r6),
          ("rt-unbound-hasRoot", .bool hy)]
  match program with
  | .ok rows =>
      for (label, v) in rows do
        IO.println (label ++ " => " ++ render v)
  | .error e => IO.println ("ERR " ++ (repr e).pretty)
