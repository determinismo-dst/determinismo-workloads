import Clj.CompilerState

/-! Kernel-checked laws of the AtomicReference mapping cell used by generated
`Namespace.intern`/`getMapping`. -/
namespace Clj

def atomicTestCell : Value :=
  .jobj "java.util.concurrent.atomic.AtomicReference" [("owner", .str "user")]

def macroTestVar : Value :=
  .jobj "clojure.lang.Var"
    [("ns", .jobj "clojure.lang.Namespace"
        [("name", .jobj "clojure.lang.Symbol"
          [("ns", .nil), ("name", .str "user")])]),
     ("sym", .jobj "clojure.lang.Symbol"
        [("ns", .nil), ("name", .str "core-macro-fn")]),
     ("root", .nil), ("macro", .bool false)]

def macroBoundVar : Value :=
  .jobj "clojure.lang.Var"
    [("ns", .jobj "clojure.lang.Namespace"
        [("name", .jobj "clojure.lang.Symbol"
          [("ns", .nil), ("name", .str "user")])]),
     ("sym", .jobj "clojure.lang.Symbol"
        [("ns", .nil), ("name", .str "core-macro-fn")]),
     ("root", .long 42), ("macro", .bool false)]

theorem atomicSet_get :
    ARun.run (do
      let _ ← ARun.atomicSet atomicTestCell (.long 7)
      ARun.atomicGet atomicTestCell) = .ok (.long 7) := by
  rfl

theorem atomicCompareAndSet_empty :
    ARun.run (ARun.atomicCompareAndSet atomicTestCell (.mapv [])
      (.mapv [(Value.kw "a", .long 1)])) = .ok (.bool true) := by
  rfl

theorem atomicCompareAndSet_mismatch :
    ARun.run (do
      let _ ← ARun.atomicSet atomicTestCell (.mapv [(Value.kw "a", .long 1)])
      ARun.atomicCompareAndSet atomicTestCell (.mapv []) (.mapv [])) = .ok (.bool false) := by
  rfl

theorem bindRoot_root :
    ARun.run (do
      let v ← ARun.bindRoot macroTestVar (.long 42)
      Clj.jfield v "root") = .ok (.long 42) := by
  rfl

theorem markMacroVar_macro :
    ARun.run (do
      let v ← ARun.markMacroVar macroBoundVar
      Clj.jfield v "macro") = .ok (.bool true) := by
  rfl

theorem markMacroVar_expansion :
    ARun.run (do
      let v ← ARun.markMacroVar macroBoundVar
      Clj.jfield v "expansion") = .ok (.long 42) := by
  rfl

#print axioms bindRoot_root
#print axioms markMacroVar_macro
#print axioms markMacroVar_expansion
#print axioms atomicSet_get
#print axioms atomicCompareAndSet_empty
#print axioms atomicCompareAndSet_mismatch

end Clj
