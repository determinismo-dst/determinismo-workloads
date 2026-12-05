import Clj.CompilerState

/-! Kernel-checked laws of the AtomicReference mapping cell used by generated
`Namespace.intern`/`getMapping`. -/
namespace Clj

def atomicTestCell : Value :=
  .jobj "java.util.concurrent.atomic.AtomicReference" [("owner", .str "user")]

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

#print axioms atomicSet_get
#print axioms atomicCompareAndSet_empty
#print axioms atomicCompareAndSet_mismatch

end Clj
