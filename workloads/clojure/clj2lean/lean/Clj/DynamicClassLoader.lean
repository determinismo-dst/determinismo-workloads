import Clj.Rt

/-! A model of `clojure.lang.DynamicClassLoader`: classes are defined by name and cached; a
second definition of the same name is an error (the JVM's `LinkageError` behavior), and defining
one class does not disturb another. -/

namespace Clj

structure DynamicClassLoader where
  classes : List (String × List UInt8) := []
  deriving Repr, Inhabited

def DynamicClassLoader.findClass? (l : DynamicClassLoader) (name : String) : Option (List UInt8) :=
  (l.classes.find? (fun (n, _) => n == name)).map (fun (_, b) => b)

def DynamicClassLoader.defineClass (l : DynamicClassLoader) (name : String)
    (bytes : List UInt8) : Except String (DynamicClassLoader × String) :=
  if l.classes.any (fun (n, _) => n == name) then
    .error ("duplicate class " ++ name)
  else
    .ok ({ l with classes := (name, bytes) :: l.classes }, name)

theorem findClass?_empty (name : String) :
    ({} : DynamicClassLoader).findClass? name = none := by
  rfl

theorem defineClass_find (l : DynamicClassLoader) (name : String) (bytes : List UInt8)
    (l' : DynamicClassLoader) (n : String)
    (h : l.defineClass name bytes = .ok (l', n)) :
    l'.findClass? name = some bytes := by
  unfold DynamicClassLoader.defineClass at h
  by_cases hdup : l.classes.any (fun (n, _) => n == name) = true
  · simp [hdup] at h
  · rw [if_neg hdup] at h
    cases h
    simp [DynamicClassLoader.findClass?]

theorem defineClass_other (l : DynamicClassLoader) (name other : String) (bytes : List UInt8)
    (l' : DynamicClassLoader) (n : String) (hne : other ≠ name)
    (h : l.defineClass name bytes = .ok (l', n)) :
    l'.findClass? other = l.findClass? other := by
  unfold DynamicClassLoader.defineClass at h
  by_cases hdup : l.classes.any (fun (n, _) => n == name) = true
  · simp [hdup] at h
  · rw [if_neg hdup] at h
    cases h
    unfold DynamicClassLoader.findClass?
    simp [show name ≠ other from fun h => hne h.symm]

theorem defineClass_duplicate (l : DynamicClassLoader) (name : String) (bytes : List UInt8)
    (h : l.classes.any (fun (n, _) => n == name) = true) :
    l.defineClass name bytes = .error ("duplicate class " ++ name) := by
  unfold DynamicClassLoader.defineClass
  simp [h]

theorem defineClass_length (l : DynamicClassLoader) (name : String) (bytes : List UInt8)
    (l' : DynamicClassLoader) (n : String)
    (h : l.defineClass name bytes = .ok (l', n)) :
    l'.classes.length = l.classes.length + 1 := by
  unfold DynamicClassLoader.defineClass at h
  by_cases hdup : l.classes.any (fun (n, _) => n == name) = true
  · simp [hdup] at h
  · rw [if_neg hdup] at h
    cases h
    simp

#print axioms findClass?_empty
#print axioms defineClass_find
#print axioms defineClass_other
#print axioms defineClass_duplicate
#print axioms defineClass_length

end Clj
