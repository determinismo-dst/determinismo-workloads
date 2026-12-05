import MapGen
import Clj.Render

open Clj

def run1 (r : Run Value) : String := match r with
  | .ok v => render v
  | .error e => "ERR " ++ (repr e).pretty

def bindV (r : Run Value) (f : Value → Run Value) : Run Value := match r with
  | .ok v => f v
  | .error e => .error e

def row (label : String) (r : Run Value) : IO Unit :=
  IO.println (label ++ " => " ++ run1 r)

def main : IO Unit := do
  row "count-emoji" (countV (.str "😀"))
  row "count-ascii" (countV (.str "abc"))
  row "first-ab" (firstV (.str "ab"))
  row "rest-ab" (restV (.str "ab"))
  row "nth-ab-1" (nthV (.str "ab") (.long 1))
  row "get-ab-0" (getV (.str "ab") (.long 0))
  row "get-ab-5" (getV (.str "ab") (.long 5))
  row "get-vec-1" (getV (.vec [.long 10, .long 20]) (.long 1))
  row "assoc-vec-0" (assocV (.vec [.long 10, .long 20]) (.long 0) (.long 99))
  row "assoc-vec-append" (assocV (.vec [.long 10, .long 20]) (.long 2) (.long 30))
  row "get-list-0" (getV (.lst [.long 10, .long 20]) (.long 0))
  row "conj-list" (conjV (.lst [.long 1, .long 2]) (.long 0))
  row "rest-list" (restV (.lst [.long 1, .long 2]))
  row "conj-map-vec" (conjV (.mapv [(.kw "a", .long 1)]) (.vec [.kw "b", .long 2]))
  row "conj-map-entry" (conjV (.mapv [(.kw "a", .long 1)])
    (mapEntryValue (.kw "b") (.long 2)))
  row "assoc-map-replace" (assocV (.mapv [(.kw "a", .long 1)]) (.kw "a") (.long 2))
  row "dissoc-map" (dissocV (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]) (.kw "a"))
  row "contains-map-a" (containsV (.mapv [(.kw "a", .long 1)]) (.kw "a"))
  row "keys-map" (keysV (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]))
  row "vals-map" (valsV (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]))
  row "keys-empty" (keysV (.mapv []))
  row "count-map-entry" (countV (mapEntryValue (.kw "a") (.long 1)))
  row "equiv-map-entry-vec" (equivV (mapEntryValue (.kw "a") (.long 1)) (.vec [.kw "a", .long 1]))
  row "get-map-missing" (getV (.mapv [(.kw "a", .long 1)]) (.kw "z"))
  row "get-map-entry-0" (getV (mapEntryValue (.kw "a") (.long 1)) (.long 0))
  row "assoc-nil" (assocV .nil (.kw "a") (.long 1))
  row "first-map" (firstV (.mapv [(.kw "a", .long 1)]))
  row "first-empty-map" (firstV (.mapv []))
  row "rest-map" (restV (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]))
  row "seq-map" (seqV (.mapv [(.kw "a", .long 1)]))
  row "next-ab" (nextV (.str "ab"))
  row "next-vec" (nextV (.vec [.long 1, .long 2, .long 3]))
  row "next-map" (nextV (.mapv [(.kw "a", .long 1), (.kw "b", .long 2)]))
  row "second-ab" (secondV (.str "ab"))
  row "nth-nil" (nthV .nil (.long 0))
  row "nth-or-nil-default" (nthOrV .nil (.long 0) (.kw "d"))
  row "count-nil" (countV .nil)
  row "hash-long" (pure (hashV (.long 42)))
  row "hash-string" (pure (hashV (.str "abc")))
  row "hash-keyword" (pure (hashV (.kw "a")))
  row "hash-symbol" (pure (hashV (.sym "a")))
  row "hash-vector" (pure (hashV (.vec [.long 1, .long 2])))
  row "hash-list" (pure (hashV (.lst [.long 1, .long 2])))
  row "hash-map" (pure (hashV (.mapv [(.kw "a", .long 1)])))
  row "hash-set" (pure (hashV (.setv [.long 1, .long 2])))
  row "hash-double" (pure (hashV (.double 1.5)))
  -- Translated PersistentArrayMap object, the representation real translated Java produces.
  let call := MapGen.javaCall 100
  let pam := MapGen.PersistentArrayMap_new call
    [Value.jarray [Value.kw "a", Value.long 1, Value.kw "b", Value.long 2]]
  row "pam-count" (bindV pam countV)
  row "pam-get-a" (bindV pam (fun m => getV m (.kw "a")))
  row "pam-assoc-c" (bindV pam (fun m =>
    bindV (assocV m (.kw "c") (.long 3)) (fun m2 => getV m2 (.kw "c"))))
  row "pam-dissoc-a" (bindV pam (fun m => bindV (dissocV m (.kw "a")) countV))
  row "pam-contains-b" (bindV pam (fun m => containsV m (.kw "b")))
  row "pam-keys" (bindV pam keysV)
  row "pam-first" (bindV pam firstV)
  row "pam-next" (bindV pam nextV)
