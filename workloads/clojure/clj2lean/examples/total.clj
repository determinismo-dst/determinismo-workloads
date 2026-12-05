(ns total)

;; A first consumer slice: pure functions over vectors and the kernel.
;; Each one is analyzed by Clojure's compiler and translated to Lean.

(defn sum [xs]
  (reduce + 0 xs))

(defn sum-squares [xs]
  (reduce + 0 (map (fn [x] (* x x)) xs)))

(defn count-positives [xs]
  (count (filter (fn [x] (> x 0)) xs)))

(defn add-if [flag x y]
  (if flag (+ x y) x))

(defn normalize [x]
  (let [y (- x 1)]
    (* y y)))

(defn pair [x y]
  [x y])

(defn sum-pairs [ps]
  (reduce + 0 (map (fn [p] (+ (first p) (second p))) ps)))
