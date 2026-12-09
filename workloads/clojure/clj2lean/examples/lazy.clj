(ns lazy)

;; Lazy seqs, with clojure.core's own map, filter, take, drop, iterate, concat ... translated
;; from core.clj (examples/clojure_core.clj).

(defn infinite []
  [(first (map inc (range)))
   (take 5 (iterate inc 0))
   (take 3 (repeat :x))
   (take 4 (filter even? (range)))
   (nth (iterate #(* 2 %) 1) 10)
   (take 3 (drop 5 (range)))])

(defn finite []
  [(map inc [1 2 3])
   (filter odd? (range 10))
   (remove odd? (range 6))
   (concat [1 2] '(3) [4])
   (take-while #(< % 4) (range 10))
   (drop-while #(< % 4) (range 7))
   (map + [1 2 3] [10 20 30])
   (keep #(when (odd? %) (* % %)) (range 6))])

;; Over a list, whose seq is not chunked, map realizes one element at a time. (Over a vector the
;; JVM realizes a chunk of up to 32: chunked seqs are not modeled.)
(defn laziness []
  (let [n (atom 0)
        s (map (fn [x] (swap! n inc) x) '(1 2 3 4 5))]
    [(first s) @n]))

(defn equality []
  [(= (map inc [1 2]) [2 3])
   (= [(map inc [1])] [[2]])
   (= (take 2 (range)) '(0 1))])
;; A lazy seq is realized once: its value is kept (LazySeq.java), so walking it twice runs the
;; mapped fn once per element.
(defn realized-once []
  (let [n (atom 0)
        s (map (fn [x] (swap! n inc) x) '(1 2 3))]
    (dorun s)
    (dorun s)
    @n))

;; Identity: an object is identical to itself only; a lazy seq too.
(defn identity-of-objects []
  (let [o (Object.)
        s (map inc '(1 2))]
    [(identical? o o) (identical? o (Object.)) (identical? s s) (identical? nil nil)]))

(defn volatiles []
  (let [v (volatile! 1)]
    (vswap! v inc)
    (vreset! v (* 10 @v))
    @v))
