(ns hcore
  "jepsen.history.core's collections (jepsen-io/history at 1a00dec): deftypes the runtime calls
  through their interfaces (Counted, Indexed, ILookup, Seqable, IReduceInit, IFn,
  IPersistentVector), over Java arrays and soft references. SoftVector declares IReduce (through
  potemkin's AbstractVector) but no reduce with an init: H1 in REPROS.md."
  (:require [jepsen.history.core :as hc]))

(defn sv [] (hc/soft-vector 5 (fn [i] (* i 10))))
(defn sv-count [] (count (sv)))
(defn sv-nth [] (nth (sv) 3))
(defn sv-nth-default [] (nth (sv) 7 :none))
(defn sv-seq [] (vec (seq (sv))))
(defn sv-get [] (get (sv) 2))
(defn sv-invoke [] ((sv) 4))
(defn sv-vector? [] [(vector? (sv)) (sequential? (sv)) (counted? (sv)) (coll? (sv))])
(defn sv-eq [] (= [0 10 20 30 40] (sv)))
(defn sv-peek [] (peek (sv)))
(defn sv-chunks [] (let [v (sv)] (identical? v (hc/chunks v))))
(defn sv-loads-once []
  (let [n (atom 0)
        v (hc/soft-vector 3 (fn [i] (swap! n inc) i))]
    (nth v 1) (nth v 1) (nth v 2)
    @n))

;; H1: what goes through IReduceInit
(defn sv-reduce [] (reduce + (sv)))
(defn sv-reduce-init [] (reduce + 100 (sv)))
(defn sv-into [] (into [] (sv)))
(defn sv-conj [] (conj (sv) 50))
(defn sv-eq-left [] (= (sv) [0 10 20 30 40]))

(defn chunked-reduce [] (reduce + 0 (hc/chunked [[1 2] [3 4]])))
(defn chunks-vec [] (mapv count (hc/chunks (vec (range 40000)))))
(defn scv [] (hc/soft-chunked-vector 6 [0 2 4] (fn [i] (vec (range (* 2 i) (+ 2 (* 2 i)))))))
(defn scv-nth [] (mapv #(nth (scv) %) (range 6)))
(defn scv-count [] (count (scv)))
(defn scv-reduce [] (reduce + 0 (scv)))
(defn scv-seq [] (vec (seq (scv))))
(defn scv-into [] (into [] (scv)))
(defn scv-eq [] (= (scv) [0 1 2 3 4 5]))
(defn chunk-id [] (mapv #(hc/chunked-vector-chunk-id 6 (int-array [0 2 4]) %) (range 6)))
