;; H1 (REPROS.md) on the JVM: jepsen.history.core's soft-vector declares IReduce (through
;; potemkin's AbstractVector) but defines no IReduceInit reduce, so everything that reduces it
;; with an init (reduce, into, vec, conj, =, hash) throws AbstractMethodError. The control,
;; soft-chunked-vector, defines one and works. With tests/history_fix.patch every line answers.
;;
;;   java -cp "$CLOJURE_CP" clojure.main tests/history_h1.clj [fixed]
(require '[jepsen.history.core :as hc]
         '[clojure.java.io :as io])

(defn attempt [f]
  (try (pr-str (f)) (catch Throwable t (str "throws " (.getName (class t))))))

(let [fixed (first *command-line-args*)
      sv  (hc/soft-vector 3 (fn [i] (* 10 i)))
      scv (hc/soft-chunked-vector 4 [0 2] (fn [i] [(* 2 i) (inc (* 2 i))]))
      lines [["(reduce + 0 sv)" #(reduce + 0 sv)]
             ["(reduce + sv)" #(reduce + sv)]
             ["(into [] sv)" #(into [] sv)]
             ["(conj sv 30)" #(conj sv 30)]
             ["(= sv [0 10 20])" #(= sv [0 10 20])]
             ["(nth sv 1)" #(nth sv 1)]
             ["control: (reduce + 0 scv)" #(reduce + 0 scv)]
             ["control: (= scv [0 1 2 3])" #(= scv [0 1 2 3])]]
      results (mapv (fn [[label f]] [label (attempt f)]) lines)]
  (println (str "jepsen.history.core from " (io/resource "jepsen/history/core.clj")))
  (doseq [[label r] results] (println (str label " => " r)))
  ;; with the fix, a line that throws is a failure
  (System/exit (if (and fixed (some #(.startsWith ^String (second %) "throws") results)) 1 0)))
