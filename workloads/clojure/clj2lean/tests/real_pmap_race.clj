;; D1 (REPROS.md) on the JVM: dom-top's real-pmap with one task that fails at once and others
;; that wait on a promise no one delivers. On the release, a run whose failure comes before the
;; later threads are started never returns; with tests/domtop_fix.patch, every run throws.
;;
;;   java -cp "$CLOJURE_CP" clojure.main tests/real_pmap_race.clj RUNS [fixed]
(require '[dom-top.core :as dt]
         '[clojure.java.io :as io])

(defn once
  "One run with n tasks: :deadlock if it has not returned in 2 s."
  [n]
  (let [p (promise)]
    (deref (future
             (try (dt/real-pmap (fn [x] (if (= x 0) (throw (ex-info "first" {})) @p)) (range n))
                  (catch clojure.lang.ExceptionInfo e (ex-message e))))
           2000 :deadlock)))

(let [[runs fixed] *command-line-args*
      runs (Long/parseLong (or runs "50"))
      n 16
      seen (frequencies (repeatedly runs #(once n)))]
  (println (str "real-pmap, 1 failing and " (dec n) " waiting tasks, " runs " runs: " (pr-str seen)
                " (dom-top from " (io/resource "dom_top/core.clj") ")"))
  ;; with the fix, a run that does not return is a failure
  (System/exit (if (and fixed (contains? seen :deadlock)) 1 0)))
