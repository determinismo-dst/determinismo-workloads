(ns run-cases-conc
  "The real-Clojure side of the concurrent cases: load a consumer namespace and run each case
  many times, printing the distinct results, sorted, as the Lean side prints every interleaving's.

      clojure.main tests/run_clojure_conc.clj CLIENT.clj tests/cases_conc.edn TRIALS"
  (:require [clojure.edn :as edn]
            [clojure.string :as str]))

(defn run-once
  "One run of a case, its result as the Lean side prints it. With a timeout, the run is on its own
  thread and one that has not returned by then is a deadlock (its threads are left blocked)."
  [f args timeout-ms]
  (let [go (fn [] (try (pr-str (apply f args))
                       (catch Throwable t (str "ERROR " (.getName (class t))))))]
    (if timeout-ms
      (deref (future (go)) timeout-ms "DEADLOCK")
      (go))))

(defn -main [& [client cases-file trials]]
  (load-file client)
  (let [trials (Long/parseLong (or trials "1000"))
        blocked (atom false)]
    ;; a case is [name args] or [name args {:trials n, :timeout-ms t}]
    (doseq [[name args {:keys [timeout-ms] :as opts}] (edn/read-string (slurp cases-file))]
      (let [v (resolve (symbol name))
            n (min trials (:trials opts trials))
            results (if (nil? v)
                      #{"ERROR unknown function"}
                      (set (for [_ (range n)] (run-once @v args timeout-ms))))]
        (when (contains? results "DEADLOCK") (reset! blocked true))
        (println name "=>" (str/join " | " (sort results)))))
    (shutdown-agents)
    ;; threads a deadlocked run left blocked would keep the JVM up
    (when @blocked (System/exit 0))))

(apply -main *command-line-args*)
