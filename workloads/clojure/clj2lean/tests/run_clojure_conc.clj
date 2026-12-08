(ns run-cases-conc
  "The real-Clojure side of the concurrent cases: load a consumer namespace and run each case
  many times, printing the distinct results, sorted, as the Lean side prints every interleaving's.

      clojure.main tests/run_clojure_conc.clj CLIENT.clj tests/cases_conc.edn TRIALS"
  (:require [clojure.edn :as edn]
            [clojure.string :as str]))

(defn -main [& [client cases-file trials]]
  (load-file client)
  (let [trials (Long/parseLong (or trials "1000"))]
    (doseq [[name args] (edn/read-string (slurp cases-file))]
      (let [v (resolve (symbol name))
            results (if (nil? v)
                      #{"ERROR unknown function"}
                      (set (for [_ (range trials)]
                             (try (pr-str (apply @v args))
                                  (catch Throwable t (str "ERROR " (.getName (class t))))))))]
        (println name "=>" (str/join " | " (sort results))))))
  (shutdown-agents))

(apply -main *command-line-args*)
