(ns run-cases
  "The real-Clojure side of the differential harness: load a consumer namespace and run the
  cases in the given EDN file, printing the value the same way the Lean side renders it.

      clojure.main tests/run_clojure.clj CLIENT.clj tests/cases.edn"
  (:require [clojure.edn :as edn]))

(defn -main [& [client cases-file]]
  (load-file client)
  (doseq [[name args] (edn/read-string (slurp cases-file))]
    (let [v (resolve (symbol name))]
      (if (nil? v)
        (println name "=> ERROR unknown function")
        (try
          (println name "=>" (pr-str (apply @v args)))
          (catch Throwable t
            (println name "=> ERROR" (.getName (class t)))))))))

(apply -main *command-line-args*)
