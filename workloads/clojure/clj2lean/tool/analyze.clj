(ns analyze
  "Drives clj2lean's front end: read a Clojure file, evaluate its ns forms, and dump the
  compiler's analyzed Expr tree as JSON. Run with clojure.main:

      java -cp \"$CLOJURE_CP:tool/classes\" clojure.main tool/analyze.clj FILE OUT

  The Clojure on the classpath is the pinned build; it is both the macroexpander/analyzer here
  and the oracle the differential tests run against."
  (:require [clojure.java.io :as io]
            [clojure.string :as str])
  (:import [clojure.lang LineNumberingPushbackReader]))

(defn json-string [s]
  (pr-str s))

(defn read-forms [file]
  (with-open [rdr (LineNumberingPushbackReader. (io/reader file))]
    (let [eof (Object.)]
      (loop [acc []]
        (let [line (.getLineNumber rdr)
              col (inc (max 0 (.getColumnNumber rdr)))
              form (read {:eof eof} rdr)]
          (if (identical? form eof)
            acc
            (recur (conj acc {:form form :line line :column col}))))))))

(defn ns-form? [form]
  (and (seq? form) (= 'ns (first form))))

(defn do-form? [form]
  (and (seq? form) (= 'do (first form))))

(defn flatten-do [form line column]
  (if (do-form? form)
    (mapcat (fn [f] (flatten-do f line column)) (rest form))
    [{:form form :line line :column column}]))

(defn -main [& args]
  (let [[file out] args
        _ (when-not (and file out)
            (binding [*out* *err*]
              (println "usage: analyze.clj FILE OUT"))
            (System/exit 2))
        forms (binding [*read-eval* false] (read-forms file))
        entries (atom [])]
    (doseq [{:keys [form line column]} forms]
      (cond
        (ns-form? form)
        (do
          ;; Set *ns* and load requires, exactly as loading the file would.
          (eval form)
          (swap! entries conj
                 (str "{\"op\":\"ns\",\"name\":" (json-string (str (second form)))
                      ",\"line\":" line ",\"column\":" column "}")))

        :else
        (doseq [{:keys [form line column]} (flatten-do form line column)]
          (let [json (clojure.lang.Analyze/jsonAt form file line column)]
            (swap! entries conj
                   (str "{\"op\":\"form\",\"line\":" line ",\"column\":" column
                        ",\"expr\":" json "}"))))))
    (let [doc (str "{\"file\":" (json-string file)
                   ",\"forms\":[" (str/join "," @entries) "]}\n")]
      (if (= out "-")
        (print doc)
        (spit out doc)))))

(apply -main *command-line-args*)
