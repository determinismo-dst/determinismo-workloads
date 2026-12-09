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

(defn model-go!
  "core.async's `go` builds an ioc state machine. The world models a go block from its source
  instead (clj2lean/lean/Clj/Sched.lean): here `go` expands to `(thread-call (fn [] body)
  :clj2lean/go)`, which the translator turns into a go block whose `<!`, `>!` and `alts!` park."
  []
  (when-let [v (and (find-ns 'clojure.core.async) (find-var 'clojure.core.async/go))]
    (when-not (::modeled (meta v))
      (alter-var-root v (constantly
                          (fn [_form _env & body]
                            `(clojure.core.async/thread-call (fn [] ~@body) :clj2lean/go))))
      (alter-meta! v assoc ::modeled true))))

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
          (model-go!)
          (swap! entries conj
                 (str "{\"op\":\"ns\",\"name\":" (json-string (str (second form)))
                      ",\"line\":" line ",\"column\":" column "}")))

        :else
        (doseq [{:keys [form line column]} (flatten-do form line column)]
          (let [json (try (clojure.lang.Analyze/jsonAt form file line column)
                          (catch Throwable t
                            (str "{\"op\":\"unsupported\",\"what\":"
                                 (json-string (str "analysis failed: " (.getName (class t)) ": "
                                                   (.getMessage t)))
                                 ",\"line\":" line "}")))]
            (swap! entries conj
                   (str "{\"op\":\"form\",\"line\":" line ",\"column\":" column
                        ",\"expr\":" json "}"))
            ;; Then evaluated, as loading the file would: a later form's macros (defrecord
            ;; over a defprotocol, a defmacro's use) need it. Not clojure.core's own source:
            ;; it is loaded already.
            (when-not (= 'clojure.core (ns-name *ns*))
              (eval form))))))
    (let [doc (str "{\"file\":" (json-string file)
                   ",\"forms\":[" (str/join "," @entries) "]}\n")]
      (if (= out "-")
        (print doc)
        (spit out doc)))))

(apply -main *command-line-args*)
