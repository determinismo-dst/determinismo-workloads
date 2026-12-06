;; Macroexpand every top-level form of a pinned Clojure source file with the real Clojure
;; macroexpander, normalize the one host call the core bootstrap needs, and serialize with
;; metadata. This is the trusted oracle path for core.clj: it does not model defmacro or syntax
;; quote; it records the expansions the real compiler would use.
(require '[clojure.walk :as walk])
(import '[clojure.lang LineNumberingPushbackReader])

(defn edn-value? [x]
  (cond
    (nil? x) true
    (or (string? x) (number? x) (boolean? x) (keyword? x) (symbol? x) (char? x)) true
    (map? x) (every? (fn [[k v]] (and (edn-value? k) (edn-value? v))) x)
    (coll? x) (every? edn-value? x)
    :else false))

(defn safe-meta [m]
  (when (map? m)
    (into {} (filter (fn [[_ v]] (edn-value? v))) m)))

(defn sanitize [form]
  (walk/postwalk
    (fn [x]
      (cond
        (edn-value? x) x
        (instance? clojure.lang.Namespace x) (symbol (str x))
        (instance? clojure.lang.IObj x)
        (if-let [m (meta x)] (with-meta x (safe-meta m)) x)
        :else (str x)))
    form))

(defn normalize [form]
  (walk/prewalk
    (fn [x]
      (if (and (seq? x)
               (= '. (first x))
               (seq? (second x))
               (= 'var (first (second x)))
               (seq? (nth x 2 nil))
               (= 'setMacro (first (nth x 2 nil)))
               (= 1 (count (nth x 2 nil))))
        (list 'set-macro! (second x))
        x))
    form))

(defn main [src out]
  (with-open [r (LineNumberingPushbackReader. (java.io.FileReader. src))]
    (binding [*read-eval* false *print-meta* true]
      (with-open [w (java.io.FileWriter. out)]
        (loop [n 0]
          (let [f (read {:eof ::eof :read-cond :allow} r)]
            (if (= f ::eof)
              (println "core-expand:" n "forms ->" out)
              (do
                (binding [*out* w]
                  (binding [*ns* (the-ns (quote clojure.core))]
                    (prn (sanitize (normalize (walk/macroexpand-all f))))))
                (recur (inc n))))))))))

(apply main *command-line-args*)
