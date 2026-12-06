;; Compare the serialized expansions with a fresh real-Clojure macroexpansion pass.
(require '[clojure.walk :as walk] '[clojure.string :as str])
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

(defn read-forms [path]
  (with-open [r (LineNumberingPushbackReader. (java.io.FileReader. path))]
    (binding [*read-eval* false *print-meta* true]
      (loop [acc []]
        (let [f (read {:eof ::eof :read-cond :allow} r)]
          (if (= f ::eof) acc (recur (conj acc f))))))))

(defn canon [form]
  (walk/postwalk
    (fn [x]
      (if (symbol? x)
        (symbol (str/replace (str x) #"\d+" "#"))
        x))
    form))

(defn main [src expanded]
  (let [orig (read-forms src)
        got (read-forms expanded)
        want (mapv (comp sanitize normalize
                   (fn [f] (binding [*ns* (the-ns (quote clojure.core))]
                             (walk/macroexpand-all f)))) orig)]
    (when (not= (count got) (count want))
      (println "core-expand: count differs" (count got) (count want))
      (System/exit 1))
    (let [got (mapv canon got)
          want (mapv canon want)]
      (dotimes [i (count want)]
        (when (not= (nth got i) (nth want i))
          (println "core-expand: form" i "differs")
          (System/exit 1))))
    (println "core-expand: all" (count want) "forms agree")))

(apply main *command-line-args*)
