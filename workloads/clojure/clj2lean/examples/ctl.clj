(ns ctl)

;; Control forms: keyword lookup, case, try/catch/finally, throw, ex-info.

(defn kw-get [] [(:a {:a 1}) (:b {:a 1}) (:a nil)])

(defn classify [x]
  (case x
    1 :one
    (2 3) :two-or-three
    :k :keyword
    "s" :string
    [1 2] :vector
    :other))

(defn classify-all [] (mapv classify [1 2 3 :k "s" [1 2] 9 nil]))

(defn safe-div [x]
  (try (quot 10 x)
       (catch ArithmeticException e (str "div: " (ex-message e)))))

(defn divs [] [(safe-div 2) (safe-div 0)])

(defn info-data []
  (try (throw (ex-info "boom" {:a 1}))
       (catch clojure.lang.ExceptionInfo e [(ex-message e) (ex-data e)])))

(defn first-catch-wins []
  (try (throw (ex-info "x" {}))
       (catch ArithmeticException _ :arith)
       (catch RuntimeException _ :runtime)
       (catch Exception _ :exception)))

(defn finally-runs []
  (let [a (atom [])]
    (try (try (swap! a conj :body)
              (throw (ex-info "inner" {}))
              (finally (swap! a conj :finally)))
         (catch Exception e (swap! a conj (ex-message e))))
    @a))

(defn uncaught [] (throw (ex-info "out" {:k 2})))
