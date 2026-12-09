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

;; Recursion through vars (self and mutual) and rest parameters.

(defn fact [n] (if (zero? n) 1 (* n (fact (dec n)))))

(declare od?)
(defn ev? [n] (if (zero? n) true (od? (dec n))))
(defn od? [n] (if (zero? n) false (ev? (dec n))))

(defn sum [& xs] (reduce + 0 xs))

(defn head-and-rest [a & more] [a more])

(defn recursion-and-rest []
  [(fact 10) (ev? 10) (od? 7) (sum) (sum 1 2 3) (head-and-rest 1) (head-and-rest 1 2 3)
   (apply sum [4 5])])

(defn arity-error [] (head-and-rest))
