(ns hexec
  "jepsen.history.task's executor (jepsen-io/history at 1a00dec): tasks run on a
  ThreadPoolExecutor's worker threads, which take them from a StateQueue (a deftype
  BlockingQueue over the executor's state atom) under a ReentrantLock and its Condition."
  (:require [jepsen.history.task :as t]))

(defn one [] (let [e (t/executor) a (t/submit! e :a (fn [_] 41))] @a))

(defn one-throws []
  (let [e (t/executor)
        a (t/submit! e :a (fn [_] (throw (ex-info "boom" {:x 1}))))]
    (try @a (catch clojure.lang.ExceptionInfo ex (ex-data ex)))))

(defn submit-all
  "Tasks submitted in one transaction: (f state) gives [state tasks]."
  [e f]
  (let [res (volatile! nil)]
    (t/txn! e (fn [s] (let [[s ts] (f s)] (vreset! res ts) s)))
    @res))

(defn dep-txn []
  (let [e (t/executor)
        [a b] (submit-all e (fn [s]
                              (let [[s a] (t/submit s :a (fn [_] 1))
                                    [s b] (t/submit s :b [a] (fn [[x]] (+ x 10)))]
                                [s [a b]])))]
    @b))

;; Independently submitted tasks (two `submit!`s) reach tens of thousands of worlds at
;; synchronization actions, and three tasks in one transaction too: they wait for partial-order
;; reduction (PLAN).
