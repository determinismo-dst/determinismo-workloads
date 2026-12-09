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

;; Two tasks or more: the worlds number in the tens of thousands at synchronization actions;
;; they wait for a coarser exploration (PLAN).
