(ns htask
  "jepsen.history.task (jepsen-io/history at 1a00dec): tasks (deftypes with mutable fields,
  IDeref, IPending, Runnable) and the executor's state, a record over translated bifurcan's
  DirectedGraph, Set and List, which hash and compare tasks through their own hashCode and
  equals. Tasks are run here by hand; the executor's threads come next."
  (:require [jepsen.history.task :as t])
  (:import (io.lacuna.bifurcan IList ISet DirectedGraph)))

(defn run! [task] (.run ^Runnable task) task)

(defn submit-one []
  (let [[s a] (t/submit (t/state) :a (fn [_] 1))]
    [(t/id a) (t/name a) (t/has-task? s a) (t/pending? s a) (.size ^ISet (.ready-tasks s))
     (.size ^IList (.effects s)) (t/state-done? s)]))

(defn run-one []
  (let [[s a] (t/submit (t/state) :a (fn [_] 41))]
    [(t/ran? a) (do (run! a) (t/ran? a)) @a]))

(defn with-deps []
  (let [[s a] (t/submit (t/state) :a (fn [_] 1))
        [s b] (t/submit s :b [a] (fn [[x]] (+ x 10)))]
    [(.size ^ISet (.ready-tasks s)) (t/dep-ids b) (mapv t/id (t/deps s b))]))

(defn chain []
  (let [[s a] (t/submit (t/state) :a (fn [_] 1))
        [s b] (t/submit s :b [a] (fn [[x]] (+ x 10)))
        v (volatile! nil)
        s (t/state-queue-claim-task*! s v)
        _ (run! @v)
        s (t/finish s a)
        ready (mapv t/id (seq (.ready-tasks s)))
        s (t/state-queue-claim-task*! s v)
        _ (run! @v)
        s (t/finish s b)]
    [ready @b (t/state-done? s)]))

(defn throws []
  (let [[s a] (t/submit (t/state) :a (fn [_] (throw (ex-info "boom" {:x 1}))))
        [s b] (t/submit s :b [a] (fn [[x]] (inc x)))
        [s c] (t/catch s :c b (fn [e] [:caught (ex-message e)]))]
    (run! a) (run! b) (run! c)
    [(try @a (catch clojure.lang.ExceptionInfo e (ex-data e)))
     (try @b (catch clojure.lang.ExceptionInfo e (ex-data e)))
     @c]))

(defn catch-passes []
  (let [[s a] (t/submit (t/state) :a (fn [_] 5))
        [s c] (t/catch s :c a (fn [e] :nope))]
    (run! a) (run! c)
    @c))

(defn cancel []
  (let [[s a] (t/submit (t/state) :a (fn [_] 1))
        [s b] (t/submit s :b [a] (fn [_] 2))
        [s c] (t/submit s :c (fn [_] 3))
        s (t/cancel s a)]
    [(t/has-task? s a) (t/has-task? s b) (t/has-task? s c) (.size ^ISet (.ready-tasks s))]))

(defn equality []
  (let [[s a] (t/submit (t/state) :a (fn [_] 1))]
    [(= a (t/pseudotask 0)) (= a (t/pseudotask 1)) (= (hash a) (hash (t/pseudotask 0)))
     (t/id (t/get-task s 0)) (t/get-task s 7)]))

(defn claim []
  (let [[s a] (t/submit (t/state) :a (fn [_] 1))
        [s b] (t/submit s :b (fn [_] 2))
        v (volatile! nil)
        s (t/state-queue-claim-task*! s v)]
    [(t/id @v) (.size ^ISet (.ready-tasks s)) (.size ^ISet (.running-tasks s))]))

(defn bfs []
  (let [[s a] (t/submit (t/state) :a (fn [_] 1))
        ^DirectedGraph g (.dep-graph s)
        f (reify java.util.function.Function (apply [_ x] (.out g x)))]
    [(.contains (.vertices g) a)
     (mapv t/id (seq (io.lacuna.bifurcan.Graphs/bfsVertices a f)))
     (.size (.remove g a))
     (.size (.forked (.remove (.linear g) a)))]))
