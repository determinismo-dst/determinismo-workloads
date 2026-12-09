(ns domtop
  (:require [dom-top.core :as dt]))

;; dom-top (aphyr/dom-top at 781c867), translated from its source with clojure.core's, run in the
;; world: real-pmap's threads, thread group and interrupts (Clj/Sched.lean).

;; A thread per element: the results, in order.
(defn pmap-inc []
  (dt/real-pmap inc [1 2 3]))

;; One element's f throws: real-pmap rethrows it, after every thread has finished.
(defn pmap-throws []
  (try (dt/real-pmap (fn [x] (if (= x 2) (throw (ex-info "boom" {:x x})) x)) [1 2 3])
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

;; One f throws while another waits on a promise no one delivers: the thread group's interrupt
;; wakes the waiter (InterruptedException), and real-pmap rethrows the first exception.
(defn pmap-interrupts-waiter []
  (let [p (promise)]
    (try (dt/real-pmap (fn [x] (if (= x 1) (throw (ex-info "first" {:x x})) @p)) [1 2])
         (catch clojure.lang.ExceptionInfo e (ex-message e)))))

;; with-retry: the body again, with new bindings, from a catch.
(defn retries []
  (let [tries (atom 0)]
    (dt/with-retry [n 0]
      (do (swap! tries inc)
          (if (< n 3) (throw (ex-info "again" {})) [n @tries]))
      (catch clojure.lang.ExceptionInfo e (retry (inc n))))))

;; The control: the same, but the failing element waits until the other's thread has started (its
;; f has delivered `started`), so the interrupt reaches it: always "first".
(defn pmap-interrupts-started-waiter []
  (let [p (promise)
        started (promise)]
    (try (dt/real-pmap (fn [x] (if (= x 1)
                                 (do @started (throw (ex-info "first" {:x x})))
                                 (do (deliver started true) @p)))
                       [1 2])
         (catch clojure.lang.ExceptionInfo e (ex-message e)))))
