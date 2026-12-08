(ns conc)

;; Shared state between threads: atoms, futures and promises. Each function's result depends on
;; the interleaving of its threads; the model gives every outcome (clj2lean/lean/Clj/Sched.lean).

;; Two threads each (swap! a inc): always 2.
(defn atomic-incs []
  (let [a (atom 0)
        f (future (swap! a inc))]
    (swap! a inc)
    @f
    @a))

;; Two threads each (reset! a (inc @a)): a read, then a write; 1 or 2.
(defn racy-incs []
  (let [a (atom 0)
        f (future (reset! a (inc @a)))]
    (reset! a (inc @a))
    @f
    @a))

;; A future delivers to a promise the caller waits on: always 42.
(defn handoff []
  (let [p (promise)
        f (future (deliver p 42))]
    @p))
;; Refs and the STM.

;; One thread moves 3 from a to b in a transaction; another reads both in one: always 10
;; (a transaction reads a consistent snapshot).
(defn transfer-total []
  (let [a (ref 10)
        b (ref 0)
        f (future (dosync (alter a - 3) (alter b + 3)))
        total (dosync (+ @a @b))]
    @f
    total))

;; One thread increments a and b together; another reads a, then commutes (inc b) and takes
;; b before its own inc. A snapshot gives [n n]; S1 lets it see [0 1]: b newer than a.
(defn commute-view []
  (let [a (ref 0)
        b (ref 0)
        f (future (dosync (alter a inc) (alter b inc)))
        seen (dosync (let [av @a
                           bv (commute b inc)]
                       [av (dec bv)]))]
    @f
    seen))
