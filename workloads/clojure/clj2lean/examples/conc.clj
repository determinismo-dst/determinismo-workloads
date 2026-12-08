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
