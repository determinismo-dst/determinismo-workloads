(ns conc
  (:require [clojure.core.async :as a]))

;; Shared state between threads: atoms, futures, promises, refs and core.async channels. Each function's result depends on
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
;; core.async (1.9.865) channels.

;; A thread puts 1 then 2 on an unbuffered channel; the caller takes twice: always [1 2].
(defn pingpong []
  (let [c (a/chan)]
    (a/thread (a/>!! c 1) (a/>!! c 2))
    [(a/<!! c) (a/<!! c)]))

;; Two puts on a channel of 2, closed, then three takes: the values, then nil.
(defn closed-drain []
  (let [c (a/chan 2)]
    (a/>!! c 1)
    (a/>!! c 2)
    (a/close! c)
    [(a/<!! c) (a/<!! c) (a/<!! c)]))

;; A1 (REPROS.md): b is closed; a future puts 42 on a, a channel of one, while the caller runs
;; (alts!! [a [b :x]] :priority true). Gives [value, port is a, the put's answer, what is left
;; in a]. Either alts took 42, [42 true true nil], or it put on b first, [false false true 42];
;; [false false true nil] is the put done and 42 nowhere.
(defn alts-closed-put []
  (let [a (a/chan 1)
        b (a/chan)]
    (a/close! b)
    (let [f (future (a/>!! a 42))
          [v port] (a/alts!! [a [b :x]] :priority true)
          put-ok @f]
      [v (= port a) put-ok (a/poll! a)])))

;; go blocks: `<!`, `>!` and `alts!` park the block; the op's callback resumes it.

;; A go block puts 1 then 2 on an unbuffered channel; the caller takes twice: always [1 2].
(defn go-pingpong []
  (let [c (a/chan)]
    (a/go (a/>! c 1) (a/>! c 2))
    [(a/<!! c) (a/<!! c)]))

;; A go block's value comes on the channel go returns.
(defn go-value []
  (let [c (a/chan)]
    (a/thread (a/>!! c 20))
    (a/<!! (a/go (+ 1 (a/<! c))))))

;; A1 in a go block: as alts-closed-put, with (alts! ...) in a go block that records what it got.
;; Gives what the block recorded by the time its first value comes out. [42] or [false] once;
;; with A1 the code after alts! can run twice, once with each answer.
(defn go-alts-twice []
  (let [a (a/chan 1)
        b (a/chan)
        runs (atom [])]
    (a/close! b)
    (let [f (future (a/>!! a 42))
          g (a/go (let [[v _] (a/alts! [a [b :x]] :priority true)]
                    (swap! runs conj v)))]
      @f
      (a/<!! g)
      @runs)))

;; The heap: a lazy seq realized from two threads at once runs its fn once (LazySeq's lock):
;; always 1.
(defn shared-lazy []
  (let [n (atom 0)
        s (lazy-seq (swap! n inc) [1 2])
        f (future (first s))]
    (first s)
    @f
    @n))
