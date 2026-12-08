;; The replica's counterexamples (lean/Async/Counterexamples.lean) on the real core.async.
;;
;; An alts that has registered an operation on one port, and then reaches a put on a closed
;; channel, answers [false closed-port] even when another thread has meanwhile completed the
;; operation it registered (channels.clj 80-86 answer false without checking the handler is
;; still active). Each experiment races that other thread against the alts and counts the
;; outcomes; extra empty channels between the two ports widen the window between them.
;;
;;   java -cp <clojure, core.async> clojure.main tests/alts_race.clj [trials]
(require '[clojure.core.async :as a])

(def trials (Long/parseLong (or (first *command-line-args*) "1000")))

(defn race
  "Start f on another thread, released together with the caller; returns its future."
  [f]
  (let [start (java.util.concurrent.CountDownLatch. 1)
        fut (future (.await start) (f))]
    (.countDown start)
    fut))

(defn ports [first-port k closed]
  (into [first-port] (conj (vec (repeatedly k a/chan)) [closed :x])))

(defn take-lost
  "Thread 1: (alts!! [a ... [b :x]]), b closed. Thread 0: (>!! a 42). Lost: the put returned
  true and the alts returned [false b]; 42 is nowhere."
  [k]
  (let [ch-a (a/chan)
        ch-b (doto (a/chan) a/close!)
        prts (ports ch-a k ch-b)
        putter (race #(a/>!! ch-a 42))
        [_ port] (a/alts!! prts :priority true)]
    (if (= port ch-a)
      :alts-took-42
      (let [[v _] (a/alts!! [ch-a (a/timeout 200)])
            p (deref putter 1000 ::stuck)]
        (cond (= v 42) :alts-reported-b-42-still-there
              (true? p) :LOST-put-true-alts-reported-b
              :else :unexplained)))))

(defn put-unreported
  "Thread 1: (alts!! [[a 42] ... [b :x]]), b closed. Thread 0: (<!! a). Unreported: thread 0
  took 42 and the alts returned [false b]."
  [k]
  (let [ch-a (a/chan)
        ch-b (doto (a/chan) a/close!)
        prts (ports [ch-a 42] k ch-b)
        taker (race #(a/<!! ch-a))
        [_ port] (a/alts!! prts :priority true)]
    (if (= port ch-a)
      :alts-put-42
      (let [t (deref taker 200 ::blocked)]
        (if (= t 42)
          :UNREPORTED-taken-42-alts-reported-b
          (do (a/close! ch-a) (deref taker 1000 nil) :alts-reported-b-nothing-taken))))))

(defn go-twice
  "A go block's (alts! [a ... [b :x]]), b closed, raced by (>!! a 42) on another thread.
  The code after the alts! runs twice when both the callback and the immediate answer resume
  the block."
  [k]
  (let [ch-a (a/chan)
        ch-b (doto (a/chan) a/close!)
        runs (atom 0)
        done (a/chan 4)
        prts (ports ch-a k ch-b)
        start (java.util.concurrent.CountDownLatch. 1)
        putter (future (.await start) (a/>!! ch-a 42))]
    (a/go (.countDown start)
          (let [r (a/alts! prts :priority true)]
            (swap! runs inc)
            (a/>! done r)))
    (a/<!! done)
    (a/alts!! [done (a/timeout 200)])
    (when (= ::stuck (deref putter 100 ::stuck))
      (a/alts!! [ch-a (a/timeout 1000)]))
    (case @runs 1 :ran-once 2 :RAN-TWICE :unexplained)))

(defn run [nm f]
  (doseq [k [0 50 500]]
    (let [rs (frequencies (repeatedly trials #(f k)))]
      (println (format "%-15s extra channels %2d: %s" nm k (into (sorted-map) rs))))))

(let [res #(-> (Thread/currentThread) .getContextClassLoader (.getResource %) str)]
  (println "core.async" (res "clojure/core/async.clj"))
  (println "channels  " (res "clojure/core/async/impl/channels.clj")))
(run "take-lost" take-lost)
(run "put-unreported" put-unreported)
(run "go-twice" go-twice)
(shutdown-agents)
(System/exit 0)
