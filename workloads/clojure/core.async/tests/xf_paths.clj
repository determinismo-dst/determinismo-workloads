;; Transducer paths of core.async's channel, on the JVM: what the replica's theorems state
;; (core.async/lean/Async/Counterexamples.lean). Prints one line per check; exits 1 on a mismatch.
(require '[clojure.core.async :as a] '[clojure.datafy :refer [datafy]])

(defn summing [rf]
  (let [sum (volatile! 0)]
    (fn ([] (rf))
        ([r] (rf (unreduced (rf r @sum))))
        ([r x] (vswap! sum + x) r))))

(defn wait-puts [c n]
  (loop [k 0]
    (when (and (< (:put-count (datafy c)) n) (< k 2000))
      (Thread/sleep 1) (recur (inc k)))))

(def failed (atom false))
(defn check [what got want]
  (println (if (= got want) "ok  " "FAIL") what got)
  (when (not= got want) (reset! failed true)))

;; completion_every_take: (chan 2 summing), put 1 and 2, close, take five times
(let [c (a/chan 2 summing)]
  (a/>!! c 1) (a/>!! c 2) (a/close! c)
  (check "completion on every take:" (vec (repeatedly 5 #(a/<!! c))) [3 3 3 3 3]))
(check "into calls it once:" (into [] summing [1 2]) [3])

;; take_abort_releases: (chan 1 (take 2)), put 1; putters of 2 then 3 wait; take three times
(let [c (a/chan 1 (take 2))
      _ (a/>!! c 1)
      p2 (a/thread (a/>!! c 2))
      _ (wait-puts c 1)
      p3 (a/thread (a/>!! c 3))
      _ (wait-puts c 2)
      takes [(a/<!! c) (a/<!! c) (a/<!! c)]]
  (check "take 2 with two putters waiting, takes:" takes [1 2 nil])
  (check "putters told:" [(a/<!! p2) (a/<!! p3)] [true true]))

(shutdown-agents)
(System/exit (if @failed 1 0))
