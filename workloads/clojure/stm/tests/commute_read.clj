;; A read after `commute` in Clojure's STM, on the JVM: what the replica's theorems state
;; (stm/lean/Stm/Counterexamples.lean). Each case runs transaction T1, which starts, waits while
;; T2 commits, then commutes and reads. clojure.org/reference/refs: "All reads of Refs will see a
;; consistent snapshot of the 'Ref world' as of the starting point of the transaction (its 'read
;; point'). The transaction will see any changes it has made."
;;
;; Usage: clojure.main commute_read.clj release|fixed
;; Prints what T1 saw and what its snapshot plus its own changes give; exits 1 if the outcome is
;; not the one expected for the argument. release: 1.12.3's, T1 sees T2's commit on its first
;; attempt. fixed (tests/fix.patch): T1 sees its snapshot, on its first attempt if the ref kept
;; the version at its read point, otherwise on a second attempt after a read fault.

(def expect (keyword (or (first *command-line-args*) "release")))
(def failed (atom false))

(defn run-case
  "T1's body gets `wait`, to call once after its first reads; T2 runs while it waits."
  [t1-body t2]
  (let [started (promise) t2-done (promise) tries (atom 0)
        f (future
            (dosync
              (swap! tries inc)
              (t1-body (fn [] (when (= 1 @tries) (deliver started true) @t2-done)))))]
    @started
    (t2)
    (deliver t2-done true)
    [@f @tries]))

(defn check
  "`pre`: T1's snapshot plus its own changes if its read point is before T2; `post`: if after
  (a retry); `release`: what 1.12.3 gives on the first attempt."
  [what saw tries pre post release]
  (let [ok (case expect
             :release (and (= saw release) (= tries 1))
             :fixed (or (and (= tries 1) (= saw pre)) (and (= tries 2) (= saw post))))]
    (println (if ok "ok  " "FAIL") what "T1 saw" saw "attempts" tries
             "| snapshot plus own changes:" pre "(read point before T2)," post "(after)")
    (when-not ok (reset! failed true))))

;; commute_read_not_snapshot: x = []; T2 conj 1; T1: (commute x conj 2), @x
(let [x (ref [])
      [saw tries] (run-case (fn [wait] (wait) (commute x conj 2) @x)
                            #(dosync (alter x conj 1)))]
  (check "commute then read:" saw tries [2] [1 2] [1 2])
  (println "     final x" @x))

;; the same with history kept: a fixed doCommute finds the version at the read point
(let [x (ref [] :min-history 2)
      [saw tries] (run-case (fn [wait] (wait) (commute x conj 2) @x)
                            #(dosync (alter x conj 1)))]
  (check "commute then read, :min-history 2:" saw tries [2] [1 2] [1 2])
  (println "     final x" @x))

;; a, b counters kept equal by T2; T1: @a, (commute b inc), @b
(let [a (ref 0) b (ref 0)
      [saw tries] (run-case (fn [wait] (let [av @a] (wait) [av (commute b inc) @b]))
                            #(dosync (alter a inc) (alter b inc)))]
  (check "counters a = b, T1 [@a (commute b inc) @b]:" saw tries [0 1 1] [1 2 2] [0 2 2])
  (println "     final a" @a "b" @b))

;; two vectors appended together by T2; T1: @s, (commute r conj 1), @r
(let [r (ref []) s (ref [])
      [saw tries] (run-case (fn [wait] (let [sv @s] (wait) (commute r conj 1) {:s sv :r @r}))
                            #(dosync (alter r conj 2) (alter s conj 2)))]
  (check "r, s appended together, T1 {@s, (commute r conj 1), @r}:" saw tries
         {:s [] :r [1]} {:s [2] :r [2 1]} {:s [] :r [2 1]})
  (println "     final r" @r "s" @s))

;; what T1 saw, written into a third ref and committed: a, b kept equal by T2
(let [a (ref 0) b (ref 0) seen (ref [])
      [saw tries] (run-case (fn [wait]
                              (let [av @a]
                                (wait)
                                (let [bv (dec (commute b inc))] ; b before T1's own inc
                                  (alter seen conj {:a av :b bv})
                                  @seen)))
                            #(dosync (alter a inc) (alter b inc)))]
  (check "committed record of T1's view of a, b:" saw tries [{:a 0 :b 0}] [{:a 1 :b 1}] [{:a 0 :b 1}])
  (println "     committed seen" @seen "final a" @a "b" @b))

(println "LockingTransaction from" (str (.getResource (clojure.lang.RT/baseLoader) "clojure/lang/LockingTransaction.class")))
(shutdown-agents)
(System/exit (if @failed 1 0))
