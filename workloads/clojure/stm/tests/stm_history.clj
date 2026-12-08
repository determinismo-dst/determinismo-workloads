;; A list-append history of Clojure's STM on the JVM, for the Lean replica of Elle to judge
;; (stm/lean/Judge.lean). Threads run random transactions over a few refs holding vectors:
;; reads (`@r`, or `(ensure r)` in ensure mode) and appends (`(alter r conj x)`, every x
;; distinct). No `commute`: its documented commit-time write would be judged as an anomaly
;; (see ../README.md).
;;
;; Usage: clojure.main stm_history.clj mixed|ensure threads txns-per-thread refs seed
;; Output, one event per line in real-time order:
;;   invoke <thread>
;;   ok <thread> r:<ref>:<v1>,<v2>,... a:<ref>:<x> ...   (what the committing attempt did)

(let [[mode threads n nrefs seed] *command-line-args*
      ensure? (= mode "ensure")
      threads (parse-long threads) n (parse-long n) nrefs (parse-long nrefs) seed (parse-long seed)
      refs (vec (repeatedly nrefs #(ref [])))
      counter (atom 0)
      log (java.util.concurrent.ConcurrentLinkedQueue.)
      lock (Object.)
      emit (fn [line] (locking lock (.add log line)))
      run (fn [t]
            (let [rnd (java.util.Random. (+ seed t))]
              (dotimes [_ n]
                (let [plan (vec (for [_ (range (inc (.nextInt rnd 4)))]
                                  (let [k (.nextInt rnd nrefs)]
                                    (if (.nextBoolean rnd) [:r k] [:a k (swap! counter inc)]))))]
                  (emit (str "invoke " t))
                  (let [obs (dosync
                              (vec (for [[f k x] plan]
                                     (do
                                       ;; let other threads in between operations
                                       (Thread/yield)
                                       (case f
                                         :r [:r k (if ensure? (ensure (refs k)) @(refs k))]
                                         :a (do (alter (refs k) conj x) [:a k x]))))))]
                    (emit (apply str "ok " t
                                 (for [[f k v] obs]
                                   (if (= f :r)
                                     (str " r:" k ":" (clojure.string/join "," v))
                                     (str " a:" k ":" v))))))))))
      fs (mapv (fn [t] (future (run t))) (range threads))]
  (run! deref fs)
  (doseq [line log] (println line))
  (shutdown-agents))
