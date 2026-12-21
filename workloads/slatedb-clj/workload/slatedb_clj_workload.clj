;; SPDX-License-Identifier: MIT
(ns slatedb-clj-workload
  "SlateDB Hardcore v3 distributed workload in Clojure (determinismo.workload over
  libdeterminismo), replicating workloads/slatedb/slatedb_test.zig 1-to-1 with a warm
  long-lived JVM driver + live nREPL/CIDER server (port 7888) on the :client node.

  Topology (6 nodes):
    s3        determinismo-s3 crash-durable multi-bucket S3 server + cloud faults
    writer-1  primary SlateDB 0.18.1 Db writer (SSI/SI, MergeOperator, CompactionFilter,
              FoyerHybridCache, ObjectStoreMirror, DbCacheManagerOps, segments, clones, Admin)
    writer-2  competing SlateDB Db writer (conditional-PUT fencing + failover)
    reader-1  independent DbReader (ManagedCheckpoint + Checkpoint(uuid) + monotonicity,
              plus WalReader & SstReader file inspection)
    compactor optional standalone Compactor (compactor_mode=standalone)
    client    warm Clojure JVM running all scenario commands via serve-commands (7889)
              and exposing live nREPL + CIDER middleware on port 7888"
  (:require [determinismo.json :as json]
            [determinismo.workload :as w])
  (:import (java.net URI)
           (java.net.http HttpClient HttpClient$Version HttpRequest HttpRequest$BodyPublishers
                          HttpResponse$BodyHandlers)
           (java.nio.file Files LinkOption Path)
           (java.time Duration)))

(set! *warn-on-reflection* true)

;; Constants ----------------------------------------------------------------------------------

(def s3-port 9000)
(def http-port 8080)
(def nrepl-port 7888)
(def keys-max 10)
(def keys-window-min 3)
(def keys-window-max 8)
(def window-ns 1000000000) ;; 1s virtual-time key rotation window (keeps append lists bounded)
(def pause-ms-min 15)
(def pause-ms-span 75)
(def all-keys (vec (range 1 (inc keys-max))))
(def mops-max 4)
(def elle-mops-max 16)
(def txns-per-driver 10)
(def rollback-sentinel-base (bit-shift-left 1 58))

(defonce ^:private timeline-start-ns (atom nil))

(defn window-base
  "1-based starting key of the current 1-second virtual-time rotation window.
  Keeps per-key list lengths bounded (~25-80 elements) so Elle histories and guest tmpfs
  stay O(N) instead of O(N^2) under 32-way warm-JVM parallelism."
  ^long []
  (let [t0 (long (or @timeline-start-ns
                     (let [now (System/nanoTime)]
                       (compare-and-set! timeline-start-ns nil now)
                       (or @timeline-start-ns now))))
        elapsed-ns (max 0 (- (System/nanoTime) t0))]
    (inc (quot elapsed-ns window-ns))))

(defn active-keys
  "Keys in the current rotation window (plus a small overlap)."
  []
  (let [b (window-base)]
    (vec (range b (+ b keys-max)))))

(def binary-path "workloads/slatedb/node/target/aarch64-unknown-linux-musl/release/slatedb-node")
(def s3-binary-path "services/s3/target/aarch64-unknown-linux-musl/release/determinismo-s3")
(def coverage {:include ["/slatedb/" "/src/app/" "/src/determinismo-s3/"]})

;; Node addressing & HTTP client --------------------------------------------------------------

(defonce ^:private node-addresses
  (delay
    (into {}
          (map (fn [{:keys [name address]}] [(keyword name) address]))
          (:nodes (w/system)))))

(defn node-addr
  "Resolved IP address for node keyword (e.g. :writer-1), falling back to its hostname."
  ^String [node-kw]
  (or (get @node-addresses node-kw) (name node-kw)))

(defonce ^:private ^HttpClient http-client
  (delay
    (-> (HttpClient/newBuilder)
        (.version HttpClient$Version/HTTP_1_1)
        (.connectTimeout (Duration/ofMillis 2000))
        (.build))))

(defn http-req
  "Send an HTTP/1.1 request to node-kw:port path. Returns {:status int :body string} or nil on I/O error."
  ([node-kw port method path body] (http-req node-kw port method path body 5000))
  ([node-kw port method path body timeout-ms]
   (try
     (let [uri (URI/create (str "http://" (node-addr node-kw) ":" port path))
           builder (-> (HttpRequest/newBuilder uri)
                       (.timeout (Duration/ofMillis (long timeout-ms))))
           req (case method
                 :get (.GET builder)
                 :post (-> builder
                           (.header "Content-Type" "application/json")
                           (.POST (HttpRequest$BodyPublishers/ofString (if (string? body) body (json/write-str body))))))
           resp (.send ^HttpClient @http-client (.build req) (HttpResponse$BodyHandlers/ofString))]
       {:status (.statusCode resp) :body (.body resp)})
     (catch InterruptedException e
       (.interrupt (Thread/currentThread))
       (throw e))
     (catch Throwable _
       nil))))

(defn http-json
  "POST or GET JSON from node-kw:port path; returns {:status int :data parsed-or-nil} or nil."
  ([node-kw port method path body] (http-json node-kw port method path body 5000))
  ([node-kw port method path body timeout-ms]
   (when-let [{:keys [status body]} (http-req node-kw port method path body timeout-ms)]
     (let [data (try (json/read-str body) (catch Throwable _ nil))]
       {:status status :data data :raw body}))))

;; Live REPL / Driver Helpers -----------------------------------------------------------------

(defn writer-quiesce! [node-kw]
  (= 200 (:status (http-req node-kw http-port :post "/quiesce" "{}" 2000))))

(defn writer-reopen!
  ([node-kw] (writer-reopen! node-kw 5000))
  ([node-kw timeout-ms]
   (= 200 (:status (http-req node-kw http-port :post "/reopen" "{}" timeout-ms)))))

(defn writer-ensure-open! [node-kw]
  (= 200 (:status (http-req node-kw http-port :post "/ensure_open" "{}" 5000))))

(defn writer-flush! [node-kw]
  (= 200 (:status (http-req node-kw http-port :post "/flush" "{}" 5000))))

(defn writer-health [node-kw]
  (let [{:keys [status data]} (http-json node-kw http-port :get "/health" nil 2000)]
    (when (= 200 status) data)))

(defn writer-open? [node-kw]
  (let [{:keys [ok open fenced]} (writer-health node-kw)]
    (boolean (and ok open (not fenced)))))

(defn active-writer []
  (cond
    (writer-open? :writer-1) :writer-1
    (writer-open? :writer-2) :writer-2
    :else nil))

(defn s3-faults! [enabled?]
  (= 200 (:status (http-req :s3 s3-port :post "/_faults" {:enabled (boolean enabled?)} 2000))))

(defn compactor-ensure! []
  (= 200 (:status (http-req :compactor http-port :post "/ensure" "{}" 2000))))

(defn node-http-up? [node-kw port]
  (= 200 (:status (http-req node-kw port :get "/health" nil 1000))))

(defn status!
  "Interactive REPL helper: inspect health of all cluster nodes at the current moment."
  []
  {:s3 (node-http-up? :s3 s3-port)
   :writer-1 (writer-health :writer-1)
   :writer-2 (writer-health :writer-2)
   :reader-1 (node-http-up? :reader-1 http-port)
   :compactor (node-http-up? :compactor http-port)})

;; Shared integrity checks --------------------------------------------------------------------

(defn- check-list-integrity [k vals source]
  (let [vals (vec (or vals []))
        bad-sentinel (some #(when (>= (long %) rollback-sentinel-base) %) vals)
        bad-dup (loop [seen #{} xs (seq vals)]
                  (when xs
                    (let [v (first xs)]
                      (if (contains? seen v)
                        v
                        (recur (conj seen v) (next xs))))))]
    (w/always (nil? bad-sentinel) "a rolled-back write never becomes visible"
              {:key k :value (or bad-sentinel 0) :source source})
    (w/always (nil? bad-dup) "a list never contains duplicate values"
              {:key k :value (or bad-dup 0) :source source})))

(defn- parse-key-map
  "Convert {:1 [v1 v2] ...} JSON map from /read into {1 [v1 v2] ...}."
  [m]
  (into {}
        (keep (fn [[k v]]
                (when-let [kn (try (Long/parseLong (name k)) (catch Throwable _ nil))]
                  [kn (vec (or v []))])))
        m))

;; Setup --------------------------------------------------------------------------------------

(defn setup-ready
  "Wait for all 5 HTTP listeners WITHOUT opening SlateDB yet so the setup snapshot
  happens before ClusterConfig (wal_mode, block_transformer, segment_mode, compactor_mode)
  is drawn — giving every timeline its own fresh mode combination."
  [_]
  (let [ready? (loop [tries 120]
                 (cond
                   (and (node-http-up? :s3 s3-port)
                        (node-http-up? :writer-1 http-port)
                        (node-http-up? :writer-2 http-port)
                        (node-http-up? :reader-1 http-port)
                        (node-http-up? :compactor http-port))
                   true
                   (zero? tries) false
                   :else (do (w/sleep-ms 100) (recur (dec tries)))))]
    (when-not ready?
      (throw (ex-info "SlateDB cluster nodes did not become ready" (status!))))
    ;; Anchor the 1s key-rotation window right before the setup snapshot so every
    ;; timeline starts at key 1 (populating k000001..k000005 for projected clones).
    (reset! timeline-start-ns (System/nanoTime))))

(defn- ensure-cluster-active! []
  (when-not (active-writer)
    (writer-ensure-open! :writer-1)
    (compactor-ensure!)
    (s3-faults! true)))

;; Parallel driver: Elle SSI list-append + MergeOperator + SSI range scans + rollbacks --------

(defn- pick-txn-target []
  (cond
    (zero? (w/random-below 6)) (w/choice [:writer-1 :writer-2])
    (writer-open? :writer-1) :writer-1
    (writer-open? :writer-2) :writer-2
    :else (w/choice [:writer-1 :writer-2])))

(defn- unique-val ^long [^long process ^long seq-num]
  (bit-or (bit-shift-left (bit-and process 0x00003fffffffffff) 12)
          (bit-and seq-num 0xfff)))

(defn- build-txn-ops [base key-count process value-seq]
  (let [base (long base)
        key-count (long key-count)
        max-key (+ base key-count -1)
        n-mops (inc (w/random-below mops-max))]
    (loop [i 0
           req-ops []
           asked []
           vseq (long value-seq)
           has-write? false
           used-merge? false
           used-scan? false]
      (if (= i n-mops)
        {:req-ops req-ops :asked asked :value-seq vseq
         :has-write? has-write? :used-merge? used-merge? :used-scan? used-scan?}
        (let [roll (w/random-below 20)]
          (cond
            (< roll 8)
            (let [k (+ base (w/random-below key-count))
                  v (unique-val process vseq)]
              (recur (inc i)
                     (conj req-ops {:op "append" :key k :val v})
                     (conj asked [:append k v])
                     (inc vseq) true used-merge? used-scan?))

            (< roll 13)
            (let [k (+ base (w/random-below key-count))
                  v (unique-val process vseq)]
              (recur (inc i)
                     (conj req-ops {:op "merge" :key k :val v})
                     (conj asked [:append k v])
                     (inc vseq) true true used-scan?))

            (or (< roll 17) (> (+ (count asked) 3) elle-mops-max))
            (let [k (+ base (w/random-below key-count))]
              (recur (inc i)
                     (conj req-ops {:op "r" :key k})
                     (conj asked [:r k nil])
                     vseq has-write? used-merge? used-scan?))

            :else
            (let [span (inc (w/random-below 2))
                  max-offset (if (> key-count span) (- key-count span) 1)
                  lo (+ base (w/random-below max-offset))
                  hi (min max-key (+ lo span))
                  scan-asked (into asked (for [k (range lo (inc hi))] [:r k nil]))]
              (recur (inc i)
                     (conj req-ops {:op "scan" :key lo :end_key hi})
                     scan-asked
                     vseq has-write? used-merge? true))))))))

(defn- decode-txn-done [done-ops asked]
  (let [result (reduce (fn [acc op-resp]
                         (let [op-type (:op op-resp)]
                           (cond
                             (= op-type "r")
                             (let [k (:key op-resp)
                                   vs (vec (or (:values op-resp) []))]
                               (check-list-integrity k vs "writer")
                               (conj acc [:r k vs]))

                             (= op-type "scan")
                             (if-let [entries (:scan_entries op-resp)]
                               (reduce (fn [a {:keys [key values]}]
                                         (let [vs (vec (or values []))]
                                           (check-list-integrity key vs "writer-scan")
                                           (conj a [:r key vs])))
                                       acc entries)
                               (reduced nil))

                             :else
                             (if (< (count acc) (count asked))
                               (conj acc (nth asked (count acc)))
                               (reduced nil)))))
                       []
                       done-ops)]
    (when (and result (= (count result) (count asked)))
      result)))

(defn drive-txns [_]
  (ensure-cluster-active!)
  (let [key-count (+ keys-window-min (w/swarm-index "slatedb.key_count" (- keys-window-max keys-window-min -1)))]
    (loop [txn-idx 0
           process (long (w/elle-process))
           value-seq 1
           rollback-seq 1]
      (when (< txn-idx txns-per-driver)
        (when (pos? txn-idx) (w/sleep-ms (+ pause-ms-min (w/random-below pause-ms-span))))
        (let [base (window-base)
              target (pick-txn-target)]
          (if (zero? (w/random-below 10))
            ;; Explicit rollback transaction with sentinel value.
            (let [k (+ base (w/random-below key-count))
                  sentinel (bit-or rollback-sentinel-base
                                   (bit-shift-left (bit-and process 0x00ffffff) 16)
                                   rollback-seq)
                  op-name (if (zero? (w/random-below 2)) "merge" "append")
                  {:keys [status data]} (http-json target http-port :post "/txn"
                                                   {:rollback true
                                                    :ops [{:op op-name :key k :val sentinel}]}
                                                   5000)]
              (when (and (= 200 status) (= "rolled_back" (:status data)))
                (w/sometimes true "a transaction was explicitly rolled back" {}))
              (recur (inc txn-idx) process value-seq (inc rollback-seq)))
            ;; Normal Elle list-append transaction.
            (let [{:keys [req-ops asked has-write? used-merge? used-scan?]
                   next-vseq :value-seq} (build-txn-ops base key-count process value-seq)
                  next-vseq (long next-vseq)
                  _ (w/elle-note :elle process :invoke asked)
                  resp (http-json target http-port :post "/txn" {:ops req-ops} 5000)
                  data (when (= 200 (:status resp)) (:data resp))
                  st (:status data)]
              (cond
                (nil? data)
                (if has-write?
                  (do (w/elle-note :elle process :info asked)
                      (w/sometimes true "a transaction's outcome is unknown" {})
                      (recur (inc txn-idx) (long (w/elle-process)) next-vseq rollback-seq))
                  (do (w/elle-note :elle process :fail asked)
                      (recur (inc txn-idx) process next-vseq rollback-seq)))

                (= st "ok")
                (if-let [done (and (= (count (:ops data)) (count req-ops))
                                   (decode-txn-done (:ops data) asked))]
                  (do (w/elle-note :elle process :ok done)
                      (w/sometimes true "a transaction committed" {})
                      (when used-merge? (w/sometimes true "a merge-operator transaction committed" {}))
                      (when used-scan? (w/sometimes true "a range-scan SSI transaction committed" {}))
                      (recur (inc txn-idx) process next-vseq rollback-seq))
                  (do (w/elle-note :elle process :info asked)
                      (recur (inc txn-idx) (long (w/elle-process)) next-vseq rollback-seq)))

                (= st "conflict")
                (do (w/elle-note :elle process :fail asked)
                    (w/sometimes true "a transaction was refused (OCC conflict)" {})
                    (recur (inc txn-idx) process next-vseq rollback-seq))

                (= st "fenced")
                (do (w/elle-note :elle process :fail asked)
                    (w/sometimes true "a writer was fenced" {})
                    (recur (inc txn-idx) process next-vseq rollback-seq))

                (= st "fenced_unknown")
                (do (w/elle-note :elle process :info asked)
                    (w/sometimes true "a writer was fenced" {})
                    (w/sometimes true "a transaction's outcome is unknown" {})
                    (recur (inc txn-idx) (long (w/elle-process)) next-vseq rollback-seq))

                (= st "unavailable")
                (do (w/elle-note :elle process :fail asked)
                    (w/sometimes true "a transaction was refused" {})
                    (recur (inc txn-idx) process next-vseq rollback-seq))

                :else
                (do (w/elle-note :elle process :info asked)
                    (w/sometimes true "a transaction's outcome is unknown" {})
                    (recur (inc txn-idx) (long (w/elle-process)) next-vseq rollback-seq))))))))))

;; Anytime commands ---------------------------------------------------------------------------

(defn drive-aux-txns [_]
  (when-let [target (active-writer)]
    (let [k1 (inc (w/random-below 6))
          k2 (inc (w/random-below 6))
          val (inc (w/random-below 10000))
          mode (w/random-below 3)
          payload (case (long mode)
                    0 {:isolation "si"
                       :ops [{:op "aux_put" :key k1 :val val}
                             {:op "aux_del" :key k1}
                             {:op "aux_get" :key k1}]}
                    1 {:isolation "si"
                       :ops [{:op "mark_read" :key (+ (window-base) (w/random-below keys-window-max))}
                             {:op "unmark_write" :key k2 :val val}]}
                    {:isolation "ssi"
                     :ops [{:op "aux_put" :key k1 :val val}
                           {:op "aux_get" :key k1}]})
          {:keys [status data]} (http-json target http-port :post "/txn" payload 5000)]
      (when (and (= 200 status) (= "ok" (:status data)))
        (let [ops (:ops data)]
          (cond
            (and (zero? mode) (= 3 (count ops)))
            (do (w/always (nil? (:val (nth ops 2))) "delete within a transaction hides prior write" {:key k1})
                (w/sometimes true "a delete tombstone transaction committed" {}))

            (= 1 mode)
            (w/sometimes true "a Snapshot-Isolation mark_read/unmark_write transaction committed" {})

            (and (= 2 mode) (= 2 (count ops)))
            (w/always (= val (:val (nth ops 1))) "aux_get reads its own aux_put within a transaction"
                      {:key k1 :expected val})))))))

(defn check-snapshot [_]
  (when-let [target (active-writer)]
    (let [{:keys [status data]} (http-json target http-port :post "/snapshot/take" {:keys (active-keys)} 5000)]
      (when (and (= 200 status) (:ok data) (pos? (long (or (:id data) 0))))
        (let [snap-id (:id data)]
          (w/sleep-ms 300)
          (let [{vstatus :status vdata :data} (http-json target http-port :post "/snapshot/verify" {:id snap-id} 5000)]
            (when (and (= 200 vstatus) (:ok vdata))
              (w/always (:matches vdata) "DbSnapshot remains immutable across concurrent writes and compactions"
                        {:snap_id snap-id
                         :get_matches (:get_matches vdata)
                         :scan_matches (:scan_matches vdata)})
              (w/sometimes true "DbSnapshot immutability verified across concurrent activity" {}))))))))

(defn check-checkpoint-and-clone [_]
  (when-let [writer (active-writer)]
    (let [{:keys [status data]} (http-json writer http-port :post "/checkpoint/create" {} 6000)]
      (when (and (= 200 status) (:ok data) (seq (:id data)))
        (let [cp-id (:id data)
              read-req {:checkpoint_id cp-id :keys (active-keys)}
              {bstatus :status bdata :data} (http-json :reader-1 http-port :post "/read_checkpoint" read-req 6000)]
          (when (and (= 200 bstatus) (:ok bdata) (:values bdata))
            (let [before-map (parse-key-map (:values bdata))]
              (doseq [[k vs] before-map]
                (check-list-integrity k vs "checkpoint-before-gc"))
              (w/sleep-ms 1500)
              (let [{astatus :status adata :data} (http-json :reader-1 http-port :post "/read_checkpoint" read-req 6000)]
                (when (and (= 200 astatus) (:ok adata) (:values adata))
                  (let [after-map (parse-key-map (:values adata))]
                    (w/always (= before-map after-map)
                              "pinned checkpoint remains readable and identical after aggressive GC"
                              {:checkpoint_id cp-id})
                    (w/sometimes true "pinned checkpoint survived aggressive GC" {})
                    (let [clone-writer (or (active-writer) writer)
                          {cstatus :status cdata :data} (http-json clone-writer http-port :post "/clone/verify" read-req 12000)]
                      (when (and (= 200 cstatus) (:ok cdata))
                        (w/always (and (:state_matches cdata) (:parent_clean cdata))
                                  "clone preserves checkpoint state and isolates mutations from parent"
                                  {:state_matches (:state_matches cdata)
                                   :clone_write_ok (:clone_write_ok cdata)
                                   :parent_clean (:parent_clean cdata)})
                        (w/sometimes true "database clone verified against checkpoint and isolated from parent" {})))))))))))))

(defn drive-failover [_]
  (let [w1-open (writer-open? :writer-1)
        w2-open (writer-open? :writer-2)]
    (if (and (zero? (w/random-below 3)) (or w1-open w2-open))
      (when (writer-flush! (if w1-open :writer-1 :writer-2))
        (w/sometimes true "a writer flushed to S3" {}))
      (let [next-w (if (and w1-open (not w2-open)) :writer-2 :writer-1)]
        (when (writer-reopen! next-w)
          (w/sometimes true "a writer took over via fencing" {}))))))

(defn check-reader [_]
  (let [{:keys [status data]} (http-json :reader-1 http-port :post "/read" {:keys (active-keys)} 5000)]
    (when (and (= 200 status) (:ok data) (:values data))
      (let [m (parse-key-map (:values data))
            saw-any? (some (comp seq val) m)]
        (doseq [[k vs] m]
          (check-list-integrity k vs "reader"))
        (when saw-any?
          (w/sometimes true "reader observed committed data" {}))))))

(defn check-reader-latest [_]
  (let [{:keys [status data]} (http-json :reader-1 http-port :post "/read_latest" {:keys (active-keys)} 5000)]
    (when (and (= 200 status) (:ok data) (:values data))
      (let [m (parse-key-map (:values data))
            saw-any? (some (comp seq val) m)]
        (doseq [[k vs] m]
          (check-list-integrity k vs "reader-latest"))
        (when saw-any?
          (w/sometimes true "FollowLatest reader observed committed data" {}))))))

(defn drive-bulk-scan [_]
  (let [target (w/choice [:writer-1 :writer-2])]
    (when (= 200 (:status (http-req target http-port :post "/bulk_scan" "{}" 8000)))
      (w/sometimes true "bulk multi-block scan & seek completed" {}))))

(defn drive-ttl-check [_]
  (when-let [target (active-writer)]
    (when (= 200 (:status (http-req target http-port :post "/ttl_test" "{}" 8000)))
      (w/sometimes true "TTL expiration check completed" {}))))

(defn drive-batch-status [_]
  (when-let [target (active-writer)]
    (when (= 200 (:status (http-req target http-port :post "/batch_verify" "{}" 8000)))
      (w/sometimes true "atomic WriteBatch and DbStatus check completed" {}))))

(defn drive-cf-merge-ttl [_]
  (when-let [target (active-writer)]
    (compactor-ensure!)
    (when (= 200 (:status (http-req target http-port :post "/cf_merge_verify" "{}" 12000)))
      (w/sometimes true "merge-over-tombstone and CompactionFilter check completed" {}))))

(defn drive-admin-clone-gc [_]
  (when-let [target (active-writer)]
    (when (= 200 (:status (http-req target http-port :post "/admin_verify" "{}" 12000)))
      (w/sometimes true "Admin, projected clone, and detach GC check completed" {}))))

(defn drive-segments-scan [_]
  (when-let [target (active-writer)]
    (when (= 200 (:status (http-req target http-port :post "/prefix_scan_verify" "{}" 8000)))
      (w/sometimes true "prefix scan and recency scan completed" {}))
    (when (= 200 (:status (http-req :reader-1 http-port :post "/reader_scan" "{}" 8000)))
      (w/sometimes true "DbReader scan and scan_prefix completed" {}))))

(defn drive-inspect-files [_]
  (when (= 200 (:status (http-req :reader-1 http-port :post "/inspect_files" "{}" 8000)))
    (w/sometimes true "WalReader and SstReader inspection completed" {})))

(defn drive-conflict-verify [_]
  (when-let [target (active-writer)]
    (when (= 200 (:status (http-req target http-port :post "/conflict_verify" "{}" 8000)))
      (w/sometimes true "positive SI/SSI/phantom conflict verification completed" {}))))

;; Eventually: post-fault crash recovery, Elle durability check, DbReader convergence ---------

(defn- committed-appends
  "Stream /opt/determinismo/records/elle.jsonl line-by-line (O(1) memory, avoiding
  whole-file StringSeq JSON parsing) and return {key #{val ...}} for all :ok appends."
  []
  (let [path (Path/of "/opt/determinismo/records/elle.jsonl" (make-array String 0))]
    (if-not (Files/exists path (make-array LinkOption 0))
      {}
      (with-open [rdr (Files/newBufferedReader path)]
        (loop [acc {}]
          (if-let [line (.readLine rdr)]
            (if (re-find #"\"type\"\s*:\s*\"ok\"" line)
              (recur (reduce (fn [m [_ ks vs]]
                               (update m (Long/parseLong ks) (fnil conj #{}) (Long/parseLong vs)))
                             acc
                             (re-seq #"\[\"append\"\s*,\s*(\d+)\s*,\s*(\d+)\]" line)))
              (recur acc))
            acc))))))

(defn- read-writer-key [k]
  (loop [tries 30]
    (let [{:keys [status data]} (http-json :writer-1 http-port :post "/txn"
                                           {:ops [{:op "r" :key k}]} 5000)]
      (if (and (= 200 status) (= "ok" (:status data)) (= 1 (count (:ops data))))
        (let [vals (vec (or (:values (first (:ops data))) []))]
          (check-list-integrity k vals "final-read")
          vals)
        (when (pos? tries)
          (writer-reopen! :writer-1)
          (w/sleep-ms 100)
          (recur (dec tries)))))))

(defn final-converge [_]
  ;; Disable S3-level HTTP fault injection now that platform faults stopped.
  (loop [tries 20]
    (when (and (pos? tries) (not (s3-faults! false)))
      (w/sleep-ms 50)
      (recur (dec tries))))

  ;; Quiesce both writers before reopening/snapshotting ground truth.
  (writer-quiesce! :writer-1)
  (writer-quiesce! :writer-2)

  ;; Force a fresh writer-1 reopen (full WAL/L0/SR crash recovery from S3).
  ;; Use a 60s HTTP timeout because replaying 180s of WALs + Foyer recovery can exceed 10s;
  ;; if a call times out while writer-1 finishes opening in the background, accept it via
  ;; writer-open? instead of piling up redundant /reopen calls behind open_lock.
  (let [recovered? (loop [tries 6]
                     (writer-quiesce! :writer-1)
                     (cond
                       (writer-reopen! :writer-1 60000) true
                       (writer-open? :writer-1) true
                       (<= tries 1) false
                       :else (do (w/sleep-ms 500) (recur (dec tries)))))]
    (w/always recovered? "writer recovers after faults stop" {})
    (when recovered?
      (writer-flush! :writer-1)
      ;; Read recovered ground truth for all committed keys and verify every committed append survived.
      (let [appends (committed-appends)
            target-keys (if (seq appends) (vec (sort (keys appends))) all-keys)
            expected (into {} (keep (fn [k] (when-let [vs (read-writer-key k)] [k vs])) target-keys))
            judged (reduce (fn [n [k committed-vals]]
                             (if-let [actual (get expected k)]
                               (let [actual-set (set actual)
                                     missing (remove actual-set committed-vals)]
                                 (w/always (empty? missing) "every committed append is in the final read"
                                           {:key k :missing (vec (take 16 missing))})
                                 (inc n))
                               n))
                           0 appends)]
        (when (seq appends)
          (w/sometimes (pos? judged) "the final reads reach a node once faults stop" {:keys (count appends)}))

        ;; Verify independent DbReader converges to the exact recovered writer state.
        (when (= (count expected) (count target-keys))
          (let [converged?
                (loop [tries 60]
                  (let [{:keys [status data]} (http-json :reader-1 http-port :post "/read" {:keys target-keys} 5000)
                        rmap (when (and (= 200 status) (:ok data) (:values data))
                               (parse-key-map (:values data)))]
                    (if (and rmap
                             (every? (fn [k]
                                       (when-let [rv (get rmap k)]
                                         (check-list-integrity k rv "final-reader")
                                         (= rv (get expected k))))
                                     target-keys))
                      true
                      (if (<= tries 1)
                        false
                        (do (w/sleep-ms 150) (recur (dec tries)))))))]
            (w/always converged? "DbReader converges to writer state after recovery" {})))))))

;; System Definition --------------------------------------------------------------------------

(def ^:private s3-faults
  {:crash true
   :restart true
   :disk-lost-writes false
   :signals true
   :file-errors true
   :names-follow-liveness true})

(def ^:private compute-faults
  {:crash true
   :restart true
   :stop true
   :wipe true
   :clock-skew true
   :clock-skew-ms-max 1500
   :disk true
   :disk-lost-writes true
   :file-errors true
   :signals true})

(def ^:private client-faults
  {:pause false :isolate false :partition false :sync-stall false
   :disk-lost-writes false :degrade false :runner-links false
   :throttle false :process-pause false :interleave false})

(def ^:private client-node
  [:client {:build {:context "workloads/slatedb-clj" :dockerfile "Dockerfile.client"}
            :command ["sh" "-c" "/opt/workload/run prepare && exec /opt/workload/run nrepl 7888 0.0.0.0"]
            :after [:s3]
            :ready {:tcp nrepl-port :timeout-s 180}
            :faults client-faults}])

(defn- docker-profile []
  (let [build {:context "workloads/slatedb" :dockerfile "Dockerfile"}
        s3-build {:context "workloads/slatedb" :dockerfile "Dockerfile.s3"}]
    {:name "default"
     :nodes [[:s3 {:build s3-build
                   :command ["--listen" "0.0.0.0:9000" "--data" "/data" "--bucket" "slate" "--bucket" "slate-wal"]
                   :ready {:tcp s3-port}
                   :faults s3-faults
                   :coverage coverage}]
             [:writer-1 {:build build
                         :command ["writer" "--listen" "0.0.0.0:8080" "--s3" "http://s3:9000" "--cache" "/data/cache"]
                         :after [:s3]
                         :ready {:tcp http-port}
                         :faults compute-faults
                         :coverage coverage}]
             [:writer-2 {:build build
                         :command ["writer" "--listen" "0.0.0.0:8080" "--s3" "http://s3:9000" "--cache" "/data/cache"]
                         :after [:s3]
                         :ready {:tcp http-port}
                         :faults compute-faults
                         :coverage coverage}]
             [:reader-1 {:build build
                         :command ["reader" "--listen" "0.0.0.0:8080" "--s3" "http://s3:9000" "--cache" "/data/cache"]
                         :after [:s3]
                         :ready {:tcp http-port}
                         :faults compute-faults
                         :coverage coverage}]
             [:compactor {:build build
                          :command ["compactor" "--listen" "0.0.0.0:8080" "--s3" "http://s3:9000"]
                          :after [:s3]
                          :ready {:tcp http-port}
                          :faults compute-faults
                          :coverage coverage}]
             client-node]}))

(defn- binary-profile []
  {:name "binary"
   :nodes [[:s3 {:binary s3-binary-path
                 :command ["--listen" "0.0.0.0:9000" "--data" "/data" "--bucket" "slate" "--bucket" "slate-wal"]
                 :ready {:tcp s3-port}
                 :faults s3-faults
                 :coverage coverage}]
           [:writer-1 {:binary binary-path
                       :command ["writer" "--listen" "0.0.0.0:8080" "--s3" "http://s3:9000" "--cache" "/data/cache"]
                       :after [:s3]
                       :ready {:tcp http-port}
                       :faults compute-faults
                       :coverage coverage}]
           [:writer-2 {:binary binary-path
                       :command ["writer" "--listen" "0.0.0.0:8080" "--s3" "http://s3:9000" "--cache" "/data/cache"]
                       :after [:s3]
                       :ready {:tcp http-port}
                       :faults compute-faults
                       :coverage coverage}]
           [:reader-1 {:binary binary-path
                       :command ["reader" "--listen" "0.0.0.0:8080" "--s3" "http://s3:9000" "--cache" "/data/cache"]
                       :after [:s3]
                       :ready {:tcp http-port}
                       :faults compute-faults
                       :coverage coverage}]
           [:compactor {:binary binary-path
                        :command ["compactor" "--listen" "0.0.0.0:8080" "--s3" "http://s3:9000"]
                        :after [:s3]
                        :ready {:tcp http-port}
                        :faults compute-faults
                        :coverage coverage}]
           client-node]})

(def program
  {:profiles [(docker-profile) (binary-profile)]
   :node :client
   :program "/opt/workload/run"
   :scenarios [{:name "append"
                ;; SlateDB's MonotonicClock enforces a 10s max backward lag; node-level
                ;; clock_skew (1.5s) tests NTP skew without 60s clock_skip snapbacks.
                :clock-skip false
                :commands [(w/setup "ready" #'setup-ready)
                           (w/parallel-driver "txn" #'drive-txns)
                           (w/anytime "failover" #'drive-failover)
                           (w/anytime "snapshot" #'check-snapshot)
                           (w/anytime "checkpoint_clone" #'check-checkpoint-and-clone)
                           (w/anytime "aux_txn" #'drive-aux-txns)
                           (w/anytime "reader" #'check-reader)
                           (w/anytime "reader_latest" #'check-reader-latest)
                           (w/anytime "bulk_scan" #'drive-bulk-scan)
                           (w/anytime "ttl_check" #'drive-ttl-check)
                           (w/anytime "batch_status" #'drive-batch-status)
                           (w/anytime "cf_merge_ttl" #'drive-cf-merge-ttl)
                           (w/anytime "admin_clone_gc" #'drive-admin-clone-gc)
                           (w/anytime "segments_scan" #'drive-segments-scan)
                           (w/anytime "inspect_files" #'drive-inspect-files)
                           (w/anytime "conflict_verify" #'drive-conflict-verify)
                           (w/eventually "converge" #'final-converge)]}]
   :checks {:elle (w/elle-check {:consistency "serializable"})}})

(defn -main [& arguments]
  (w/main program arguments))
