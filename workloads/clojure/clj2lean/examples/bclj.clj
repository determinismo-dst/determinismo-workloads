(ns bclj
  (:require [clojure.datafy :refer [datafy]]
            [bifurcan-clj.core :as b]
            [bifurcan-clj.map :as bm]
            [bifurcan-clj.list :as bl]
            [bifurcan-clj.set :as bs]))

;; bifurcan-clj (aphyr/bifurcan-clj) translated by clj2lean, calling bifurcan (lacuna/bifurcan)
;; translated by java2lean, in one world: Clojure's calls of bifurcan's methods, and bifurcan's
;; calls of Clojure's fns (bifurcan-clj's Functional wrappers) and of Clojure's values
;; (keywords' hashCode and equals).

(defn map-put-get []
  (-> bm/empty (bm/put :a 1) (bm/put :b 2) (bm/get :a)))

(defn map-from-size []
  (b/size (bm/from {:a 1 :b 2 :c 3})))

(defn map-remove []
  (let [m (bm/remove (bm/from {:a 1 :b 2}) :a)]
    [(b/size m) (bm/get m :a :none) (bm/get m :b)]))

;; update through a Clojure fn bifurcan calls (bifurcan-clj's Functional, a deftype)
(defn map-update []
  (-> (bm/from {:a 1}) (bm/update :a inc) (bm/update :b (fnil inc 10)) datafy))

;; back to Clojure: datafy (a protocol extended to bifurcan's interfaces)
(defn map-datafy []
  (datafy (bm/from {:x [1 2] :y "z"})))

(defn list-ops []
  (let [l (bl/from [1 2 3])]
    [(b/size l) (b/nth l 1) (datafy (bl/add-last l 4)) (datafy (bl/add-first l 0))]))

(defn list-seq []
  (reduce + (seq (bl/from (range 10)))))

(defn set-ops []
  (let [a (bs/from [1 2 3]) c (bs/from [2 3 4])]
    [(sort (datafy (bs/union a c))) (sort (datafy (bs/intersection a c))) (bs/contains? a 1)]))
