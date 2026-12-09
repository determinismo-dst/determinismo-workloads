(ns types)

;; Protocols, records, deftypes, extend-protocol, reify.

(defprotocol Shape
  (area [s])
  (scale [s k]))

(defrecord Rect [w h]
  Shape
  (area [_] (* w h))
  (scale [_ k] (->Rect (* w k) (* h k))))

(deftype Sq [side]
  Shape
  (area [_] (* side side))
  (scale [_ k] (Sq. (* side k))))

(extend-protocol Shape
  Long
  (area [n] n)
  (scale [n k] (* n k))
  nil
  (area [_] 0)
  (scale [_ _] nil))

(defn areas [] (mapv area [(->Rect 2 3) (Sq. 4) 5 nil]))

(defn scaled [] [(scale (->Rect 1 2) 3) (area (scale (Sq. 2) 5)) (scale 7 2) (scale nil 2)])

(defn record-map []
  (let [r (->Rect 7 8)]
    [(:w r) (:h r) (:z r) (get r :w) (= r (->Rect 7 8)) (= r (map->Rect {:w 7 :h 8}))]))

(defn record-extra []
  (let [r (map->Rect {:w 1 :h 2 :color :red})]
    [(:color r) (:w r) r]))

(defn anon []
  (let [k 10
        s (reify Shape (area [_] k) (scale [this _] this))]
    [(area s) (= s (scale s 3))]))

(defn no-impl [] (area "str"))

(defn field-access [] [(.-side (Sq. 9)) (.w (->Rect 3 4))])

;; A protocol over a tree: recursion through the protocol.
(defprotocol Sized (node-count [t]))

(defrecord Leaf [v] Sized (node-count [_] 1))

(defrecord Node [l r] Sized (node-count [_] (+ (node-count l) (node-count r))))

(defn tree-size [] (node-count (->Node (->Leaf 1) (->Node (->Leaf 2) (->Leaf 3)))))
