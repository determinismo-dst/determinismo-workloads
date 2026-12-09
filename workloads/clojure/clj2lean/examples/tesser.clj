(ns tesser
  (:require [tesser.core :as t]))

;; tesser.core (aphyr/tesser at 8279f53), translated from its source with clojure.core's, run in
;; the world: `t/tesser` reduces chunks on worker futures (two: the world's availableProcessors)
;; that take chunks from one iterator under its lock, and combines their results under another.

;; A sum over chunks: 10 in every schedule (+ commutes and associates).
(defn sum []
  (t/tesser [[1 2] [3 4]] (t/fold +)))

;; The docstring's example: str does not commute, so the chunks' order shows.
(defn strs []
  (t/tesser [["hi"] ["there"]] (t/fold str)))

;; map and filter fused into the fold.
(defn mapped []
  (->> (t/map inc)
       (t/filter even?)
       (t/fold +)
       (t/tesser [[1 2 3] [4 5]])))

;; count.
(defn counted []
  (t/tesser [[1 2] [3] []] (t/count)))
