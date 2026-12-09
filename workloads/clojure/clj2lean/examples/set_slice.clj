(ns set-slice
  "The first real consumer: clojure.set, translated from its own source."
  (:require [clojure.set :as set]))

(defn union-count [a b]
  (count (set/union a b)))

(defn union-has [a b x]
  (contains? (set/union a b) x))

(defn union-empty-count []
  (count (set/union)))

(defn union-one-count [a]
  (count (set/union a)))

(defn difference-count [a b]
  (count (set/difference a b)))

(defn subset? [a b]
  (set/subset? a b))

(defn superset? [a b]
  (set/superset? a b))

(defn select-positive-count [s]
  (count (set/select (fn [x] (> x 0)) s)))

(defn intersection-count [a b]
  (count (set/intersection a b)))

(defn index-count [xrel ks]
  (count (set/index xrel ks)))

(defn index-contains [xrel ks k]
  (contains? (set/index xrel ks) k))

(defn join-count [xrel yrel]
  (count (set/join xrel yrel)))

(defn join-has [xrel yrel x]
  (contains? (set/join xrel yrel) x))

(defn rename-get [m k]
  (get (set/rename-keys m {:a :x}) k))

(defn invert-get [m k]
  (get (set/map-invert m) k))

(defn join-keymap-count [xrel yrel km]
  (count (set/join xrel yrel km)))

(defn join-keymap-has [xrel yrel km x]
  (contains? (set/join xrel yrel km) x))

(defn difference-three-count [a b c]
  (count (set/difference a b c)))
