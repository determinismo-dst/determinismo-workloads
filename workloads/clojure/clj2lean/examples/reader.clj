;; Run with: ./examples/repl.sh examples/reader.clj
(println "form" (pr-str (read-string "(+ 1 2)")))
(println "coll" (pr-str (read-string "[1 {:a 2}]")))
(println "char" (pr-str (read-string "\\a")))
(println "discard" (pr-str (read-string "#_ignored 42")))
