;; Run with: ./examples/repl.sh examples/compiler.clj
(println "eval" (eval '(+ 1 2)))
(println "fn-nil" ((fn* [] 42)))
(println "fn-param" ((fn* [x] x) 7))
(println "let-if" (let* [x 1] (if x 2 3)))
(println "macroexpand" (pr-str (macroexpand '(when true 1))))
