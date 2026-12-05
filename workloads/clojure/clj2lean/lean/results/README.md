# Results

`summary.txt` is the current gate output. Regenerate it with `collect.sh` (needs `CLOJURE_CP`
and `CLOJURE_HOME` as in `../REPROS.md`):

```sh
CLOJURE_CP=... CLOJURE_HOME=... ./collect.sh
```

The gates are differentials against the pinned Clojure JVM, not self-consistency checks.
