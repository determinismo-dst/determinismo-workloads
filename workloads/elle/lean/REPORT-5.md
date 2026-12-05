# Elle 4e359e5 in Lean 4: round 5, the search, the exceptions and rw-register

Round 4 proved Theorem 1 for any closed walk of the analysis's edges that its explainers explain, and left open whether the cycles Elle reports are such walks: `bfsSearch` was a `partial def`, so nothing could be said about what it returns. Round 5 makes the search total, proves what it returns and that it terminates, carries Theorem 1 to every cycle list-append's check reports (timeouts included), proves that list-append's check throws no exception, and proves Theorem 1 for every cycle rw-register's check reports, the deployed service's configuration (D13's fix) included. Rounds 1 to 4 are in `REPORT.md` to `REPORT-4.md`.

Versions:
- Elle main is still 4e359e5. Lean v4.36.0, `sdk/lean` b8f9cc9, as in round 4.
- `lake build Elle elle-r6` builds round 5. The proofs are in `Elle/R5/` (5,790 lines, 279 theorems); `Elle/R5/Theorems5.lean` prints their axioms.
- The round's runner is `elle-r6` (`Main6.lean`). Results are in `results/r5/`.

## Replica changes this round

- `Elle/Bfs.lean`: `search-from-op` and `trim-loop` (bfs.clj:96-155) were mutually recursive `partial def`s. Now:
  - `scanShell` is one shell's loop over its paths (round 1's `for` with an early `return`, as a function on the list): the first valid loop without a tail is the cycle; a valid loop with a tail is trimmed and searched again; other loops are dropped; the other paths are kept, in order.
  - `shells` is the loop over shells (round 1's `while`, with its counter `verts + 2` as the bound).
  - `searchFromOpN depth` is the search, structural on how deep `trim-loop`'s searches nest. `searchFromOp` runs it at the edge count plus one, `trimLoop` and `bfsSearch` as before.
  - Round 1's `partial def`s stay, as `searchFromOpPartial`, `trimLoopPartial` and `bfsSearchPartial`, to compare against.
- `Main6.lean` (`elle-r6`): `bfs`, the comparison below; `rr-witness`, what rw-register's check reports for the witness history below, under each configuration covered, the deployed service's for five models among them.

Nothing else in the replica changed. One proof change outside round 5's files: round 4's order lemmas (`pairIndex_ok`, `lt_invIdx_of_proc`, `lt_invIdx_of_realtime`, the graphs' `_src_ok`, in `Elle/R4/Orders.lean`) and round 5's (`pairIndex_symm`, `processGraph_edge`, `realtimeGraph_edge`, ...) used list-append's `WF` only for "each op sits at its index". They now take that alone (`IdxOK`, the `_ix` versions), so rw-register uses them; round 4's statements stay, as wrappers. `bfsSearch` is the only caller's entry point (`cycleInSccOfType`, Txn.lean).

## Theorems proved

Each has the axioms `propext`, `Classical.choice`, `Quot.sound` only (`ofRank_orderOK` needs no `Classical.choice`). None uses `sorry` or `native_decide`.

### The search returns cycles of its graph (`Elle/R5/Search.lean`)

- **`bfsSearch_closedWalk`**: a cycle `bfsSearch` returns is a closed walk of the graph it searched. It has at least two vertices, the first equals the last, and each consecutive pair is an edge.
  - `PathOK`, the invariant of every path in a search: its vertices are a walk of the graph, its last vertex is `lastIndex`, the others are `indexSet`, and those are distinct.
  - `step_stepRel`: every path `BFSPath.step` returns (BFSPath.java:204-292) is a `stepRel` of the path, one vertex longer. `stepRel_fields` says what every branch of `stepRel` writes.
  - `expand_ok`: `expand-paths` keeps `PathOK`. `loop_closedWalk`: a loop without a tail is a closed walk.
  - `scan_inl`, `scan_inr`, `shells_closedWalk`, `searchFromOpN_closedWalk`: the shells, and the nested searches in their subgraphs, at any depth.
- **`OrderOK`**: the iteration order lists only what it is given. `default_orderOK` (Bifurcan's CHAMP order, `Hash.opsOrder`) and `ofRank_orderOK` (an order by rank) prove it for both orders the replica uses.

### The search terminates (`Elle/R5/Search.lean`)

Round 4 said the loop trimming "may not terminate in general". It does, for every graph:

- **`select_trimmed_lt`**: a trimmed loop leaves out the path's first vertex. The path's vertices other than the last are distinct, and its last is not its first, since the loop has a tail. So the subgraph the nested search runs in has fewer edges: the path's first edge is not in it.
- **`searchFromOpN_enough`**: with more depth than the graph has edges, every depth gives the same result. So `searchFromOp`'s depth never runs out, and the function is the search with no bound on nesting.
- **`searchFromOp_unfold`**: `searchFromOp` and `trimLoop` satisfy the equations of round 1's `partial def`s: the search from `op` is its shells, with `trim-loop` (the search from each vertex of the trimmed loop, in its subgraph) for each valid loop with a tail.

### Every reported cycle is covered by Theorem 1 (`Elle/R5/Reported.lean`, `Elle/R5/Fallback.lean`, `Elle/R5/Analyze.lean`)

- `cycleInSccOfType_ok`: a cycle `cycle-in-scc-of-type` (txn.clj:758) returns is a closed walk of the SCC's subgraph (projection keeps only edges of the graph), and explains to the steps reported with it.
- `sccSearches_ok`, `cycleCasesInSccE_ok`: those are the only cycle cases `cycle-cases-in-scc` reports.
- **`fallbackCycle_walk`**: when a search times out, `cycle-cases-in-scc` reports `fallback-cycle` (graph.clj:490). It returns nothing or a closed walk of the SCC's subgraph: the walk follows successors, and closes at the first successor already on it. `cycleCasesInSccE_ok_any`: with a timeout, the cases are that cycle (reported only once it classifies, so it is not empty) and the cycles the searches found before the cut.
- **`cyclesE_ok`**: every cycle case `cycles` (txn.clj:928) reports, whether or not a search times out, is a closed walk of the analysis's graph, explained to its steps. The SCCs are whatever Tarjan's algorithm returns: the subgraph of any set of vertices has only edges of the graph.
- `reported_cycle_clean`: so round 4's `la_cycle_clean` applies to every cycle `cycles` reports on list-append's analysis.
- `unreadCycles_ok`, **`analyze_cycles_ok`**: every cycle case `analyze` (list-append's check up to `result-map`) reports comes from `cycles` on the main analysis or, with D1's fix, on the analysis with the unread pairs. Retyping and the other cases it adds keep that.
- **`analyze_cycle_clean`**: **Theorem 1 for every cycle list-append's check reports.** For a well-formed history, models that prohibit G1a, and the process, real-time or per-key real-time graph (`ExtraOK`), every cycle case `analyze` reports, whether or not a search times out, shows in every clean interpretation the phenomenon `classify`'s branch claims for its steps, or a G-single through one of D1's unread steps. Round 4's assumption "the search returns cycles of the graph it searched" is no longer needed.

### List-append's cycle analysis throws no exception (`Elle/R5/NoThrow.lean`)

`cycle-in-scc-of-type` throws "Explainer was unable to explain the relationship" (core.clj:445) or "Don't know how to classify" (txn.clj:526). Neither happens:

- `pairIndex_symm`: `pair-index` (history.clj:421) maps an invocation and its completion each to the other, and exactly one of the two is an invocation. `completion_pair`: an invocation's completion comes after it, and its invocation is that op.
- `processGraph_edge`, `realtimeGraph_edge`: the process and real-time graphs' edges go forward in the history, and each holds what its own explainer checks (same process, or the source completed before the target's invocation). `processGraph_explained`, `realtimeGraph_explained` follow.
- **`combined_explained`**: every edge of the combined analysis (list-append's graph with or without the unread pairs, plus the process or real-time graph) has an explanation. The list-append graph's part is round 4's `graph_explain_complete`.
- `combined_forward`: a step the list-append explainers did not explain is an edge of the process or real-time graph, so it goes forward.
- **`classify_some`**: a cycle of the combined analysis always classifies. `cycle-explainer` gives up only when no step is `ww`, `wr` or `rw` (`classify_none_types`); then every step would go forward, and the cycle would come back to where it started.
- `cycleInSccOfType_noThrow`, `cycleCasesInSccE_noThrow`, `cyclesE_noThrow`, **`la_cycles_noThrow`**: for every well-formed history and the service's analyses, `cycles` returns, when no search times out.

### List-append's check throws no exception (`Elle/R5/NoThrowLA.lean`)

`analyze` throws from three more places. None fires on a well-formed history whose invocations append each element once (`InvAppendsUnique`, the precondition Elle's README states and `verify-unique-appends` checks), with D8's fix:

- `verifyMopTypes_none`: every micro-op of a well-formed history is a read or an append (list_append.clj:41).
- `verifyUniqueAppends_none`: the loop over invocations (list_append.clj:61) finds no element appended twice. Its invariant: `written` holds exactly the pairs of the invocations before, and of the micro-ops before in the current one; the next pair is not among them, since all pairs are distinct.
- `dirtyUpdateCases_some`: with D8's fix, `dirty-update-cases` (list_append.clj:434) passes over an element no op appended instead of asserting.
- `preprocess_ok`, `unreadCycles_noThrow`, **`analyze_noThrow`**: so `analyze` returns, when no search times out.

### Theorem 1 for rw-register (`Elle/R5/RRModel.lean`, `RRGraph.lean`, `RRVersions.lean`, `RRCycle.lean`, `RRWitness.lean`, `RRDeployed.lean`)

Round 4 left rw-register's edges unproved. This round proves Theorem 1 for every cycle its check reports, with upstream Elle's defaults, with D6's and D1's fixes, and with D13's, which the deployed service runs (the section after this one).

The model (`RRModel.lean`), as round 4's `Interp` is for list-append:
- `WFR`: round 4's `RR.WF` (ops at their index, written values integers, each written once per key), every micro-op a read or a write, and the reads of ops that aren't `:ok` are `nil` (list-append's `WF` has the same).
- `RInterp`: which transactions committed (`com`), and each key's version order (`ord k`, its committed writers). Version 0 of `k` is `nil`; version `i + 1` is what the order's `i`-th writer writes last to `k` (`ver`, `fw`).
- `RInterp.Clean`: `:ok` ops commit; committed ops are `:ok` or `:info`; each order lists exactly the committed writers of its key, once each; and an `:ok` transaction's external read returns a version of the order, one it didn't install itself.
- `RInterp.dsg`: `ww` between successive writers of a key, `wr` from the writer of the version read to its reader, `rw` from the reader to the next writer. The session and real-time orders are list-append's.
- `ver_inj`: versions are distinct, since each value is written once and each writer appears once in the order. `extRead_of`: an external read (`ExtReadAt`: a read with no write of its key before it) returns such a version. `ext-reads` lists external reads (the first micro-op of each key), and so does D6's `all-ext-reads` (`allExtReads_ext`, a loop invariant over the keys written so far). `rdOf` is whichever the options pick.

What the graphs and explainers hold (`RRGraph.lean`):
- `extIndex_inv`: `ext-index` (rw_register.clj:164) lists, under a key and a value, `:ok` ops whose external reads (or writes) have that pair.
- `wrGraph_pair`: a `wr` edge goes from an `:ok` writer of a value to an `:ok` external reader of it.
- `txnGraph_pair`: an edge of `version-graphs->transaction-graph` (rw_register.clj:704) joins two different `:ok` ops along a version-graph edge `v1 -> v2`, out of a writer or external reader of `v1` and into a writer of `v2`. `remove-self-edges` drops the loops.
- `graphWith_ok`: `graph` (rw_register.clj:879) returns the `wr` analysis, then the `ww`/`rw` one, then the extra order's. `explainWr_some` and `explainWwRw_some` say what their steps claim.

The version graphs (`RRVersions.lean`):
- `VGSound`: an interpretation agrees with version graphs when each edge's target is a written version and comes after the edge's source.
- `versionGraphs_edge`: every edge of `version-graphs` (rw_register.clj:647) is an edge of one of its sources. Merging only takes unions, and a source that would make a cycle is skipped.
- `initialState_sound`: the initial state's graph (`nil` before every other version) is sound in every clean interpretation.
- `wfr_sound`: `:wfr-keys?`'s graph is sound in every clean interpretation where writes follow reads (`WfrKeys`): a transaction's write of a key installs a version after the one it read. That is Elle's own assumption for the option, about the database. Without it the edge isn't sound.
- `sources_sound`: with no transaction order, no sequential keys and no linearizable keys, every source is sound.

The lift (`RRCycle.lean`):
- `rr_pair`: every edge of the analysis leaves an `:ok` op and joins two different ops. The `wr` graph has a loop only where a transaction reads externally a value it writes itself, and no clean interpretation has such a transaction (`no_self_read`).
- **`rr_step_lift`**: every explained step lifts into the DSG of every clean interpretation that agrees with the version graphs, when the step's target committed.
  - `wr`: the reader is `:ok`, because an `:info` op reads `nil` and no written value is `nil`. Its read is version `p + 1` of the key (versions are distinct), and the writer is the order's `p`-th.
  - `ww`: both writers are in the order, the source's version before the target's, so successive `ww` edges join them.
  - `rw`: the version read, `i`, comes before the target's. The anti-dependency goes to the order's `i`-th writer, then `ww` edges reach the target. When that writer is the reader itself (it installed the next version), the `ww` edges alone do. When it is also the target, the step would be a loop, and no edge of the analysis is one.
  - `process`, `realtime`: as list-append's.
  - **`un_lift`**: D1's fix (the register form) searches again with *unread pairs* `(r, w, k)`: `r` read `v1` of `k` and writes `k` too, `w ≠ r` writes `v2`, and the version graphs have `v1 -> v2` (`UnreadOK`, `unreadPairsRR_ok`). Their `rw` edges become unread `ww` steps. The read version `i` comes before `w`'s, at `p2`. If `r`'s own write (at `p3`) comes before `w`'s, `ww` edges join them. Otherwise `p3 > p2 ≥ i`: `r` anti-depends on the order's `i`-th writer (not `r` itself, which is at `p3`), whose `ww` edges lead back to `r`, a G-single. Either way the step is `StepLift`'s unread `ww` form. Only these steps are unread.
- **`rr_cycle_cleanU`**: for any cycle reported on either pass's analysis, what `classify` names it, or (with unread pairs) a G-single through an unread step. `rr_cycle_clean`: on the first pass, what `classify` names it.
- **`rr_analyze_cycle_clean`**: **Theorem 1 for every cycle rw-register's check reports.** Take a well-formed register history, no D13 fix (D6's and D1's either way; the next section adds D13's), and no extra graph, the process graph or the real-time graph. Every cycle case `analyze` reports, whether or not a search times out, shows in every clean interpretation that agrees with each version-graph source what `classify` names it, or a G-single through one of D1's unread steps (`RRClean`, list-append's form). The second pass's retyped cycles are covered like the first's. **`rr_analyze_claim`**: without D1's fix, what `classify` names, outright.
- **`rr_analyze_cycle_clean_wfr`**: the same, with the sources discharged: the initial state always, and `:wfr-keys?` where the database keeps writes after reads.

The hypotheses hold together (`RRWitness.lean`). `rr_hypotheses_satisfiable` gives a read skew that is well formed: `T1` writes `x = 1, y = 1`, and `T3` reads `x = nil, y = 1`. It has a clean interpretation, which agrees with every source. `skew_gsingle`: that interpretation's DSG has the G-single. `elle-r6 rr-witness` shows Elle reports that cycle (`G-single-item [3, 1, 3]`, `rw` then `wr`) under each configuration covered (`results/r5/rr-witness.txt`).

### D13's fix for rw-register, the deployed configuration (`RRGraph.lean`, `RRVersions.lean`, `RRCycle.lean`, `RRNoThrow.lean`, `RRDeployed.lean`)

The deployed service checks with D13's fix (`Service.deployedOpts`). It changes three things. `ext-index` lists `:info` ops too, so `:info` writers enter the `wr` graph and the `ww`/`rw` graph's targets. `ww` edges leave an `:info` writer when an `:ok` read observed one of its values and the model prohibits G1a. And `step-over-info` adds `a -> c` to a key's version graph whenever `a -> b -> c` and only `:info` ops wrote `b` (and `c ≠ a`), to a fixpoint with fuel 50.

What the graphs hold, generalized (`RRGraph.lean`): `idxGet_op13` (an indexed op is `:ok`, or with the fix `:info`), `wrGraph_pair` and `txnGraph_pair` with the writer `:ok` or `:info` (`TgPair`: out of an `:info` writer only when it was `Observed` and the model prohibits G1a), `UnreadOK` with an `:info` target. `vgsOf` names the version graphs `graph` uses, stepped over or not, and `graphWith_ok` and `graphWith_unread_ok` no longer assume the fix off.

Stepping over is sound only from the right edges (`RRVersions.lean`). An `:info` writer may or may not have committed, so `b` may be installed or not. From an order alone, `a -> b` and `b -> c` say nothing about `a` and `c` when nobody installed `b`. So `VQ` asks two things of an edge `x -> y`: the order (`x`'s version before `y`'s), and that `x` is `nil` when no committed writer installed `y`.
- **`vq_step`**: `VQ` for `a -> b` and `b -> c`, `b` written (so not `nil`) and `c ≠ a`, gives `VQ` for `a -> c`. If some version `q` is `b`, `a`'s comes before it and it before `c`'s. If none is, `a` is `nil`, version 0, and `c` is not `nil` (it differs from `a`), so it comes later. The second clause holds because `b -> c` forces it on `b`, and `b` is not `nil`.
- **`stepOverInfo_inv`**: any property of the version graphs that adding such an `a -> c` keeps, `step-over-info` keeps: the `for` over keys, the `while` with its fuel (`loop_inv`), and the two `for`s over the edges as they stood when the pass began. **`stepOverInfo_sound`** and `vgsOf_keys` (one entry per key) follow.
- `initialState_sound13`: initial-state edges leave `nil`. `wfr_sound13`: `:wfr-keys?` edges enter a value an `:ok` op installed. So **`sources_sound13`**, **`vgsOf_sound`**: with no transaction order and no sequential or linearizable keys, the version graphs D13's fix uses are sound. The keys sources' edges can leave a written value into one nobody installed, so they aren't covered with the fix.

The lift (`RRCycle.lean`). An edge may now leave an `:info` op, and such an op can't anti-depend on anything (its reads are `nil`, and the DSG's `rw` edges leave `:ok` readers):
- **`com_of_read`**: a `wr` edge's writer committed, `:info` or not. The `:ok` reader's external read returned a version some committed writer installed, and only one op writes that value.
- **`com_of_observed`**: an observed `:info` writer committed, where no read sees a write that never committed (`ReadsCommitted`: every value an `:ok` op reads is `nil`, its own write, or a committed op's). This is an assumption about the database, as `WfrKeys` is, and needed: without it, an `:ok` read of an aborted `:info` write would put a `ww` edge out of an uncommitted op into a reported cycle.
- `SrcOK`, `wr_pair`, `tg_pair`, **`rr_pair`**: every edge leaves a committed op, and it is `:ok` or the edge's step is `wr` or `ww`. A `wr` edge's explainer finds it (`explainWr_ne_none`); an observed writer's `ww` edge too (`explainOpDeps_ne_none`, keys distinct). So the explainers never fall through to `rw`, process or real time out of an `:info` op (`explainWwRw_ww`, `explainWwRw_of_deps`).
- `wwrw_lift` takes the source committed instead of `:ok`, `un_lift` the target committed (with D1's fix an unread pair's writer may be `:info`). **`rr_step_lift`**, **`rr_cycle_cleanU`**, `rr_cycle_clean` take `VGSound` of `vgsOf` and `ReadsCommitted` when the fix is on.
- **`rr_analyze_clean`**: **Theorem 1 for every cycle rw-register's check reports, with or without D13's, D6's and D1's fixes**, in every clean interpretation whose version orders agree with the version graphs `graph` uses (and with D13's fix, in which no read sees a write that never committed). `rr_analyze_cycle_clean` (D13's fix off, sources `VGSound`), `rr_analyze_cycle_clean13` (sources `VGSound13`), `rr_analyze_claim` (D1's fix off: what `classify` names) and **`rr_analyze_cycle_clean_wfr`** (initial state and `:wfr-keys?`, either way on D13) are corollaries.
- **`rr_deployed_claim`** (`RRDeployed.lean`): **Theorem 1 for the deployed check**, every consistency model, per-key or not. `deployedOf m pk` is the deployed options for model `m` (strict-serializable with `pk` for strict-serializable-per-key), without linearizable keys, as the service's `check` builds them. Every cycle case reports what `classify` names it, in every clean interpretation in which reads see only committed writes. **`additionalGraphs_ok`**: without D2's fix (the deployed service has none), every model's extra graph is covered (none, process, real time or per-key real time), by case analysis on `additional-graphs`' branches rather than evaluating them. `la_deployed_claim`: the same for list-append.
- `rr_hypotheses_satisfiable13`: the read skew's interpretation satisfies `ReadsCommitted` and sources sound for D13's fix, so the theorem isn't vacuous. Elle reports its G-single with D13's fix and under the deployed options for the five models (`results/r5/rr-witness.txt`).

### rw-register's sequential-keys and linearizable-keys sources (`Elle/R5/RRKeys.lean`)

With `:sequential-keys?` and `:linearizable-keys?`, Elle infers version orders from the process graph or the real-time graph. `transaction-graph->version-graphs` (rw_register.clj:464) builds the *external key graph* (rw_register.clj:278-462): for each op and key, the nearest ops downstream that touch the key. It then links the value the op left the key at (`lastVal`: an `:ok` op's external write, else its read, else `nil`; an `:info` op's write) to the value each downstream op first saw (`firstVal`).

These edges hold only where the database keeps each key's versions in the order of the graph's paths. That is Elle's assumption for these options, stated as `KeysFollow h I g`: along a path of `g` from `a` to `b`, the version `a` left a key at (`LastVer`: the one it installed, else the one it read) is no later than any version `b` read or installed (`SomeVer`).

- **`kgOf_inv`**: every downstream op of an entry of the external key graph is reachable from the entry's op and touches the key. This is all soundness needs of the graph search, so neither its shadowing nor its condensing has to be proved minimal. The proof is invariants for `ext-key-graph-search-op` (`searchOp_inv`), `ext-key-graph-condense` (`condense_inv`), the search's `while` loop with its fuel (`kgSearch_inv`, `loop_inv`) and the fold over vertices.
- `vgOfEntry_edge`: an edge of one entry runs from `lastVal` of the entry's op to a different `firstVal` of a downstream op.
- **`entry_edge_sound`**, **`txnGraphVG_sound`**: under `KeysFollow`, such an edge is sound. A written value names its writer's position (`pos_of_ver`). The value left is `nil` (version 0, before any other) or names `LastVer` (`lastVer_of`). The value first seen names `SomeVer`, or is a `nil` read, which `KeysFollow` makes impossible after a written version (`someVer_of`). Distinct values give distinct versions.
- `VGSound` now asks only that an edge orders the versions it names. Edges into `nil` are harmless wherever no version precedes `nil`, and no lemma used the old clause (`target ≠ nil`).
- **`sources_sound_keys`**, **`rr_analyze_cycle_clean_keys`**: Theorem 1 for rw-register with every source but the transaction order. It holds in every clean interpretation in which the database keeps writes after reads (`:wfr-keys?`) and each key's versions in process order (`:sequential-keys?`) or real-time order (`:linearizable-keys?`, per-key real time included), as the options assume.

### rw-register's transaction-order source (`Elle/R5/RRTxnOrder.lean`)

With `:transaction-order`, the caller gives each transaction a place (op index to integer). `key-writes-version-sorted` (rw_register.clj:210) collects each key's external writes of `:ok` and `:info` ops with their writers' places, `conj`ed onto a list (newest first), and sorts them stably by place, no place (`nil`) before every number. `transaction-order-graphs` (rw_register.clj:234) links successive values.

The option's assumption, as round 2's specification put it, is that versions follow their writers' places. Stated so it can be used: `TxnOrderKeys I ord`, along each key's version order the writers' places strictly increase. This rules out ties among a key's committed writers, and committed writers with no place where the key has another writer. Elle's stable sort orders those by history, newest first, which the database need not have done, so no weaker assumption makes the edges sound.

- `kw_inner`, `kw_outer`, **`kw_entry`**: each key's list holds distinct values, each written last by an op that is not an invocation, with its place. The pass runs in index order (`history_sorted`); a value already in a key's list came from an earlier op, and two ops can't write the same value (`writer_unique`). The step functions are taken as parameters with their equations, so the replica's lambdas unify by `rfl`.
- **`txnOrder_edge`**: an edge joins two successive values of a key's sorted list (`zip_drop_mem`).
- **`txnOrder_sound`**: under `TxnOrderKeys`, the source is sound. The two values are distinct (the sorted list is a permutation of a list of distinct values, `mergeSort_perm`); each names its writer's position (`pos_of_ver`). Were the second's writer earlier in the version order, its place would be strictly smaller, but the sort (`pairwise_mergeSort`, `cmpVersion` transitive and total) puts the first's place at most the second's.
- **`sources_sound_all`**, **`rr_analyze_cycle_clean_all`**: **Theorem 1 for rw-register with every version-graph source**, D13's fix off, D6's and D1's either way. It holds in every clean interpretation in which the database keeps what each option assumes.
- `rr_hypotheses_satisfiable_txn`: the read skew keeps a transaction order (each key has one committed writer). `elle-r6 rr-witness` shows Elle reports its G-single with the order, alone and with `:wfr-keys?` and the real-time graph.

D13's fix with the transaction-order or keys sources is not covered. `VQ` fails for them: their edges can leave a written value into one nobody installed. A `step-over-info` edge through such a value would need an order on aborted writes too.

### The per-key real-time graph (`Elle/R4/Orders.lean`, `Elle/R4/LACycle.lean`, `Elle/R5/NoThrow.lean`)

For strict-serializable-per-key the service replaces Elle's real-time graph with its own (`realtimePerKeyGraph`, elle_service.clj:186-219; deployed with D19's `keys-of`): one buffer of completed `:ok` ops per key, each invocation linked from the buffers of its keys. Its explainer is Elle's `RealtimeExplainer`.

- `realtimePerKeyGraph_src_ok_ix`: its edges leave `:ok` ops; every buffer holds only `:ok` ops.
- **`realtimePerKeyGraph_edge`**: its edges go forward, from an op that completed before the target's invocation, as the real-time graph's do (the buffers hold earlier ops). `realtimePerKeyGraph_explained`, `realtimePerKeyGraph_explain` (round 4's form) and `realtimePerKeyGraph_unread` follow.
- `ExtraOK` now includes both per-key variants, so Theorem 1 and no exception, for list-append and rw-register, cover them. Each case analysis on the extra graph gained two cases, the real-time graph's proofs with the per-key lemmas.
- What Theorem 1 then says: each per-key step lifts to the DSG's real-time order (completed before invoked). Whether the cycle is also one of the per-key DSG (real time only between transactions sharing a key) is not proved; the graph links only through a shared key's buffer, but the theorems' DSG has the full real-time order.

The association-list lemmas `amPut_mem`, `amUpdate_mem` and `mem_lookup_getD` moved to `Elle/R4/Prelude.lean`, so round 4's files can use them.

### rw-register's check throws no exception (`Elle/R5/RRNoThrow.lean`)

rw-register's `analyze` throws from two places: `wr-graph`, when a value has two writers ("value written by more than one op"), and the cycle analysis. Neither fires on a well-formed register history, with or without D13's, D6's and D1's fixes, and no search timing out:

- `extIndex_sorted`: each list of `ext-index` is increasing. Ops are added in history order, and each op adds itself once per key (`ext-writes` has one entry per key). `writer_unique`: two ops writing a value to a key are the same op, `:ok` or `:info` (with D13's fix the index lists both, from `possible`, still in history order). So a writer list has at most one entry, and **`wrGraph_some`**.
- `versionGraphs_keys`, `vgsOf_keys`: the merged version graphs have one entry per key, stepped over or not, so `explain-op-deps`'s lookup finds the edge an op pair came from.
- **`rr_explainsU`**, `rr_explains`: every edge of either pass's analysis has an explanation. The `wr` and `ww`/`rw` explainers are complete on their own graphs (an `rw` edge D1 left in is not an unread pair, so its explainer does not skip it), the unread pairs' on theirs, and the process and real-time graphs' explainers on theirs. A step that is neither `ww`, `wr` nor `rw` is a process or real-time edge, so it goes forward.
- `cycles_noThrow_of`: for any analysis with those two properties (`Explains`), `cycles` returns. This is the list-append argument (`classify_some`, `cycleInSccOfType_noThrow`) stated for any analysis.
- **`rr_analyze_noThrow`**, **`rr_check_noThrow`**: so `analyze` returns, and `check` gives a result, never `.thrown`. **`rr_deployed_judge`**: the deployed service's judgement of a register history is a result, for every model, per-key or not.

## Search runs this round

`elle-r6 bfs`: the total search against round 1's `partial def`s on generated graphs. Every spec of `cycleSpecsFx` (both D20 settings) is run on the graph projected as `cycle-in-scc-of-type` projects it, under Bifurcan's order and under a generated rank order. Each cycle found is also checked to be a closed walk.

| Run | Graphs | Searches | Cycles found | Disagreements |
|---|---:|---:|---:|---:|
| up to 7 vertices, 14 links (seeds 0-99,999) | 100,000 | 9,600,000 | 2,166,194 | 0 |
| up to 10 vertices, 30 links (seeds 100,000-149,999) | 50,000 | 4,800,000 | 2,078,358 | 0 |
| up to 4 vertices, 8 links (seeds 200,000-399,999) | 200,000 | 19,200,000 | 2,974,314 | 0 |

## What is still partial, and exactly what is left

- **The search's completeness**: that the search finds a cycle of a spec whenever the graph has one. Not proved. D23's "caught" depends on it.
- **Tarjan's SCCs** aren't proved to be the components. Soundness doesn't need it: any set of vertices gives a subgraph with only edges of the graph. No exception with a timeout would need it: `fallback-cycle` finds a cycle in a strongly connected subgraph, but returns nothing in another, and an empty cycle doesn't classify.
- **No exception without D8's fix.** `dirty-update-cases` asserts on a garbage read without it, as D8 says.
- **rw-register past what's covered**: D13's fix together with the transaction-order, sequential-keys or linearizable-keys sources (`VGSound13` fails for them). For strict-serializable-per-key, the theorems' DSG has the full real-time order; that the reported cycle is one of the per-key DSG is not proved.
- **Closed predicate, the non-cycle anomalies, D12's refinement past the version order, the model link by evaluation, and the declarative model against round 1's specification**: as round 4 left them.

## Assumptions

As round 4's, without "the search returns cycles of the graph it searched", which is now proved:
- Histories are well-formed (`LA.WF`): what the service hands Elle, closed and deduplicated.
- Models that prohibit G1a are judged on clean interpretations.
- For rw-register: histories are well-formed (`WFR`), interpretations clean (`RInterp.Clean`), and their version orders agree with the version-graph sources the options turn on (`VGSound`). For `:wfr-keys?` that is the database keeping writes after reads (`WfrKeys`); for `:transaction-order`, each key's versions following the places (`TxnOrderKeys`); for the keys options, each key's versions along the process or real-time order (`KeysFollow`). With D13's fix, reads see only committed writes (`ReadsCommitted`).
- The iteration order lists only what it is given (`OrderOK`), proved for both orders the replica uses. `flip` is arbitrary.
- The specification's DSG has every edge the declarative one has (checked by search).

## Library gaps

- **`partial def`s.** The cycle search could be made total after all: bound the nesting by a depth, show each nested search has fewer edges, and prove that any depth above the edge count gives the same result.
- **`do` blocks with early `return`.** Lean compiles a loop's `return` into an `Option` in its state; the proofs state the invariant over that state and let unification find the loop's body (`generalize ... = S`, `forIn_id_inv`, `forIn_except_inv`) instead of restating it. A restated body has its own `match` auxiliaries and doesn't match.
- **Large terms.** `split` gives up on `BFSPath.step`'s unfolded body (`maximum number of steps exceeded`). Generalizing its repeated masks first makes it small enough.

## Reproducing

    lake build Elle elle-r6
    .lake/build/bin/elle-r6 bfs seeds=100000 verts=7 edges=14
    .lake/build/bin/elle-r6 bfs seeds=50000 first=100000 verts=10 edges=30
    .lake/build/bin/elle-r6 bfs seeds=200000 first=200000 verts=4 edges=8
    .lake/build/bin/elle-r6 rr-witness
