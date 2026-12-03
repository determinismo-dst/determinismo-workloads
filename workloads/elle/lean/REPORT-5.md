# Elle 4e359e5 in Lean 4: round 5, the search and the exceptions

Round 4 proved Theorem 1 for any closed walk of the analysis's edges that its explainers explain, and left open whether the cycles Elle reports are such walks: `bfsSearch` was a `partial def`, so nothing could be said about what it returns. Round 5 makes the search total, proves what it returns and that it terminates, carries Theorem 1 to every cycle list-append's check reports (timeouts included), and proves that list-append's check throws no exception. Rounds 1 to 4 are in `REPORT.md` to `REPORT-4.md`.

Versions:
- Elle main is still 4e359e5. Lean v4.36.0, `sdk/lean` b8f9cc9, as in round 4.
- `lake build Elle elle-r6` builds round 5. The proofs are in `Elle/R5/` (1,527 lines, 70 theorems); `Elle/R5/Theorems5.lean` prints their axioms.
- The round's runner is `elle-r6` (`Main6.lean`). Results are in `results/r5/`.

## Replica changes this round

- `Elle/Bfs.lean`: `search-from-op` and `trim-loop` (bfs.clj:96-155) were mutually recursive `partial def`s. Now:
  - `scanShell` is one shell's loop over its paths (round 1's `for` with an early `return`, as a function on the list): the first valid loop without a tail is the cycle; a valid loop with a tail is trimmed and searched again; other loops are dropped; the other paths are kept, in order.
  - `shells` is the loop over shells (round 1's `while`, with its counter `verts + 2` as the bound).
  - `searchFromOpN depth` is the search, structural on how deep `trim-loop`'s searches nest. `searchFromOp` runs it at the edge count plus one, `trimLoop` and `bfsSearch` as before.
  - Round 1's `partial def`s stay, as `searchFromOpPartial`, `trimLoopPartial` and `bfsSearchPartial`, to compare against.
- `Main6.lean` (`elle-r6`): `bfs`, the comparison below.

Nothing else in the replica changed. `bfsSearch` is the only caller's entry point (`cycleInSccOfType`, Txn.lean).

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
- **`analyze_cycle_clean`**: **Theorem 1 for every cycle list-append's check reports.** For a well-formed history, models that prohibit G1a, and the process or real-time graph (`ExtraOK`), every cycle case `analyze` reports, whether or not a search times out, shows in every clean interpretation the phenomenon `classify`'s branch claims for its steps, or a G-single through one of D1's unread steps. Round 4's assumption "the search returns cycles of the graph it searched" is no longer needed.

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
- **rw-register's edges and D6, closed predicate, per-key real time, the non-cycle anomalies, D12's refinement past the version order, the model link by evaluation, and the declarative model against round 1's specification**: as round 4 left them.

## Assumptions

As round 4's, without "the search returns cycles of the graph it searched", which is now proved:
- Histories are well-formed (`LA.WF`): what the service hands Elle, closed and deduplicated.
- Models that prohibit G1a are judged on clean interpretations.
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
