import Elle

/-!
# Round 5's runner (`elle-r6`)

    elle-r6 bfs seeds=N [first=S] [verts=V] [edges=E]
    elle-r6 rr-witness

`bfs`: the cycle search as round 5 writes it (`bfsSearch`, total) against round 1's `partial def`s
(`bfsSearchPartial`), on generated graphs: every spec of `cycleSpecsFx` (both D20 settings), each
on the graph projected as `cycle-in-scc-of-type` projects it, under Bifurcan's order and under a
generated order. Each found cycle is also checked to be a closed walk of the graph searched.

`rr-witness`: what rw-register's check reports for `RRWitness`'s read skew, the history whose
clean interpretation shows rw-register's Theorem 1 is not vacuous, under the configurations the
theorem covers, the deployed service's (D13's fix, one model each) among them.
-/

open Elle

def argNat (args : List String) (k : String) (d : Nat) : Nat :=
  (args.findSome? fun a => match a.splitOn "=" with
    | [k', v] => if k' == k then v.toNat? else none
    | _ => none).getD d

/-- A 64-bit LCG (Knuth's MMIX constants). -/
structure Rng where
  s : UInt64

def Rng.next (r : Rng) : Rng × Nat :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  (⟨s⟩, (s >>> 33).toNat)

def Rng.below (r : Rng) (n : Nat) : Rng × Nat :=
  let (r, x) := r.next
  (r, if n == 0 then 0 else x % n)

/-- A graph of up to `V` vertices (op indices up to `4V`, not contiguous) and up to `E` links, each
with one to three relationships. -/
def genGraph (r : Rng) (V E : Nat) : Rng × Graph := Id.run do
  let mut r := r
  let (r1, nv) := r.below V; r := r1
  let nv := nv + 1
  let mut vs : List Nat := []
  for _ in [0:nv] do
    let (r1, v) := r.below (4 * V); r := r1
    if !vs.contains v then vs := vs ++ [v]
  let mut g : Graph := vs.foldl Graph.addVertex {}
  let (r1, ne) := r.below (E + 1); r := r1
  for _ in [0:ne] do
    let (r1, a) := r.below vs.length; r := r1
    let (r2, b) := r.below vs.length; r := r2
    let (r3, k) := r.below 3; r := r3
    let mut rel : Rels := 0
    for _ in [0:k + 1] do
      let (r4, j) := r.below 8; r := r4
      rel := rel ||| Rels.ALL.getD j 0
    g := g.link (vs.getD a 0) (vs.getD b 0) rel
  return (r, g)

def isClosedWalk (g : Graph) (c : List Nat) : Bool :=
  c.length ≥ 2 && c.head? == c.getLast? &&
    (List.range (c.length - 1)).all fun i => g.hasEdge (c.getD i 0) (c.getD (i + 1) 0)

def bfsRun (args : List String) : IO UInt32 := do
  let seeds := argNat args "seeds" 1000
  let first := argNat args "first" 0
  let V := argNat args "verts" 7
  let E := argNat args "edges" 14
  let specs := (cycleSpecsFx false ++ cycleSpecsFx true).map (·.2)
  let mut searches := 0
  let mut found := 0
  let mut bad := 0
  for seed in [first:first + seeds] do
    let (r, g) := genGraph ⟨seed.toUInt64 * 2654435761 + 1⟩ V E
    let (_, salt) := r.next
    let orders : List Order := [{}, Order.ofRank fun v => (v * 2654435761 + salt) % 1000003]
    for o in orders do
      for s in specs do
        let rels := s.rels ||| (s.nonadjacent.getD 0) ||| (s.required.foldl (· ||| ·) 0) |||
                    (s.single.getD 0) ||| (s.multiple.getD 0)
        let gp := g.project rels
        let a := bfsSearch gp o s
        let b := bfsSearchPartial gp o s
        searches := searches + 1
        if a.isSome then found := found + 1
        if a != b || !(a.map (isClosedWalk gp)).getD true then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"DIFF seed={seed} total={a} partial={b} graph={repr gp}"
  IO.println s!"bfs: seeds {first}..{first + seeds - 1}, {searches} searches, {found} cycles found, {bad} disagreements"
  return (if bad == 0 then 0 else 1)

def rrWitness : IO UInt32 := do
  let configs : List (String × Opts × Extra) := [
    ("defaults", {}, .none), ("wfr-keys", { wfrKeys := true }, .none),
    ("process", {}, .process), ("realtime", {}, .realtime),
    ("wfr-keys, realtime", { wfrKeys := true }, .realtime), ("D6's fix", { fixD6 := true }, .none),
    ("D6's fix, wfr-keys, process", { fixD6 := true, wfrKeys := true }, .process),
    ("D13's fix", { fixD13 := true }, .none), ("D13's fix, D1's fix", { fixD13 := true, fixD1 := true }, .none),
    ("D13's fix, wfr-keys, realtime", { fixD13 := true, wfrKeys := true }, .realtime),
    ("transaction order", { txnOrder := some [(1, 0), (3, 1)] }, .none),
    ("transaction order, wfr-keys, realtime", { txnOrder := some [(1, 0), (3, 1)], wfrKeys := true }, .realtime)]
  let deployed : List (String × Opts × Extra) := (["serializable", "strict-serializable", "snapshot-isolation",
    "repeatable-read", "read-committed"].map fun m => (m, false)) ++ [("strict-serializable", true)] |>.map
    fun (m, pk) =>
      let o : Opts := { Service.deployedOpts with models := some [m], perKey := pk }
      (s!"deployed {m}{if pk then " per-key" else ""} ({repr (additionalGraphs o)})", o, additionalGraphs o)
  for (name, opts, extra) in configs ++ deployed do
    match RwRegister.analyze opts Elle.R5.RR.Witness.skew extra with
    | .ok m =>
      let cyc := m.flatMap fun (t, cs) => cs.filterMap fun c => match c with
        | .cycle ops steps => some s!"{t} {ops} {steps.map (·.type)}"
        | _ => none
      IO.println s!"{name}: {cyc}"
    | .error e => IO.println s!"{name}: threw {e}"
  return 0

def main (argv : List String) : IO UInt32 := do
  match argv with
  | "bfs" :: args => bfsRun args
  | ["rr-witness"] => rrWitness
  | _ => IO.println "usage: elle-r6 bfs seeds=N [first=S] [verts=V] [edges=E] | elle-r6 rr-witness"; return 2
