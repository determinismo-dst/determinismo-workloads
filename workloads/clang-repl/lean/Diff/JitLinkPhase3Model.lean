import GenJITLink

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-!
# C98: the real JITLink phase-3 one-shot link

`GenJITLink` is the release (`-DNDEBUG`) translation of the real JITLink one-shot source.
This harness builds a fake `LinkGraph`/`Section`/`Block`/`Edge` with the real layout used by
the generated code (DenseMap/DenseSet bucket arrays, `std::vector<Edge>` storage), then calls
the actual `JITLinkerBase::linkPhase3`.  The virtual `fixUpBlocks` call is resolved through the
generated vtable table to the actual `JITLinker<MachOJITLinker_x86_64>::fixUpBlocks`, which runs
the actual `x86_64::applyFixup`.

The unique_ptr moves and destructors are external stubs (std::unique_ptr is not translated):
the move nulls the source, and the `JITLinkerBase` destructor runs the generated
`JITLinkerBase::~JITLinkerBase` (which destroys the graph member).  This models the ownership
that makes the link one-shot: after phase 3 the caller's handle and the linker's graph member
are both null.
-/

namespace Diff

open Cpp GenJITLink

/-- Little-endian byte swap used by the generated `packed_endian_specific_integral` writer. -/
def bswap64p3 (x : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + ((x / 256 ^ i) % 256) * 256 ^ (7 - i)) 0

/-- `std::unique_ptr` move: copy the pointer and null the source. -/
def uptrMove (dst src : Val) : M Val := do
  let p ← load src .ptr
  store dst .ptr p
  store src .ptr .null
  pure .unit

/-- External calls on the phase-3 path.  Names are the exact mangled names emitted by the
translator; unrecognized calls fault so no mechanism is silently skipped. -/
def p3Ext (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  -- unique_ptr<JITLinkerBase> move and destructor.
  | "_ZNSt10unique_ptrIN4llvm7jitlink13JITLinkerBaseESt14default_deleteIS2_EEC1EOS5_", [dst, src] =>
      uptrMove dst src
  | "_ZNSt10unique_ptrIN4llvm7jitlink9LinkGraphESt14default_deleteIS2_EEC1EOS5_", [dst, src] =>
      uptrMove dst src
  | "_ZNSt10unique_ptrIN4llvm7jitlink13JITLinkerBaseESt14default_deleteIS2_EED1Ev", [p] => do
      let q ← load p .ptr
      let isNull ← valEq q .null
      if isNull then pure ()
      else do
        let _ ← call "_ZN4llvm7jitlink13JITLinkerBaseD1Ev" [q]
        pure ()
      store p .ptr .null
      pure .unit
  -- unique_ptr member accessors.
  | "_ZNKSt10unique_ptrIN4llvm7jitlink9LinkGraphESt14default_deleteIS2_EEdeEv", [p] =>
      load p .ptr
  | "_ZNKSt10unique_ptrIN4llvm7jitlink9LinkGraphESt14default_deleteIS2_EEptEv", [p] =>
      load p .ptr
  | "_ZNKSt10unique_ptrIN4llvm7jitlink14JITLinkContextESt14default_deleteIS2_EEptEv", [p] =>
      load p .ptr
  | "_ZNKSt10unique_ptrIN4llvm7jitlink20JITLinkMemoryManager13InFlightAllocESt14default_deleteIS3_EEcvbEv", [p] => do
      let q ← load p .ptr
      let isNull ← valEq q .null
      pure (ofBool (!isNull))
  | "_ZNKSt10unique_ptrIN4llvm7jitlink20JITLinkMemoryManager13InFlightAllocESt14default_deleteIS3_EEptEv", [p] =>
      load p .ptr
  -- unique_ptr member destructors: the graph/context/alloc handles are nulled.
  | "_ZNSt10unique_ptrIN4llvm7jitlink20JITLinkMemoryManager13InFlightAllocESt14default_deleteIS3_EED1Ev", [p] => do
      store p .ptr .null; pure .unit
  | "_ZNSt10unique_ptrIN4llvm7jitlink9LinkGraphESt14default_deleteIS2_EED1Ev", [p] => do
      store p .ptr .null; pure .unit
  | "_ZNSt10unique_ptrIN4llvm7jitlink14JITLinkContextESt14default_deleteIS2_EED1Ev", [p] => do
      store p .ptr .null; pure .unit
  -- std::vector<Edge> begin/end and iterator operations.
  | "_ZNSt6vectorIN4llvm7jitlink4EdgeESaIS2_EE5beginEv", [v, sret] => do
      store sret .ptr (← load v .ptr); pure sret
  | "_ZNSt6vectorIN4llvm7jitlink4EdgeESaIS2_EE3endEv", [v, sret] => do
      store sret .ptr (← load (← ptrAdd v 8) .ptr); pure sret
  | "_ZNK9__gnu_cxx17__normal_iteratorIPN4llvm7jitlink4EdgeESt6vectorIS3_SaIS3_EEEdeEv", [i] =>
      load i .ptr
  | "_ZN9__gnu_cxx17__normal_iteratorIPN4llvm7jitlink4EdgeESt6vectorIS3_SaIS3_EEEppEv", [i] => do
      let p ← load i .ptr
      store i .ptr (← ptrAdd p 32)
      pure i
  | "_ZN9__gnu_cxxneIPN4llvm7jitlink4EdgeESt6vectorIS3_SaIS3_EEEEbRKNS_17__normal_iteratorIT_T0_EESD_", [a, b] => do
      let x ← load a .ptr; let y ← load b .ptr
      pure (ofBool (!(← valEq x y)))
  -- std::vector<unique_function<Error(LinkGraph&)>> begin/end, inequality, destructor.
  | "_ZNSt6vectorIN4llvm15unique_functionIFNS0_5ErrorERNS0_7jitlink9LinkGraphEEEESaIS7_EE5beginEv", [v, sret] => do
      store sret .ptr (← load v .ptr); pure sret
  | "_ZNSt6vectorIN4llvm15unique_functionIFNS0_5ErrorERNS0_7jitlink9LinkGraphEEEESaIS7_EE3endEv", [v, sret] => do
      store sret .ptr (← load (← ptrAdd v 8) .ptr); pure sret
  | "_ZN9__gnu_cxxneIPN4llvm15unique_functionIFNS1_5ErrorERNS1_7jitlink9LinkGraphEEEESt6vectorIS8_SaIS8_EEEEbRKNS_17__normal_iteratorIT_T0_EESI_", [a, b] => do
      let x ← load a .ptr; let y ← load b .ptr
      pure (ofBool (!(← valEq x y)))
  | "_ZNSt6vectorIN4llvm15unique_functionIFNS0_5ErrorERNS0_7jitlink9LinkGraphEEEESaIS7_EED1Ev", [p] => do
      store p .ptr .null
      store (← ptrAdd p 8) .ptr .null
      store (← ptrAdd p 16) .ptr .null
      pure .unit
  -- The stateless section functor's std::optional / std::invoke.
  | "_ZNSt8optionalIN4llvm7jitlink9LinkGraph23GetSectionMapEntryValueEEC1IJRKS3_ETnNSt9enable_ifIX7__and_vISt16is_constructibleIS3_JDpT_EEEEbE4typeELb0EEESt10in_place_tDpOSA_", [dst, _, _] => do
      memset dst 0 2; pure .unit
  | "_ZNSt8optionalIN4llvm7jitlink9LinkGraph30GetExternalSymbolMapEntryValueEEC1IJRKS3_ETnNSt9enable_ifIX7__and_vISt16is_constructibleIS3_JDpT_EEEEbE4typeELb0EEESt10in_place_tDpOSA_", [dst, _, _] => do
      memset dst 0 2; pure .unit
  | "_ZNKRSt8optionalIN4llvm7jitlink9LinkGraph23GetSectionMapEntryValueEEdeEv", [opt] => pure opt
  | "_ZSt6invokeIRKN4llvm7jitlink9LinkGraph23GetSectionMapEntryValueEJRNS0_6detail12DenseMapPairINS0_9StringRefESt10unique_ptrINS1_7SectionESt14default_deleteISA_EEEEEENSt13invoke_resultIT_JDpT0_EE4typeEOSH_DpOSI_", [_, kv] =>
      load (← ptrAdd kv 16) .ptr
  -- ExecutorAddr and the fixup's exact external operations.
  | "_ZN4llvm3orc12ExecutorAddrC1Em", [p, v] => do
      store p (.int 8 false) v; pure .unit
  | "_ZN4llvm3orc12ExecutorAddr8setValueEm", [p, v] => do
      store p (.int 8 false) v; pure p
  | "_ZNK4llvm3orc12ExecutorAddr8getValueEv", [p] => do
      let c ← global "phase3FixupCount" 8
      let n ← (← load c (.int 8 false)).toInt
      store c (.int 8 false) (.int (n + 1))
      load p (.int 8 false)
  | "_ZN4llvm3orcplERKNS0_12ExecutorAddrERKm", [sret, a, b] => do
      let x ← (← load a (.int 8 false)).toInt
      let y ← (← load b (.int 8 false)).toInt
      store sret (.int 8 false) (.int (x + y)); pure sret
  | "__builtin_bswap64", [v] => do
      let x ← v.toInt
      pure (.int (bswap64p3 x.toNat))
  | "__builtin_ctz", [v] => do
      let x ← v.toInt
      let rec go (i : Nat) : Nat :=
        if i >= 32 then 32 else if (x.toNat / 2 ^ i) % 2 == 1 then i else go (i + 1)
      pure (.int (go 0))
  | "__builtin_assume_aligned", [p, _] => pure p
  | "__builtin_expect", [v, _] => pure v
  | "memcpy", [d, s, n] | "__builtin_memcpy", [d, s, n] => do
      memcpy d s (← n.toInt).toNat; pure d
  | "memset", [d, c, n] => do memset d (← c.toInt) (← n.toInt).toNat ; pure d
  | "__assert_fail", _ => pure .unit
  -- Context virtual without a generated overrider, and the finalized-value destructors.
  | "_ZN4llvm7jitlink14JITLinkContext15notifyFinalizedENS0_20JITLinkMemoryManager14FinalizedAllocE", _ =>
      pure .unit
  | "_ZN4llvm7jitlink14JITLinkContext12notifyFailedENS_5ErrorE", _ => pure .unit
  | "_ZN4llvm5ErrorD1Ev", _ => pure .unit
  | "_ZN4llvm7jitlink20JITLinkMemoryManager14FinalizedAllocD1Ev", _ => pure .unit
  | "_ZN4llvm8ExpectedINS_7jitlink20JITLinkMemoryManager14FinalizedAllocEEUt_D1Ev", _ => pure .unit
  | "_ZN4llvm8ExpectedINS_7jitlink20JITLinkMemoryManager14FinalizedAllocEED1Ev", _ => pure .unit
  | _, _ => fault s!"unmodeled JITLink phase3 ext: {name} / {args.length}"
def p3Call (f : Fn) (args : List Val) : M Val := GenJITLink.run p3Ext 12000 f args

/-- The fake linker object: vtable class, context, graph, empty pass configuration, null
allocation.  The `G` member is at +16, the `Alloc` member at +144. -/
def mkLinker (graph ctx : Val) : M Val := do
  let lk ← alloc 160 "MachOJITLinker_x86_64"
  memset lk 0 160
  store lk .ptr (.vt "llvm::jitlink::JITLinker")
  store (← ptrAdd lk 8) .ptr ctx
  store (← ptrAdd lk 16) .ptr graph
  pure lk

/-- A fake context object with a vtable class; `notifyFinalized` has no generated overrider,
so it is dispatched to the external stub. -/
def mkContext : M Val := do
  let c ← alloc 8 "JITLinkContext"
  memset c 0 8
  store c .ptr (.vt "llvm::jitlink::JITLinkContext")
  pure c

/-- Build the real-layout fake graph: one Standard section, one block, one Pointer64 edge.
DenseMap: Buckets, Used, NumEntries, NumBuckets (24 bytes).  Bucket array then used words.
DenseSet is a DenseMap with 8-byte buckets. -/
def mkGraph : M Val := do
  let g ← alloc 272 "LinkGraph"
  memset g 0 272
  -- The generated packed-endian writer reads this global; 1 = little-endian.
  let eg ← global "_ZN4llvm7support6detail31packed_endian_specific_integralImLNS_10endiannessE1ELm1ELm1EE6endianE" 4
  store eg (.int 4 true) (.int 1)

  let sec ← alloc 64 "Section"
  memset sec 0 64
  -- MemLifetime::Standard == 0 at Section+20.

  let blk ← alloc 64 "Block"
  memset blk 0 64
  let content ← alloc 8 "content"
  memset content 0 8
  store (← ptrAdd blk 24) .ptr content
  store (← ptrAdd blk 32) (.int 8 false) (.int 8)

  let edge ← alloc 32 "Edge"
  memset edge 0 32
  -- one Edge in the vector at Block+40
  store (← ptrAdd blk 40) .ptr edge
  store (← ptrAdd blk 48) .ptr (← ptrAdd edge 32)
  store (← ptrAdd blk 56) .ptr (← ptrAdd edge 32)

  -- Section block DenseSet at Section+32.
  let bb ← alloc 40 "blockBuckets"
  memset bb 0 40
  store bb .ptr blk
  store (← ptrAdd bb 32) (.int 4 false) (.int 1)
  store (← ptrAdd sec 32) .ptr bb
  store (← ptrAdd sec 40) .ptr (← ptrAdd bb 32)
  store (← ptrAdd sec 48) (.int 4 false) (.int 1)
  store (← ptrAdd sec 52) (.int 4 false) (.int 4)

  -- LinkGraph SectionMap DenseMap at LinkGraph+216.
  let sb ← alloc 104 "sectionBuckets"
  memset sb 0 104
  let name ← alloc 4 "secname"
  memset name 0 4
  store name (.int 4 false) (.int 0x00636573)  -- "sec"
  store sb .ptr name
  store (← ptrAdd sb 8) (.int 8 false) (.int 3)
  store (← ptrAdd sb 16) .ptr sec
  store (← ptrAdd sb 96) (.int 4 false) (.int 1)
  store (← ptrAdd g 216) .ptr sb
  store (← ptrAdd g 224) .ptr (← ptrAdd sb 96)
  store (← ptrAdd g 232) (.int 4 false) (.int 1)
  store (← ptrAdd g 236) (.int 4 false) (.int 4)

  -- Edge -> Symbol -> Addressable(0x1000), Pointer64 (kind 2).
  let sym ← alloc 32 "Symbol"
  let addr ← alloc 16 "Addressable"
  memset sym 0 32; memset addr 0 16
  store (← ptrAdd sym 8) .ptr addr
  store (← ptrAdd sym 16) (.int 8 true) (.int 0)
  store addr (.int 8 false) (.int 0x1000)
  store edge .ptr sym
  store (← ptrAdd edge 8) (.int 4 false) (.int 0)
  store (← ptrAdd edge 16) (.int 8 true) (.int 0)
  store (← ptrAdd edge 24) (.int 1 false) (.int 2)
  pure g

