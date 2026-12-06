import GenJITLink

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-!
# C98: the real JITLink x86_64 fixup

`GenJITLink` is the release (`-DNDEBUG`) translation of the real JITLink one-shot source
(`JITLink.cpp`, `JITLinkGeneric.cpp`, `MachO_x86_64.cpp`, `x86_64.cpp` with their headers,
2,318 functions). This harness runs the actual `x86_64::applyFixup` on a fake Pointer64 edge:
the block content is written once with the target symbol address. External calls are dispatched
by exact names; the endianness global is initialized to little-endian.
-/

namespace Diff

open Cpp GenJITLink

def bswap64 (x : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + ((x / 256 ^ i) % 256) * 256 ^ (7 - i)) 0

def realExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK4llvm3orc12ExecutorAddr8getValueEv", [p] => load p (.int 8 false)
  | "_ZN4llvm3orcplERKNS0_12ExecutorAddrERKm", [sret, a, b] => do
      let x ← (← load a (.int 8 false)).toInt
      let y ← (← load b (.int 8 false)).toInt
      store sret (.int 8 false) (.int (x + y)); pure sret
  | "__builtin_expect", [v, _] => pure v
  | "__builtin_bswap64", [v] => do
      let x ← v.toInt
      pure (.int (bswap64 x.toNat))
  | "__builtin_assume_aligned", [p, _] => pure p
  | "memcpy", [d, s, n] | "__builtin_memcpy", [d, s, n] => do
      memcpy d s (← n.toInt).toNat; pure d
  | "memset", [d, c, n] => do memset d (← c.toInt) (← n.toInt).toNat; pure d
  | "__assert_fail", _ => pure .unit
  | _, _ => fault s!"unmodeled JITLink ext: {name}"

def realCall (f : Fn) (args : List Val) : M Val := GenJITLink.run realExt 4000 f args

/-- Run the real `x86_64::applyFixup` on a Pointer64 edge targeting 0x1000. -/
def applyFixupRun : M Int := do
  let g ← alloc 16 "LinkGraph"
  let b ← alloc 64 "Block"
  let e ← alloc 32 "Edge"
  let s ← alloc 32 "Symbol"
  let a ← alloc 16 "Addressable"
  let content ← alloc 8 "content"
  memset b 0 64; memset e 0 32; memset s 0 32; memset a 0 16; memset content 0 8
  store b (.int 8 false) (.int 0x1000)
  store (← ptrAdd b 24) .ptr content
  store (← ptrAdd b 32) (.int 8 false) (.int 8)
  store e .ptr s
  store (← ptrAdd e 8) (.int 4 false) (.int 0)
  store (← ptrAdd e 16) (.int 8 true) (.int 0)
  store (← ptrAdd e 24) (.int 1 false) (.int 2)
  store (← ptrAdd s 8) .ptr a
  store (← ptrAdd s 16) (.int 8 true) (.int 0)
  store a (.int 8 false) (.int 0x1000)
  let eglobal ← global "_ZN4llvm7support6detail31packed_endian_specific_integralImLNS_10endiannessE1ELm1ELm1EE6endianE" 4
  store eglobal (.int 4 true) (.int 1)
  let sret ← alloc 8 "Error"
  let _ ← «llvm::jitlink::x86_64::applyFixup(LinkGraph &, Block &, const Edge &, const Symbol *)»
    realCall 4000 [sret, g, b, e, .null]
  (← load content (.int 8 false)).toInt

def applyFixupResult : Option Int :=
  match (applyFixupRun.run {}).1 with
  | .ok v => some v
  | .error _ => none

def applyFixupOk : Bool :=
  match applyFixupResult with
  | some 0x1000 => true
  | _ => false

/-- The real `x86_64::applyFixup` writes the Pointer64 target (0x1000) into the call slot. -/
theorem jitlink_real_applyFixup_pointer64 :
    applyFixupOk = true := by
  decide +kernel

end Diff
