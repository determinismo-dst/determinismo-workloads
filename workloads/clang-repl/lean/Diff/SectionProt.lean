import GenSectionProt.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C35: a custom `__TEXT` section gets RW, not RX

`MachOLinkGraphBuilder::addSection` (`MachOLinkGraphBuilder.cpp:175-180`) chooses section
permissions from `S_ATTR_PURE_INSTRUCTIONS` alone:

```
if (NSec.Flags & S_ATTR_PURE_INSTRUCTIONS)
  Prot = Read | Exec;
else
  Prot = Read | Write;
```

A user section declared `__attribute__((section("__TEXT,__mytext")))` is `S_REGULAR`, not
`S_ATTR_PURE_INSTRUCTIONS`, so the JIT maps it RW; calling its code SIGBUSes.  The default
`__TEXT,__text` section carries the pure-instructions flag and gets RX.
-/

namespace Diff

open Cpp GenSectionProt

def protExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected section-prot ext: {name} / {args.length}"

def protCall (f : Fn) (args : List Val) : M Val := GenSectionProt.run protExt 100 f args

/-- Run the reduced generated permission choice.  `flags` is the Mach-O section flags. -/
def sectionProtRun (flags : Int) : Option Int :=
  let go : M Int := do
    let r ← protCall Fn.«determinismo::sectionProtection(unsigned int)» [.int flags]
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- `S_ATTR_PURE_INSTRUCTIONS` from `llvm/BinaryFormat/MachO.h`. -/
def sAttrPureInstructions : Int := 0x80000000

/-- **C35 on generated source**: default text (`S_ATTR_PURE_INSTRUCTIONS`) is RX (5); a custom
`__TEXT` section without the flag is RW (3), so its code is not executable. -/
theorem gen_section_prot_custom_text_rw :
    sectionProtRun sAttrPureInstructions = some 5 ∧
    sectionProtRun 0 = some 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
