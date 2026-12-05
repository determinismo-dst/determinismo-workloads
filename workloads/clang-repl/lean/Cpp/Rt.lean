/-!
# The runtime of translated C++

What the code `cpp2lean` generates runs on. One semantics for the subset of C++ the interpreter's
sources use, in the style of an `-O0` compiler:

- **Values** (`Val`): integers (of any width; the generated code wraps them to their type),
  floating values, pointers (a block and a byte offset), function designators, vtable pointers.
- **Memory** (`World.mem`): blocks of cells, as in CompCert. An integer is stored as its bytes,
  little-endian; a pointer as eight fragments of itself, so that copying it byte by byte copies it,
  and reading half of it gives nothing. Every object has an address: locals and parameters are
  blocks, and so are temporaries.
- **Lifetimes**: a scope frame per block statement collects the destructors of its locals and the
  blocks to free; a frame per full expression collects its temporaries'. Both run in reverse
  order when the frame ends, normally or by `return`, `break`, `continue`.
- **Calls** go through one dispatcher with fuel (`Fn`, generated); a function not written in the
  translated files is external and goes to `World.ext`, a model given with the world.
- **Faults**: reading a freed or out-of-range block, a null pointer, an `assert` that fails, an
  external function with no model, running out of fuel: each stops the run with its reason.
-/

namespace Cpp

/-- A value. -/
inductive Val where
  | int (v : Int)
  | flt (f : Float)
  /-- A pointer: block `0` holds no object (null is `ptr 0 0`, and integer addresses are `ptr 0 n`). -/
  | ptr (b : Nat) (off : Int)
  /-- A function designator or function pointer, by mangled name. -/
  | fn (name : String)
  /-- A vtable pointer: the dynamic class. -/
  | vt (cls : String)
  | undef
  | unit
  deriving Repr, Inhabited

def Val.null : Val := .ptr 0 0

/-- The size and shape of a load or a store. -/
inductive Ty where
  | int (size : Nat) (signed : Bool)
  | bool
  | ptr
  | flt (size : Nat)
  /-- A record, an array, anything copied as bytes. -/
  | bytes (size : Nat)
  | void
  deriving Repr, Inhabited, BEq

def Ty.size : Ty → Nat
  | .int s _ => s | .bool => 1 | .ptr => 8 | .flt s => s | .bytes s => s | .void => 0

/-- A byte of memory. -/
inductive Cell where
  | byte (b : UInt8)
  /-- The `i`-th of the `n` bytes of a value that is not an integer (a pointer, a float). -/
  | frag (v : Val) (i : Nat) (n : Nat)
  | undef
  deriving Repr, Inhabited

structure Block where
  cells : Array Cell
  live : Bool := true
  /-- What made it: a local's name, `new`, a temporary, a string literal. -/
  what : String := ""
  deriving Repr, Inhabited

/-- What happens at the end of a frame. -/
structure Cleanup where
  obj : Val
  /-- A destructor to call on `obj` first, by mangled name. -/
  dtor : Option String := none
  /-- Free `obj`'s block after. -/
  free : Bool := false
  deriving Repr, Inhabited

/-- Why a run stopped, or the control transfers. -/
inductive Sig where
  | ret (v : Val)
  | brk
  | cont
  | fault (msg : String)
  | fuel
  deriving Repr, Inhabited

/-- Something a program did that one can see: output, an external call, a destructor run. -/
structure Event where
  what : String
  args : List Val := []
  deriving Repr, Inhabited

structure World where
  mem : Array Block := #[{ cells := #[], live := false, what := "null" }]
  scopes : List (List Cleanup) := []
  temps : List (List Cleanup) := []
  globals : List (String × Val) := []
  events : Array Event := #[]
  /-- Free-form state of the external models. -/
  extState : List (String × Val) := []
  deriving Inhabited

abbrev M := ExceptT Sig (StateM World)

def fault {α} (msg : String) : M α := throw (.fault msg)

def event (what : String) (args : List Val := []) : M Unit :=
  modify fun w => { w with events := w.events.push { what, args } }

/-! ## Integers -/

def wrap (size : Nat) (signed : Bool) (v : Int) : Int :=
  let m : Int := (2 : Int) ^ (8 * size)
  let u := v % m
  if signed && u ≥ m / 2 then u - m else u

/-- Bitwise operations on two's complement integers (128 bits wide; the caller wraps to the type). -/
def bitop (f : Nat → Nat → Nat) (a b : Int) : Int :=
  let m : Int := (2 : Int) ^ 128
  let n := f (a % m).toNat (b % m).toNat
  wrap 16 true n

def band (a b : Int) : Int := bitop (· &&& ·) a b
def bor (a b : Int) : Int := bitop (· ||| ·) a b
def bxor (a b : Int) : Int := bitop (· ^^^ ·) a b

def Val.toInt : Val → M Int
  | .int v => pure v
  | .ptr 0 off => pure off
  | .ptr b off => pure ((b : Int) * 4294967296 + off)
  -- cpp2lean: an indeterminate value in an integer context (the front end leaves some
  -- moved-from or padding bytes `undef`); it contributes zero.
  | .undef => pure 0
  | v => fault s!"not an integer: {repr v}"

def truthy : Val → M Bool
  | .int v => pure (v != 0)
  | .ptr b off => pure (b != 0 || off != 0)
  | .fn _ => pure true
  | .flt f => pure (f != 0)
  | v => fault s!"not a condition: {repr v}"

def ofBool (b : Bool) : Val := .int (if b then 1 else 0)

/-! ## Memory -/

def alloc (size : Nat) (what : String) : M Val := do
  let w ← get
  let b := w.mem.size
  set { w with mem := w.mem.push { cells := Array.replicate size .undef, what } }
  pure (.ptr b 0)

def block (p : Val) (n : Nat) (why : String) : M (Nat × Nat × Block) := do
  match p with
  | .ptr b off =>
    if b == 0 then fault s!"{why}: null or integer address {off}"
    else
      let w ← get
      match w.mem[b]? with
      | none => fault s!"{why}: no block {b}"
      | some bl =>
        if !bl.live then fault s!"{why}: block {b} ({bl.what}) already freed"
        else if off < 0 || off.toNat + n > bl.cells.size then
          fault s!"{why}: offset {off}, {n} bytes, out of block {b} ({bl.what}, {bl.cells.size} bytes)"
        else pure (b, off.toNat, bl)
  | v => fault s!"{why}: not a pointer: {repr v}"

/-- Write the cells `cs` at `off`, `off+1`, ... (out-of-range writes are no-ops, as with
`Array.set!`). The recursion is on the cell list, which makes read-after-write lemmas direct. -/
def setCellsGo (a : Array Cell) (off : Nat) : List Cell → Array Cell
  | [] => a
  | c :: cs => setCellsGo (a.set! off c) (off + 1) cs

def setCells (b : Nat) (off : Nat) (cs : List Cell) : M Unit :=
  modify fun w =>
    match w.mem[b]? with
    | some bl =>
      { w with mem := w.mem.set! b { bl with cells := setCellsGo bl.cells off cs } }
    | none => w

def free (p : Val) : M Unit := do
  match p with
  | .ptr 0 0 => pure ()
  | .ptr b 0 =>
    let w ← get
    match w.mem[b]? with
    | some bl =>
      if !bl.live then fault s!"free: block {b} ({bl.what}) freed twice"
      else set { w with mem := w.mem.set! b { bl with live := false } }
    | none => fault s!"free: no block {b}"
  | v => fault s!"free: not the start of a block: {repr v}"

def bytesOf (size : Nat) (v : Int) : List Cell :=
  (List.range size).map fun i => .byte (UInt8.ofNat ((v / (2 : Int) ^ (8 * i)) % 256).toNat)

def store (p : Val) (t : Ty) (v : Val) : M Unit := do
  let (b, off, _) ← block p t.size "store"
  match t, v with
  | .int s _, _ => setCells b off (bytesOf s (← v.toInt))
  | .bool, _ => setCells b off (bytesOf 1 (if (← truthy v) then 1 else 0))
  | .ptr, .ptr 0 off' => setCells b off (bytesOf 8 off')
  | .ptr, .int n => setCells b off (bytesOf 8 n)
  | .ptr, _ => setCells b off ((List.range 8).map fun i => .frag v i 8)
  | .flt s, _ => setCells b off ((List.range s).map fun i => .frag v i s)
  | .bytes n, _ => setCells b off (List.replicate n .undef)
  | .void, _ => pure ()

/-- Bytes to an integer, little-endian; `none` if one is not a byte. -/
def decode (cs : List Cell) : Option Int :=
  cs.foldr (fun c acc => match c, acc with
    | .byte x, some a => some (x.toNat + 256 * a)
    | _, _ => none) (some 0)

def load (p : Val) (t : Ty) : M Val := do
  let (_, off, bl) ← block p t.size "load"
  let cs := (bl.cells.extract off (off + t.size)).toList
  match t with
  | .int s sg => match decode cs with
    | some n => pure (.int (wrap s sg n))
    | none =>
      -- a pointer read as an integer: its address
      match cs with
      | .frag v 0 8 :: _ => if s == 8 then pure (.int (← v.toInt)) else pure .undef
      | _ => pure .undef
  | .bool => match decode cs with
    | some n => pure (ofBool (n != 0))
    | none => pure .undef
  | .ptr =>
    match cs with
    | .frag v 0 8 :: rest =>
      if rest.length == 7 && (rest.zipIdx.all fun (c, i) => match c with
          | .frag _ j 8 => j == i + 1 | _ => false) then pure v else pure .undef
    | _ => match decode cs with
      | some n => pure (.ptr 0 n)
      | none => pure .undef
  | .flt _ => match cs with
    | .frag v 0 _ :: _ => pure v
    | _ => pure .undef
  | .bytes _ => pure .undef
  | .void => pure .unit

def ptrAdd (p : Val) (n : Int) : M Val :=
  match p with
  | .ptr b off => pure (.ptr b (off + n))
  | .int a => pure (.int (a + n))
  | v => fault s!"pointer arithmetic on {repr v}"

def ptrDiff (p q : Val) : M Int :=
  match p, q with
  | .ptr b o, .ptr c r => if b == c then pure (o - r) else fault "subtracting pointers into different blocks"
  | _, _ => fault "pointer difference of non-pointers"

def ptrCmp (p q : Val) : M (Int × Int) := do
  match p, q with
  | .ptr b o, .ptr c r => if b == c then pure (o, r) else pure ((b : Int) * 4294967296 + o, (c : Int) * 4294967296 + r)
  | _, _ => pure (← p.toInt, ← q.toInt)

def valEq (p q : Val) : M Bool := do
  match p, q with
  -- cpp2lean: a moved-from pointer is null; the front end leaves it `undef`.
  | .undef, .ptr 0 0 | .ptr 0 0, .undef => pure true
  | .ptr b o, .ptr c r => pure (b == c && o == r)
  | .fn f, .fn g => pure (f == g)
  | .fn _, .ptr _ _ | .ptr _ _, .fn _ => pure false
  | .flt f, .flt g => pure (f == g)
  | _, _ => pure ((← p.toInt) == (← q.toInt))

def memcpy (dst src : Val) (n : Nat) : M Unit := do
  if n == 0 then return
  let (_, off, bl) ← block src n "memcpy (source)"
  let cs := (bl.cells.extract off (off + n)).toList
  let (b, off', _) ← block dst n "memcpy (destination)"
  setCells b off' cs

def memset (dst : Val) (c : Int) (n : Nat) : M Unit := do
  if n == 0 then return
  let (b, off, _) ← block dst n "memset"
  setCells b off (List.replicate n (.byte (UInt8.ofNat (c % 256).toNat)))

def cellEq : Cell → Cell → Bool
  | .byte x, .byte y => x == y
  | _, _ => false

/-- `memcmp`: the first differing byte decides. -/
def memcmp (p q : Val) (n : Nat) : M Int := do
  if n == 0 then return 0
  let (_, o1, b1) ← block p n "memcmp"
  let (_, o2, b2) ← block q n "memcmp"
  let xs := (b1.cells.extract o1 (o1 + n)).toList
  let ys := (b2.cells.extract o2 (o2 + n)).toList
  let rec go : List Cell → List Cell → M Int
    | .byte a :: r, .byte b :: s => if a == b then go r s else pure ((a.toNat : Int) - b.toNat)
    | [], [] => pure 0
    | _, _ => fault "memcmp of bytes that are not all known"
  go xs ys

/-- A string literal: a block holding its bytes and a NUL, made once per literal. -/
def strLit (s : String) : M Val := do
  let key := "lit:" ++ s
  match (← get).globals.lookup key with
  | some p => pure p
  | none =>
    let bs := s.toUTF8.toList.map (fun b => Cell.byte b) ++ [.byte 0]
    let p ← alloc bs.length key
    let .ptr b _ := p | fault "strLit"
    setCells b 0 bs
    modify fun w => { w with globals := (key, p) :: w.globals }
    pure p

/-- A C string's bytes, up to its NUL. -/
partial def cString (p : Val) : M String := do
  let rec go (q : Val) (acc : List UInt8) (k : Nat) : M (List UInt8) := do
    if k > 100000 then fault "cString: no NUL"
    else
      match ← load q (.int 1 false) with
      | .int 0 => pure acc.reverse
      | .int c => go (← ptrAdd q 1) (UInt8.ofNat c.toNat :: acc) (k + 1)
      | _ => fault "cString: a byte that is not known"
  let bs ← go p [] 0
  pure (String.fromUTF8! (ByteArray.mk bs.toArray))

/-! ## Frames: scopes and full expressions -/

def pushCleanup (c : Cleanup) : M Unit :=
  modify fun w => match w.scopes with
    | f :: fs => { w with scopes := (c :: f) :: fs }
    | [] => { w with scopes := [[c]] }

def pushTemp (c : Cleanup) : M Unit :=
  modify fun w => match w.temps with
    | f :: fs => { w with temps := (c :: f) :: fs }
    | [] => match w.scopes with
      | f :: fs => { w with scopes := (c :: f) :: fs }
      | [] => { w with scopes := [[c]] }

/-- Run cleanups (already in reverse order of registration). `dtor` calls a destructor. -/
def runCleanups (dtor : String → Val → M Unit) : List Cleanup → M Unit
  | [] => pure ()
  | c :: cs => do
    if let some d := c.dtor then dtor d c.obj
    if c.free then free c.obj
    runCleanups dtor cs

/-- A block statement: its locals' destructors and blocks, in reverse, however it ends. -/
def scope {α} (dtor : String → Val → M Unit) (body : M α) : M α := do
  modify fun w => { w with scopes := [] :: w.scopes }
  let r ← tryCatch (do let a ← body; pure (Except.ok a)) (fun e => pure (Except.error e))
  let frame := (← get).scopes.headD []
  modify fun w => { w with scopes := w.scopes.tail }
  match r with
  | .error (.fault m) => throw (.fault m)
  | .error .fuel => throw .fuel
  | _ => pure ()
  runCleanups dtor frame
  match r with
  | .ok a => pure a
  | .error e => throw e

/-- A full expression: its temporaries' destructors and blocks, in reverse, at its end. -/
def fullExpr {α} (dtor : String → Val → M Unit) (body : M α) : M α := do
  modify fun w => { w with temps := [] :: w.temps }
  let a ← body
  let frame := (← get).temps.headD []
  modify fun w => { w with temps := w.temps.tail }
  runCleanups dtor frame
  pure a

/-- A function body: a `return` becomes its result. -/
def body (b : M Unit) : M Val :=
  tryCatch (do b; pure .unit) fun
    | .ret v => pure v
    | e => throw e

/-- `while`, `for` and `do` loops, with at most `fuel` iterations. -/
def loop (fuel : Nat) (cond : M Bool) (b : M Unit) (inc : M Unit) (doFirst : Bool := false) : M Unit := do
  let rec go : Nat → Bool → M Unit
    | 0, _ => throw .fuel
    | n + 1, first => do
      if !(first && doFirst) then
        if !(← cond) then return
      let r ← tryCatch (do b; pure true) fun
        | .brk => pure false
        | .cont => pure true
        | e => throw e
      if !r then return
      inc
      go n false
  go fuel true

/-- `switch`: the arms in order; control enters at the first matching label (or `default`) and
falls through until a `break`. -/
def switch (v : Int) (arms : List (List Int × Bool × M Unit)) : M Unit := do
  let start := match arms.findIdx? (fun (a : List Int × Bool × M Unit) => a.1.contains v) with
    | some i => some i
    | none => arms.findIdx? (fun (a : List Int × Bool × M Unit) => a.2.1)
  match start with
  | none => pure ()
  | some i =>
    tryCatch ((arms.drop i).forM fun (a : List Int × Bool × M Unit) => a.2.2) fun
      | Sig.brk => pure ()
      | e => throw e

/-- A global's block, made zeroed on first use; `init` runs once, then. -/
def global (name : String) (size : Nat) (init : Val → M Unit := fun _ => pure ()) : M Val := do
  match (← get).globals.lookup name with
  | some p => pure p
  | none =>
    let p ← alloc size name
    memset p 0 size
    modify fun w => { w with globals := (name, p) :: w.globals }
    init p
    pure p

def arg (args : List Val) (i : Nat) : Val := args.getD i .undef

/-- A parameter passed by value: a block holding it, freed when the function's scope ends. -/
def param (v : Val) (t : Ty) (what : String) : M Val := do
  let p ← alloc t.size what
  store p t v
  pushCleanup { obj := p, free := true }
  pure p

/-- A local: its block, freed when its scope ends. -/
def «local» (size : Nat) (what : String) : M Val := do
  let p ← alloc size what
  pushCleanup { obj := p, free := true }
  pure p

/-- A temporary: its block, freed when its full expression ends (or its scope, if extended). -/
def temp (size : Nat) (extended : Bool) : M Val := do
  let p ← alloc size "temporary"
  if extended then pushCleanup { obj := p, free := true } else pushTemp { obj := p, free := true }
  pure p

end Cpp
