/-!
# `clang::Value` and its reference-counted storage (clang/lib/Interpreter/Value.cpp)

Replicated from llvm-project `llvmorg-23.1.0` (ea7d852a70e8):
- `clang/lib/Interpreter/Value.cpp`: `ValueStorage` (28-95: `CreatePayload`, `Retain`,
  `Release`, `IsAlive`, the canary), `Value::Value(const Interpreter *, void *)` (123-165: when a
  value gets storage, its destructor and element count), the copy and move constructors and
  assignments (167-215), `clear` (217-224), the destructor (226).
- `clang/include/clang/Interpreter/Value.h` (the fields: `Data`, `ValueKind`, `IsManuallyAlloc`).

ClangRepl.rst: "In case of objects, the ``Value`` class provides reference-counted memory
management."

The machine: values in numbered slots (a C++ program's `Value` objects), storages in a heap of
blocks. A block's payload is its bytes; the JIT constructs an object there (placement new,
`__clang_Interpreter_SetValueWithAlloc` returns the payload) by writing some of them.
-/

namespace ClangRepl.Value

/-- `ValueStorage::Canary` (Value.cpp 93-94). -/
def canary : List UInt8 := [0x4c, 0x37, 0xad, 0x8f, 0x2d, 0x23, 0x95, 0x91]

/-- A `ValueStorage` block. -/
structure Block where
  refCnt : Nat
  /-- `Dtor`: the compiled destructor, if any. -/
  dtor : Option Nat
  /-- `AllocSize`, after `CreatePayload` raised it to the canary's size. -/
  allocSize : Nat
  /-- `Elements`. -/
  elements : Nat
  payload : List UInt8
  /-- `delete[]` ran (Value.cpp 69). -/
  freed : Bool := false
  deriving Repr, DecidableEq

/-- A `Value`'s fields that matter here: `IsManuallyAlloc`, the storage it points to
(`Data.m_Ptr`), and whether it is valid (`ValueKind != K_Unspecified`). -/
structure Val where
  manual : Bool
  ptr : Nat := 0
  valid : Bool := true
  deriving Repr, DecidableEq

/-- What a release does that one can see. -/
inductive Event where
  /-- A destructor call on the element at `offset` of block `b` (Value.cpp 66-67). -/
  | dtorCall (dtor b offset : Nat)
  /-- `Retain` or `Release` on a freed block. -/
  | useAfterFree (b : Nat)
  deriving Repr, DecidableEq

def Event.isUAF : Event → Bool
  | .useAfterFree _ => true
  | _ => false

structure M where
  slots : List (Option Val)
  heap : List Block := []
  events : List Event := []
  deriving Repr

/-- `IsAlive` (Value.cpp 76-78): `memcmp(getPayload(), Canary, sizeof(Canary)) != 0`. -/
def isAlive (bl : Block) : Bool := bl.payload.take 8 != canary

/-- The destructor calls of the last `Release` (Value.cpp 61-68): when there is a destructor and
`IsAlive`, one per element at stride `AllocSize / Elements`, in increasing order. -/
def dtorEvents (b : Nat) (bl : Block) : List Event :=
  match bl.dtor with
  | some d => if isAlive bl then (List.range bl.elements).map (fun i => .dtorCall d b (i * (bl.allocSize / bl.elements))) else []
  | none => []

/-- `ValueStorage::CreatePayload` (Value.cpp 32-41): `AllocSize` raised to the canary's 8 bytes,
the canary copied in (the rest of the bytes: `rest`, uninitialized there). -/
def createPayload (dtor : Option Nat) (allocSize elements : Nat) : Block :=
  let a := if allocSize < 8 then 8 else allocSize
  { refCnt := 1, dtor, allocSize := a, elements, payload := canary ++ List.replicate (a - 8) 0 }

/-- `Retain` (Value.cpp 57). On a freed block: a use after free. -/
def retain (m : M) (b : Nat) : M :=
  match m.heap[b]? with
  | none => { m with events := m.events ++ [.useAfterFree b] }
  | some bl =>
    if bl.freed then { m with events := m.events ++ [.useAfterFree b] }
    else { m with heap := m.heap.set b { bl with refCnt := bl.refCnt + 1 } }

/-- `Release` (Value.cpp 59-71). -/
def release (m : M) (b : Nat) : M :=
  match m.heap[b]? with
  | none => { m with events := m.events ++ [.useAfterFree b] }
  | some bl =>
    if bl.freed then { m with events := m.events ++ [.useAfterFree b] }
    else if bl.refCnt = 1 then
      { m with heap := m.heap.set b { bl with refCnt := 0, freed := true }, events := m.events ++ dtorEvents b bl }
    else { m with heap := m.heap.set b { bl with refCnt := bl.refCnt - 1 } }

/-- An operation of a C++ program on `Value` objects in slots. -/
inductive Op where
  /-- `Value(In, Ty)` into an empty slot: with storage (an object type) or not (a builtin). -/
  | create (i : Nat) (alloc : Bool) (dtor : Option Nat) (allocSize elements : Nat)
  /-- The JIT constructs the object: placement new writes these bytes of the payload. -/
  | construct (i : Nat) (bytes : List (Nat × UInt8))
  /-- `Value(const Value &)` (167-172). -/
  | copyCtor (i j : Nat)
  /-- `Value(Value &&)` (174-184). -/
  | moveCtor (i j : Nat)
  /-- `operator=(const Value &)` (186-200). -/
  | copyAssign (i j : Nat)
  /-- `operator=(Value &&)` (202-215). -/
  | moveAssign (i j : Nat)
  /-- `clear()` (217-224). -/
  | clear (i : Nat)
  /-- `~Value()` (226): `clear()`, and the slot is empty. -/
  | destroy (i : Nat)
  deriving Repr, DecidableEq

def slot (m : M) (i : Nat) : Option Val := (m.slots[i]?).getD none

def setSlot (m : M) (i : Nat) (o : Option Val) : M := { m with slots := m.slots.set i o }

/-- A moved-from or cleared value: `ValueKind = K_Unspecified`, `IsManuallyAlloc = false`. -/
def reset (v : Val) : Val := { v with manual := false, valid := false }

def writeBytes (p : List UInt8) : List (Nat × UInt8) → List UInt8
  | [] => p
  | (k, x) :: rest => writeBytes (p.set k x) rest

/-- One operation (Value.cpp 123-226). An operation a C++ program could not do (constructing into a
live slot, using an empty one) does nothing. -/
def step (m : M) : Op → M
  | .create i alloc dtor size n =>
    if slot m i ≠ none ∨ i ≥ m.slots.length then m
    else if alloc then
      let b := m.heap.length
      setSlot { m with heap := m.heap ++ [createPayload dtor size n] } i (some { manual := true, ptr := b })
    else setSlot m i (some { manual := false })
  | .construct i bytes =>
    match slot m i with
    | some v =>
      if v.manual then
        match m.heap[v.ptr]? with
        | some bl => { m with heap := m.heap.set v.ptr { bl with payload := writeBytes bl.payload bytes } }
        | none => m
      else m
    | none => m
  | .copyCtor i j =>
    match slot m i, slot m j with
    | none, some rhs =>
      if i ≥ m.slots.length then m else
      let m := setSlot m i (some rhs)
      if rhs.manual then retain m rhs.ptr else m
    | _, _ => m
  | .moveCtor i j =>
    match slot m i, slot m j with
    | none, some rhs =>
      if i = j ∨ i ≥ m.slots.length then m else setSlot (setSlot m i (some rhs)) j (some (reset rhs))
    | _, _ => m
  | .copyAssign i j =>
    match slot m i, slot m j with
    | some this, some rhs =>
      -- 197-198: release the old storage first ...
      let m := if this.manual then release m this.ptr else m
      -- 200-204: ... copy the fields ...
      let m := setSlot m i (some rhs)
      -- 206-207: ... and retain the new one.
      if rhs.manual then retain m rhs.ptr else m
    | _, _ => m
  | .moveAssign i j =>
    match slot m i, slot m j with
    | some this, some rhs =>
      if i = j then m
      else
        let m := if this.manual then release m this.ptr else m
        setSlot (setSlot m i (some rhs)) j (some (reset rhs))
    | _, _ => m
  | .clear i =>
    match slot m i with
    | some v => setSlot (if v.manual then release m v.ptr else m) i (some (reset v))
    | none => m
  | .destroy i =>
    match slot m i with
    | some v => setSlot (if v.manual then release m v.ptr else m) i none
    | none => m

def run (m : M) (ops : List Op) : M := ops.foldl step m

/-! ## The reference count is the number of owners -/

/-- Slot `o` owns block `b`. -/
def own (b : Nat) (o : Option Val) : Bool :=
  match o with
  | some v => v.manual && v.ptr == b
  | none => false

def owners (m : M) (b : Nat) : Nat := m.slots.countP (own b)

/-- The invariant: a live block's count is its number of owners, a freed block has none, every
owned block is in the heap, and no use after free happened. -/
structure Inv (m : M) : Prop where
  live : ∀ d bl, m.heap[d]? = some bl → bl.freed = false → bl.refCnt = owners m d
  dead : ∀ d bl, m.heap[d]? = some bl → bl.freed = true → owners m d = 0
  inHeap : ∀ d, owners m d > 0 → ∃ bl, m.heap[d]? = some bl
  noUAF : ∀ e ∈ m.events, e.isUAF = false

theorem dtorEvents_noUAF (b : Nat) (bl : Block) : ∀ e ∈ dtorEvents b bl, e.isUAF = false := by
  intro e he
  unfold dtorEvents at he
  split at he
  · split at he
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp he; rfl
    · cases he
  · cases he

theorem dtorEvents_none (b : Nat) (bl : Block) (h : bl.dtor = none) :
    dtorEvents b bl = [] := by
  simp [dtorEvents, h]

theorem dtorEvents_not_alive (b : Nat) (bl : Block) (h : isAlive bl = false) :
    dtorEvents b bl = [] := by
  cases hd : bl.dtor <;> simp [dtorEvents, hd, h]

theorem dtorEvents_eq_map_range (b : Nat) (bl : Block) (d : Nat)
    (hd : bl.dtor = some d) (ha : isAlive bl = true) :
    dtorEvents b bl =
      (List.range bl.elements).map
        (fun i => .dtorCall d b (i * (bl.allocSize / bl.elements))) := by
  simp [dtorEvents, hd, ha]

theorem dtorEvents_get (b : Nat) (bl : Block) (d : Nat) (i : Nat)
    (hd : bl.dtor = some d) (ha : isAlive bl = true) (hi : i < bl.elements) :
    (dtorEvents b bl)[i]? = some (.dtorCall d b (i * (bl.allocSize / bl.elements))) := by
  simp [dtorEvents, hd, ha, hi]

theorem dtorEvents_length (b : Nat) (bl : Block) (d : Nat)
    (hd : bl.dtor = some d) (ha : isAlive bl = true) :
    (dtorEvents b bl).length = bl.elements := by
  simp [dtorEvents, hd, ha]

theorem slot_eq {m : M} {i : Nat} (h : i < m.slots.length) : slot m i = m.slots[i] := by
  simp [slot, List.getElem?_eq_getElem h]

theorem slot_none_of_ge {m : M} {i : Nat} (h : m.slots.length ≤ i) : slot m i = none := by
  simp [slot, List.getElem?_eq_none h]

/-- Setting a slot changes the owner counts by the old and the new value. -/
theorem owners_setSlot (m : M) (i : Nat) (o : Option Val) (b : Nat) (h : i < m.slots.length) :
    owners (setSlot m i o) b + (if own b (slot m i) then 1 else 0) = owners m b + (if own b o then 1 else 0) := by
  unfold owners setSlot
  simp only
  rw [List.countP_set h, slot_eq h]
  have : (if own b m.slots[i] = true then 1 else 0) ≤ m.slots.countP (own b) := by
    split
    · rename_i hb
      exact List.countP_pos_iff.mpr ⟨_, List.getElem_mem h, hb⟩
    · exact Nat.zero_le _
  split <;> split <;> simp_all <;> omega

@[simp] theorem setSlot_heap (m : M) (i : Nat) (o : Option Val) : (setSlot m i o).heap = m.heap := rfl
@[simp] theorem setSlot_events (m : M) (i : Nat) (o : Option Val) : (setSlot m i o).events = m.events := rfl
@[simp] theorem setSlot_slots_length (m : M) (i : Nat) (o : Option Val) :
    (setSlot m i o).slots.length = m.slots.length := by simp [setSlot]

theorem slot_setSlot (m : M) (i j : Nat) (o : Option Val) (h : i < m.slots.length) :
    slot (setSlot m i o) j = if i = j then o else slot m j := by
  unfold slot setSlot
  simp only
  by_cases hij : i = j
  · subst hij; simp [List.getElem?_set_self h]
  · rw [List.getElem?_set_ne hij]; simp [hij]

def incBlock (bl : Block) : Block := { bl with refCnt := bl.refCnt + 1 }
def decBlock (bl : Block) : Block := { bl with refCnt := bl.refCnt - 1, freed := decide (bl.refCnt = 1) }

/-- `Retain` on a live block: its count goes up by one; nothing else changes. -/
theorem retain_live (m : M) (b : Nat) (hb : b < m.heap.length) (hf : m.heap[b].freed = false) :
    retain m b = { m with heap := m.heap.set b (incBlock m.heap[b]) } := by
  unfold retain
  rw [List.getElem?_eq_getElem hb]
  simp [hf, incBlock]

/-- `Release` on a live block whose count is at least one. -/
theorem release_live (m : M) (b : Nat) (hb : b < m.heap.length) (hf : m.heap[b].freed = false)
    (hc : m.heap[b].refCnt ≥ 1) :
    release m b = { m with heap := m.heap.set b (decBlock m.heap[b]), events := m.events ++ (if m.heap[b].refCnt = 1 then dtorEvents b m.heap[b] else []) } := by
  unfold release
  rw [List.getElem?_eq_getElem hb]
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h1; simp [h1, decBlock]
  · rename_i h1; simp [h1, decBlock]

@[simp] theorem release_slots (m : M) (b : Nat) : (release m b).slots = m.slots := by
  unfold release; split
  · rfl
  · split
    · rfl
    · split <;> rfl

@[simp] theorem retain_slots (m : M) (b : Nat) : (retain m b).slots = m.slots := by
  unfold retain; split
  · rfl
  · split <;> rfl

theorem owners_release (m : M) (b d : Nat) : owners (release m b) d = owners m d := by
  simp [owners]

theorem owners_retain (m : M) (b d : Nat) : owners (retain m b) d = owners m d := by
  simp [owners]

theorem slot_lt {m : M} {i : Nat} {v : Val} (h : slot m i = some v) : i < m.slots.length := by
  rcases Nat.lt_or_ge i m.slots.length with hc | hc
  · exact hc
  · rw [slot_none_of_ge hc] at h; cases h

theorem owners_pos {m : M} {i : Nat} {v : Val} (h : slot m i = some v) (hm : v.manual = true) :
    owners m v.ptr ≥ 1 := by
  have hi := slot_lt h
  rw [slot_eq hi] at h
  exact List.countP_pos_iff.mpr ⟨_, List.getElem_mem hi, by rw [h]; simp [own, hm]⟩

/-- Two different slots owning one block: its count is at least two. -/
theorem owners_two {m : M} {i j : Nat} {v w : Val} (hij : i ≠ j) (hv : slot m i = some v) (hw : slot m j = some w)
    (hm : v.manual = true) (hn : w.manual = true) (he : w.ptr = v.ptr) : owners m v.ptr ≥ 2 := by
  have hi := slot_lt hv
  have hj := slot_lt hw
  have h1 := owners_setSlot m i none v.ptr hi
  rw [hv] at h1
  simp only [own, hm, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true] at h1
  have h2 : owners (setSlot m i none) v.ptr ≥ 1 := by
    have : slot (setSlot m i none) j = some w := by rw [slot_setSlot m i j none hi, if_neg hij, hw]
    have := owners_pos this hn
    rwa [he] at this
  omega

/-- The heap block of an owned value is live and counted. -/
theorem owned_live {m : M} (hI : Inv m) {i : Nat} {v : Val} (hv : slot m i = some v) (hm : v.manual = true) :
    ∃ bl, m.heap[v.ptr]? = some bl ∧ bl.freed = false ∧ bl.refCnt = owners m v.ptr ∧ bl.refCnt ≥ 1 := by
  have hpos := owners_pos hv hm
  obtain ⟨bl, hbl⟩ := hI.inHeap v.ptr (by omega)
  have hf : bl.freed = false := by
    cases h : bl.freed
    · rfl
    · have := hI.dead v.ptr bl hbl h; omega
  have hr := hI.live v.ptr bl hbl hf
  exact ⟨bl, hbl, hf, hr, by omega⟩

theorem getElem?_heap_set {h : List Block} {b d : Nat} {x : Block} (hb : b < h.length) :
    (h.set b x)[d]? = if b = d then some x else h[d]? := by
  rw [List.getElem?_set]; simp [hb]

/-- Lemma R: releasing a value's storage and leaving its slot without ownership. -/
theorem inv_release_drop (m : M) (hI : Inv m) (i : Nat) (v : Val) (hv : slot m i = some v) (hm : v.manual = true)
    (o : Option Val) (ho : ∀ d, own d o = false) : Inv (setSlot (release m v.ptr) i o) := by
  have hi := slot_lt hv
  obtain ⟨bl, hbl, hf, hr, hc⟩ := owned_live hI hv hm
  have hb : v.ptr < m.heap.length := (List.getElem?_eq_some_iff.mp hbl).1
  have hbl' : m.heap[v.ptr] = bl := (List.getElem?_eq_some_iff.mp hbl).2
  have hrel := release_live m v.ptr hb (by rw [hbl']; exact hf) (by rw [hbl']; exact hc)
  rw [hbl'] at hrel
  have hown : ∀ d, owners (setSlot (release m v.ptr) i o) d + (if v.ptr = d then 1 else 0) = owners m d := by
    intro d
    have := owners_setSlot (release m v.ptr) i o d (by simp; exact hi)
    have hs : slot (release m v.ptr) i = some v := by simp [slot] at hv ⊢; exact hv
    rw [hs, owners_release, ho d] at this
    simp only [own, hm, Bool.true_and, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d bl' hd hf'
    have := hown d
    simp only [setSlot_heap, hrel, getElem?_heap_set hb] at hd
    split at hd
    · rename_i heq; subst heq
      simp only [Option.some.injEq] at hd; subst hd
      simp only [decBlock, decide_eq_false_iff_not] at hf' ⊢
      simp only [↓reduceIte] at this
      omega
    · rename_i hne
      simp only [hne, ↓reduceIte, Nat.add_zero] at this
      rw [this]; exact hI.live d bl' hd hf'
  · intro d bl' hd hf'
    have := hown d
    simp only [setSlot_heap, hrel, getElem?_heap_set hb] at hd
    split at hd
    · rename_i heq; subst heq
      simp only [Option.some.injEq] at hd; subst hd
      simp only [decBlock, decide_eq_true_eq] at hf'
      simp only [↓reduceIte] at this
      omega
    · rename_i hne
      simp only [hne, ↓reduceIte, Nat.add_zero] at this
      rw [this]; exact hI.dead d bl' hd hf'
  · intro d hd
    have := hown d
    obtain ⟨b2, hb2⟩ := hI.inHeap d (by split at this <;> omega)
    simp only [setSlot_heap, hrel]
    rw [getElem?_heap_set hb]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨b2, hb2⟩
  · intro e he
    simp only [setSlot_events, hrel, List.mem_append] at he
    rcases he with he | he
    · exact hI.noUAF e he
    · split at he
      · exact dtorEvents_noUAF _ _ e he
      · cases he

/-- Lemma S: a slot without ownership replaced by a value without ownership. -/
theorem inv_set_plain (m : M) (hI : Inv m) (i : Nat) (hi : i < m.slots.length) (hold : ∀ d, own d (slot m i) = false)
    (o : Option Val) (ho : ∀ d, own d o = false) : Inv (setSlot m i o) := by
  have hown : ∀ d, owners (setSlot m i o) d = owners m d := by
    intro d
    have := owners_setSlot m i o d hi
    rw [hold d, ho d] at this
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at this
    exact this
  exact ⟨fun d bl h hf => by rw [hown]; exact hI.live d bl h hf, fun d bl h hf => by rw [hown]; exact hI.dead d bl h hf,
    fun d h => by rw [hown] at h; exact hI.inHeap d h, hI.noUAF⟩

/-- Lemma T: a copy into a slot without ownership, the source in another slot (`retain`). -/
theorem inv_copy_into (m : M) (hI : Inv m) (i j : Nat) (hi : i < m.slots.length) (hij : i ≠ j)
    (hold : ∀ d, own d (slot m i) = false) (rhs : Val) (hr : slot m j = some rhs) :
    Inv (if rhs.manual then retain (setSlot m i (some rhs)) rhs.ptr else setSlot m i (some rhs)) := by
  split
  · rename_i hm
    obtain ⟨bl, hbl, hf, hrc, -⟩ := owned_live hI hr hm
    have hb : rhs.ptr < m.heap.length := (List.getElem?_eq_some_iff.mp hbl).1
    have hbl' : m.heap[rhs.ptr] = bl := (List.getElem?_eq_some_iff.mp hbl).2
    have hret := retain_live (setSlot m i (some rhs)) rhs.ptr (by simpa using hb) (by simp [hbl', hf])
    have hown : ∀ d, owners (retain (setSlot m i (some rhs)) rhs.ptr) d = owners m d + (if rhs.ptr = d then 1 else 0) := by
      intro d
      have := owners_setSlot m i (some rhs) d hi
      rw [owners_retain]
      rw [hold d] at this
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, own, hm, Bool.true_and, beq_iff_eq] at this
      exact this
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d bl' hd hf'
      rw [hown]
      rw [hret] at hd
      simp only [setSlot_heap, getElem?_heap_set hb] at hd
      split at hd
      · rename_i heq; subst heq
        simp only [Option.some.injEq] at hd; subst hd
        simp [incBlock, hbl', hrc]
      · rename_i hne
        simp only [hne, ↓reduceIte, Nat.add_zero]
        exact hI.live d bl' hd hf'
    · intro d bl' hd hf'
      rw [hown]
      rw [hret] at hd
      simp only [setSlot_heap, getElem?_heap_set hb] at hd
      split at hd
      · rename_i heq; subst heq
        simp only [Option.some.injEq] at hd; subst hd
        simp [incBlock, hbl', hf] at hf'
      · rename_i hne
        simp only [hne, ↓reduceIte, Nat.add_zero]
        exact hI.dead d bl' hd hf'
    · intro d hd
      rw [hown] at hd
      rw [hret]
      simp only [setSlot_heap]
      rw [getElem?_heap_set hb]
      split
      · exact ⟨_, rfl⟩
      · rename_i hne
        simp only [hne, ↓reduceIte, Nat.add_zero] at hd
        exact hI.inHeap d hd
    · rw [hret]; exact hI.noUAF
  · rename_i hm
    simp only [Bool.not_eq_true] at hm
    exact inv_set_plain m hI i hi hold (some rhs) (fun d => by simp [own, hm])

/-- Lemma U: ownership moved from slot `j` to slot `i` (a move). -/
theorem inv_transfer (m : M) (hI : Inv m) (i j : Nat) (hi : i < m.slots.length) (hij : i ≠ j)
    (hold : ∀ d, own d (slot m i) = false) (rhs : Val) (hr : slot m j = some rhs) :
    Inv (setSlot (setSlot m i (some rhs)) j (some (reset rhs))) := by
  have hj := slot_lt hr
  have hown : ∀ d, owners (setSlot (setSlot m i (some rhs)) j (some (reset rhs))) d = owners m d := by
    intro d
    have h1 := owners_setSlot m i (some rhs) d hi
    have h2 := owners_setSlot (setSlot m i (some rhs)) j (some (reset rhs)) d (by simpa using hj)
    rw [slot_setSlot m i j _ hi, if_neg hij, hr] at h2
    rw [hold d] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
    have hz : own d (some (reset rhs)) = false := by simp [own, reset]
    rw [hz] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h2
    omega
  exact ⟨fun d bl h hf => by rw [hown]; exact hI.live d bl h hf, fun d bl h hf => by rw [hown]; exact hI.dead d bl h hf,
    fun d h => by rw [hown] at h; exact hI.inHeap d h, hI.noUAF⟩

/-- Lemma V: a new storage block, owned by a value created in an empty slot. -/
theorem inv_create (m : M) (hI : Inv m) (i : Nat) (hi : i < m.slots.length) (hnone : slot m i = none) (bl : Block)
    (h1 : bl.refCnt = 1) (hf : bl.freed = false) :
    Inv (setSlot { m with heap := m.heap ++ [bl] } i (some { manual := true, ptr := m.heap.length })) := by
  have hL : owners m m.heap.length = 0 := by
    rcases Nat.eq_zero_or_pos (owners m m.heap.length) with h | h
    · exact h
    · obtain ⟨b2, hb2⟩ := hI.inHeap _ h; simp at hb2
  have hown : ∀ d, owners (setSlot { m with heap := m.heap ++ [bl] } i (some { manual := true, ptr := m.heap.length })) d =
      owners m d + (if m.heap.length = d then 1 else 0) := by
    intro d
    have := owners_setSlot { m with heap := m.heap ++ [bl] } i (some { manual := true, ptr := m.heap.length }) d hi
    have hs : slot { m with heap := m.heap ++ [bl] } i = none := hnone
    rw [hs] at this
    simp only [own, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.true_and, beq_iff_eq] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d b2 hd hf2
    rw [hown]
    simp only [setSlot_heap] at hd
    rcases Nat.lt_or_ge d m.heap.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hd
      simp only [Nat.ne_of_gt hlt, ↓reduceIte, Nat.add_zero]
      exact hI.live d b2 hd hf2
    · rw [List.getElem?_append_right hge] at hd
      rcases Nat.lt_or_ge d (m.heap.length + 1) with hd2 | hd2
      · have : d = m.heap.length := by omega
        subst this
        simp at hd; subst hd
        simp [hL, h1]
      · rw [List.getElem?_eq_none (by simp; omega)] at hd; cases hd
  · intro d b2 hd hf2
    rw [hown]
    simp only [setSlot_heap] at hd
    rcases Nat.lt_or_ge d m.heap.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hd
      simp only [Nat.ne_of_gt hlt, ↓reduceIte, Nat.add_zero]
      exact hI.dead d b2 hd hf2
    · rw [List.getElem?_append_right hge] at hd
      rcases Nat.lt_or_ge d (m.heap.length + 1) with hd2 | hd2
      · have : d = m.heap.length := by omega
        subst this
        simp at hd; subst hd
        simp [hf] at hf2
      · rw [List.getElem?_eq_none (by simp; omega)] at hd; cases hd
  · intro d hd
    rw [hown] at hd
    simp only [setSlot_heap]
    by_cases hdl : m.heap.length = d
    · subst hdl; simp
    · simp only [hdl, ↓reduceIte, Nat.add_zero] at hd
      obtain ⟨b2, hb2⟩ := hI.inHeap d hd
      have hlt : d < m.heap.length := (List.getElem?_eq_some_iff.mp hb2).1
      exact ⟨b2, by rw [List.getElem?_append_left hlt]; exact hb2⟩
  · exact hI.noUAF

/-- Lemma W: the JIT writing an object's bytes changes no count. -/
theorem inv_payload (m : M) (hI : Inv m) (b : Nat) (bl : Block) (hbl : m.heap[b]? = some bl) (p : List UInt8) :
    Inv { m with heap := m.heap.set b { bl with payload := p } } := by
  have hb : b < m.heap.length := (List.getElem?_eq_some_iff.mp hbl).1
  have hown : ∀ d, owners { m with heap := m.heap.set b { bl with payload := p } } d = owners m d := fun d => rfl
  refine ⟨?_, ?_, ?_, hI.noUAF⟩
  · intro d b2 hd hf2
    rw [hown]
    simp only [getElem?_heap_set hb] at hd
    split at hd
    · rename_i heq; subst heq
      simp only [Option.some.injEq] at hd; subst hd
      exact hI.live b bl hbl hf2
    · exact hI.live d b2 hd hf2
  · intro d b2 hd hf2
    rw [hown]
    simp only [getElem?_heap_set hb] at hd
    split at hd
    · rename_i heq; subst heq
      simp only [Option.some.injEq] at hd; subst hd
      exact hI.dead b bl hbl hf2
    · exact hI.dead d b2 hd hf2
  · intro d hd
    rw [hown] at hd
    obtain ⟨b2, hb2⟩ := hI.inHeap d hd
    simp only
    rw [getElem?_heap_set hb]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨b2, hb2⟩

theorem own_none (d : Nat) : own d none = false := rfl
theorem own_reset (d : Nat) (v : Val) : own d (some (reset v)) = false := by simp [own, reset]
theorem own_plain (d : Nat) (v : Val) (h : v.manual = false) : own d (some v) = false := by simp [own, h]

theorem setSlot_setSlot (m : M) (i : Nat) (a b : Option Val) : setSlot (setSlot m i a) i b = setSlot m i b := by
  simp [setSlot, List.set_set]

theorem setSlot_release (m : M) (i b : Nat) (o : Option Val) :
    setSlot (release m b) i o = setSlot (setSlot (release m b) i none) i o := by rw [setSlot_setSlot]

theorem slot_release (m : M) (b i : Nat) : slot (release m b) i = slot m i := by simp [slot]

/-- **Every operation but a self copy-assignment keeps the invariant**: a live storage's count is
the number of values that own it, a freed storage has no owner, and no `Retain` or `Release` ever
touches freed memory (Value.cpp 57-71, 167-226). -/
theorem inv_step (m : M) (hI : Inv m) (op : Op) (hop : ∀ i, op ≠ .copyAssign i i) : Inv (step m op) := by
  cases op with
  | create i alloc dtor size n =>
    simp only [step]
    split
    · exact hI
    · rename_i hg
      simp only [not_or, ne_eq, Decidable.not_not, Nat.not_le] at hg
      obtain ⟨hnone, hi⟩ := hg
      split
      · exact inv_create m hI i hi hnone _ rfl rfl
      · exact inv_set_plain m hI i hi (fun d => by rw [hnone]; rfl) _ (fun d => rfl)
  | construct i bytes =>
    simp only [step]
    split
    · rename_i v hv
      split
      · split
        · rename_i bl hbl
          exact inv_payload m hI v.ptr bl hbl _
        · exact hI
      · exact hI
    · exact hI
  | copyCtor i j =>
    simp only [step]
    split
    · rename_i rhs hi hj
      split
      · exact hI
      · rename_i hlt
        have hij : i ≠ j := by intro e; subst e; rw [hi] at hj; cases hj
        exact inv_copy_into m hI i j (by omega) hij (fun d => by rw [hi]; rfl) rhs hj
    · exact hI
  | moveCtor i j =>
    simp only [step]
    split
    · rename_i rhs hi hj
      split
      · exact hI
      · rename_i hg
        simp only [not_or, Nat.not_le] at hg
        exact inv_transfer m hI i j hg.2 hg.1 (fun d => by rw [hi]; rfl) rhs hj
    · exact hI
  | copyAssign i j =>
    have hij : i ≠ j := fun e => hop i (by rw [e])
    simp only [step]
    split
    · rename_i this rhs hi hj
      have hlt := slot_lt hi
      by_cases hm : this.manual
      · simp only [hm, ↓reduceIte]
        have hmid := inv_release_drop m hI i this hi hm none (fun d => rfl)
        rw [setSlot_release]
        have hsl : slot (setSlot (release m this.ptr) i none) j = some rhs := by
          rw [slot_setSlot _ i j none (by simpa using hlt), if_neg hij, slot_release, hj]
        exact inv_copy_into _ hmid i j (by simpa using hlt) hij
          (fun d => by rw [slot_setSlot _ i i none (by simpa using hlt), if_pos rfl]; rfl) rhs hsl
      · simp only [Bool.not_eq_true] at hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact inv_copy_into m hI i j hlt hij (fun d => by rw [hi]; exact own_plain d this hm) rhs hj
    · exact hI
  | moveAssign i j =>
    simp only [step]
    split
    · rename_i this rhs hi hj
      split
      · exact hI
      · rename_i hij
        have hlt := slot_lt hi
        by_cases hm : this.manual
        · simp only [hm, ↓reduceIte]
          have hmid := inv_release_drop m hI i this hi hm none (fun d => rfl)
          rw [setSlot_release]
          have hsl : slot (setSlot (release m this.ptr) i none) j = some rhs := by
            rw [slot_setSlot _ i j none (by simpa using hlt), if_neg hij, slot_release, hj]
          rw [setSlot_setSlot]
          have := inv_transfer _ hmid i j (by simpa using hlt) hij
            (fun d => by rw [slot_setSlot _ i i none (by simpa using hlt), if_pos rfl]; rfl) rhs hsl
          rwa [setSlot_setSlot] at this
        · simp only [Bool.not_eq_true] at hm
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact inv_transfer m hI i j hlt hij (fun d => by rw [hi]; exact own_plain d this hm) rhs hj
    · exact hI
  | clear i =>
    simp only [step]
    split
    · rename_i v hv
      by_cases hm : v.manual
      · simp only [hm, ↓reduceIte]
        exact inv_release_drop m hI i v hv hm _ (own_reset · v)
      · simp only [Bool.not_eq_true] at hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact inv_set_plain m hI i (slot_lt hv) (fun d => by rw [hv]; exact own_plain d v hm) _ (own_reset · v)
    · exact hI
  | destroy i =>
    simp only [step]
    split
    · rename_i v hv
      by_cases hm : v.manual
      · simp only [hm, ↓reduceIte]
        exact inv_release_drop m hI i v hv hm none (fun d => rfl)
      · simp only [Bool.not_eq_true] at hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact inv_set_plain m hI i (slot_lt hv) (fun d => by rw [hv]; exact own_plain d v hm) none (fun d => rfl)
    · exact hI

/-- Every operation preserves the number of slots. -/
theorem step_slots_length (m : M) (op : Op) :
    (step m op).slots.length = m.slots.length := by
  cases op <;> simp only [step] <;>
    repeat' (first | split | simp [setSlot, release, retain, List.length_set])

/-- Every operation either preserves the heap length or appends exactly one storage. -/
theorem step_heap_length (m : M) (op : Op) :
    (step m op).heap.length = m.heap.length ∨
      (step m op).heap.length = m.heap.length + 1 := by
  cases op <;> simp only [step] <;>
    repeat' (first | split | simp [setSlot, release, retain])
  all_goals omega

theorem step_heap_length_ge (m : M) (op : Op) :
    m.heap.length ≤ (step m op).heap.length := by
  have := step_heap_length m op
  omega

theorem run_heap_length_ge (m : M) (ops : List Op) :
    m.heap.length ≤ (run m ops).heap.length := by
  induction ops generalizing m with
  | nil => simp [run]
  | cons op rest ih =>
    simp only [run, List.foldl_cons]
    change m.heap.length ≤ (run (step m op) rest).heap.length
    have h1 := step_heap_length_ge m op
    have h2 := ih (step m op)
    omega

theorem run_heap_length_le (m : M) (ops : List Op) :
    (run m ops).heap.length ≤ m.heap.length + ops.length := by
  induction ops generalizing m with
  | nil => simp [run]
  | cons op rest ih =>
    simp only [run, List.foldl_cons, List.length_cons]
    change (run (step m op) rest).heap.length ≤ m.heap.length + (rest.length + 1)
    have h1 := step_heap_length m op
    have h2 := ih (step m op)
    omega

/-- Every operation only appends events. -/
theorem step_events_append (m : M) (op : Op) :
    ∃ ev, (step m op).events = m.events ++ ev := by
  cases op <;> simp only [step] <;>
    repeat' (first | split | simp [setSlot, release, retain])
  all_goals exact ⟨[], by simp⟩

/-- A whole run only appends events. -/
theorem run_events_append (m : M) (ops : List Op) :
    ∃ ev, (run m ops).events = m.events ++ ev := by
  induction ops generalizing m with
  | nil => exact ⟨[], by simp [run]⟩
  | cons op rest ih =>
    simp only [run, List.foldl_cons]
    change ∃ ev, (run (step m op) rest).events = m.events ++ ev
    obtain ⟨ev0, h0⟩ := step_events_append m op
    obtain ⟨ev1, h1⟩ := ih (step m op)
    exact ⟨ev0 ++ ev1, by rw [h1, h0, List.append_assoc]⟩

/-- A whole run preserves the number of slots. -/
theorem run_slots_length (m : M) (ops : List Op) :
    (run m ops).slots.length = m.slots.length := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    simp only [run, List.foldl_cons]
    change (run (step m op) rest).slots.length = m.slots.length
    rw [ih (step m op), step_slots_length]

/-- The empty machine: `n` empty slots, no storage. -/
def empty (n : Nat) : M := { slots := List.replicate n none }

theorem inv_empty (n : Nat) : Inv (empty n) := by
  refine ⟨fun d bl h => by simp [empty] at h, fun d bl h => by simp [empty] at h, ?_, fun e h => by simp [empty] at h⟩
  intro d h
  have : owners (empty n) d = 0 := by
    unfold owners empty; simp only; rw [List.countP_eq_zero]; intro a ha; simp at ha; rw [ha.2]; simp [own]
  omega

/-- **`Value`'s reference counting is sound for every program without a self copy-assignment**:
from no values at all, after any sequence of creations, copies, moves, assignments, clears and
destructions (`v = v` excepted), each live storage's count is the number of values that own it,
a storage is freed exactly when its last owner lets go, and nothing touches freed memory.
ClangRepl.rst: "In case of objects, the ``Value`` class provides reference-counted memory
management." -/
theorem refcount_sound (n : Nat) (ops : List Op) (hops : ∀ op ∈ ops, ∀ i, op ≠ .copyAssign i i) :
    Inv (run (empty n) ops) := by
  unfold run
  suffices h : ∀ m, Inv m → Inv (ops.foldl step m) from h _ (inv_empty n)
  induction ops with
  | nil => intro m hm; exact hm
  | cons op rest ih =>
    intro m hm
    simp only [List.foldl_cons]
    exact ih (fun o ho => hops o (List.mem_cons_of_mem _ ho)) _ (inv_step m hm op (hops op List.mem_cons_self))

/-- **The all-sequences transfer, including the self copy-assignment boundary**: for every
sequence of operations, either the reference-count invariant holds, or the sequence contains a
self copy-assignment.  The no-self-copy case is `refcount_sound`; the boundary case is exactly
`self_copy_assign_uaf`. -/
theorem refcount_sound_or_self_copy (n : Nat) (ops : List Op) :
    Inv (run (empty n) ops) ∨ ∃ op ∈ ops, ∃ i, op = .copyAssign i i := by
  by_cases h : ∀ op ∈ ops, ∀ i, op ≠ .copyAssign i i
  · exact Or.inl (refcount_sound n ops h)
  · right
    apply Classical.byContradiction
    intro hc
    apply h
    intro op hop i hEq
    exact hc ⟨op, hop, i, hEq⟩

/-- **A self copy-assignment of a value that solely owns its storage is a use after free**
(Value.cpp 186-200): `operator=(const Value &)` releases its own storage first (freeing it, the
count reaching zero) and then retains the same storage, already deleted. There is no
`this != &RHS` check, unlike the move assignment (203). -/
theorem self_copy_assign_uaf (m : M) (hI : Inv m) (i : Nat) (v : Val) (hv : slot m i = some v) (hm : v.manual = true)
    (h1 : owners m v.ptr = 1) : .useAfterFree v.ptr ∈ (step m (.copyAssign i i)).events := by
  obtain ⟨bl, hbl, hf, hrc, -⟩ := owned_live hI hv hm
  have hb : v.ptr < m.heap.length := (List.getElem?_eq_some_iff.mp hbl).1
  have hbl' : m.heap[v.ptr] = bl := (List.getElem?_eq_some_iff.mp hbl).2
  have hrel := release_live m v.ptr hb (by rw [hbl']; exact hf) (by rw [hbl', hrc, h1]; decide)
  simp only [step, hv, hm, ↓reduceIte]
  rw [hrel]
  unfold retain
  simp only [setSlot_heap, getElem?_heap_set hb, ↓reduceIte, hbl', decBlock, hrc, h1, decide_true, setSlot_events]
  simp

/-- A self copy-assignment that triggers the use after free destroys the hand invariant
(`Inv.noUAF`), so the invariant cannot be transferred across that operation. -/
theorem self_copy_assign_breaks_inv (m : M) (hI : Inv m) (i : Nat) (v : Val) (hv : slot m i = some v)
    (hm : v.manual = true) (h1 : owners m v.ptr = 1) :
    ¬ Inv (step m (.copyAssign i i)) := by
  intro h
  have he := self_copy_assign_uaf m hI i v hv hm h1
  have hno := h.noUAF _ he
  simp [Event.isUAF] at hno

/-! ## Which destructor calls a release makes -/

/-- A type, as far as `Value(In, Ty)` looks at it (Value.cpp 123-165). -/
inductive Ty where
  /-- A builtin (or pointer): no storage. -/
  | builtin (size : Nat)
  /-- A class of `size` bytes; `dtor`: its compiled destructor (`CompileDtorCall`; none for an
  irrelevant destructor, InterpreterValuePrinter.cpp 351-352). -/
  | record (size : Nat) (dtor : Option Nat)
  /-- A constant array. -/
  | array (elem : Ty) (n : Nat)
  deriving Repr, DecidableEq

def Ty.size : Ty → Nat
  | .builtin s => s
  | .record s _ => s
  | .array e n => n * e.size

/-- The element count `Value(In, Ty)` computes: the product of every dimension (139-149). -/
def Ty.elements : Ty → Nat
  | .array e n => n * e.elements
  | _ => 1

/-- The storage `Value(In, Ty)` makes (123-165): for a class or a constant array, `CreatePayload`
with the destructor of `DtorTy` (the array's element type, one level down: 139-141), the type's
size and the element count of every dimension. -/
def storageOf : Ty → Option (Option Nat × Nat × Nat)
  | .builtin _ => none
  | .record s d => some (d, s, 1)
  | .array e n =>
    -- 141: `DtorTy = ArrTy->getElementType()`, one level only; 150: `getAsCXXRecordDecl()`
    let dtor := match e with | .record _ d => d | _ => none
    some (dtor, n * e.size, n * e.elements)

/-- **A two-dimensional array of objects gets no destructor** (Value.cpp 137-156): `DtorTy` is
the element type one level down, itself an array, which is no class, so `DtorF` stays null and no
element of the copy is ever destroyed. -/
theorem storageOf_array2 (s m n : Nat) (d : Option Nat) :
    (storageOf (.array (.array (.record s d) m) n)).map (·.1) = some none := rfl

/-- The machine for one value: created with the storage of `ty`, the object's bytes written, then
destroyed (its last owner, so the storage is released). -/
def lifetime (ty : Ty) (bytes : List (Nat × UInt8)) : List Event :=
  match storageOf ty with
  | some (dtor, size, n) => (run (empty 1) [.create 0 true dtor size n, .construct 0 bytes, .destroy 0]).events
  | none => []

/-- **An object that writes nothing in its storage is never destroyed** (Value.cpp 61-63, 76-78):
`IsAlive` is "the canary was overwritten", and an empty class's construction writes no byte (clang
emits no store for it), so the destructor is skipped. clang/test/Interpreter/pretty-print.cpp has
`S4{}` with a printing destructor and only a `TODO-CHECK-NEXT: ~S4()`. -/
theorem empty_class_not_destroyed : lifetime (.record 1 (some 7)) [] = [] := by decide

/-- An object that writes its first byte is destroyed, once, at offset 0. -/
theorem object_destroyed : lifetime (.record 8 (some 7)) [(0, 1)] = [.dtorCall 7 0 0] := by decide

/-- **An object whose first eight bytes equal the canary is never destroyed**: `IsAlive` compares
bytes, so a value `0x9195232d8fad374c` (little-endian `4c 37 ad 8f 2d 23 95 91`) in a class's first
`unsigned long long` makes the storage look untouched. -/
theorem canary_object_not_destroyed :
    lifetime (.record 8 (some 7)) [(0, 0x4c), (1, 0x37), (2, 0xad), (3, 0x8f), (4, 0x2d), (5, 0x23), (6, 0x95), (7, 0x91)] = [] := by
  decide

/-- **Small arrays of objects are destroyed at the wrong addresses** (Value.cpp 34-35 and 65-67):
`CreatePayload` raises `AllocSize` to 8, and `Release` steps by `AllocSize / Elements`. For two
one-byte objects (at offsets 0 and 1) the destructor runs at offsets 0 and 4: on the first object
and on a byte of the canary. -/
theorem small_array_wrong_offsets : lifetime (.array (.record 1 (some 7)) 2) [(0, 1), (1, 2)] =
    [.dtorCall 7 0 0, .dtorCall 7 0 4] := by decide

/-- And what the second destructor call sees: offset 4 of the storage holds the canary's fifth
byte, `0x2d` (45), which no object wrote. clang-repl 23.1.0 prints `~C 1` then `~C 45` for
`struct C { char c; ~C() { printf("~C %d\n", c); } }; C arr[2] = {{1}, {2}}; arr`. -/
theorem small_array_second_reads_canary :
    ((run (empty 1) [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)]]).heap[0]?.map (·.payload[4]?)) =
      some (some 45) := by
  decide

/-- In general, for a small array of `n` objects of `s` bytes (`n * s < 8`), the destructor runs at
`i * (8 / n)`; the objects are at `i * s`. -/
theorem dtorEvents_small (b d n s : Nat) (hn : n * s < 8) (bl : Block) (hbl : bl = createPayload (some d) (n * s) n)
    (p : List UInt8) (halive : isAlive { bl with payload := p } = true) :
    dtorEvents b { bl with payload := p } = (List.range n).map (fun i => .dtorCall d b (i * (8 / n))) := by
  subst hbl
  simp only [dtorEvents, createPayload, hn, ↓reduceIte] at halive ⊢
  simp [halive]

end ClangRepl.Value
