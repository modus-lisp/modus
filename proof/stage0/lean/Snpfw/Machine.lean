/-!
# The machine FWL programs run on

FWL procedures (snpfw/fwl.lisp) are exported as Lean functions in the monad `M`.  This file
is everything those functions can do to the world, so it is also the list of assumptions:
each primitive below models one instruction sequence, and the model is what AMD's documents
say, not something proved.  Reviewing this file is reviewing the trusted base.

* State: the host's answers (any function at all: the theorems quantify over it), the CPU's
  RMP "validated" bit per page, memory, and a trace of what the firmware asked the machine to
  do.
* Memory: private memory is ordinary.  SHARED memory belongs to the host as much as to us, and
  the host may rewrite it at any moment, so every load from a shared byte answers whatever the
  host chooses at that moment (`hostMem`, indexed by how many loads came before).  Two loads
  of one shared address need not agree.
* A load or store of a private page that is not validated faults on the real CPU (#VC 0x404:
  `rom/handlers.S` stops).  The model lets it happen but records it (`St.seen`), and
  `Proofs/Touch.lean` proves it never does.
* Failure: `Prim.fail c` stops the firmware with code `c` (the ROM halts).  `EStateM` keeps
  the state on failure, so the theorems also say what had happened by the time it stopped.
-/

namespace Snpfw

/-- One thing the firmware did, in order. -/
inductive Ev where
  /-- a GHCB MSR protocol exchange, started with this request value -/
  | msr (req : UInt64)
  /-- PVALIDATE of `gpa`, page size `size` (0 = 4 KB), `validate` (1 = validate) -/
  | pvalidate (gpa size validate : UInt64)
  /-- a store of `width` bytes at `addr` -/
  | store (addr width : UInt64)
  /-- an I/O port write of `width` bytes (under SEV-SNP, a GHCB exit: the host sees all three) -/
  | ioOut (width port value : UInt64)
  /-- an I/O port read of `width` bytes (a GHCB exit: the host chooses the answer) -/
  | ioIn (width port : UInt64)
  /-- control passes to `entry`, with `bp` in RSI (the Linux 64-bit boot protocol); the
  firmware is done -/
  | handover (entry bp : UInt64)
  deriving Repr, DecidableEq, BEq

/-- One byte of memory the firmware loaded or stored. -/
structure Access where
  addr : UInt64
  /-- a store, not a load -/
  write : Bool
  /-- the RMP's Validated bit of the byte's page at that moment -/
  valid : Bool

/-- The 4 KB page a byte is on. -/
def pageOf (a : UInt64) : UInt64 := a - a % 0x1000

structure St where
  /-- The host's answer to the n-th GHCB exchange.  Arbitrary: the host is not trusted. -/
  host  : Nat → UInt64
  /-- How many exchanges so far. -/
  nexit : Nat
  /-- The RMP's Validated bit, by 4 KB-aligned guest physical address. -/
  rmp   : UInt64 → Bool
  /-- Everything the firmware did, oldest first. -/
  trace : List Ev
  /-- Memory, by byte address. -/
  mem : UInt64 → UInt8 := fun _ => 0
  /-- Which bytes are shared with the host (fixed by the page tables the firmware set up). -/
  shared : UInt64 → Bool := fun _ => false
  /-- What the host makes the n-th load see at a shared address.  Arbitrary. -/
  hostMem : Nat → UInt64 → UInt8 := fun _ _ => 0
  /-- How many loads so far. -/
  nload : Nat := 0
  /-- Every byte loaded or stored, oldest first.  Only a record: nothing the firmware does
  depends on it. -/
  seen : List Access := []

abbrev M := EStateM UInt64 St

/-- `for i from a below b`: the bound is fixed at entry, so every loop terminates. -/
def forRange.loop (f : UInt64 → M Unit) : Nat → UInt64 → M Unit
  | 0, _ => pure ()
  | k+1, i => do f i; forRange.loop f k (i + 1)

def forRange (a b : UInt64) (f : UInt64 → M Unit) : M Unit :=
  forRange.loop f (b.toNat - a.toNat) a

/-- `fold`: a counted loop carrying a value (FWL's carried variables, as a tuple). -/
def forFold.loop {σ : Type} (f : UInt64 → σ → M σ) : Nat → UInt64 → σ → M σ
  | 0, _, x => pure x
  | k+1, i, x => do let y ← f i x; forFold.loop f k (i + 1) y

def forFold {σ : Type} (a b : UInt64) (init : σ) (f : UInt64 → σ → M σ) : M σ :=
  forFold.loop f (b.toNat - a.toNat) a init

namespace Prim

/-- Stop the firmware with a code (the ROM prints it and halts). -/
def fail {α : Type} (code : Nat) : M α := throw (UInt64.ofNat code)

/-- ASSUMPTION (GHCB spec, MSR protocol): WRMSR to the GHCB MSR, VMGEXIT, RDMSR.  The answer
is whatever the host puts there; nothing else in the guest changes.  (`rom/handlers.S`'s
`fw_prim_vmgexit_msr` does those three: `call_vmgexit` in `Proofs/PrimCalls.lean`.  Without SEV-SNP it answers 0x015 itself, as a host granting a page-state
change would: one of the answers this allows.) -/
def vmgexitMsr (req : UInt64) : M UInt64 := fun s =>
  .ok (s.host s.nexit) { s with nexit := s.nexit + 1, trace := s.trace ++ [.msr req] }

/-- ASSUMPTION (AMD APM vol. 3, PVALIDATE), for the cases the firmware uses:
* a misaligned address or a size other than 4 KB answers 1 (FAIL_INPUT) and changes nothing;
* if the page's Validated bit already equals the request, nothing changes and the
  instruction sets CF; the firmware folds that into the answer `0x100`;
* otherwise the bit is set to the request and the answer is 0.
Not modelled: the host-side RMP states that make PVALIDATE fault or answer other codes; any
answer but 0 makes the firmware stop, so they cannot weaken the theorems.
(`rom/handlers.S`'s `fw_prim_pvalidate`: `call_pvalidate` in `Proofs/PrimCalls.lean`.  Without SEV-SNP there is no RMP and it answers 1 or 0 by
the first rule alone: this model with every page starting not validated, which is how the ROM
uses it, each page once: `validate_pages_never_twice`.) -/
def pvalidate (gpa size validate : UInt64) : M UInt64 := fun s =>
  let s := { s with trace := s.trace ++ [.pvalidate gpa size validate] }
  let want := validate != 0
  if gpa &&& 0xFFF != 0 || size != 0 then .ok 1 s
  else if s.rmp gpa == want then .ok 0x100 s
  else .ok 0 { s with rmp := fun g => if g == gpa then want else s.rmp g }

/-- The record of `n` bytes touched at `a`. -/
def touch (s : St) (write : Bool) (a : UInt64) (n : Nat) : List Access :=
  (List.range n).map fun i =>
    ⟨a + UInt64.ofNat i, write, s.rmp (pageOf (a + UInt64.ofNat i))⟩

/-- What a load of the byte at `a` sees: private memory, or whatever the host chooses now. -/
def byteSeen (s : St) (a : UInt64) : UInt8 :=
  if s.shared a then s.hostMem s.nload a else s.mem a

/-- ASSUMPTION: `MOVZX r, BYTE [a]` (one access). -/
def load8 (a : UInt64) : M UInt64 := fun s =>
  .ok (byteSeen s a).toUInt64 { s with nload := s.nload + 1, seen := s.seen ++ touch s false a 1 }

/-- ASSUMPTION: `MOV r, [a]`, little-endian, one access (one host moment for all 8 bytes). -/
def load64 (a : UInt64) : M UInt64 := fun s =>
  let b (i : Nat) : UInt64 := (byteSeen s (a + UInt64.ofNat i)).toUInt64 <<< (UInt64.ofNat (8 * i))
  .ok (b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7)
    { s with nload := s.nload + 1, seen := s.seen ++ touch s false a 8 }

/-- ASSUMPTION: `MOV BYTE [a], r`: the low byte of `v`. -/
def store8 (a v : UInt64) : M Unit := fun s =>
  .ok () { s with mem := fun x => if x == a then v.toUInt8 else s.mem x,
                  trace := s.trace ++ [.store a 1], seen := s.seen ++ touch s true a 1 }

/-- ASSUMPTION: `MOV [a], r`, little-endian. -/
def store64 (a v : UInt64) : M Unit := fun s =>
  .ok () { s with mem := fun x => if (x - a).toNat < 8 then (v >>> (8 * (x - a))).toUInt8
                                  else s.mem x,
                  trace := s.trace ++ [.store a 8], seen := s.seen ++ touch s true a 8 }

/-- The port instruction a `width` selects (`PrimOp.routine` in `Fwl/Encode.lean`): 1 and 2 bytes, else 4. -/
def ioWidth (width : UInt64) : UInt64 := if width = 1 then 1 else if width = 2 then 2 else 4

/-- The bits of a value a port access of that width carries. -/
def ioMask (width : UInt64) : UInt64 :=
  if width = 1 then 0xFF else if width = 2 then 0xFFFF else 0xFFFFFFFF

/-- ASSUMPTION: `OUT DX, AL/AX/EAX` under SEV-SNP: the #VC handler's GHCB IOIO exit (`vc_handler`
in `rom/handlers.S`, proved to be this: `event_ok` in `Proofs/EventStep.lean`; its
`fw_setup`, proved too (`Proofs/Setup.lean`), sets up and registers the GHCB before the entry).  The host learns the port (DX: the low 16 bits) and the value (the low `width` bytes);
nothing in the guest the program can see changes (the handler writes only the GHCB page, which
the program does not use, and a stack of its own).  When the host reports an error the handler
does not return: it asks the host to end the guest and halts, a run the theorems need not
cover (nothing is handed over).  (What the host then does to SHARED memory needs no modelling: every load of a shared
byte is the host's choice anyway.) -/
def ioOut (width port value : UInt64) : M Unit := fun s =>
  .ok () { s with trace := s.trace ++ [.ioOut (ioWidth width) (port &&& 0xFFFF) (value &&& ioMask width)] }

/-- ASSUMPTION: `IN AL/AX/EAX, DX` under SEV-SNP: a GHCB IOIO exit, as for `ioOut` (an error, or
an answer the host does not mark valid, ends the guest); the answer is whatever the host says, from the same stream as the GHCB MSR answers, in the low `width` bytes (the rest
zero: the routine clears EAX first). -/
def ioIn (width port : UInt64) : M UInt64 := fun s =>
  .ok (s.host s.nexit &&& ioMask width)
    { s with nexit := s.nexit + 1, trace := s.trace ++ [.ioIn (ioWidth width) (port &&& 0xFFFF)] }

/-- Hand over: jump to `entry` with `bp` in RSI.  In the ROM, a jump that does not return;
here, the last event. -/
def handover (entry bp : UInt64) : M Unit := fun s =>
  .ok () { s with trace := s.trace ++ [.handover entry bp] }

end Prim
end Snpfw
