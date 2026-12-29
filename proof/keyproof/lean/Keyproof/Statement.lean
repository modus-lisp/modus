import Keyproof.Cpu
import Keyproof.Spec

/-!
# What is claimed of the crypto block

`Claim`, at the end, of the block's bytes: four parts.

* `KeyIndependent`: two runs that differ only in the PSP's keys are the same, step for step, in all the host can see of them, if
  their `zeroTests`, eight places where the one bit "this 128-bit value is zero" decides something, came out the same; but for the
  bytes that the two `stores` of a message's bytes store.
* `GcmEnds`, `EraseEnds`: what a call of LISP-GCM or LISP-ERASE leaves when it returns: the registers, XMM ones too, and of memory
  only what it is meant to change.  LISP-ERASE's counts are of the forms of each key in the RAM it scans.
* `EraseClean`: so when LISP-ERASE's caller finds the counts it wants, there is no key in the secrets page and no form of one in
  the places it scans.

`Keyproof/Proved.lean` proves it (`keyproof`), from `Keyproof/Proof/`.  To review the claim, read this file, then `Keyproof/Cpu.lean` (the CPU)
and `Keyproof/Sse.lean` (its XMM instructions).  proof/keyproof/README.md says it in words.
-/

namespace Keyproof

open Keyproof.Spec

set_option autoImplicit false

/-! ## Where things are (scripts/snp-stage0-builder.lisp's layout, as the released builder has it) -/

/-- LISP-GCM and LISP-ERASE, the block's two entries. -/
def gcmAt : UInt64 := 0x21000
def eraseAt : UInt64 := 0x21020
/-- The message page, which LISP-GCM seals and opens in place, and LISP-ERASE writes its counts to. -/
def msgPage : Nat := 0x22000
/-- The shim's copy of the secrets page.  Its four VMPCKs, 32 bytes each, are `[keysLo, keysLo + 128)`. -/
def secretsPage : Nat := 0x1C000
def keysLo : Nat := 0x1C020

/-- A byte of one of the PSP's keys. -/
def KeyByte (a : Nat) : Prop := keysLo ≤ a ∧ a < keysLo + 128
instance (a : Nat) : Decidable (KeyByte a) := inferInstanceAs (Decidable (_ ∧ _))

/-- The guest's private RAM, as the shim leaves it and the scan covers it: below 640 KB; from 1 MB to the first shared region; from
there to the results region, which is shared too. -/
def InRam (a : Nat) : Prop := a < 0xA0000 ∨ (0x100000 ≤ a ∧ a < 0xC000000) ∨ (0xC200000 ≤ a ∧ a < 0xA8000000)
instance (a : Nat) : Decidable (InRam a) := inferInstanceAs (Decidable (_ ∨ _))

/-- The little-endian number in the `n` bytes at `a`. -/
def num (m : UInt64 → UInt8) (a : Nat) (n : Nat) : Nat := (List.range n).foldr (fun i acc => (m (.ofNat (a + i))).toNat + 256 * acc) 0

/-- The 16 bytes at `a`, as an XMM register would hold them. -/
def window (m : UInt64 → UInt8) (a : Nat) : V := V.ofBytes fun i => m (.ofNat (a + i))

/-- Key `k`'s halves. -/
def keyOf (m : UInt64 → UInt8) (k : Nat) : V × V := (window m (keysLo + 32 * k), window m (keysLo + 32 * k + 16))

/-- Where a call returns to: the word at RSP. -/
def retAddr (c : C) : UInt64 := .ofNat (num c.mem (c.reg 4).toNat 8)

/-- The stack the block may use: the 64 bytes below RSP (the most it pushes), and the return address. -/
def StackByte (c : C) (a : Nat) : Prop := (c.reg 4).toNat - 64 ≤ a ∧ a < (c.reg 4).toNat
instance (c : C) (a : Nat) : Decidable (StackByte c a) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The start: a call from Lisp -/

/-- The CPU at one of the block's entries, as the builder's kernel calls it (`%AB-FN`, lib/bare-build-host.lisp).  Every register,
XMM ones included, and every other byte of memory is whatever it is. -/
structure Entry (code : List UInt8) (c : C) : Prop where
  /-- The block is at `blockLo`.  (The shim copied it there, and nothing writes that page: `C.st` has no rule for it.) -/
  code : ∀ i < code.length, c.mem (blockLo + .ofNat i) = code.getD i 0
  entry : c.rip = gcmAt ∨ c.rip = eraseAt
  /-- All of private RAM can be got at.  ASSUMED: the shim's page tables and the RMP make it so (the shim is not proved). -/
  ram : ∀ a : UInt64, InRam a.toNat → c.ok a = true
  /-- The stack: in private RAM, clear of the secrets page, the block's page and the message page. -/
  stack : 64 ≤ (c.reg 4).toNat ∧ ∀ k < 72, InRam ((c.reg 4).toNat - 64 + k) ∧
    ¬ (secretsPage ≤ (c.reg 4).toNat - 64 + k ∧ (c.reg 4).toNat - 64 + k < secretsPage + 0x1000) ∧
    ¬ (codePage ≤ (c.reg 4).toNat - 64 + k ∧ (c.reg 4).toNat - 64 + k < msgPage + 0x1000)
  /-- and the call is from outside the block. -/
  back : ¬ (blockLo ≤ retAddr c ∧ retAddr c < blockHi)

/-! ## Claim 1: the keys change nothing the host can see, but these -/

/-- Two CPUs that differ in the PSP's keys, and in the XMM registers, and in nothing else. -/
def Twins (c1 c2 : C) : Prop :=
  c1.rip = c2.rip ∧ c1.reg = c2.reg ∧ c1.fl = c2.fl ∧ c1.ok = c2.ok ∧ ∀ a : UInt64, ¬ KeyByte a.toNat → c1.mem a = c2.mem a

/-- **The exceptions, one by one**, by the instruction's address (the listing's offset - 0xA000 + 0x21000).

The PTESTs whose ZF is the one bit "this XMM register is zero", that is "these 128 bits are equal": the runs need only be the same
where these bits are.
* `0x2103B`, `0x21046`, LISP-ERASE: "this half of VMPCK k is zero" (a VMPCK of zeros is no key, and is skipped);
* `0x210E9`, `0x210FD`, `0x21110`, `0x21123`, `0x21137`, the scan: "the 16 bytes here are this form of the key" (five forms a place);
* `0x21262`, opening: "the answer's tag is the one the key gives". -/
def zeroTests : List (UInt64 × Nat) :=
  [(0x2103B, 0), (0x21046, 1), (0x210E9, 1), (0x210FD, 1), (0x21110, 1), (0x21123, 1), (0x21137, 1), (0x21262, 0)]

/-- PTEST XMMr, XMMr: `66 0F 38 17`, ModRM `11 r r`.  An exception is one only where the instruction is this one: other code with
an instruction at one of those addresses has no exception there. -/
def ptestBytes (r : Nat) : List UInt8 := [0x66, 0x0F, 0x38, 0x17, UInt8.ofNat (0xC0 + 9 * r)]

/-- And the stores whose bytes may differ, the two of a message's bytes: `0x21248`, the tag, when sealing; `0x21354`, a block of
the payload, encrypted when sealing, decrypted when opening (only after the tag was right).  Where they store is the same. -/
def stores : List UInt64 := [0x21248, 0x21354]

/-- At a zero test, whether the register is zero. -/
def zeroBit (c : C) : Option Bool :=
  match zeroTests.lookup c.rip with
  | some r => if (List.range 5).map c.fetch = ptestBytes r then some (decide (c.xmm r = 0)) else none
  | none => none

/-- What the host can see of a state, single-stepping: RIP, the general registers and the flags.  Not the XMM registers (see
README.md, claim 2). -/
structure View where
  rip : UInt64
  regs : List UInt64
  fl : Flags
  deriving DecidableEq

def view (c : C) : View := ⟨c.rip, (List.range 16).map c.reg, c.fl⟩

/-- A step's accesses as the claim compares them: all of them, the address of every byte loaded or stored and what was stored; but
at the two message stores, without what. -/
def masked (c : C) (e : List Acc) : List Acc := if c.rip ∈ stores then e.map fun a => { a with val := 0 } else e

/-- A run as the host sees it: each step's accesses, and the view of the state after it. -/
def views (c : C) : List (List Acc × C) → List (List Acc × View)
  | [] => []
  | (e, c') :: t => (masked c e, view c') :: views c' t

/-- **Claim 1.**  Two runs of the block from a call, that differ in the keys and the XMM registers and in nothing else, and have gone
as many steps: if their zero tests have come out the same, the host sees the same of them at every step, but for the bytes the two
message stores store. -/
def KeyIndependent (code : List UInt8) : Prop :=
  ∀ (H : Hw) (c1 c2 : C) (t1 t2 : List (List Acc × C)), Entry code c1 → Twins c1 c2 → Steps H c1 t1 → Steps H c2 t2 →
    t1.length = t2.length → (states c1 t1).map zeroBit = (states c2 t2).map zeroBit →
    view c1 = view c2 ∧ views c1 t1 = views c2 t2

/-! ## Claims 2 and 3: what a return leaves -/

/-- What LISP-GCM keeps (Lisp's registers RBX, RBP, R12 to R15), and that it returns: RSP above the return address. -/
def Returned (c c' : C) : Prop :=
  c'.rip = retAddr c ∧ c'.reg 4 = c.reg 4 + 8 ∧ ∀ r ∈ [3, 5, 12, 13, 14, 15], c'.reg r = c.reg r

/-- **LISP-GCM**: when it has returned, RAX is 2 or 0 (tagged 1, sealed or opened, or 0, refused), all sixteen XMM registers are
zero, and of memory only the message page and the stack below the return address may have changed. -/
def GcmEnds (code : List UInt8) : Prop :=
  ∀ (H : Hw) (c : C) (t : List (List Acc × C)), Entry code c → c.rip = gcmAt → Steps H c t → ¬ Inside (last c t) →
    let c' := last c t
    Returned c c' ∧ (c'.reg 0 = 0 ∨ c'.reg 0 = 2) ∧ (∀ i < 16, c'.xmm i = 0) ∧
    ∀ a : UInt64, ¬ (msgPage ≤ a.toNat ∧ a.toNat < msgPage + 0x1000) → ¬ StackByte c a.toNat → c'.mem a = c.mem a

/-- The places the scan looks at, from its table (`count-ranges`): from the first, by the step, below the end.  Every 4-aligned
16 bytes of private RAM; in the secrets page every 16-aligned.  (Noncomputable only so that a program built with this file does not
make the list, 704 million places, when it starts.) -/
def scanTable : List (Nat × Nat × Nat) :=
  [(0, 0x1BFF4, 4), (0x1C000, 0x1D000, 16), (0x1D000, 0x9FFF4, 4), (0x100000, 0xBFFFFF4, 4), (0xC200000, 0xA7FFFFF4, 4)]
noncomputable def places : List Nat := scanTable.flatMap fun (lo, hi, st) => (List.range ((hi - lo + st - 1) / st)).map fun j => lo + st * j

/-- How many places hold `v`, as a 32-bit count. -/
noncomputable def count (m : UInt64 → UInt8) (v : V) : Nat := (places.filter fun q => window m q = v).length % 2 ^ 32

/-- The record LISP-ERASE writes of key `k`: seven u32 at the message page + 32k. -/
def recAt (k i : Nat) : Nat := msgPage + 32 * k + 4 * i
def word32 (m : UInt64 → UInt8) (k i : Nat) : Nat := num m (recAt k i) 4

/-- What LISP-ERASE may write besides the keys: its records and the stack. -/
def Scratch (c : C) (a : Nat) : Prop := StackByte c a ∨ (msgPage ≤ a ∧ a < msgPage + 128) ∨ KeyByte a
instance (c : C) (a : Nat) : Decidable (Scratch c a) := inferInstanceAs (Decidable (_ ∨ _))

/-- Key `k`'s record: if the key is not all zeros, 1, then its forms counted in memory as it was before the key was zeroed and as
it was after (`mB`, `mA`: memory as the scan saw it, which is the memory at the start, or at the end, but for scratch); the forms
of H in one count.  If it is all zeros, the record is as it was. -/
def Record (H : Hw) (c c' : C) (k : Nat) : Prop :=
  let key := keyOf c.mem k
  if key = (0, 0) then ∀ i < 32, c'.mem (.ofNat (msgPage + 32 * k + i)) = c.mem (.ofNat (msgPage + 32 * k + i))
  else
    let f := forms H.ops key.1 key.2
    word32 c'.mem k 0 = 1 ∧
    ∃ mB mA : UInt64 → UInt8, (∀ a : UInt64, ¬ Scratch c a.toNat → mB a = c.mem a ∧ mA a = c'.mem a) ∧
      keyOf mB k = key ∧ keyOf mA k = (0, 0) ∧
      word32 c'.mem k 1 = count mB f.lo ∧ word32 c'.mem k 2 = count mB f.hi ∧
      word32 c'.mem k 3 = (count mB f.h + count mB f.hrev + count mB f.hx) % 2 ^ 32 ∧
      word32 c'.mem k 4 = count mA f.lo ∧ word32 c'.mem k 5 = count mA f.hi ∧
      word32 c'.mem k 6 = (count mA f.h + count mA f.hrev + count mA f.hx) % 2 ^ 32

/-- **LISP-ERASE**: when it has returned, every key is zero, all sixteen XMM registers are zero, RAX is 0, nothing outside its scratch
has changed, and each key's record says what its scans found. -/
def EraseEnds (code : List UInt8) : Prop :=
  ∀ (H : Hw) (c : C) (t : List (List Acc × C)), Entry code c → c.rip = eraseAt → Steps H c t → ¬ Inside (last c t) →
    let c' := last c t
    Returned c c' ∧ c'.reg 0 = 0 ∧ (∀ i < 16, c'.xmm i = 0) ∧ (∀ a : UInt64, KeyByte a.toNat → c'.mem a = 0) ∧
    (∀ a : UInt64, ¬ Scratch c a.toNat → c'.mem a = c.mem a) ∧ ∀ k < 4, Record H c c' k

/-- What the caller (`%AB-ERASE-KEYS`) takes for success: VMPCK0 was there, and of each key that was: its halves found before the
erase (the instrument's control), and none of its forms after. -/
def Accepted (m : UInt64 → UInt8) : Prop :=
  word32 m 0 0 = 1 ∧ ∀ k < 4, word32 m k 0 = 1 →
    word32 m k 1 ≠ 0 ∧ word32 m k 2 ≠ 0 ∧ word32 m k 4 = 0 ∧ word32 m k 5 = 0 ∧ word32 m k 6 = 0

/-- **Erasure.**  A call of LISP-ERASE with its records zero (the caller zeroes the message page first) that returns with counts its
caller accepts leaves: every key zero; all XMM registers zero; and at no place the scan looks at, that is clear of the scratch, any of
the five forms of any key there was. -/
def EraseClean (code : List UInt8) : Prop :=
  ∀ (H : Hw) (c : C) (t : List (List Acc × C)), Entry code c → c.rip = eraseAt → (∀ i < 128, c.mem (.ofNat (msgPage + i)) = 0) →
    Steps H c t → ¬ Inside (last c t) → Accepted (last c t).mem →
    let c' := last c t
    (∀ a : UInt64, KeyByte a.toNat → c'.mem a = 0) ∧ (∀ i < 16, c'.xmm i = 0) ∧
    ∀ k < 4, keyOf c.mem k ≠ (0, 0) → ∀ q ∈ places, (∀ j < 16, ¬ Scratch c (q + j)) →
      let f := forms H.ops (keyOf c.mem k).1 (keyOf c.mem k).2
      window c'.mem q ∉ [f.lo, f.hi, f.h, f.hrev, f.hx]

/-! ## The claim -/

def Claim (code : List UInt8) : Prop := KeyIndependent code ∧ GcmEnds code ∧ EraseEnds code ∧ EraseClean code

end Keyproof
