import Shim.Proof.Decoded

/-!
# The shim's run as a machine of program points

`Reaches` is proved by an invariant over the states of a run: at every moment the CPU is at one of the program points `Pt`
below, and `Inv H s0 p s` says what the state `s` is there, `s0` being the start.  A point is an instruction of the listing with
whatever counts the loops have reached (pages taken, quadwords copied, characters sent), and for the few instructions after a host's
answer, which way the answer went.  Of the state, `Inv` pins:

* RIP (`addrOf`), and the registers that matter at that point (`RegsAt`);
* all of memory but the GHCB's page, as a function of the point and the start's memory (`memAt`): the shim's stores do not depend
  on the host, so memory is the same at the same point of any two runs;
* which pages are validated (`rmpAt`), which bytes are shared (`sharedAt`), the control and descriptor registers (by `posOf`, where
  in the straight-line code the point is);
* the requests: the start's, then the first `kOf p` of `requests`, then for a refusal its request to end the guest (`extraAt`);
* the tables in force say what the model takes them to (`Mapped`), and the record: `SharedStores`, `SecretLoads`, and exactly which
  bytes of the secrets page have been loaded (`secAt`).

Routines are entered from several places; their points name the call (`TakeC`, `ShareC`, `PscC`, `MsrC`), which fixes the
range, the return address and the counts.  Offsets `o` are the listing's: the address is `blobAt + o` but for the last step, which
runs in low RAM (`low o`).
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## The calls of the routines -/

/-- The five calls of TAKE (blob offset 0x1DC): step 1's, of low RAM, and step 5's four. -/
inductive TakeC where | low | r1 | r2 | r3 | r4
  deriving DecidableEq, Repr

def TakeC.lo : TakeC → Nat | .low => 0 | .r1 => kernelAt | .r2 => 0x812000 | .r3 => validEnd | .r4 => 0xC200000
def TakeC.hi : TakeC → Nat | .low => 0xA0000 | .r1 => 0x800000 | .r2 => blobAt | .r3 => 0xC000000 | .r4 => 0xA8000000
/-- Where the call is, and where it returns (blob offsets). -/
def TakeC.at : TakeC → Nat | .low => 0x2B | .r1 => 0x184 | .r2 => 0x195 | .r3 => 0x1A6 | .r4 => 0x1B7
def TakeC.ret (t : TakeC) : Nat := t.at + 5
def TakeC.rank : TakeC → Nat | .low => 0 | .r1 => 1 | .r2 => 2 | .r3 => 3 | .r4 => 4
def TakeC.pages (t : TakeC) : Nat := (t.hi - t.lo) / 0x1000

/-- The two calls of SHARE (0x230). -/
inductive ShareC where | c | a
  deriving DecidableEq, Repr

def ShareC.lo : ShareC → Nat | .c => 0xC000000 | .a => 0xA8000000
def ShareC.hi : ShareC → Nat | .c => 0xC200000 | .a => ramEnd
def ShareC.at : ShareC → Nat | .c => 0x4D | .a => 0x5E
def ShareC.ret (c : ShareC) : Nat := c.at + 5
def ShareC.pages (c : ShareC) : Nat := (c.hi - c.lo) / 0x1000

/-- The calls of PAGE-STATE (0x24B): from TAKE (operation 1, private) or SHARE (2, shared). -/
inductive PscC where | take (t : TakeC) | share (c : ShareC)
  deriving DecidableEq, Repr

def PscC.lo : PscC → Nat | .take t => t.lo | .share c => c.lo
def PscC.hi : PscC → Nat | .take t => t.hi | .share c => c.hi
def PscC.op : PscC → Nat | .take _ => 1 | .share _ => 2
def PscC.ret : PscC → Nat | .take _ => 0x1E6 | .share _ => 0x23A
def PscC.pages (c : PscC) : Nat := (c.hi - c.lo) / 0x1000

/-- The calls of GHCB-MSR (0x26F): from PAGE-STATE, or step 2's registration of the GHCB. -/
inductive MsrC where | psc (c : PscC) | ghcb
  deriving DecidableEq, Repr

def MsrC.ret : MsrC → Nat | .psc _ => 0x256 | .ghcb => 0x6F

/-! ## The points -/

inductive Pt where
  /-- steps 0 to 5, an instruction not in a loop (`mainOffs`) -/
  | main (o : Nat)
  /-- step 1's REP MOVSB of LOW-IMAGE (0x3F), `i` bytes copied -/
  | low (i : Nat)
  /-- step 3's REP MOVSQ of the secrets page (0x93), REP STOSQ of it (0xA2), REP MOVSQ of the CPUID page (0xB4): `i` quadwords -/
  | sec (i : Nat)
  | zsec (i : Nat)
  | cpuid (i : Nat)
  /-- step 4's loop over the 2048 PD entries (0x119 .. 0x128): iteration `j`, at `o` -/
  | pd (j o : Nat)
  /-- step 4's loop making the results region shared (0x143 .. 0x14F): iteration `j`, at `o` -/
  | zap (j o : Nat)
  /-- TAKE, at `o`, `k` pages of its range done (at 0x226 and 0x229, after R12 has moved on, `k` counts the page just done) -/
  | take (t : TakeC) (k o : Nat)
  /-- TAKE just after its PVALIDATE (0x1F6, 0x1FC, 0x1FE): `ok`, whether it validated the page -/
  | pv (t : TakeC) (k o : Nat) (ok : Bool)
  /-- TAKE's REP STOSQ (0x21C), page `k`, `i` quadwords zeroed -/
  | zpage (t : TakeC) (k i : Nat)
  | share (c : ShareC) (k o : Nat)
  /-- PAGE-STATE for page `k` of its caller's range -/
  | psc (c : PscC) (k o : Nat)
  /-- GHCB-MSR, for page `k` of the range of the PAGE-STATE that called it (0 for step 2's) -/
  | msr (c : MsrC) (k o : Nat)
  /-- step 5's message: PUTS, PUTC, IO-INFO and the GHCB exit, `n` characters sent (`n` counts a character once its exit is made) -/
  | puts (n o : Nat)
  | putc (n o : Nat)
  | io (n o : Nat)
  | exit (n o : Nat)
  /-- the last step, in low RAM (listing offsets 0x9000 ..); its REP MOVSB of the kernel (`i` bytes) and REP STOSB after it -/
  | tail (o : Nat)
  | kmov (i : Nat)
  | kzero (i : Nat)
  /-- TERMINATE (blob 0x283C .. 0x2856), from the conditional jump at `q`, with `code` in BL -/
  | refuse (q : Pt) (code o : Nat)
  deriving DecidableEq, Repr

/-- The straight-line instructions of steps 0 to 5 (not the REPs and the two table loops). -/
def mainOffs : List Nat :=
  [0x000, 0x005, 0x006, 0x007, 0x00B, 0x00E, 0x011, 0x014, 0x017, 0x01A, 0x01F, 0x022, 0x025, 0x02B, 0x030, 0x035, 0x03A,
   0x041, 0x047, 0x04D, 0x052, 0x058, 0x05E, 0x063, 0x068, 0x06A, 0x06F, 0x071, 0x076, 0x07C, 0x07E, 0x084, 0x089, 0x08E,
   0x096, 0x09B, 0x09D, 0x0A5, 0x0AA, 0x0AF, 0x0B7, 0x0BC, 0x0BF, 0x0C7, 0x0CC, 0x0CF, 0x0D7, 0x0DC, 0x0DF, 0x0E7, 0x0EC,
   0x0EF, 0x0F7, 0x0FC, 0x0FF, 0x107, 0x10C, 0x111, 0x114, 0x12E, 0x139, 0x13E, 0x155, 0x15A, 0x15D, 0x160, 0x168, 0x16D,
   0x170, 0x178, 0x17E, 0x184, 0x189, 0x18F, 0x195, 0x19A, 0x1A0, 0x1A6, 0x1AB, 0x1B1, 0x1B7, 0x1BC, 0x1C3, 0x1C8, 0x1CD,
   0x1D5, 0x1DA]
def pdOffs : List Nat := [0x119, 0x11C, 0x120, 0x126, 0x128]
def zapOffs : List Nat := [0x143, 0x149, 0x14D, 0x14F]
def ioOffs : List Nat := [0x285B, 0x2867, 0x2873, 0x287B, 0x2887, 0x288F, 0x289B, 0x28A3, 0x28AB, 0x28B5, 0x28C0, 0x28C5, 0x28CD,
  0x28CF, 0x28D1, 0x28D7, 0x28DF]
def exitOffs : List Nat := [0x28E0, 0x28E5, 0x28E7, 0x28EC, 0x28EE, 0x28F2]
def termOffs : List Nat := [0x283C, 0x283F, 0x2842, 0x2847, 0x2849, 0x284E, 0x2850, 0x2854, 0x2855, 0x2856]
def tailOffs : List Nat := [0x9000, 0x9005, 0x900A, 0x9011, 0x9013, 0x901A, 0x9020, 0x9026, 0x902C, 0x9031, 0x9034, 0x9039]

/-- The kernel's size, and how much of the blob's pages is zeroed after it. -/
def kzeroLen : Nat := validEnd - (kernelAt + kernelSize)
/-- Step 5's message, at blob offset 0x27D: 42 characters and a zero. -/
def msgAt : Nat := 0x27D
def msgLen : Nat := 42

/-- The conditional jumps to TERMINATE, and the code each has put in BL. -/
def RefuseFrom : Pt → Nat → Bool
  | .main o, c => (o == 0x76 || o == 0x7E) && c == 6
  | .pv _ _ o _, c => (o == 0x1F6 || o == 0x1FE) && c == 8
  | .psc _ _ o, c => (o == 0x260 || o == 0x268) && c == 7
  | .io _ o, c => o == 0x28D1 && c == 9
  | _, _ => false

/-- The points that are points of the run. -/
def Pt.valid : Pt → Bool
  | .main o => mainOffs.contains o
  | .low i => i ≤ 0xA000
  | .sec i | .zsec i | .cpuid i => i ≤ 512
  | .pd j o => j < 2048 && pdOffs.contains o
  | .zap j o => j < 56 && zapOffs.contains o
  | .take t k o =>
      (k < t.pages && [0x1DC, 0x1E1, 0x1E6, 0x1E9, 0x1EB, 0x1F0, 0x1F2, 0x204, 0x209, 0x212, 0x215, 0x217, 0x21F].contains o) ||
      (1 ≤ k && k ≤ t.pages && (o == 0x226 || o == 0x229)) || (k == t.pages && o == 0x22F)
  | .pv t k o _ => k < t.pages && [0x1F6, 0x1FC, 0x1FE].contains o
  | .zpage t k i => k < t.pages && i ≤ 512
  | .share c k o =>
      (k < c.pages && [0x230, 0x235].contains o) || (1 ≤ k && k ≤ c.pages && [0x23A, 0x241, 0x244].contains o) ||
      (k == c.pages && o == 0x24A)
  | .psc c k o => k < c.pages && [0x24B, 0x24E, 0x251, 0x256, 0x258, 0x25D, 0x260, 0x266, 0x268, 0x26E].contains o
  | .msr (.psc c) k o => k < c.pages && [0x26F, 0x274, 0x276, 0x27A, 0x27C].contains o
  | .msr .ghcb k o => k == 0 && [0x26F, 0x274, 0x276, 0x27A, 0x27C].contains o
  | .puts n o =>
      (n ≤ msgLen && [0x29BC, 0x29BF, 0x29C1].contains o) || (n < msgLen && o == 0x29C7) ||
      (1 ≤ n && n ≤ msgLen && (o == 0x29CC || o == 0x29CF)) || (n == msgLen && o == 0x29D4)
  | .putc n o => n < msgLen && [0x29AF, 0x29B2, 0x29B7].contains o
  | .io n o => n < msgLen && ioOffs.contains o
  | .exit n o => n < msgLen && exitOffs.contains o
  | .tail o => tailOffs.contains o
  | .kmov i => i ≤ kernelSize
  | .kzero i => i ≤ kzeroLen
  | .refuse q c o => q.valid && RefuseFrom q c && termOffs.contains o

/-- Where the point's instruction is. -/
def addrOf : Pt → Nat
  | .main o | .pd _ o | .zap _ o | .take _ _ o | .pv _ _ o _ | .share _ _ o | .psc _ _ o | .msr _ _ o
  | .puts _ o | .putc _ o | .io _ o | .exit _ o | .refuse _ _ o => blobAt + o
  | .low _ => blobAt + 0x3F
  | .sec _ => blobAt + 0x93
  | .zsec _ => blobAt + 0xA2
  | .cpuid _ => blobAt + 0xB4
  | .zpage _ _ _ => blobAt + 0x21C
  | .tail o => low o
  | .kmov _ => low 0x900F
  | .kzero _ => low 0x9018

/-- Where in steps 0 to 5 the point is: its own offset, or that of the call or REP it is in (0x1DB: the last step). -/
def posOf : Pt → Nat
  | .main o => o
  | .low _ => 0x3F
  | .sec _ => 0x93
  | .zsec _ => 0xA2
  | .cpuid _ => 0xB4
  | .pd _ _ => 0x119
  | .zap _ _ => 0x143
  | .take t _ _ | .pv t _ _ _ | .zpage t _ _ | .psc (.take t) _ _ | .msr (.psc (.take t)) _ _ => t.at
  | .share c _ _ | .psc (.share c) _ _ | .msr (.psc (.share c)) _ _ => c.at
  | .msr .ghcb _ _ => 0x6A
  | .puts _ _ | .putc _ _ | .io _ _ | .exit _ _ => 0x1C3
  | .tail _ | .kmov _ | .kzero _ => 0x1DB
  | .refuse q _ _ => posOf q

/-! ## The requests -/

def nLow : Nat := 2 * TakeC.low.pages
def nShareA : Nat := nLow + ShareC.c.pages
def nGhcb : Nat := nShareA + ShareC.a.pages
def TakeC.base : TakeC → Nat
  | .low => 0
  | .r1 => nGhcb + 1
  | .r2 => nGhcb + 1 + 2 * TakeC.r1.pages
  | .r3 => nGhcb + 1 + 2 * TakeC.r1.pages + 2 * TakeC.r2.pages
  | .r4 => nGhcb + 1 + 2 * TakeC.r1.pages + 2 * TakeC.r2.pages + 2 * TakeC.r3.pages
def nPuts : Nat := TakeC.r4.base + 2 * TakeC.r4.pages
def ShareC.base : ShareC → Nat | .c => nLow | .a => nShareA

/-- Requests made by step 5 before each of its TAKEs and after it (for the points of the straight-line code). -/
def mainK (o : Nat) : Nat :=
  if o ≤ 0x2B then 0 else if o ≤ 0x4D then nLow else if o ≤ 0x5E then nShareA else if o ≤ 0x6A then nGhcb
  else if o ≤ 0x184 then TakeC.r1.base else if o ≤ 0x195 then TakeC.r2.base else if o ≤ 0x1A6 then TakeC.r3.base
  else if o ≤ 0x1B7 then TakeC.r4.base else if o ≤ 0x1C3 then nPuts else nPuts + msgLen

/-- How many of `requests` the shim has made at the point. -/
def kOf : Pt → Nat
  | .main o => mainK o
  | .low _ => nLow
  | .sec _ | .zsec _ | .cpuid _ | .pd _ _ | .zap _ _ => TakeC.r1.base
  | .take t k o => t.base + 2 * k + (if 0x1E6 ≤ o ∧ o ≤ 0x1F2 then 1 else if 0x204 ≤ o ∧ o ≤ 0x21F then 2 else 0)
  | .pv t k _ _ | .zpage t k _ => t.base + 2 * k + 2
  | .share c k _ => c.base + k
  | .psc (.take t) k o => t.base + 2 * k + (if 0x256 ≤ o then 1 else 0)
  | .psc (.share c) k o => c.base + k + (if 0x256 ≤ o then 1 else 0)
  | .msr (.psc (.take t)) k o => t.base + 2 * k + (if 0x27A ≤ o then 1 else 0)
  | .msr (.psc (.share c)) k o => c.base + k + (if 0x27A ≤ o then 1 else 0)
  | .msr .ghcb _ o => nGhcb + (if 0x27A ≤ o then 1 else 0)
  | .puts n _ | .putc n _ => nPuts + n
  | .io n o => nPuts + n + (if 0x28C5 ≤ o then 1 else 0)
  | .exit n o => nPuts + n + (if 0x28F2 ≤ o then 1 else 0)
  | .tail _ | .kmov _ | .kzero _ => nPuts + msgLen
  | .refuse q _ _ => kOf q

/-- TERMINATE's request: reason set 0xB, the code in bits 16-23. -/
def termReq (code : Nat) : Ev := .msr ((0xB100 : UInt64) ||| (UInt64.ofNat code <<< 16))

/-- After TERMINATE's VMGEXIT, its request; else nothing beyond `requests`. -/
def extraAt : Pt → List Ev
  | .refuse _ c o => if 0x2854 ≤ o then [termReq c] else []
  | _ => []

/-! ## Memory -/

/-- `m` with the `n` bytes from `a` replaced by `f` of their offset. -/
def ovl (m : UInt64 → UInt8) (a n : Nat) (f : Nat → UInt8) : UInt64 → UInt8 :=
  fun x => if a ≤ x.toNat ∧ x.toNat < a + n then f (x.toNat - a) else m x

/-- `m` with the `n` bytes from `a` zero. -/
def zr (m : UInt64 → UInt8) (a n : Nat) : UInt64 → UInt8 := ovl m a n fun _ => 0

/-- Byte `j` of the little-endian word `v`. -/
def wb (v : Nat) (j : Nat) : UInt8 := .ofNat (v / 256 ^ j)

section phases
variable (c : Nat) (m0 : UInt64 → UInt8)

/-- Step 1: `n` bytes of low RAM zeroed by TAKE; then LOW-IMAGE, `n` bytes of it copied to 0x18000. -/
def mT0 (n : Nat) := zr m0 0 n
def m1 := mT0 m0 0xA0000
def mL (n : Nat) := ovl (m1 m0) 0x18000 n fun j => Bytes.byte (0x1000 + j)
def m2 := mL m0 0xA000
/-- Step 3: the secrets page copied to 0x1C000, zeroed, the CPUID page copied to 0x1E000 (`n` bytes of each). -/
def mS (n : Nat) := ovl (m2 m0) 0x1C000 n fun j => m0 (.ofNat (0x811000 + j))
def m3a := mS m0 0x1000
def mZ (n : Nat) := zr (m3a m0) 0x811000 n
def m3b := mZ m0 0x1000
def mC (n : Nat) := ovl (m3b m0) 0x1E000 n fun j => m0 (.ofNat (0x810000 + j))
def m3 := mC m0 0x1000

/-- Step 4's stores to the tables, in order: the PML4 entry (0), the four PDPT entries (1 to 4), the 2048 PD entries with the
C-bit (5 to 2052), the high half of the entry for 0xC000000 made zero (2053), and those of the 56 for the results region
(2054 to 2109).  `tbWord c t a`: the word at `a` once `t` of them are done.  The tables' place is zero before (step 1). -/
def tbPatched (t j : Nat) : Bool := (j == 0x60 && 2054 ≤ t) || (1344 ≤ j && j < 1400 && 2055 + (j - 1344) ≤ t)
def tbWord (t a : Nat) : Nat :=
  if a = 0x10000 then (if 1 ≤ t then 0x11023 + 2 ^ c else 0)
  else if 0x11000 ≤ a ∧ a < 0x11020 then (if 2 + (a - 0x11000) / 8 ≤ t then 0x12023 + 0x1000 * ((a - 0x11000) / 8) + 2 ^ c else 0)
  else if 0x12000 ≤ a ∧ a < 0x16000 then
    let j := (a - 0x12000) / 8
    if 6 + j ≤ t then 0xE3 + 0x200000 * j + (if tbPatched t j then 0 else 2 ^ c) else 0
  else 0
def tbDone : Nat := 2110
def mTb (t : Nat) : UInt64 → UInt8 :=
  fun x => if 0x10000 ≤ x.toNat ∧ x.toNat < 0x16000 then wb (tbWord c t (x.toNat / 8 * 8)) (x.toNat % 8) else m3 m0 x
/-- LTR marks the TSS's descriptor busy. -/
def m4 := ovl (mTb c m0 tbDone) 0x1A225 1 fun _ => 0x8B

/-- Step 5: its four ranges taken, `n` bytes of `t`'s zeroed. -/
def mR1 (n : Nat) := zr (m4 c m0) TakeC.r1.lo n
def mR2 (n : Nat) := zr (mR1 c m0 (TakeC.r1.hi - TakeC.r1.lo)) TakeC.r2.lo n
def mR3 (n : Nat) := zr (mR2 c m0 (TakeC.r2.hi - TakeC.r2.lo)) TakeC.r3.lo n
def mR4 (n : Nat) := zr (mR3 c m0 (TakeC.r3.hi - TakeC.r3.lo)) TakeC.r4.lo n
def mT5 : TakeC → Nat → UInt64 → UInt8
  | .low, n => mT0 m0 n
  | .r1, n => mR1 c m0 n
  | .r2, n => mR2 c m0 n
  | .r3, n => mR3 c m0 n
  | .r4, n => mR4 c m0 n
def m5 := mT5 c m0 .r4 (TakeC.r4.hi - TakeC.r4.lo)
/-- `WIPE-END` set to the end of RAM (0x1CD). -/
def mW := ovl (m5 c m0) wipeEndAt 8 (wb ramEnd)

end phases

/-- The memory of the straight-line code at `o`. -/
def mainMem (c : Nat) (m0 : UInt64 → UInt8) (o : Nat) : UInt64 → UInt8 :=
  if o ≤ 0x2B then m0 else if o ≤ 0x3A then m1 m0 else if o ≤ 0x8E then m2 m0 else if o ≤ 0x9D then m3a m0
  else if o ≤ 0xAF then m3b m0 else if o ≤ 0xBF then mTb c m0 0 else if o ≤ 0xCF then mTb c m0 1
  else if o ≤ 0xDF then mTb c m0 2 else if o ≤ 0xEF then mTb c m0 3 else if o ≤ 0xFF then mTb c m0 4
  else if o ≤ 0x114 then mTb c m0 5 else if o ≤ 0x12E then mTb c m0 2053 else if o ≤ 0x13E then mTb c m0 2054
  else if o ≤ 0x16D then mTb c m0 tbDone else if o ≤ 0x184 then m4 c m0
  else if o ≤ 0x195 then mT5 c m0 .r1 (TakeC.r1.hi - TakeC.r1.lo)
  else if o ≤ 0x1A6 then mT5 c m0 .r2 (TakeC.r2.hi - TakeC.r2.lo)
  else if o ≤ 0x1B7 then mT5 c m0 .r3 (TakeC.r3.hi - TakeC.r3.lo)
  else if o ≤ 0x1CD then m5 c m0 else mW c m0

/-- The memory of TAKE `t` with `n` bytes of its range zeroed. -/
def takeMem (c : Nat) (m0 : UInt64 → UInt8) (t : TakeC) (n : Nat) : UInt64 → UInt8 := mT5 c m0 t n

/-- The memory at the point, but for the stack (`stkAt`) and the last step (`memAt`). -/
def phaseMem (c : Nat) (m0 : UInt64 → UInt8) : Pt → UInt64 → UInt8
  | .main o => mainMem c m0 o
  | .low i => mL m0 i
  | .sec i => mS m0 (8 * i)
  | .zsec i => mZ m0 (8 * i)
  | .cpuid i => mC m0 (8 * i)
  | .pd j o => mTb c m0 (5 + j + (if 0x119 < o then 1 else 0))
  | .zap j o => mTb c m0 (2054 + j + (if 0x143 < o then 1 else 0))
  | .take t k o => takeMem c m0 t (0x1000 * k + (if 0x21F ≤ o ∧ o < 0x226 then 0x1000 else 0))
  | .pv t k _ _ | .psc (.take t) k _ | .msr (.psc (.take t)) k _ => takeMem c m0 t (0x1000 * k)
  | .zpage t k i => takeMem c m0 t (0x1000 * k + 8 * i)
  | .share _ _ _ | .psc (.share _) _ _ | .msr (.psc (.share _)) _ _ | .msr .ghcb _ _ => m2 m0
  | .puts _ _ | .putc _ _ | .io _ _ | .exit _ _ => m5 c m0
  | .tail _ | .kmov _ | .kzero _ => mW c m0
  | .refuse q _ _ => phaseMem c m0 q

/-! ### The stack

RSP is 0x1010000 from step 0's first instruction on; calls go three deep at most, so the stack is the three quadwords below it,
in the blob's zeros (`OurBlob`).  Their contents at a point: the return addresses last pushed there. -/

def rTake : Nat := blobAt + 0x1E6
def rShare : Nat := blobAt + 0x23A
def rMsr : Nat := blobAt + 0x256
def rPuts : Nat := blobAt + 0x1C8
def rPutc : Nat := blobAt + 0x29CC
def rExit : Nat := blobAt + 0x28C5

/-- The two inner words when TAKE `t` begins (from the routine that ran before it). -/
def TakeC.prior : TakeC → Nat × Nat | .low => (0, 0) | .r1 => (rShare, rMsr) | _ => (rTake, rMsr)
def ShareC.prior : ShareC → Nat × Nat | .c => (rTake, rMsr) | .a => (rShare, rMsr)

/-- The words at 0x100FFF8, 0x100FFF0, 0x100FFE8. -/
def stkAt : Pt → Nat × Nat × Nat
  | .main o =>
      if o ≤ 0x2B then (0, 0, 0) else if o ≤ 0x4D then (blobAt + TakeC.low.ret, rTake, rMsr)
      else if o ≤ 0x5E then (blobAt + ShareC.c.ret, rShare, rMsr) else if o ≤ 0x6A then (blobAt + ShareC.a.ret, rShare, rMsr)
      else if o ≤ 0x184 then (blobAt + MsrC.ghcb.ret, rShare, rMsr) else if o ≤ 0x195 then (blobAt + TakeC.r1.ret, rTake, rMsr)
      else if o ≤ 0x1A6 then (blobAt + TakeC.r2.ret, rTake, rMsr) else if o ≤ 0x1B7 then (blobAt + TakeC.r3.ret, rTake, rMsr)
      else if o ≤ 0x1C3 then (blobAt + TakeC.r4.ret, rTake, rMsr) else (rPuts, rPutc, rExit)
  | .low _ => (blobAt + TakeC.low.ret, rTake, rMsr)
  | .sec _ | .zsec _ | .cpuid _ | .pd _ _ | .zap _ _ => (blobAt + MsrC.ghcb.ret, rShare, rMsr)
  | .take t k o => (blobAt + t.ret, if k = 0 ∧ o ≤ 0x1E1 then t.prior.1 else rTake, if k = 0 ∧ o ≤ 0x1E1 then t.prior.2 else rMsr)
  | .pv t _ _ _ | .zpage t _ _ => (blobAt + t.ret, rTake, rMsr)
  | .psc (.take t) k o => (blobAt + t.ret, rTake, if k = 0 ∧ o ≤ 0x251 then t.prior.2 else rMsr)
  | .msr (.psc (.take t)) _ _ => (blobAt + t.ret, rTake, rMsr)
  | .share c k o => (blobAt + c.ret, if k = 0 ∧ o ≤ 0x235 then c.prior.1 else rShare, if k = 0 ∧ o ≤ 0x235 then c.prior.2 else rMsr)
  | .psc (.share c) _ _ | .msr (.psc (.share c)) _ _ => (blobAt + c.ret, rShare, rMsr)
  | .msr .ghcb _ _ => (blobAt + MsrC.ghcb.ret, rShare, rMsr)
  | .puts n o => (rPuts, if n = 0 ∧ o ≤ 0x29C7 then rTake else rPutc, if n = 0 ∧ o ≤ 0x29C7 then rMsr else rExit)
  | .putc n _ => (rPuts, rPutc, if n = 0 then rMsr else rExit)
  | .io n o => (rPuts, rPutc, if n = 0 ∧ o ≤ 0x28C0 then rMsr else rExit)
  | .exit _ _ => (rPuts, rPutc, rExit)
  | .tail _ | .kmov _ | .kzero _ => (rPuts, rPutc, rExit)
  | .refuse q _ _ => stkAt q

def stkTop : Nat := 0x1010000

/-- `m` with the three stack words. -/
def stkOv (w : Nat × Nat × Nat) (m : UInt64 → UInt8) : UInt64 → UInt8 :=
  ovl (ovl (ovl m (stkTop - 8) 8 (wb w.1)) (stkTop - 16) 8 (wb w.2.1)) (stkTop - 24) 8 (wb w.2.2)

/-- The last step: the kernel copied (`i` bytes), then the rest of the blob's pages zeroed. -/
def mE (c : Nat) (m0 : UInt64 → UInt8) : UInt64 → UInt8 := stkOv (rPuts, rPutc, rExit) (mW c m0)
def mK (c : Nat) (m0 : UInt64 → UInt8) (i : Nat) : UInt64 → UInt8 :=
  ovl (mE c m0) kernelAt i fun j => m0 (.ofNat (blobAt + 0x10000 + j))
def mKZ (c : Nat) (m0 : UInt64 → UInt8) (i : Nat) : UInt64 → UInt8 := zr (mK c m0 kernelSize) (kernelAt + kernelSize) i

/-- **Memory at the point** (all of it but the GHCB's page), `c` the C-bit's place, `m0` memory at the start. -/
def memAt (c : Nat) (p : Pt) (m0 : UInt64 → UInt8) : UInt64 → UInt8 :=
  match p with
  | .tail o => if o ≤ 0x900A then mE c m0 else if o ≤ 0x9013 then mK c m0 kernelSize else mKZ c m0 kzeroLen
  | .kmov i => mK c m0 i
  | .kzero i => mKZ c m0 i
  | p => stkOv (stkAt p) (phaseMem c m0 p)

/-! ## Pages, shared bytes, the record -/

/-- How many bytes of TAKE `t`'s range have been validated at the point. -/
def vAt (p : Pt) (u : TakeC) : Nat :=
  let size := u.hi - u.lo
  let doneBy (n : Nat) : Nat := if u.rank < n then size else 0
  match p with
  | .main o =>
      doneBy (if o ≤ 0x2B then 0 else if o ≤ 0x184 then 1 else if o ≤ 0x195 then 2 else if o ≤ 0x1A6 then 3
        else if o ≤ 0x1B7 then 4 else 5)
  | .take t k o =>
      if u = t then 0x1000 * k + (if 0x204 ≤ o ∧ o ≤ 0x21F then 0x1000 else 0) else doneBy t.rank
  | .pv t k _ ok => if u = t then 0x1000 * k + (if ok then 0x1000 else 0) else doneBy t.rank
  | .zpage t k _ => if u = t then 0x1000 * k + 0x1000 else doneBy t.rank
  | .psc (.take t) k _ | .msr (.psc (.take t)) k _ => if u = t then 0x1000 * k else doneBy t.rank
  | .puts _ _ | .putc _ _ | .io _ _ | .exit _ _ | .tail _ | .kmov _ | .kzero _ => doneBy 5
  | .refuse q _ _ => vAt q u
  | _ => doneBy 1

def takes : List TakeC := [.low, .r1, .r2, .r3, .r4]

/-- **The validated pages at the point**: the start's, and the pages TAKE has validated. -/
def rmpAt (p : Pt) (r0 : UInt64 → Bool) : UInt64 → Bool :=
  fun g => r0 g || (g.toNat % 0x1000 == 0 && takes.any fun u => decide (u.lo ≤ g.toNat ∧ g.toNat < u.lo + vAt p u))

/-- **The shared bytes**: the start's until the shim's CR3 is loaded (0x15D), then the two shared regions. -/
def sharedAt (p : Pt) (sh0 : UInt64 → Bool) : UInt64 → Bool :=
  if 0x15D < posOf p then fun x => decide (SharedRegion x.toNat) else sh0

/-- The bytes of the secrets page loaded so far, in order: by step 3's copy, eight a step. -/
def secAt : Pt → List UInt64
  | .sec i => (List.range (8 * i)).map fun j => .ofNat (0x811000 + j)
  | p => if 0x93 < posOf p then (List.range 0x1000).map fun j => .ofNat (0x811000 + j) else []

def secLoaded (s : S) : List UInt64 := (s.log.filter fun r => !r.write && decide (Secret0 r.addr.toNat)).map (·.addr)

/-! ## Registers -/

def cbit (c : Nat) : UInt64 := .ofNat (2 ^ c)

/-- The low byte of RBX, where a refusal's code goes. -/
def bl (s : S) : Nat := (s.reg 3).toNat % 256

/-- RSP at the point: the start's at the first instruction, then 0x1010000 less the depth of the calls. -/
def depthOf : Pt → Nat
  | .main _ | .low _ | .sec _ | .zsec _ | .cpuid _ | .pd _ _ | .zap _ _ | .tail _ | .kmov _ | .kzero _ => 0
  | .take _ _ _ | .pv _ _ _ _ | .zpage _ _ _ | .share _ _ _ | .msr .ghcb _ _ | .puts _ _ => 1
  | .psc _ _ _ | .putc _ _ | .io _ _ => 2
  | .msr (.psc _) _ _ | .exit _ _ => 3
  | .refuse q _ _ => depthOf q

/-- RSP at the point (`Inv.rsp`): 0x1010000 less the depth of the calls, but after the last step's MOV ESP (0x902C), the
kernel's stack. -/
def rspOf : Pt → Nat
  | .tail o => if 0x902C < o then 0xC000000 else stkTop - 8 * depthOf (.tail o)
  | p => stkTop - 8 * depthOf p

@[simp] theorem rspOf_main (o : Nat) : rspOf (.main o) = stkTop - 8 * depthOf (.main o) := rfl
@[simp] theorem rspOf_low (i : Nat) : rspOf (.low i) = stkTop - 8 * depthOf (.low i) := rfl
@[simp] theorem rspOf_sec (i : Nat) : rspOf (.sec i) = stkTop - 8 * depthOf (.sec i) := rfl
@[simp] theorem rspOf_zsec (i : Nat) : rspOf (.zsec i) = stkTop - 8 * depthOf (.zsec i) := rfl
@[simp] theorem rspOf_cpuid (i : Nat) : rspOf (.cpuid i) = stkTop - 8 * depthOf (.cpuid i) := rfl
@[simp] theorem rspOf_pd (j o : Nat) : rspOf (.pd j o) = stkTop - 8 * depthOf (.pd j o) := rfl
@[simp] theorem rspOf_zap (j o : Nat) : rspOf (.zap j o) = stkTop - 8 * depthOf (.zap j o) := rfl
@[simp] theorem rspOf_take (t : TakeC) (k o : Nat) : rspOf (.take t k o) = stkTop - 8 * depthOf (.take t k o) := rfl
@[simp] theorem rspOf_pv (t : TakeC) (k o : Nat) (ok : Bool) : rspOf (.pv t k o ok) = stkTop - 8 * depthOf (.pv t k o ok) := rfl
@[simp] theorem rspOf_zpage (t : TakeC) (k i : Nat) : rspOf (.zpage t k i) = stkTop - 8 * depthOf (.zpage t k i) := rfl
@[simp] theorem rspOf_share (c : ShareC) (k o : Nat) : rspOf (.share c k o) = stkTop - 8 * depthOf (.share c k o) := rfl
@[simp] theorem rspOf_psc (c : PscC) (k o : Nat) : rspOf (.psc c k o) = stkTop - 8 * depthOf (.psc c k o) := rfl
@[simp] theorem rspOf_msr (c : MsrC) (k o : Nat) : rspOf (.msr c k o) = stkTop - 8 * depthOf (.msr c k o) := rfl
@[simp] theorem rspOf_puts (n o : Nat) : rspOf (.puts n o) = stkTop - 8 * depthOf (.puts n o) := rfl
@[simp] theorem rspOf_putc (n o : Nat) : rspOf (.putc n o) = stkTop - 8 * depthOf (.putc n o) := rfl
@[simp] theorem rspOf_io (n o : Nat) : rspOf (.io n o) = stkTop - 8 * depthOf (.io n o) := rfl
@[simp] theorem rspOf_exit (n o : Nat) : rspOf (.exit n o) = stkTop - 8 * depthOf (.exit n o) := rfl
@[simp] theorem rspOf_kmov (i : Nat) : rspOf (.kmov i) = stkTop - 8 * depthOf (.kmov i) := rfl
@[simp] theorem rspOf_kzero (i : Nat) : rspOf (.kzero i) = stkTop - 8 * depthOf (.kzero i) := rfl
@[simp] theorem rspOf_refuse (q : Pt) (c o : Nat) : rspOf (.refuse q c o) = stkTop - 8 * depthOf (.refuse q c o) := rfl
@[simp] theorem rspOf_tail (o : Nat) : rspOf (.tail o) = if 0x902C < o then 0xC000000 else stkTop - 8 * depthOf (.tail o) := rfl

theorem rspOf_eq {p : Pt} (h : ∀ o, p ≠ .tail o ∨ o ≤ 0x902C) : rspOf p = stkTop - 8 * depthOf p := by
  cases p with
  | tail o => rcases h o with h | h
              · exact absurd rfl h
              · simp [rspOf, show ¬ 0x902C < o by omega]
  | _ => rfl

/-- What the registers hold at a point of the straight-line code (all but RSP and R15, `Inv.rsp`, `Inv.r15`). -/
def mainRegs (H : Hw) (s0 : S) (o : Nat) (s : S) : Prop :=
  let r := s.reg
  if o ≤ 0x7 then r 7 = .ofNat Stage0.handoffAt
  else if o = 0xE then r 0 = s0.cr0
  else if o = 0x11 then r 0 = s0.cr0 &&& 0xFFFFFFF3
  else if o = 0x14 then r 0 = (s0.cr0 &&& 0xFFFFFFF3) ||| 2
  else if o = 0x1A then r 0 = s0.cr4
  else if o = 0x1F then r 0 = s0.cr4 ||| 0x600
  else if o = 0x25 then r 12 = 0
  else if o = 0x2B then r 12 = .ofNat TakeC.low.lo ∧ r 13 = .ofNat TakeC.low.hi
  else if o = 0x35 then r 6 = .ofNat (blobAt + 0x1000)
  else if o = 0x3A then r 6 = .ofNat (blobAt + 0x1000) ∧ r 7 = 0x18000
  else if o = 0x47 then r 12 = .ofNat ShareC.c.lo
  else if o = 0x4D then r 12 = .ofNat ShareC.c.lo ∧ r 13 = .ofNat ShareC.c.hi
  else if o = 0x58 then r 12 = .ofNat ShareC.a.lo
  else if o = 0x5E then r 12 = .ofNat ShareC.a.lo ∧ r 13 = .ofNat ShareC.a.hi
  else if o = 0x68 then r 0 = .ofNat (ghcb + 0x12)
  else if o = 0x6A then r 0 = .ofNat (ghcb + 0x12) ∧ r 2 = 0
  else if 0x71 ≤ o ∧ o ≤ 0x7E then bl s = 6
  else if o = 0x89 then r 6 = 0x811000
  else if o = 0x8E then r 6 = 0x811000 ∧ r 7 = 0x1C000
  else if o = 0x9B then r 7 = 0x811000
  else if o = 0x9D then r 7 = 0x811000 ∧ r 0 = 0
  else if o = 0xAA then r 6 = 0x810000
  else if o = 0xAF then r 6 = 0x810000 ∧ r 7 = 0x1E000
  else if o = 0xBC then r 0 = 0x11023
  else if o = 0xBF then r 0 = 0x11023 ||| cbit H.cpos
  else if o = 0xCC then r 0 = 0x12023
  else if o = 0xCF then r 0 = 0x12023 ||| cbit H.cpos
  else if o = 0xDC then r 0 = 0x13023
  else if o = 0xDF then r 0 = 0x13023 ||| cbit H.cpos
  else if o = 0xEC then r 0 = 0x14023
  else if o = 0xEF then r 0 = 0x14023 ||| cbit H.cpos
  else if o = 0xFC then r 0 = 0x15023
  else if o = 0xFF then r 0 = 0x15023 ||| cbit H.cpos
  else if o = 0x10C then r 7 = 0x12000
  else if o = 0x111 then r 7 = 0x12000 ∧ r 0 = 0xE3
  else if o = 0x114 then r 7 = 0x12000 ∧ r 0 = 0xE3 ||| cbit H.cpos
  else if o = 0x13E then r 7 = 0x14A04
  else if o = 0x15A then r 0 = 0x10000
  else if o = 0x15D then r 0 = 0x10000 ||| cbit H.cpos
  else if o = 0x16D then r 0 = 0x20
  else if o = 0x17E then r 12 = .ofNat TakeC.r1.lo
  else if o = 0x184 then r 12 = .ofNat TakeC.r1.lo ∧ r 13 = .ofNat TakeC.r1.hi
  else if o = 0x18F then r 12 = .ofNat TakeC.r2.lo
  else if o = 0x195 then r 12 = .ofNat TakeC.r2.lo ∧ r 13 = .ofNat TakeC.r2.hi
  else if o = 0x1A0 then r 12 = .ofNat TakeC.r3.lo
  else if o = 0x1A6 then r 12 = .ofNat TakeC.r3.lo ∧ r 13 = .ofNat TakeC.r3.hi
  else if o = 0x1B1 then r 12 = .ofNat TakeC.r4.lo
  else if o = 0x1B7 then r 12 = .ofNat TakeC.r4.lo ∧ r 13 = .ofNat TakeC.r4.hi
  else if o = 0x1C3 then r 6 = .ofNat (blobAt + msgAt)
  else if o = 0x1CD then r 0 = .ofNat ramEnd
  else if o = 0x1DA then r 0 = 0x20000
  else True

/-- Of the last step. -/
def tailRegs (o : Nat) (s : S) : Prop :=
  let r := s.reg
  if o = 0x9005 then r 6 = .ofNat (blobAt + 0x10000)
  else if o = 0x900A then r 6 = .ofNat (blobAt + 0x10000) ∧ r 7 = .ofNat kernelAt
  else if o = 0x9011 then r 7 = .ofNat (kernelAt + kernelSize)
  else if o = 0x9013 then r 0 = 0 ∧ r 7 = .ofNat (kernelAt + kernelSize)
  else if o ≥ 0x901A then
    (o ≥ 0x9020 → r 15 = 0xDEAD0001) ∧ (o ≥ 0x9026 → r 12 = 0x10000000) ∧ (o ≥ 0x902C → r 14 = 0x9C000000) ∧
    (o ≥ 0x9031 → r 4 = 0xC000000) ∧ (o ≥ 0x9034 → r 5 = 0xC000000) ∧ (o ≥ 0x9039 → r 0 = .ofNat kernelAt)
  else True

/-- **The registers at the point.**  For the routines (TAKE, SHARE, PAGE-STATE, GHCB-MSR, PUTS, PUTC, IO-INFO, the exit): what their
callers rely on, and what their own steps need; their proofs may say more inside a routine, so long as what holds at its entry
and its return is kept. -/
def RegsAt (H : Hw) (s0 : S) : Pt → S → Prop
  | .main o, s => mainRegs H s0 o s
  | .low i, s => s.reg 6 = .ofNat (blobAt + 0x1000 + i) ∧ s.reg 7 = .ofNat (0x18000 + i) ∧ s.reg 1 = .ofNat (0xA000 - i)
  | .sec i, s => s.reg 6 = .ofNat (0x811000 + 8 * i) ∧ s.reg 7 = .ofNat (0x1C000 + 8 * i) ∧ s.reg 1 = .ofNat (512 - i)
  | .zsec i, s => s.reg 7 = .ofNat (0x811000 + 8 * i) ∧ s.reg 0 = 0 ∧ s.reg 1 = .ofNat (512 - i)
  | .cpuid i, s => s.reg 6 = .ofNat (0x810000 + 8 * i) ∧ s.reg 7 = .ofNat (0x1E000 + 8 * i) ∧ s.reg 1 = .ofNat (512 - i)
  | .pd j o, s =>
      s.reg 7 = .ofNat (0x12000 + 8 * j + (if 0x11C < o then 8 else 0)) ∧
      s.reg 0 = .ofNat (0xE3 + 0x200000 * j + 2 ^ H.cpos + (if 0x120 < o then 0x200000 else 0)) ∧
      s.reg 1 = .ofNat (2048 - j - (if 0x126 < o then 1 else 0)) ∧ (o = 0x128 → s.fl.zf = decide (j + 1 = 2048))
  | .zap j o, s =>
      s.reg 7 = .ofNat (0x14A04 + 8 * j + (if 0x149 < o then 8 else 0)) ∧ s.reg 1 = .ofNat (56 - j - (if 0x14D < o then 1 else 0)) ∧
      (o = 0x14F → s.fl.zf = decide (j + 1 = 56))
  | .take t k o, s =>
      s.reg 12 = .ofNat (t.lo + 0x1000 * k) ∧ s.reg 13 = .ofNat t.hi ∧
      (o = 0x1E1 → s.reg 2 = 0x100000) ∧
      (0x1E9 ≤ o ∧ o ≤ 0x1F2 → s.reg 0 = .ofNat (t.lo + 0x1000 * k)) ∧ (0x1EB ≤ o ∧ o ≤ 0x1F2 → s.reg 1 &&& 0xFFFFFFFF = 0) ∧
      (0x1F0 ≤ o ∧ o ≤ 0x1F2 → s.reg 2 &&& 0xFFFFFFFF = 1) ∧ (o = 0x1F2 → bl s = 8) ∧
      (0x215 ≤ o ∧ o ≤ 0x217 → s.reg 7 = .ofNat (t.lo + 0x1000 * k)) ∧ (o = 0x217 → s.reg 0 = 0) ∧
      (o = 0x229 → s.fl.cf = decide (k < t.pages))
  | .pv t k o ok, s =>
      s.reg 12 = .ofNat (t.lo + 0x1000 * k) ∧ s.reg 13 = .ofNat t.hi ∧ bl s = 8 ∧
      (ok = true → s.reg 0 = 0 ∧ (o = 0x1F6 → s.fl.cf = false)) ∧ (ok = false → s.reg 0 &&& 0xFFFFFFFF ≠ 0) ∧
      (o = 0x1FE → s.fl.zf = ok)
  | .zpage t k i, s =>
      s.reg 12 = .ofNat (t.lo + 0x1000 * k) ∧ s.reg 13 = .ofNat t.hi ∧ s.reg 7 = .ofNat (t.lo + 0x1000 * k + 8 * i) ∧
      s.reg 0 = 0 ∧ s.reg 1 = .ofNat (512 - i)
  | .share c k o, s =>
      s.reg 12 = .ofNat (c.lo + 0x1000 * (if o = 0x23A then k - 1 else k)) ∧ s.reg 13 = .ofNat c.hi ∧
      (o = 0x235 → s.reg 2 = 0x200000) ∧
      (o = 0x244 → s.fl.cf = decide (k < c.pages))
  | .psc c k o, s =>
      s.reg 12 = .ofNat (c.lo + 0x1000 * k) ∧ s.reg 13 = .ofNat c.hi ∧
      (o ≤ 0x251 → s.reg 2 = .ofNat (c.op * 0x100000)) ∧ (o = 0x24E → s.reg 0 = .ofNat (c.lo + 0x1000 * k)) ∧
      (o = 0x251 → s.reg 0 = .ofNat (c.lo + 0x1000 * k + 0x14)) ∧ (0x258 ≤ o ∧ o ≤ 0x268 → bl s = 7)
  | .msr (.psc c) k o, s =>
      s.reg 12 = .ofNat (c.lo + 0x1000 * k) ∧ s.reg 13 = .ofNat c.hi ∧
      (o ≤ 0x274 → s.reg 0 = .ofNat (c.lo + 0x1000 * k + 0x14) ∧ s.reg 2 = .ofNat (c.op * 0x100000)) ∧
      (0x274 ≤ o ∧ o ≤ 0x27A → s.reg 1 &&& 0xFFFFFFFF = 0xC0010130) ∧
      (o = 0x276 → s.msr = .ofNat (c.lo + 0x1000 * k + 0x14 + 2 ^ 52 * c.op))
  | .msr .ghcb _ o, s =>
      (o ≤ 0x274 → s.reg 0 = .ofNat (ghcb + 0x12) ∧ s.reg 2 = 0) ∧ (0x274 ≤ o ∧ o ≤ 0x27A → s.reg 1 &&& 0xFFFFFFFF = 0xC0010130) ∧
      (o = 0x276 → s.msr = .ofNat (ghcb + 0x12))
  | .puts n o, s =>
      s.reg 6 = .ofNat (blobAt + msgAt + n - (if o = 0x29CC then 1 else 0)) ∧
      (0x29BF ≤ o ∧ o ≤ 0x29C7 → s.reg 0 = (Bytes.byte (msgAt + n)).toUInt64) ∧ (o = 0x29C1 → s.fl.zf = decide (n = msgLen))
  | .putc n o, s =>
      s.reg 6 = .ofNat (blobAt + msgAt + n) ∧ (s.reg 0) &&& 0xFF = (Bytes.byte (msgAt + n)).toUInt64 ∧
      (0x29B2 ≤ o → s.reg 0 = (Bytes.byte (msgAt + n)).toUInt64) ∧ (o = 0x29B7 → s.reg 2 = 0x3F80010)
  | .io n o, s =>
      s.reg 6 = .ofNat (blobAt + msgAt + n) ∧ (o ≤ 0x28C0 → s.reg 0 = (Bytes.byte (msgAt + n)).toUInt64 ∧ s.reg 2 = 0x3F80010) ∧
      (0x28CF ≤ o ∧ o ≤ 0x28D1 → bl s = 9)
  | .exit n o, s =>
      s.reg 6 = .ofNat (blobAt + msgAt + n) ∧ (0x28E5 ≤ o ∧ o < 0x28F2 → s.reg 0 = .ofNat ghcb) ∧
      (0x28E7 ≤ o ∧ o < 0x28F2 → s.reg 2 = 0) ∧ (o = 0x28EC → s.reg 1 &&& 0xFFFFFFFF = 0xC0010130) ∧
      (o = 0x28EE → s.msr = .ofNat ghcb)
  | .tail o, s => tailRegs o s
  | .kmov i, s => s.reg 6 = .ofNat (blobAt + 0x10000 + i) ∧ s.reg 7 = .ofNat (kernelAt + i) ∧ s.reg 1 = .ofNat (kernelSize - i)
  | .kzero i, s => s.reg 0 = 0 ∧ s.reg 7 = .ofNat (kernelAt + kernelSize + i) ∧ s.reg 1 = .ofNat (kzeroLen - i)
  | .refuse _ c o, s =>
      bl s = c ∧ (o = 0x283F → s.reg 0 = .ofNat c) ∧ (o = 0x2842 → s.reg 0 = .ofNat (c * 65536)) ∧
      (0x2847 ≤ o ∧ o ≤ 0x2850 → s.reg 0 = .ofNat (c * 65536 + 0xB100)) ∧
      (0x2849 ≤ o ∧ o ≤ 0x2850 → s.reg 2 = 0) ∧ (0x284E ≤ o ∧ o ≤ 0x2850 → s.reg 1 &&& 0xFFFFFFFF = 0xC0010130) ∧
      (o = 0x2850 → s.msr = (0xB100 : UInt64) ||| (UInt64.ofNat c <<< 16))

/-! ## The invariant -/

/-- **The CPU at point `p`** of a run from `s0`. -/
structure Inv (H : Hw) (s0 : S) (p : Pt) (s : S) : Prop where
  valid : p.valid = true
  rip : s.rip = .ofNat (addrOf p)
  rsp : p ≠ .main 0 → s.reg 4 = .ofNat (rspOf p)
  r15 : 0x7 < posOf p → posOf p ≤ 0x1DA → s.reg 15 = cbit H.cpos
  regs : RegsAt H s0 p s
  /-- memory, but the GHCB's page, which the host sees -/
  mem : ∀ x : UInt64, ¬ GhcbPage x → s.st.mem x = memAt H.cpos p s0.st.mem x
  rmp : s.st.rmp = rmpAt p s0.st.rmp
  shared : s.st.shared = sharedAt p s0.st.shared
  trace : s.st.trace = s0.st.trace ++ requests.take (kOf p) ++ extraAt p
  host : s.st.host = s0.st.host ∧ s.st.hostMem = s0.st.hostMem
  mapped : Mapped H s
  cr0 : s.cr0 = if 0x14 < posOf p then (s0.cr0 &&& ~~~0xC) ||| 2 else s0.cr0
  cr4 : s.cr4 = if 0x1F < posOf p then s0.cr4 ||| 0x600 else s0.cr4
  cr3 : s.cr3 = if 0x15D < posOf p then 0x10000 ||| cbit H.cpos else s0.cr3
  gdtr : s.gdtr = if 0x160 < posOf p then ⟨0x1A200, 47⟩ else s0.gdtr
  tr : s.tr = if 0x16D < posOf p then ⟨0x20, 0x1A240, 0x67, 0x8B, false⟩ else s0.tr
  idtr : s.idtr = if 0x170 < posOf p then ⟨0x18000, 0xFFF⟩ else s0.idtr
  intr : s.intr = if 0x5 < posOf p then false else s0.intr
  df : s.df = if 0x6 < posOf p then false else s0.df
  same : s.cs = s0.cs ∧ s.efer = s0.efer ∧ s.tf = s0.tf ∧ s.cr2 = s0.cr2 ∧ s.xmm = s0.xmm
  shStores : SharedStores s
  secrets : SecretLoads s
  secLoads : secLoaded s = secAt p

/-- An event at a state, as `Step` has it: delivered (`Go.event`), or found a gate it could not follow (`Step.lost`). -/
def EventAt (s : S) (w' : W) : Prop :=
  ∃ v fr, v < 256 ∧ (fr.length = 5 ∨ fr.length = 6) ∧ Stage0.GateFor s.idtr s.st.rmp ∧
    (deliver s v fr = none ∨ ∃ s1, deliver s v fr = some s1 ∧ w' = .run s1)

end Shim.Proof
