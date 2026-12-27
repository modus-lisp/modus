/-!
# 128-bit words and what the vector instructions do with them

From Intel's manual (volume 2, the pages of `AESENC`, `AESENCLAST`, `PSHUFB`, `PCLMULQDQ`, `PINSRD`,
`PSLLD`, `PSLLDQ` ...) and, for the field and the S-box, FIPS 197.  `tools/vecvec.c` runs each of these on the
CPU and `vectest` compares.
-/
namespace Mvmproof

/-- An XMM register: its low and high 64 bits. -/
structure XV where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Inhabited, Repr

/-- Byte `i`, 0 the lowest: in memory they are in this order. -/
def XV.b (v : XV) (i : Nat) : UInt8 :=
  if i < 8 then (v.lo >>> UInt64.ofNat (8 * i)).toUInt8 else (v.hi >>> UInt64.ofNat (8 * (i - 8))).toUInt8

/-- Eight bytes as a word, the first the lowest. -/
def le8 (f : Nat → UInt8) : UInt64 := (List.range 8).foldr (fun i acc => (f i).toUInt64 ||| acc <<< 8) 0

/-- Sixteen bytes, 0 the lowest. -/
def XV.of (f : Nat → UInt8) : XV := ⟨le8 f, le8 fun i => f (i + 8)⟩

instance : XorOp XV := ⟨fun a b => ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩⟩
instance : OrOp XV := ⟨fun a b => ⟨a.lo ||| b.lo, a.hi ||| b.hi⟩⟩

theorem XV.xor_lo (a b : XV) : (a ^^^ b).lo = a.lo ^^^ b.lo := rfl
theorem XV.xor_hi (a b : XV) : (a ^^^ b).hi = a.hi ^^^ b.hi := rfl

/-! ## AES (FIPS 197) -/

/-- Times `x` in GF(2^8), the polynomial `x^8 + x^4 + x^3 + x + 1` (4.2.1). -/
def xtime (a : UInt8) : UInt8 := a <<< 1 ^^^ if a >>> 7 = 1 then 0x1B else 0

/-- The product (4.2). -/
def gmul (a b : UInt8) : UInt8 :=
  ((List.range 8).foldl (fun (p, a) i => (if b >>> UInt8.ofNat i &&& 1 = 1 then p ^^^ a else p, xtime a)) ((0 : UInt8), a)).1

/-- The inverse, 0 for 0: the 254th power. -/
def ginv (a : UInt8) : UInt8 :=
  let a2 := gmul a a; let a4 := gmul a2 a2; let a8 := gmul a4 a4; let a16 := gmul a8 a8
  let a32 := gmul a16 a16; let a64 := gmul a32 a32; let a128 := gmul a64 a64
  gmul (gmul (gmul (gmul (gmul (gmul a2 a4) a8) a16) a32) a64) a128

def rotl8 (a : UInt8) (n : UInt8) : UInt8 := a <<< n ||| a >>> (8 - n)

/-- The S-box (5.1.1): the inverse, then the affine map. -/
def sbox (a : UInt8) : UInt8 :=
  let b := ginv a
  b ^^^ rotl8 b 1 ^^^ rotl8 b 2 ^^^ rotl8 b 3 ^^^ rotl8 b 4 ^^^ 0x63

/-- The state is bytes 0 to 15, byte `r + 4c` in row `r` and column `c` (3.4). -/
def subBytes (s : Nat → UInt8) : Nat → UInt8 := fun i => sbox (s i)
/-- Row `r` goes `r` places to the left (5.1.2). -/
def shiftRows (s : Nat → UInt8) : Nat → UInt8 := fun i => s ((i + 4 * (i % 4)) % 16)
/-- Each column times the matrix of 2, 3, 1, 1 (5.1.3). -/
def mixColumns (s : Nat → UInt8) : Nat → UInt8 := fun i =>
  let c := i / 4 * 4
  gmul 2 (s i) ^^^ gmul 3 (s (c + (i + 1) % 4)) ^^^ s (c + (i + 2) % 4) ^^^ s (c + (i + 3) % 4)

/-- `AESENC`: ShiftRows, SubBytes, MixColumns, the round key. -/
def aesenc (d k : XV) : XV := XV.of (mixColumns (subBytes (shiftRows d.b))) ^^^ k
/-- `AESENCLAST`: no MixColumns. -/
def aesenclast (d k : XV) : XV := XV.of (subBytes (shiftRows d.b)) ^^^ k

/-! ## The others -/

/-- `PSHUFB`. -/
def pshufb (d s : XV) : XV := XV.of fun i => if s.b i >>> 7 = 1 then 0 else d.b (s.b i &&& 15).toNat

/-- The product of polynomials over GF(2), the coefficients the bits: `b` times each of `a`'s first `n` terms. -/
def clN (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if a.testBit n then clN a b n ^^^ b <<< n else clN a b n

def clmul (a b : UInt64) : XV :=
  let n := clN a.toNat b.toNat 64
  ⟨UInt64.ofNat n, UInt64.ofNat (n >>> 64)⟩

/-- `PCLMULQDQ`: bit 0 of `n` picks the first's half, bit 4 the second's. -/
def pclmul (d s : XV) (n : UInt8) : XV := clmul (if n &&& 1 = 1 then d.hi else d.lo) (if n &&& 16 = 16 then s.hi else s.lo)

/-- On both halves of a word. -/
def lanes2 (f : UInt32 → UInt32) (x : UInt64) : UInt64 := (f x.toUInt32).toUInt64 ||| (f (x >>> 32).toUInt32).toUInt64 <<< 32
/-- `PSLLD` and `PSRLD`: four 32-bit lanes shifted. -/
def pslld (d : XV) (n : UInt8) : XV := let f := fun x : UInt32 => if n < 32 then x <<< n.toUInt32 else 0; ⟨lanes2 f d.lo, lanes2 f d.hi⟩
def psrld (d : XV) (n : UInt8) : XV := let f := fun x : UInt32 => if n < 32 then x >>> n.toUInt32 else 0; ⟨lanes2 f d.lo, lanes2 f d.hi⟩
/-- `PSLLDQ` and `PSRLDQ`: the 16 bytes shifted. -/
def pslldq (d : XV) (n : UInt8) : XV := XV.of fun i => if i < n.toNat then 0 else d.b (i - n.toNat)
def psrldq (d : XV) (n : UInt8) : XV := XV.of fun i => if i + n.toNat < 16 then d.b (i + n.toNat) else 0

/-- `PINSRD`, lane 3: the top 32 bits. -/
def pinsrd3 (d : XV) (x : UInt64) : XV := ⟨d.lo, (d.hi &&& (0xFFFFFFFF : UInt64)) ||| (x <<< 32)⟩

/-- `BSWAP`: a 32-bit word's bytes the other way round. -/
def bswap32 (x : UInt32) : UInt32 := (x <<< 24) ||| ((x &&& (0xFF00 : UInt32)) <<< 8) ||| ((x >>> 8) &&& (0xFF00 : UInt32)) ||| (x >>> 24)

end Mvmproof
