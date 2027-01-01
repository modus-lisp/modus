/-!
# What the SSE, AES-NI and PCLMULQDQ instructions of the crypto block do to an XMM register

An XMM register is a `BitVec 128`; its byte `i` is bits `8i .. 8i+7`, as the CPU stores it (little-endian).  Each function here
is the operation of one instruction as Intel's SDM vol. 2 defines it (AMD's APM vol. 4 says the same).

ASSUMED: the CPU does this.  `test.sh` runs every one of these instructions on the CPU it is on, for random inputs, and compares
(`CpuCheck.lean`, `cpucheck.c`).

Four of them, the AES and carry-less ones, are what `Ops.intel` says; the claims about keys (`Statement.lean`) hold for any
functions in their place, so they do not depend on this file being right about AES.
-/

namespace Keyproof

set_option autoImplicit false

/-- An XMM register's value. -/
abbrev V := BitVec 128

def V.byte (v : V) (i : Nat) : UInt8 := UInt8.ofNat (v.extractLsb' (8 * i) 8).toNat
def V.dword (v : V) (i : Nat) : UInt32 := UInt32.ofNat (v.extractLsb' (32 * i) 32).toNat
def V.qword (v : V) (i : Nat) : UInt64 := UInt64.ofNat (v.extractLsb' (64 * i) 64).toNat

/-- The value whose byte `i` is `f i`. -/
def V.ofBytes (f : Nat → UInt8) : V := BitVec.ofNat 128 ((List.range 16).foldr (fun i acc => (f i).toNat + 256 * acc) 0)
def V.ofDwords (f : Nat → UInt32) : V := BitVec.ofNat 128 ((List.range 4).foldr (fun i acc => (f i).toNat + 2 ^ 32 * acc) 0)
def V.ofQwords (lo hi : UInt64) : V := BitVec.ofNat 128 (lo.toNat + 2 ^ 64 * hi.toNat)

/-- PSHUFB: byte `i` is the source's byte that the mask's byte `i` names, or 0 if its top bit is set. -/
def pshufb (a m : V) : V := V.ofBytes fun i => let k := m.byte i; if k.toNat ≥ 128 then 0 else a.byte (k.toNat % 16)
/-- PSHUFD: dword `i` is the source's dword in bits `2i, 2i+1` of the immediate. -/
def pshufd (a : V) (imm : Nat) : V := V.ofDwords fun i => a.dword (imm / 4 ^ i % 4)
/-- PSLLDQ: shifted left by `n` bytes, zeros in; all zero for `n` over 15. -/
def pslldq (a : V) (n : Nat) : V := if n > 15 then 0 else a <<< (8 * n)
/-- PADDD: four 32-bit sums, each modulo 2^32. -/
def paddd (a b : V) : V := V.ofDwords fun i => a.dword i + b.dword i
/-- PCMPEQB: each byte all ones where the two are equal, else zero.  (Only the controls use it: the count of 9ff6fdd5.) -/
def pcmpeqb (a b : V) : V := V.ofBytes fun i => if a.byte i = b.byte i then 0xFF else 0
/-- PMOVMSKB: bit `i` is the top bit of byte `i`.  (The controls.) -/
def pmovmskb (a : V) : UInt64 := (List.range 16).foldr (fun i acc => acc + (if (a.byte i).toNat ≥ 128 then (1 : UInt64) <<< (UInt64.ofNat i) else 0)) 0

/-! ## AES (FIPS 197) -/

def sbox : List UInt8 :=
  [0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76, 0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47,
   0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0, 0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8,
   0x31, 0x15, 0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75, 0x09, 0x83, 0x2C, 0x1A, 0x1B,
   0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84, 0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39,
   0x4A, 0x4C, 0x58, 0xCF, 0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8, 0x51, 0xA3, 0x40,
   0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2, 0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7,
   0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73, 0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB, 0xE0,
   0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79, 0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9,
   0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08, 0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B,
   0x8A, 0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E, 0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9,
   0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF, 0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0,
   0x54, 0xBB, 0x16]

def sub (b : UInt8) : UInt8 := sbox.getD b.toNat 0

/-- `b * x` in AES's field. -/
def xtime (b : UInt8) : UInt8 := (b <<< 1) ^^^ (if b.toNat ≥ 128 then 0x1B else 0)

/-- The state's byte `i` is row `i % 4`, column `i / 4` (FIPS 197's order, and AES-NI's).  ShiftRows, then SubBytes. -/
def shiftSub (s : V) : V := V.ofBytes fun i => sub (s.byte (i % 4 + 4 * ((i / 4 + i % 4) % 4)))

def mixColumns (s : V) : V := V.ofBytes fun i =>
  let c := i / 4; let r := i % 4; let b := fun k => s.byte (4 * c + (r + k) % 4)
  xtime (b 0) ^^^ (xtime (b 1) ^^^ b 1) ^^^ b 2 ^^^ b 3

/-- AESENC: one round, then the round key XORed in. -/
def aesenc (s k : V) : V := mixColumns (shiftSub s) ^^^ k
/-- AESENCLAST: the last round, without MixColumns. -/
def aesenclast (s k : V) : V := shiftSub s ^^^ k

def subWord (w : UInt32) : UInt32 :=
  (List.range 4).foldr (fun i acc => acc ||| ((sub (UInt8.ofNat (w >>> UInt32.ofNat (8 * i)).toNat)).toUInt32 <<< UInt32.ofNat (8 * i))) 0
def rotWord (w : UInt32) : UInt32 := (w >>> 8) ||| (w <<< 24)

/-- AESKEYGENASSIST: of the source's dwords 1 and 3 (X1, X3): SubWord(X1), RotWord(SubWord(X1)) ^ RCON, the same of X3. -/
def keygen (a : V) (rcon : UInt8) : V :=
  let x1 := subWord (a.dword 1); let x3 := subWord (a.dword 3)
  V.ofDwords fun i => if i = 0 then x1 else if i = 1 then rotWord x1 ^^^ rcon.toUInt32 else if i = 2 then x3 else rotWord x3 ^^^ rcon.toUInt32

/-- The carry-less product of two 64-bit values. -/
def clmul64 (a b : UInt64) : V :=
  (List.range 64).foldl (fun acc i => if (b >>> UInt64.ofNat i) &&& 1 = 1 then acc ^^^ (BitVec.ofNat 128 a.toNat <<< i) else acc) 0

/-- PCLMULQDQ: bit 0 of the immediate picks the first operand's quadword, bit 4 the second's. -/
def pclmul (a b : V) (imm : UInt8) : V := clmul64 (a.qword (imm.toNat % 2)) (b.qword (imm.toNat / 16 % 2))

/-- The four instructions whose results the claims about keys do not depend on.  Any functions at all. -/
structure Ops where
  aesenc : V → V → V
  aesenclast : V → V → V
  keygen : V → UInt8 → V
  pclmul : V → V → UInt8 → V

/-- What the CPU does. -/
def Ops.intel : Ops := ⟨Keyproof.aesenc, Keyproof.aesenclast, Keyproof.keygen, Keyproof.pclmul⟩

end Keyproof
