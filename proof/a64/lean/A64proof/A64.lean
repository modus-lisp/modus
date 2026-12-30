import Mvmproof.Spec

/-!
# An AArch64 model for the translator's templates

The decoder and one-step semantics for the 64-bit A64 instruction forms that
`mvm/translate-aarch64.lisp` emits for the heap-free MVM opcodes.  It is written from the Arm
ARM (DDI 0487, "A64 base instructions": the encodings and their pseudocode), not from modus's
encoder.

Every instruction is one 32-bit word.  `decode` reads a word's fields as `Nat` divisions and
remainders, so an encoder that writes fields as sums of disjoint multiples can be shown to
decode back by `omega`.  The machine is deterministic for these forms, so `exec` and `mstep`
are functions.

Registers by number: x0-x30 are `reg 0`-`reg 30`.  Field value 31 is SP or XZR, depending
on the operand: `rz` reads it as zero (XZR), `rs` reads it as SP.  Memory is bytes at 64-bit
addresses (as `Nat`), the same as mvmproof's x64 model, whose `read64`/`write64` are reused.
The code is not in `mem`: it is a word list `code` fetched at address `base`.

Decoded: ADD/SUB/ADDS/SUBS (shifted register with LSL #0, and 12-bit immediate, optionally
shifted 12); AND/ORR/EOR/ANDS (shifted register with LSL #0, and the bitmask immediate);
UBFM/SBFM in their LSL/LSR/ASR forms, and UBFIZ; ADD with LSL #k or ASR #k; CSEL, CSINC; LDUR and STUR of 1, 2, 4 or 8 bytes; MOVZ/MOVN/MOVK; LDR/STR (64-bit, unsigned scaled
offset); LDP; STP pre-indexed and LDP post-indexed; 32-bit LDR and STRB
(unsigned offset); B; B.cond; CBZ; BL; RET; LDRB; STP; ADR; LSLV, ASRV; BR; BLR; NOP; MRS of TPIDR_EL0; DMB ISH; MADD, MSUB, SMULH, SDIV; SUBS with ASR #k; STR pre-indexed and LDR post-indexed, of one register, on SP; LDR and STR of 1, 2, 4 or 8 bytes, pre- and post-indexed, on another register; STP post-indexed.  Any other word does not decode, so it has no step.

LDAR is a load.  LDAXR and STLXR are a load and a store that succeeds.  On a CPU the store may fail with nothing written (an interrupt, another
CPU's store), and the program goes round again.

Not modelled: the 32-bit (`sf = 0`) forms, other shifts in register operands,
alignment checks (SP alignment, unaligned access), faults, PSTATE beyond NZCV.
-/

namespace A64proof
open Mvmproof

/-! ## Machine state -/

structure A where
  pc : UInt64
  reg : Nat → UInt64
  sp : UInt64
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  mem : Nat → UInt8
  /-- TPIDR_EL0, the thread's register; no instruction here writes it -/
  tp : UInt64
  /-- V0-V31, each two halves; no instruction here touches one (`Fp.lean`) -/
  q : Nat → XV := fun _ => ⟨0, 0⟩

/-- Register field `r` as a source where 31 is XZR. -/
def A.rz (m : A) (r : Nat) : UInt64 := if r = 31 then 0 else m.reg r
/-- Register field `r` as a source where 31 is SP. -/
def A.rs (m : A) (r : Nat) : UInt64 := if r = 31 then m.sp else m.reg r
/-- Write `w` to field `r`, where 31 is XZR (the write is discarded). -/
def A.wz (m : A) (r : Nat) (w : UInt64) : A := if r = 31 then m else { m with reg := upd m.reg r w }
/-- Write `w` to field `r`, where 31 is SP. -/
def A.ws (m : A) (r : Nat) (w : UInt64) : A :=
  if r = 31 then { m with sp := w } else { m with reg := upd m.reg r w }

/-! ## Instructions -/

inductive LOp where
  | and | orr | eor | ands
  deriving DecidableEq, Repr

/-- The second operand of an add/sub or logical instruction. -/
inductive Op2 where
  /-- a register, XZR for 31, LSL #0 -/
  | reg (m : Nat)
  /-- an immediate (already widened: imm12, maybe shifted by 12, or a bitmask) -/
  | imm (w : UInt64)
  deriving DecidableEq, Repr

inductive I where
  /-- ADD/SUB/ADDS/SUBS.  `sub`: subtract; `s`: set flags. -/
  | addsub (sub s : Bool) (d n : Nat) (o : Op2)
  /-- AND/ORR/EOR/ANDS -/
  | logic (op : LOp) (d n : Nat) (o : Op2)
  /-- LSL/LSR/ASR by an immediate (UBFM/SBFM aliases) -/
  | lsl (d n k : Nat)
  | lsr (d n k : Nat)
  | asr (d n k : Nat)
  /-- UBFIZ: the low `w` bits of Xn at bit `lsb`, zeros elsewhere (a UBFM alias) -/
  | ubfiz (d n lsb w : Nat)
  /-- ADD Xd, Xn, Xm, LSL #k (k > 0) -/
  | addlsl (d n m k : Nat)
  /-- ADD Xd, Xn, Xm, ASR #k -/
  | addasr (d n m k : Nat)
  /-- MADD/MSUB Xd, Xn, Xm, Xa: Xa ± Xn * Xm (MUL: Xa is XZR) -/
  | madd (sub : Bool) (d n m a : Nat)
  /-- SMULH: the high word of the signed product -/
  | smulh (d n m : Nat)
  /-- SDIV: towards zero; 0 for a zero divisor -/
  | sdiv (d n m : Nat)
  /-- SUBS Xd, Xn, Xm, ASR #k -/
  | subsasr (d n m k : Nat)
  /-- STR Xt, [SP, #off]!; LDR Xt, [SP], #off -/
  | strPre (t : Nat) (off : Int)
  | ldrPost (t : Nat) (off : Int)
  /-- CSEL Xd, Xn, Xm, cond -/
  | csel (d n m cond : Nat)
  /-- CSINC Xd, Xn, Xm, cond -/
  | csinc (d n m cond : Nat)
  /-- LDUR (unscaled): `2 ^ sz` bytes at [Xn|SP, #off], zero-extended into Xt -/
  | ldur (sz t n : Nat) (off : Int)
  /-- STUR (unscaled): the low `2 ^ sz` bytes of Xt at [Xn|SP, #off] -/
  | stur (sz t n : Nat) (off : Int)
  /-- MOVZ/MOVN/MOVK: `imm16` at half-word `hw` -/
  | movz (d imm hw : Nat)
  | movn (d imm hw : Nat)
  | movk (d imm hw : Nat)
  /-- LDR/STR Xt, [Xn|SP, #off] (`off` in bytes) -/
  | ldr (t n off : Nat)
  | str (t n off : Nat)
  /-- B / B.cond: `off` in words from this instruction -/
  | b (off : Int)
  | bcond (cond : Nat) (off : Int)
  /-- CBZ Xt -/
  | cbz (t : Nat) (off : Int)
  | cbnz (t : Nat) (off : Int)
  /-- CBZ Wt -/
  | cbzw (t : Nat) (off : Int)
  | cbnzw (t : Nat) (off : Int)
  /-- LDAXR Xt, [Xn] and STLXR Ws, Xt, [Xn]: a load and a store that, with one thread, succeeds (Ws gets 0) -/
  | ldaxr (t n : Nat)
  | stlxr (s t n : Nat)
  /-- BL: X30 gets the address of the next instruction -/
  | bl (off : Int)
  | ret (n : Nat)
  /-- LDP Xt, Xt2, [Xn|SP, #off] -/
  | ldp (t t2 n : Nat) (off : Int)
  /-- LDR Wt, [Xn|SP, #off]: 4 bytes, zero-extended -/
  | ldrw (t n off : Nat)
  /-- STRB Wt, [Xn|SP, #off] -/
  | strb (t n off : Nat)
  /-- LDRB Wt, [Xn|SP, #off], zero-extended -/
  | ldrb (t n off : Nat)
  /-- STP Xt, Xt2, [Xn|SP, #off] -/
  | stp (t t2 n : Nat) (off : Int)
  /-- STP Xt, Xt2, [Xn|SP, #off]! and LDP Xt, Xt2, [Xn|SP], #off -/
  | stpPre (t t2 n : Nat) (off : Int)
  | ldpPost (t t2 n : Nat) (off : Int)
  /-- ADR Xd: the address of this instruction plus `off` bytes -/
  | adr (d : Nat) (off : Int)
  /-- ADRP Xd: the page of this instruction (4096 bytes), `off` pages on -/
  | adrp (d : Nat) (off : Int)
  /-- LSLV: Xn << (Xm mod 64) -/
  | lslv (d n m : Nat)
  /-- ASRV: Xn >> (Xm mod 64), signed -/
  | asrv (d n m : Nat)
  /-- BR Xn (but not `br x17`, which only a context switch has: `Kernel.lean`); BLR Xn -/
  | brr (n : Nat)
  | blr (n : Nat)
  | nop
  /-- MRS Xt, TPIDR_EL0 -/
  | mrsTp (t : Nat)
  /-- DMB ISH: one thread sees nothing -/
  | dmb
  /-- LDR and STR of `2 ^ sz` bytes, pre- or post-indexed, on a register that is not SP -/
  | ldx (sz t n : Nat) (pre : Bool) (off : Int)
  | stx (sz t n : Nat) (pre : Bool) (off : Int)
  /-- STP post-indexed -/
  | stpPost (t t2 n : Nat) (off : Int)
  /-- LDR Xt from the address of this instruction plus `off` words -/
  | ldrLit (t : Nat) (off : Int)
  /-- STR Wt, [Xn|SP, #off]: the low 4 bytes -/
  | strw (t n off : Nat)
  deriving DecidableEq, Repr

/-! ## Bit fields and immediates -/

/-- Bits `[lo, lo+len)` of `w`. -/
def fld (w lo len : Nat) : Nat := w / 2 ^ lo % 2 ^ len

/-- A two's-complement field of `len` bits. -/
def sext (x len : Nat) : Int := if x < 2 ^ (len - 1) then x else (x : Int) - 2 ^ len

/-- The highest set bit of `x` (`x < 128`), or none. -/
def hsb (x : Nat) : Option Nat :=
  (List.range 7).reverse.find? fun i => x / 2 ^ i % 2 = 1

/-- `Replicate(ROR(Ones(s+1), r, e), 64/e)`, the bitmask immediate's value. -/
def bitmask (e s r : Nat) : Nat :=
  let elem := 2 ^ (s + 1) - 1
  let rot := (elem / 2 ^ r + elem * 2 ^ (e - r)) % 2 ^ e
  (List.range (64 / e)).foldl (fun acc i => acc + rot * 2 ^ (e * i)) 0

/-- `DecodeBitMasks(N, imms, immr, TRUE)` for 64-bit operations: the bitmask, or none
for the reserved encodings. -/
def decodeBitMasks (nb imms immr : Nat) : Option UInt64 := do
  let len ← hsb (nb * 64 + (63 - imms))
  guard (1 ≤ len)
  let levels := 2 ^ len - 1
  let s := imms % 2 ^ len
  let r := immr % 2 ^ len
  guard (s ≠ levels)
  some (UInt64.ofNat (bitmask (2 ^ len) s r))

/-! ## The decoder -/

def lopOf : Nat → LOp
  | 0 => .and | 1 => .orr | 2 => .eor | _ => .ands

/-- Decode one word (`sf = 1` forms only). -/
def decode (w : Nat) : Option I :=
  let d := fld w 0 5
  let n := fld w 5 5
  let top8 := fld w 24 8
  -- ADD/SUB (shifted register): sf op S 01011 shift 0 Rm imm6 Rn Rd, shift = 0, imm6 = 0
  if fld w 24 5 = 0b01011 ∧ fld w 31 1 = 1 ∧ fld w 21 3 = 0 ∧ fld w 10 6 = 0 then
    some (.addsub (fld w 30 1 = 1) (fld w 29 1 = 1) d n (.reg (fld w 16 5)))
  -- ADD/SUB (immediate): sf op S 100010 sh imm12 Rn Rd
  else if fld w 23 6 = 0b100010 ∧ fld w 31 1 = 1 then
    let imm := fld w 10 12 * (if fld w 22 1 = 1 then 4096 else 1)
    some (.addsub (fld w 30 1 = 1) (fld w 29 1 = 1) d n (.imm (UInt64.ofNat imm)))
  -- logical (shifted register): sf opc 01010 shift N Rm imm6 Rn Rd, shift = 0, N = 0, imm6 = 0
  else if fld w 24 5 = 0b01010 ∧ fld w 31 1 = 1 ∧ fld w 21 3 = 0 ∧ fld w 10 6 = 0 then
    some (.logic (lopOf (fld w 29 2)) d n (.reg (fld w 16 5)))
  -- logical (immediate): sf opc 100100 N immr imms Rn Rd
  else if fld w 23 6 = 0b100100 ∧ fld w 31 1 = 1 then
    (decodeBitMasks (fld w 22 1) (fld w 10 6) (fld w 16 6)).map fun imm =>
      .logic (lopOf (fld w 29 2)) d n (.imm imm)
  -- bitfield: sf opc 100110 N immr imms Rn Rd, N = 1
  else if fld w 23 9 = 0b110100110 then   -- UBFM (sf=1 opc=10), N = 1
    let immr := fld w 16 6
    let imms := fld w 10 6
    if fld w 22 1 = 1 ∧ imms = 63 then some (.lsr d n immr)
    else if fld w 22 1 = 1 ∧ imms + 1 = immr then some (.lsl d n (63 - imms))
    else if fld w 22 1 = 1 ∧ imms < immr then some (.ubfiz d n (64 - immr) (imms + 1))
    else none
  else if fld w 23 9 = 0b100100110 then   -- SBFM (sf=1 opc=00), N = 1
    if fld w 22 1 = 1 ∧ fld w 10 6 = 63 then some (.asr d n (fld w 16 6)) else none
  -- move wide: sf opc 100101 hw imm16 Rd
  else if fld w 23 9 = 0b100100101 then some (.movn d (fld w 5 16) (fld w 21 2))
  else if fld w 23 9 = 0b110100101 then some (.movz d (fld w 5 16) (fld w 21 2))
  else if fld w 23 9 = 0b111100101 then some (.movk d (fld w 5 16) (fld w 21 2))
  -- LDR/STR (immediate, unsigned offset), 64-bit: 11 111 0 01 opc imm12 Rn Rt
  else if fld w 22 10 = 0b1111100101 then some (.ldr d n (fld w 10 12 * 8))
  else if fld w 22 10 = 0b1111100100 then some (.str d n (fld w 10 12 * 8))
  -- B: 000101 imm26
  else if fld w 26 6 = 0b000101 then some (.b (sext (fld w 0 26) 26))
  -- B.cond: 01010100 imm19 0 cond
  else if top8 = 0b01010100 ∧ fld w 4 1 = 0 then some (.bcond (fld w 0 4) (sext (fld w 5 19) 19))
  -- ADD (shifted register), LSL #imm6, not 0 (that is the first case)
  else if fld w 21 11 = 0b10001011000 then some (.addlsl d n (fld w 16 5) (fld w 10 6))
  -- CSEL: 1 00 11010100 Rm cond 00 Rn Rd
  else if fld w 21 11 = 0b10011010100 ∧ fld w 10 2 = 0 then some (.csel d n (fld w 16 5) (fld w 12 4))
  -- LDUR: size 111000 01 0 imm9 00 Rn Rt
  else if fld w 21 9 = 0b111000010 ∧ fld w 10 2 = 0 then some (.ldur (fld w 30 2) d n (sext (fld w 12 9) 9))
  -- STUR: size 111000 00 0 imm9 00 Rn Rt
  else if fld w 21 9 = 0b111000000 ∧ fld w 10 2 = 0 then some (.stur (fld w 30 2) d n (sext (fld w 12 9) 9))
  -- CBZ (64-bit): 10110100 imm19 Rt
  else if top8 = 0b10110100 then some (.cbz d (sext (fld w 5 19) 19))
  -- CBNZ (64-bit): 10110101 imm19 Rt
  else if top8 = 0b10110101 then some (.cbnz d (sext (fld w 5 19) 19))
  -- CBZ of a 32-bit register
  else if top8 = 0b00110100 then some (.cbzw d (sext (fld w 5 19) 19))
  else if top8 = 0b00110101 then some (.cbnzw d (sext (fld w 5 19) 19))
  -- BL: 100101 imm26
  else if fld w 26 6 = 0b100101 then some (.bl (sext (fld w 0 26) 26))
  -- RET: 1101011001011111000000 Rn 00000
  else if fld w 10 22 = 0b1101011001011111000000 ∧ d = 0 then some (.ret n)
  -- LDP (signed offset), 64-bit: 1010100101 imm7 Rt2 Rn Rt
  else if fld w 22 10 = 0b1010100101 then some (.ldp d (fld w 10 5) n (sext (fld w 15 7) 7 * 8))
  -- LDR (immediate, unsigned offset), 32-bit; STRB
  else if fld w 22 10 = 0b1011100101 then some (.ldrw d n (fld w 10 12 * 4))
  else if fld w 22 10 = 0b0011100100 then some (.strb d n (fld w 10 12))
  else if fld w 22 10 = 0b0011100101 then some (.ldrb d n (fld w 10 12))
  -- STP (signed offset), 64-bit: 1010100100 imm7 Rt2 Rn Rt
  else if fld w 22 10 = 0b1010100100 then some (.stp d (fld w 10 5) n (sext (fld w 15 7) 7 * 8))
  -- ADR: 0 immlo 10000 immhi Rd
  else if fld w 31 1 = 0 ∧ fld w 24 5 = 0b10000 then some (.adr d (sext (fld w 5 19 * 4 + fld w 29 2) 21))
  -- ADRP: 1 immlo 10000 immhi Rd
  else if fld w 31 1 = 1 ∧ fld w 24 5 = 0b10000 then some (.adrp d (sext (fld w 5 19 * 4 + fld w 29 2) 21))
  -- LSLV: 10011010110 Rm 001000 Rn Rd
  else if fld w 21 11 = 0b10011010110 ∧ fld w 10 6 = 0b001000 then some (.lslv d n (fld w 16 5))
  else if fld w 21 11 = 0b10011010110 ∧ fld w 10 6 = 0b001010 then some (.asrv d n (fld w 16 5))
  -- BR, BLR
  else if fld w 10 22 = 0b1101011000011111000000 ∧ d = 0 ∧ n ≠ 17 then some (.brr n)
  else if fld w 10 22 = 0b1101011000111111000000 ∧ d = 0 then some (.blr n)
  -- STP (pre-index): 1010100110 imm7 Rt2 Rn Rt; LDP (post-index): 1010100011 imm7 Rt2 Rn Rt
  else if fld w 22 10 = 0b1010100110 then some (.stpPre d (fld w 10 5) n (sext (fld w 15 7) 7 * 8))
  else if fld w 22 10 = 0b1010100011 then some (.ldpPost d (fld w 10 5) n (sext (fld w 15 7) 7 * 8))
  else if w = 0xD503201F then some .nop
  -- ADD (shifted register), ASR #imm6
  else if fld w 21 11 = 0b10001011100 then some (.addasr d n (fld w 16 5) (fld w 10 6))
  -- MRS: 1101010100111 011 1101 0000 010 Rt
  else if fld w 5 27 = 0b110101010011101111010000010 then some (.mrsTp d)
  else if w = 0xD5033BBF then some .dmb
  -- LDAXR: 11001000010 11111 1 11111 Rn Rt; STLXR: 11001000000 Rs 1 11111 Rn Rt
  else if fld w 10 22 = 0b1100100001011111111111 then some (.ldaxr d n)
  else if fld w 21 11 = 0b11001000000 ∧ fld w 10 6 = 0b111111 then some (.stlxr (fld w 16 5) d n)
  -- MADD, MSUB: 10011011000 Rm o0 Ra Rn Rd; SMULH: 10011011010 Rm 011111 Rn Rd
  else if fld w 21 11 = 0b10011011000 then some (.madd (fld w 15 1 = 1) d n (fld w 16 5) (fld w 10 5))
  else if fld w 21 11 = 0b10011011010 ∧ fld w 10 6 = 0b011111 then some (.smulh d n (fld w 16 5))
  -- SDIV: 10011010110 Rm 000011 Rn Rd
  else if fld w 21 11 = 0b10011010110 ∧ fld w 10 6 = 0b000011 then some (.sdiv d n (fld w 16 5))
  -- SUBS (shifted register), ASR #imm6
  else if fld w 21 11 = 0b11101011100 then some (.subsasr d n (fld w 16 5) (fld w 10 6))
  -- STR (pre-index), LDR (post-index): 11111000000 imm9 11 Rn Rt; 11111000010 imm9 01 Rn Rt
  else if fld w 21 11 = 0b11111000000 ∧ fld w 10 2 = 3 ∧ n = 31 then some (.strPre d (sext (fld w 12 9) 9))
  else if fld w 21 11 = 0b11111000010 ∧ fld w 10 2 = 1 ∧ n = 31 then some (.ldrPost d (sext (fld w 12 9) 9))
  -- CSINC: 1 00 11010100 Rm cond 01 Rn Rd
  else if fld w 21 11 = 0b10011010100 ∧ fld w 10 2 = 1 then some (.csinc d n (fld w 16 5) (fld w 12 4))
  -- LDR, STR (pre- and post-index): size 111000 opc 0 imm9 pre 1 Rn Rt
  else if fld w 21 9 = 0b111000010 ∧ fld w 10 1 = 1 ∧ n ≠ 31 ∧ n ≠ d then some (.ldx (fld w 30 2) d n (fld w 11 1 = 1) (sext (fld w 12 9) 9))
  else if fld w 21 9 = 0b111000000 ∧ fld w 10 1 = 1 ∧ n ≠ 31 ∧ n ≠ d then some (.stx (fld w 30 2) d n (fld w 11 1 = 1) (sext (fld w 12 9) 9))
  -- STP (post-index): 1010100010 imm7 Rt2 Rn Rt
  else if fld w 22 10 = 0b1010100010 ∧ n ≠ d ∧ n ≠ fld w 10 5 then some (.stpPost d (fld w 10 5) n (sext (fld w 15 7) 7 * 8))
  -- DSB SY, DSB ISH, ISB; DC CVAU Xt, IC IVAU Xt: nothing this machine has, like `dmb`
  else if w = 0xD5033F9F ∨ w = 0xD5033B9F ∨ w = 0xD5033FDF ∨ fld w 5 27 = 0x6A85BD9 ∨ fld w 5 27 = 0x6A85BA9 then some .dmb
  -- LDR (literal), 64-bit: 01011000 imm19 Rt; STR (unsigned offset), 32-bit: 1011100100 imm12 Rn Rt
  else if top8 = 0b01011000 then some (.ldrLit d (sext (fld w 5 19) 19))
  else if fld w 22 10 = 0b1011100100 then some (.strw d n (fld w 10 12 * 4))
  -- LDAR: 11001000110 11111 1 11111 Rn Rt: a load; that it orders other CPUs' accesses is nothing this machine has
  else if fld w 10 22 = 0b1100100011011111111111 then some (.ldr d n 0)
  else none

/-- The instructions that may set the PC. -/
def I.isBr : I → Bool
  | .b _ | .bcond .. | .cbz .. | .cbnz .. | .cbzw .. | .cbnzw .. | .bl _ | .ret _ | .brr _ | .blr _ => true
  | _ => false

/-! ## Semantics -/

/-- `AddWithCarry(x, y, carry)`: the result and N, Z, C, V. -/
def addWithCarry (x y : UInt64) (carry : Bool) : UInt64 × (Bool × Bool × Bool × Bool) :=
  let ci := if carry then 1 else 0
  let r := x + y + UInt64.ofNat ci
  let us := x.toNat + y.toNat + ci
  let ss := ival x + ival y + ci
  (r, (sgn r, r == 0, decide (2 ^ 64 ≤ us), decide (ival r ≠ ss)))

def A.setNZCV (m : A) (f : Bool × Bool × Bool × Bool) : A :=
  { m with n := f.1, z := f.2.1, c := f.2.2.1, v := f.2.2.2 }

def Op2.val (m : A) : Op2 → UInt64
  | .reg r => m.rz r
  | .imm w => w

def LOp.val : LOp → UInt64 → UInt64 → UInt64
  | .and | .ands => (· &&& ·)
  | .orr => (· ||| ·)
  | .eor => (· ^^^ ·)

/-- `ConditionHolds(cond)`. -/
def A.cond (m : A) (c : Nat) : Bool :=
  let base := match c / 2 with
    | 0 => m.z
    | 1 => m.c
    | 2 => m.n
    | 3 => m.v
    | 4 => m.c && !m.z
    | 5 => m.n == m.v
    | 6 => m.n == m.v && !m.z
    | _ => true
  if c % 2 = 1 ∧ c ≠ 15 then !base else base

/-- One instruction at `m.pc`; the next instruction is at `m.pc + 4`. -/
def exec (i : I) (m : A) : A :=
  let m4 := { m with pc := m.pc + 4 }
  match i with
  | .addsub sub s d n o =>
    -- register forms read Rn as XZR; immediate forms read it as SP
    let x := match o with | .reg _ => m.rz n | .imm _ => m.rs n
    let y := o.val m
    let (r, f) := if sub then addWithCarry x (~~~ y) true else addWithCarry x y false
    let m1 := if s then m4.setNZCV f else m4
    -- Rd: XZR when setting flags or for register forms, SP for non-flag immediate forms
    match o, s with
    | .imm _, false => m1.ws d r
    | _, _ => m1.wz d r
  | .logic op d n o =>
    let r := op.val (m.rz n) (o.val m)
    match op, o with
    | .ands, _ => (m4.setNZCV (sgn r, r == 0, false, false)).wz d r
    | _, .imm _ => m4.ws d r
    | _, .reg _ => m4.wz d r
  | .lsl d n k => m4.wz d (m.rz n <<< k.toUInt64)
  | .lsr d n k => m4.wz d (m.rz n >>> k.toUInt64)
  | .asr d n k => m4.wz d (sarW (m.rz n) k)
  | .ubfiz d n lsb w => m4.wz d (UInt64.ofNat ((m.rz n).toNat % 2 ^ w * 2 ^ lsb))
  | .addlsl d n r k => m4.wz d (m.rz n + (m.rz r <<< k.toUInt64))
  | .addasr d n r k => m4.wz d (m.rz n + sarW (m.rz r) k)
  | .madd s d n r a => m4.wz d (if s then m.rz a - m.rz n * m.rz r else m.rz a + m.rz n * m.rz r)
  | .smulh d n r => m4.wz d (wOfInt (ival (m.rz n) * ival (m.rz r) / 2 ^ 64))
  | .sdiv d n r => m4.wz d (if m.rz r = 0 then 0 else wOfInt ((ival (m.rz n)).tdiv (ival (m.rz r))))
  | .subsasr d n r k =>
    let (x, f) := addWithCarry (m.rz n) (~~~ sarW (m.rz r) k) true
    (m4.setNZCV f).wz d x
  | .strPre t off =>
    let a := m.sp + UInt64.ofInt off
    { m4 with mem := write64 m.mem a (m.rz t), sp := a }
  | .ldrPost t off => { m4.wz t (read64 m.mem m.sp) with sp := m.sp + UInt64.ofInt off }
  | .csel d n r c => m4.wz d (if m.cond c then m.rz n else m.rz r)
  | .csinc d n r c => m4.wz d (if m.cond c then m.rz n else m.rz r + 1)
  | .ldur sz t n off => m4.wz t (readZ m.mem (m.rs n + UInt64.ofInt off) (2 ^ sz))
  | .stur sz t n off => { m4 with mem := writeN m.mem (m.rs n + UInt64.ofInt off) (m.rz t) (2 ^ sz) }
  | .movz d imm hw => m4.wz d (UInt64.ofNat (imm * 2 ^ (16 * hw)))
  -- NOT(imm16 << 16*hw), as 2^64 - 1 minus it
  | .movn d imm hw => m4.wz d (UInt64.ofNat (2 ^ 64 - 1 - imm * 2 ^ (16 * hw)))
  -- halfword `hw` of Xd replaced by imm16, the rest kept
  | .movk d imm hw =>
    let x := (m.rz d).toNat
    m4.wz d (UInt64.ofNat (x - x / 2 ^ (16 * hw) % 65536 * 2 ^ (16 * hw) + imm * 2 ^ (16 * hw)))
  | .ldr t n off => m4.wz t (read64 m.mem (m.rs n + UInt64.ofNat off))
  | .str t n off => { m4 with mem := write64 m.mem (m.rs n + UInt64.ofNat off) (m.rz t) }
  | .b off => { m with pc := m.pc + UInt64.ofInt (4 * off) }
  | .bcond c off => if m.cond c then { m with pc := m.pc + UInt64.ofInt (4 * off) } else m4
  | .cbz t off => if m.rz t = 0 then { m with pc := m.pc + UInt64.ofInt (4 * off) } else m4
  | .cbnz t off => if m.rz t = 0 then m4 else { m with pc := m.pc + UInt64.ofInt (4 * off) }
  | .cbzw t off => if (m.rz t).toNat % 2 ^ 32 = 0 then { m with pc := m.pc + UInt64.ofInt (4 * off) } else m4
  | .cbnzw t off => if (m.rz t).toNat % 2 ^ 32 = 0 then m4 else { m with pc := m.pc + UInt64.ofInt (4 * off) }
  | .ldaxr t n => m4.wz t (read64 m.mem (m.rs n))
  | .stlxr s t n => { m4 with mem := write64 m.mem (m.rs n) (m.rz t) }.wz s 0
  | .bl off => { m with pc := m.pc + UInt64.ofInt (4 * off), reg := upd m.reg 30 (m.pc + 4) }
  | .ret n => { m with pc := m.rz n }
  | .ldp t t2 n off =>
    let a := m.rs n + UInt64.ofInt off
    (m4.wz t (read64 m.mem a)).wz t2 (read64 m.mem (a + 8))
  | .ldrw t n off => m4.wz t (readZ m.mem (m.rs n + UInt64.ofNat off) 4)
  | .strb t n off => { m4 with mem := writeN m.mem (m.rs n + UInt64.ofNat off) (m.rz t) 1 }
  | .ldrb t n off => m4.wz t (readZ m.mem (m.rs n + UInt64.ofNat off) 1)
  | .stp t t2 n off =>
    let a := m.rs n + UInt64.ofInt off
    { m4 with mem := write64 (write64 m.mem a (m.rz t)) (a + 8) (m.rz t2) }
  | .stpPre t t2 n off =>
    let a := m.rs n + UInt64.ofInt off
    { m4 with mem := write64 (write64 m.mem a (m.rz t)) (a + 8) (m.rz t2) }.ws n a
  | .ldpPost t t2 n off =>
    let a := m.rs n
    ((m4.wz t (read64 m.mem a)).wz t2 (read64 m.mem (a + 8))).ws n (a + UInt64.ofInt off)
  | .adr d off => m4.wz d (m.pc + UInt64.ofInt off)
  | .adrp d off => m4.wz d (m.pc - m.pc % 4096 + UInt64.ofInt (4096 * off))
  | .lslv d n r => m4.wz d (m.rz n <<< (m.rz r &&& 63))
  | .asrv d n r => m4.wz d (sarW (m.rz n) (m.rz r &&& 63).toNat)
  | .brr n => { m with pc := m.rz n }
  | .blr n => { m with pc := m.rz n, reg := upd m.reg 30 (m.pc + 4) }
  | .nop => m4
  | .mrsTp t => m4.wz t m.tp
  | .dmb => m4
  | .ldx sz t n pre off =>
    let b := m.rs n + UInt64.ofInt off
    (m4.wz t (readZ m.mem (if pre then b else m.rs n) (2 ^ sz))).ws n b
  | .stx sz t n pre off =>
    let b := m.rs n + UInt64.ofInt off
    { m4 with mem := writeN m.mem (if pre then b else m.rs n) (m.rz t) (2 ^ sz) }.ws n b
  | .stpPost t t2 n off =>
    let a := m.rs n
    { m4 with mem := write64 (write64 m.mem a (m.rz t)) (a + 8) (m.rz t2) }.ws n (a + UInt64.ofInt off)
  | .ldrLit t off => m4.wz t (read64 m.mem (m.pc + UInt64.ofInt (4 * off)))
  | .strw t n off => { m4 with mem := writeN m.mem (m.rs n + UInt64.ofNat off) (m.rz t) 4 }

/-- The word at `pc`, if `pc` is in the code. -/
def fetch (code : List UInt32) (base pc : Nat) : Option UInt32 :=
  if base ≤ pc ∧ (pc - base) % 4 = 0 then code[(pc - base) / 4]? else none

/-- `br x17` is not one of `decode`'s: at the end of a context switch it leaves for code that is not followed (`Kernel.lean`).  Right after `ldr x17, #8` it is the
jump of a call pad that was patched, and is a jump like any other. -/
def wBr17 : UInt32 := 0xD61F0220
def wLit17 : UInt32 := 0x58000051

def mstep (code : List UInt32) (base : Nat) (m : A) : Option A :=
  match fetch code base m.pc.toNat with
  | none => none
  | some w => match decode w.toNat with
    | some i => some (exec i m)
    | none => if w = wBr17 ∧ fetch code base (m.pc.toNat - 4) = some wLit17 then some { m with pc := m.reg 17 } else none

/-- `k` steps. -/
def run (code : List UInt32) (base : Nat) : Nat → A → Option A
  | 0, m => some m
  | k + 1, m => (mstep code base m).bind (run code base k)

end A64proof
