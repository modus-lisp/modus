import Mvmproof.Frame
import Mvmproof.Proofs.Bitmap

/-!
# Doubles in the FP registers

The compiler's unboxed float code: twelve FP vregs, in xmm2-xmm13, no box made.  A value in one
is the 64 bits of a double (`Ieee.lean` has the arithmetic); an activation knows it (`Act.fp`)
until a call, a handler trap or a system call.

A boxed double has its 64 bits as four 16-bit chunks, high first, each a tagged fixnum in a slot
of its own (`fbits`).  The boxed operations read their operands' boxes and make a new one at the
allocation pointer (`boxMem`); with the collector on it gets its start bit.
-/
namespace Mvmproof

inductive FpOp where
  /-- `fp-mov Fd Fs`: the whole register, known or not -/
  | mov (d s : Nat)
  /-- `fpd-li Fd hi lo` -/
  | li (d : Nat) (w : UInt64)
  /-- `fpd-itof Fd Vs`: a fixnum's integer as a double -/
  | itof (d v : Nat)
  /-- `fpd-add Fd Fa Fb` (`-sub`, `-mul`, `-div`) -/
  | ar (o : FAr) (d a b : Nat)
  /-- `fpd-lt Vd Fa Fb` (`fpd-le`): the fixnum 1 or 0 -/
  | cmp (le : Bool) (v a b : Nat)
  /-- `fpd-unbox Fd Vs`: the double in the box `Vs` -/
  | unbox (d v : Nat)
  /-- `fpd-box Vd Fs`: a new box -/
  | box (d f : Nat)
  /-- `fadd Vd Va Vb` (`fsub`, `fmul`, `fdiv`): boxes in, a new box out -/
  | arB (o : FAr) (d a b : Nat)
  /-- `itof Vd Vs`: a fixnum's integer in a new box -/
  | itofB (d v : Nat)
  /-- `ftoi Vd Vs`: the box's double, cut to an integer, as a fixnum -/
  | ftoi (d v : Nat)
  /-- `fp-toi Vd Fs 5`: the same from an FP register -/
  | toi (d f : Nat)
  /-- `fp-op1 Fd Fs 1` -/
  | abs (d s : Nat)
  /-- `fpd-scale Fd Vk`: `Fd *= 2^k` -/
  | scale (d v : Nat)
  deriving Inhabited, DecidableEq, Repr

/-- The 16-bit chunk in the slot at `a`. -/
def chunk (M : Nat → UInt8) (a : UInt64) : UInt64 := sarW (read64 M a) 1 &&& 0xFFFF

/-- The double in the box with tagged address `p`. -/
def fbits (M : Nat → UInt8) (p : UInt64) : UInt64 :=
  chunk M (p + 7) <<< 48 ||| chunk M (p + 15) <<< 32 ||| chunk M (p + 23) <<< 16 ||| chunk M (p + 31)

/-- The tagged 16 bits of `w` from bit `k`. -/
def part (w k : UInt64) : UInt64 := (w >>> k &&& 0xFFFF) <<< 1

/-- `w` in a new box at `a`: the header (four slots, subtag #x60) and the chunks.  The word at
`a + 8` is padding and keeps what it held. -/
def boxMem (M : Nat → UInt8) (a w : UInt64) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 (write64 M a 0x460) (a + 16) (part w 48)) (a + 24) (part w 32)) (a + 32) (part w 16))
    (a + 40) (part w 0)

/-- `Vd` := a new box holding `w`; the allocation pointer moves past it. -/
def Act.box (A : Act) (d : Nat) (w : UInt64) : Act :=
  { A with s := { A.s.alloc d (A.s.reg 17 + 9) 48 with mem := boxMem A.s.mem (A.s.reg 17) w } }

/-- The double `2^k`, `k` a fixnum word from -1022 to 1023; past those, the word the same bits make. -/
def pow2 (k : UInt64) : UInt64 := (sarW k 1 + 1023) <<< 52

/-- An integer as a fixnum word (its top bit lost). -/
def fix (i : UInt64) : UInt64 := i <<< 1

/-- It makes a box. -/
def FpOp.boxes : FpOp → Bool
  | .box .. | .arB .. | .itofB .. => true
  | _ => false

def FpOp.ok : FpOp → Prop
  | .mov d s => d < 12 ∧ s < 12
  | .li d _ => d < 12
  | .itof d v | .unbox d v => d < 12 ∧ okReg v
  | .ar _ d a b => d < 12 ∧ a < 12 ∧ b < 12
  | .cmp _ v a b => okReg v ∧ a < 12 ∧ b < 12
  | .box d f => (okReg d ∧ d ≠ 17) ∧ f < 12
  | .arB _ d a b => (okReg d ∧ d ≠ 17) ∧ okReg a ∧ okReg b
  | .itofB d v => (okReg d ∧ d ≠ 17) ∧ okReg v
  | .ftoi d v => okReg d ∧ okReg v
  | .toi d f => okReg d ∧ f < 12
  | .abs d s => d < 12 ∧ s < 12
  | .scale d v => d < 12 ∧ okReg v

/-- The vregs it reads. -/
def FpOp.uses : FpOp → List Nat
  | .itof _ v | .unbox _ v | .ftoi _ v | .scale _ v => [v]
  | .box .. => [17]
  | .arB _ _ a b => [17, a, b]
  | .itofB _ v => [17, v]
  | _ => []

/-- The FP registers whose value it computes with. -/
def FpOp.usesX : FpOp → List Nat
  | .ar _ _ a b | .cmp _ _ a b => [a, b]
  | .box _ s | .toi _ s | .abs _ s | .scale s _ => [s]
  | _ => []

/-- The boxes it reads, in state `s`: 32 bytes each, from 7 past the tagged address. -/
def FpOp.reads (s : S) : FpOp → List UInt64
  | .unbox _ v | .ftoi _ v => [s.reg v]
  | .arB _ _ a b => [s.reg a, s.reg b]
  | _ => []

def setF (fp : Nat → Option UInt64) (d : Nat) (w : Option UInt64) : Nat → Option UInt64 :=
  fun f => if f = d then w else fp f

def fcmp (le : Bool) (x y : UInt64) : Bool := if le then Ieee.le x y else Ieee.lt x y

def stepFp (A : Act) : FpOp → Option Act
  | .mov d s => some { A with fp := setF A.fp d (A.fp s) }
  | .li d w => some { A with fp := setF A.fp d (some w) }
  | .itof d v => some { A with s := A.s.clobber, fp := setF A.fp d (some (Ieee.ofInt (untag (A.s.reg v)))) }
  | .ar o d a b => match A.fp a, A.fp b with
    | some x, some y => some { A with fp := setF A.fp d (some (o.val x y)) }
    | _, _ => none
  | .cmp le v a b => match A.fp a, A.fp b with
    | some x, some y => some { A with s := (A.s.set v (if fcmp le x y then 2 else 0)).clobber }
    | _, _ => none
  | .unbox d v => some { A with s := A.s.clobber, fp := setF A.fp d (some (fbits A.s.mem (A.s.reg v))) }
  | .box d f => (A.fp f).map (A.box d)
  | .arB o d a b => some (A.box d (o.val (fbits A.s.mem (A.s.reg a)) (fbits A.s.mem (A.s.reg b))))
  | .itofB d v => some (A.box d (Ieee.ofInt (untag (A.s.reg v))))
  | .ftoi d v => some { A with s := (A.s.set d (fix (Ieee.toInt (fbits A.s.mem (A.s.reg v))))).clobber }
  | .toi d f => (A.fp f).map fun x => { A with s := (A.s.set d (fix (Ieee.toInt x))).clobber }
  | .abs d s => (A.fp s).map fun x => { A with s := A.s.clobber, fp := setF A.fp d (some (Ieee.abs x)) }
  | .scale d v => (A.fp d).map fun x =>
      { A with s := A.s.clobber, fp := setF A.fp d (some (Ieee.mul x (pow2 (A.s.reg v)))) }

/-- The vregs unknown after it: all but the register-only ones go through RAX. -/
def kFp (o : FpOp) (K : Nat → Bool) : Nat → Bool :=
  match o with
  | .mov .. | .ar .. => K
  | .cmp _ d _ _ | .box d _ | .arB _ d _ _ | .itofB d _ | .ftoi d _ | .toi d _ => fun v => (K v || v == 16) && v != d
  | _ => fun v => K v || v == 16

/-! ## The templates -/

/-- `x64-sse-rr`: `[p] [REX] 0F op /r`, mod 11. -/
def eSse (p : List UInt8) (w : Bool) (op : UInt8) (r b : Nat) : List UInt8 :=
  let x := (if w then 8 else 0) + 4 * (r / 8) + b / 8
  p ++ (if x = 0 then [] else [UInt8.ofNat (0x40 + x)]) ++ [0x0F, op, modrm 3 r b]

/-- `x64-fpp` -/
def xp (f : Nat) : Nat := f + 2

def FAr.opc : FAr → UInt8
  | .add => 0x58 | .mul => 0x59 | .sub => 0x5C | .div => 0x5E

/-- `emit-float-load-bits` from RAX to RCX, by RDX: `mov rcx, [rax+7]`, `sar rcx, 1`,
`shl rcx, 48`; and for each other slot `mov rdx, [rax+15]`, `sar rdx, 1`, `shl rdx, 48`,
`shr rdx, 16`, `or rcx, rdx`. -/
def bitsT : List UInt8 :=
  [0x48, 0x8B, 0x48, 0x07, 0x48, 0xD1, 0xF9, 0x48, 0xC1, 0xE1, 0x30,
   0x48, 0x8B, 0x50, 0x0F, 0x48, 0xD1, 0xFA, 0x48, 0xC1, 0xE2, 0x30, 0x48, 0xC1, 0xEA, 0x10, 0x48, 0x09, 0xD1,
   0x48, 0x8B, 0x50, 0x17, 0x48, 0xD1, 0xFA, 0x48, 0xC1, 0xE2, 0x30, 0x48, 0xC1, 0xEA, 0x20, 0x48, 0x09, 0xD1,
   0x48, 0x8B, 0x50, 0x1F, 0x48, 0xD1, 0xFA, 0x48, 0xC1, 0xE2, 0x30, 0x48, 0xC1, 0xEA, 0x30, 0x48, 0x09, 0xD1]

/-- RAX to Vd. -/
def fromRax (d : Nat) : List UInt8 := (if dest d = 0 then [] else eMovRR (dest d) 0) ++ storeScratch d

/-- `movaps` D, S; nothing when they are one. -/
def movaps (d s : Nat) : List UInt8 := if d = s then [] else eSse [] false 0x28 (xp d) (xp s)

/-- `emit-float-store-bits` from RCX to the box at R12, by RDX: `mov rdx, rcx`, `shl rdx, 16`
(32, 48; none for the first), `shr rdx, 48`, `shl rdx, 1`, `mov [r12+24], rdx`. -/
def chunksT : List UInt8 :=
  [0x48, 0x89, 0xCA, 0x48, 0xC1, 0xEA, 0x30, 0x48, 0xD1, 0xE2, 0x49, 0x89, 0x54, 0x24, 0x10,
   0x48, 0x89, 0xCA, 0x48, 0xC1, 0xE2, 0x10, 0x48, 0xC1, 0xEA, 0x30, 0x48, 0xD1, 0xE2, 0x49, 0x89, 0x54, 0x24, 0x18,
   0x48, 0x89, 0xCA, 0x48, 0xC1, 0xE2, 0x20, 0x48, 0xC1, 0xEA, 0x30, 0x48, 0xD1, 0xE2, 0x49, 0x89, 0x54, 0x24, 0x20,
   0x48, 0x89, 0xCA, 0x48, 0xC1, 0xE2, 0x30, 0x48, 0xC1, 0xEA, 0x30, 0x48, 0xD1, 0xE2, 0x49, 0x89, 0x54, 0x24, 0x28]

/-- `push rcx`, `push rdx`; back. -/
def saveT : List UInt8 := [0x51, 0x52]
def backT : List UInt8 := [0x5A, 0x59]
/-- `movabs rcx, #x460`, `mov [r12], rcx` -/
def headT : List UInt8 := [0x48, 0xB9, 0x60, 0x04, 0, 0, 0, 0, 0, 0, 0x49, 0x89, 0x0C, 0x24]
/-- `lea rax, [r12+9]`, `add r12, 48` -/
def pastT : List UInt8 := [0x49, 0x8D, 0x44, 0x24, 0x09, 0x49, 0x83, 0xC4, 0x30]

/-- From the double in xmm `q`: its box, RCX and RDX back, its address in RAX. -/
def boxT (gc : Bool) (q : Nat) : List UInt8 :=
  headT ++ (eSse [0x66] true 0x7E q 1 ++ (chunksT ++ ((if gc then markT false 12 else []) ++ (pastT ++ backT))))

/-- `emit-x64-stage-vregs` of two: Va's word pushed, then Vb's; both slots pushed from RAX first
when Vb is VR and Va is not. -/
def stageT (a b : Nat) : List UInt8 :=
  if phys b = some 0 ∧ phys a ≠ some 0 then [0x50, 0x50] ++ (loadV a 0 ++ [0x48, 0x89, 0x44, 0x24, 0x08])
  else loadV a 0 ++ ([0x50] ++ (loadV b 0 ++ [0x50]))

/-- `gc`: the collector on. -/
def emitFp (gc : Bool) : FpOp → List UInt8
  | .mov d s => movaps d s
  | .li d w => eMovImm 0 w ++ eSse [0x66] true 0x6E (xp d) 0
  | .itof d v => loadV v 0 ++ (eShImm 7 0 1 ++ eSse [0xF2] true 0x2A (xp d) 0)
  | .ar o d a b => eSse [] false 0x28 0 (xp b) ++ (movaps d a ++ eSse [0xF2] false o.opc (xp d) 0)
  | .cmp le v a b => eSse [0x66] false 0x2E (xp b) (xp a) ++ ([0x0F, if le then 0x93 else 0x97, 0xC0] ++
      ([0x0F, 0xB6, 0xC0] ++ (eShImm 4 0 1 ++ fromRax v)))
  | .unbox d v => loadV v 0 ++ (ePush 1 ++ (ePush 2 ++ (bitsT ++ (eSse [0x66] true 0x6E (xp d) 1 ++ (ePop 2 ++ ePop 1)))))
  | .box d f => saveT ++ (boxT gc (xp f) ++ fromRax d)
  | .arB o d a b => saveT ++ stageT a b ++ ([0x58] ++ bitsT) ++ (eSse [0x66] true 0x6E 1 1 ++ (([0x58] ++ bitsT) ++
      (eSse [0x66] true 0x6E 0 1 ++ (eSse [0xF2] false o.opc 0 1 ++ (boxT gc 0 ++ fromRax d)))))
  | .itofB d v => (saveT ++ (loadV v 0 ++ [0x48, 0xD1, 0xF8])) ++ (eSse [0xF2] true 0x2A 0 0 ++ (boxT gc 0 ++ fromRax d))
  | .ftoi d v => (saveT ++ (loadV v 0 ++ bitsT)) ++ (eSse [0x66] true 0x6E 0 1 ++ (eSse [0xF2] true 0x2C 0 0 ++
      (([0x48, 0xD1, 0xE0] ++ backT) ++ fromRax d)))
  | .toi d f => eSse [0xF2] true 0x2C 0 (xp f) ++ ([0x48, 0xD1, 0xE0] ++ fromRax d)
  | .abs d s => eSse [0x66] true 0x7E (xp s) 0 ++ ([0x48, 0x0F, 0xBA, 0xF0, 0x3F] ++ eSse [0x66] true 0x6E (xp d) 0)
  | .scale d v => (loadV v 0 ++ [0x48, 0xD1, 0xF8, 0x48, 0x05, 0xFF, 0x03, 0, 0, 0x48, 0xC1, 0xE0, 0x34]) ++
      (eSse [0x66] true 0x6E 0 0 ++ eSse [0xF2] false 0x59 (xp d) 0)

end Mvmproof
