import Mvmproof.Frame

/-!
# Doubles in the FP registers

The compiler's unboxed float code: twelve FP vregs, in xmm2-xmm13, no box made.  A value in one
is the 64 bits of a double (`Ieee.lean` has the arithmetic); an activation knows it (`Act.fp`)
until a call, a handler trap or a system call.

A boxed double has its 64 bits as four 16-bit chunks, high first, each a tagged fixnum in a slot
of its own (`fbits`).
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
  deriving Inhabited, DecidableEq, Repr

/-- The 16-bit chunk in the slot at `a`. -/
def chunk (M : Nat → UInt8) (a : UInt64) : UInt64 := sarW (read64 M a) 1 &&& 0xFFFF

/-- The double in the box with tagged address `p`. -/
def fbits (M : Nat → UInt8) (p : UInt64) : UInt64 :=
  chunk M (p + 7) <<< 48 ||| chunk M (p + 15) <<< 32 ||| chunk M (p + 23) <<< 16 ||| chunk M (p + 31)

def FpOp.ok : FpOp → Prop
  | .mov d s => d < 12 ∧ s < 12
  | .li d _ => d < 12
  | .itof d v | .unbox d v => d < 12 ∧ okReg v
  | .ar _ d a b => d < 12 ∧ a < 12 ∧ b < 12
  | .cmp _ v a b => okReg v ∧ a < 12 ∧ b < 12

/-- The vregs it reads. -/
def FpOp.uses : FpOp → List Nat
  | .itof _ v | .unbox _ v => [v]
  | _ => []

/-- The FP registers whose value it computes with. -/
def FpOp.usesX : FpOp → List Nat
  | .ar _ _ a b | .cmp _ _ a b => [a, b]
  | _ => []

/-- The bytes of memory it reads, in state `s`: address, count. -/
def FpOp.span (s : S) : FpOp → UInt64 × Nat
  | .unbox _ v => (s.reg v + 7, 32)
  | _ => (0, 0)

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

/-- The vregs unknown after it: all but the register-only ones go through RAX. -/
def kFp (o : FpOp) (K : Nat → Bool) : Nat → Bool :=
  match o with
  | .mov .. | .ar .. => K
  | .cmp _ d _ _ => fun v => (K v || v == 16) && v != d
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

def emitFp : FpOp → List UInt8
  | .mov d s => movaps d s
  | .li d w => eMovImm 0 w ++ eSse [0x66] true 0x6E (xp d) 0
  | .itof d v => loadV v 0 ++ (eShImm 7 0 1 ++ eSse [0xF2] true 0x2A (xp d) 0)
  | .ar o d a b => eSse [] false 0x28 0 (xp b) ++ (movaps d a ++ eSse [0xF2] false o.opc (xp d) 0)
  | .cmp le v a b => eSse [0x66] false 0x2E (xp b) (xp a) ++ ([0x0F, if le then 0x93 else 0x97, 0xC0] ++
      ([0x0F, 0xB6, 0xC0] ++ (eShImm 4 0 1 ++ fromRax v)))
  | .unbox d v => loadV v 0 ++ (ePush 1 ++ (ePush 2 ++ (bitsT ++ (eSse [0x66] true 0x6E (xp d) 1 ++ (ePop 2 ++ ePop 1)))))

end Mvmproof
