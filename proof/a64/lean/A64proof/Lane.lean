import A64proof.Box

/-!
# Singles in the FP vregs, and the packed arrays' lanes

An FP vreg that holds a single has it in the low 32 bits, zeros above.
-/

namespace A64proof
open Mvmproof

inductive LaneOp where
  /-- `fp-unbox Fd Vs`: the box's double, rounded to a single -/
  | unboxS (d v : Nat)
  /-- `fpd-lane-load Fd Va Vi`, `fpd-lane-store Va Vi Fs`: a packed double -/
  | loadD (d a i : Nat)
  | storeD (a i s : Nat)
  /-- `fp-lane-store Va Vi Fs`: a packed single -/
  | storeS (a i s : Nat)
  /-- `f32-store Va Vi Vs`: the box's double, rounded, to a packed single -/
  | f32store (a i v : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Where the packed double at index `Vi` is. -/
def f64a (s : S) (a i : Nat) : UInt64 := s.reg a + (s.reg i <<< 2) + 7

namespace LaneOp

def ok : LaneOp → Prop
  | .unboxS d v => d < 12 ∧ okReg v
  | .loadD d a i | .storeD a i d | .storeS a i d => d < 12 ∧ okReg a ∧ okReg i
  | .f32store a i v => okReg v ∧ okReg a ∧ okReg i
instance (o : LaneOp) : Decidable o.ok := by cases o <;> (simp only [ok]; infer_instance)

def uses : LaneOp → List Nat
  | .unboxS _ v => [v]
  | .loadD _ a i | .storeD a i _ | .storeS a i _ => [a, i]
  | .f32store a i v => [a, i, v]

/-- The bytes it reads or writes: address, count. -/
def spans (s : S) : LaneOp → List (UInt64 × Nat)
  | .unboxS _ v => [(s.reg v + 7, 32)]
  | .loadD _ a i | .storeD a i _ => [(f64a s a i, 8)]
  | .storeS a i _ => [(f32a s a i, 4)]
  | .f32store a i v => [(f32a s a i, 4), (s.reg v + 7, 32)]

end LaneOp

def stepLane (A : Act) : LaneOp → Option Act
  | .unboxS d v => some { A with s := A.s.clobber, fp := setF A.fp d (some (dToS (fbits A.s.mem (A.s.reg v)))) }
  | .loadD d a i => some { A with s := A.s.clobber, fp := setF A.fp d (some (readZ A.s.mem (f64a A.s a i) 8)) }
  | .storeD a i s => (A.fp s).map fun x => { A with s := { A.s.clobber with mem := writeN A.s.mem (f64a A.s a i) x 8 } }
  | .storeS a i s => (A.fp s).map fun x => { A with s := { A.s.clobber with mem := writeN A.s.mem (f32a A.s a i) x 4 } }
  | .f32store a i v => some { A with s := { A.s.clobber with mem := writeN A.s.mem (f32a A.s a i) (dToS (fbits A.s.mem (A.s.reg v))) 4 } }

/-- LDUR, STUR of Dt or St at [Xn, #7]. -/
def eLdurF (big : Bool) (t n : Nat) : UInt32 := enc ((if big then 0xFC407000 else 0xBC407000) + n * 32 + t)
def eSturF (big : Bool) (t n : Nat) : UInt32 := enc ((if big then 0xFC007000 else 0xBC007000) + n * 32 + t)

variable [Loc]

def emitLane : LaneOp → List UInt32
  | .unboxS d v => ((ensureSrc v 16).1 ++ bitsT (ensureSrc v 16).2) ++ ([eMovDX 0 9] ++ [eCvtSD (vf d) 0])
  | .loadD d a i => (((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++ [eAddLsl 9 (ensureSrc a 16).2 (ensureSrc i 17).2 2]) ++ [eLdurF true (vf d) 9]
  | .storeD a i s => (((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++ [eAddLsl 10 (ensureSrc a 16).2 (ensureSrc i 17).2 2]) ++ [eSturF true (vf s) 10]
  | .storeS a i s => (((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++ [eAddLsl 10 (ensureSrc a 16).2 (ensureSrc i 17).2 1]) ++ [eSturF false (vf s) 10]
  | .f32store a i v => (((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++ ((ensureSrc v 11).1 ++ bitsT (ensureSrc v 11).2)) ++
      (([eMovDX 0 9] ++ ([eCvtSD 0 0] ++ [eMovWS 11 0])) ++ [eAddLsl 10 (ensureSrc a 16).2 (ensureSrc i 17).2 1, eStur 2 11 10 7])

end A64proof
