import A64proof.Ext
import A64proof.Single
import Mvmproof.Fp

/-!
# Doubles in the V registers

The machine's floating-point instructions (`FA`, `decodeF`, `execF`) are kept apart from `A64.lean`'s: like `svc` they are
steps of `stepK` (`Kernel.lean`), so all that was proved about runs of the others still holds of them, and says that they
leave the V registers alone.  From the Arm ARM (DDI 0487), with FPCR as Linux gives it to a program: round to nearest, no
flush to zero, NaNs propagated (DN = 0, AH = 0).

`Ieee` (mvmproof) is the arithmetic, on bit patterns, as SSE2 does it.  ARM's differs in two things, and here is ARM's:

* **NaNs** (`arA`): a signalling NaN goes before a quiet one, whichever operand it is, and the NaN an invalid operation makes is
  positive, `7FF8000000000000`; x86's is `FFF8000000000000`.  With no NaN in the result the two are equal (`arA_eq`).
* **a double that does not fit an integer** (`toIntA`): the nearest integer that does, and 0 for a NaN; x86 gives
  `8000000000000000` for all.  For a double that fits the two are equal (`toIntA_eq`).

`stepFpA` is mvmproof's `stepFp` with these.  The operations that make a box are in `Box.lean` (`okF`), the single-precision ones and the
packed vectors' in `Lane.lean`.
-/

namespace A64proof
open Mvmproof

/-! ## ARM's arithmetic -/

/-- `FPDefaultNaN` -/
def dnan : UInt64 := 0x7FF8000000000000
/-- A NaN whose top fraction bit is clear. -/
def sNaN (w : UInt64) : Bool := Ieee.isNaN w && w.toNat / 2 ^ 51 % 2 == 0

/-- `FPProcessNaNs`, or `k`. -/
def nanA (a b k : UInt64) : UInt64 :=
  if sNaN a then Ieee.quiet a else if sNaN b then Ieee.quiet b
  else if Ieee.isNaN a then a else if Ieee.isNaN b then b else k

/-- FADD, FSUB, FMUL, FDIV -/
def arA (o : FAr) (a b : UInt64) : UInt64 :=
  nanA a b (let r := o.val a b; if Ieee.isNaN r then dnan else r)

/-- FCVTZS -/
def toIntA (w : UInt64) : UInt64 :=
  if Ieee.isNaN w then 0
  else
    let n := if 0 ≤ Ieee.expo w then Ieee.mant w * 2 ^ (Ieee.expo w).toNat else Ieee.mant w / 2 ^ (-Ieee.expo w).toNat
    if Ieee.isInf w ∨ 2 ^ 63 ≤ n then (if Ieee.isNeg w then 0x8000000000000000 else 0x7FFFFFFFFFFFFFFF)
    else if Ieee.isNeg w then 0 - UInt64.ofNat n else UInt64.ofNat n

/-! ## The instructions -/

inductive FA where
  /-- FMOV Dd, Xn; FMOV Xd, Dn -/
  | movDX (d n : Nat)
  | movXD (d n : Nat)
  /-- FADD/FSUB/FMUL/FDIV Dd, Dn, Dm -/
  | ar (o : FAr) (d n m : Nat)
  /-- FABS Dd, Dn -/
  | abs (d n : Nat)
  /-- FCMP Dn, Dm -/
  | cmp (n m : Nat)
  /-- SCVTF Dd, Xn; FCVTZS Xd, Dn -/
  | scvtf (d n : Nat)
  | fcvtzs (d n : Nat)
  /-- ORR Vd.16B, Vn.16B, Vm.16B -/
  | orrV (d n m : Nat)
  /-- FSQRT Dd, Dn; FCVT Sd, Dn; FCVT Dd, Sn -/
  | sqrt (d n : Nat)
  | cvtSD (d n : Nat)
  | cvtDS (d n : Nat)
  /-- FMOV Sd, Wn; FMOV Wd, Sn -/
  | movSW (d n : Nat)
  | movWS (d n : Nat)
  /-- LDUR, STUR of Dt (`big`) or St -/
  | ldur (big : Bool) (t n : Nat) (off : Int)
  | stur (big : Bool) (t n : Nat) (off : Int)
  deriving DecidableEq, Repr

def decodeF (w : Nat) : Option FA :=
  let d := fld w 0 5
  let n := fld w 5 5
  -- FP and integer: sf 0011110 type 1 rmode opcode 000000 Rn Rd, sf = 1, type = 01
  if fld w 10 22 = 0b1001111001100111000000 then some (.movDX d n)
  else if fld w 10 22 = 0b1001111001100110000000 then some (.movXD d n)
  else if fld w 10 22 = 0b1001111001100010000000 then some (.scvtf d n)
  else if fld w 10 22 = 0b1001111001111000000000 then some (.fcvtzs d n)
  -- one operand: 00011110 01 1 opcode6 10000 Rn Rd
  else if fld w 10 22 = 0b0001111001100000110000 then some (.abs d n)
  else if fld w 10 22 = 0b0001111001100001110000 then some (.sqrt d n)
  else if fld w 10 22 = 0b0001111001100010010000 then some (.cvtSD d n)
  else if fld w 10 22 = 0b0001111000100010110000 then some (.cvtDS d n)
  else if fld w 10 22 = 0b0001111000100111000000 then some (.movSW d n)
  else if fld w 10 22 = 0b0001111000100110000000 then some (.movWS d n)
  -- unscaled offset: size 111 1 00 opc 0 imm9 00 Rn Rt, size = 10 or 11, opc = 00 or 01
  else if fld w 21 11 = 0b10111100010 ∧ fld w 10 2 = 0 then some (.ldur false d n (sext (fld w 12 9) 9))
  else if fld w 21 11 = 0b11111100010 ∧ fld w 10 2 = 0 then some (.ldur true d n (sext (fld w 12 9) 9))
  else if fld w 21 11 = 0b10111100000 ∧ fld w 10 2 = 0 then some (.stur false d n (sext (fld w 12 9) 9))
  else if fld w 21 11 = 0b11111100000 ∧ fld w 10 2 = 0 then some (.stur true d n (sext (fld w 12 9) 9))
  -- FCMP: 00011110 01 1 Rm 00 1000 Rn 00 000
  else if fld w 21 11 = 0b00011110011 ∧ fld w 10 6 = 0b001000 ∧ d = 0 then some (.cmp n (fld w 16 5))
  -- two operands: 00011110 01 1 Rm opcode4 10 Rn Rd
  else if fld w 21 11 = 0b00011110011 ∧ fld w 10 2 = 0b10 then
    match fld w 12 4 with
    | 0 => some (.ar .mul d n (fld w 16 5)) | 1 => some (.ar .div d n (fld w 16 5))
    | 2 => some (.ar .add d n (fld w 16 5)) | 3 => some (.ar .sub d n (fld w 16 5))
    | _ => none
  -- ORR (vector, register), 16 bytes: 0 1 0 01110 10 1 Rm 00011 1 Rn Rd
  else if fld w 21 11 = 0b01001110101 ∧ fld w 10 6 = 0b000111 then some (.orrV d n (fld w 16 5))
  else none

/-- `FPCompare`: N, Z, C, V. -/
def cmpF (x y : UInt64) : Bool × Bool × Bool × Bool :=
  if Ieee.isNaN x || Ieee.isNaN y then (false, false, true, true)
  else if Ieee.key x = Ieee.key y then (false, true, true, false)
  else if Ieee.key x < Ieee.key y then (true, false, false, false)
  else (false, false, true, false)

/-- To Vd; a D write clears the upper half. -/
def A.setV (m : A) (d : Nat) (v : XV) : A := { m with pc := m.pc + 4, q := fun f => if f = d then v else m.q f }

def execF (i : FA) (m : A) : A :=
  let m4 := { m with pc := m.pc + 4 }
  match i with
  | .movDX d n => m.setV d ⟨m.rz n, 0⟩
  | .movXD d n => m4.wz d (m.q n).lo
  | .ar o d n r => m.setV d ⟨arA o (m.q n).lo (m.q r).lo, 0⟩
  | .abs d n => m.setV d ⟨Ieee.abs (m.q n).lo, 0⟩
  | .cmp n r => m4.setNZCV (cmpF (m.q n).lo (m.q r).lo)
  | .scvtf d n => m.setV d ⟨Ieee.ofInt (ival (m.rz n)), 0⟩
  | .fcvtzs d n => m4.wz d (toIntA (m.q n).lo)
  | .orrV d n r => m.setV d ⟨(m.q n).lo ||| (m.q r).lo, (m.q n).hi ||| (m.q r).hi⟩
  | .sqrt d n => m.setV d ⟨sqrtA (m.q n).lo, 0⟩
  | .cvtSD d n => m.setV d ⟨dToS (m.q n).lo, 0⟩
  | .cvtDS d n => m.setV d ⟨sToD (m.q n).lo, 0⟩
  | .movSW d n => m.setV d ⟨m.rz n &&& 0xFFFFFFFF, 0⟩
  | .movWS d n => m4.wz d ((m.q n).lo &&& 0xFFFFFFFF)
  | .ldur big t n off => m.setV t ⟨readZ m.mem (m.rs n + UInt64.ofInt off) (if big then 8 else 4), 0⟩
  | .stur big t n off => { m4 with mem := writeN m.mem (m.rs n + UInt64.ofInt off) (m.q t).lo (if big then 8 else 4) }

/-! ## The operations -/

/-- The ones here: no box made. -/
def okF (o : FpOp) : Prop := o.ok ∧ o.boxes = false
instance (o : FpOp) : Decidable (okF o) := by
  cases o <;> (simp only [okF, FpOp.ok]; infer_instance)

/-- The vreg it writes. -/
def dstF : FpOp → Option Nat
  | .cmp _ d _ _ | .ftoi d _ | .toi d _ => some d
  | _ => none

/-- The vregs unknown after it. -/
def kFp (o : FpOp) (K : Nat → Bool) : Nat → Bool :=
  match dstF o with
  | some d => kill K d
  | none => K

def stepFpA (A : Act) : FpOp → Option Act
  | .mov d s => some { A with fp := setF A.fp d (A.fp s) }
  | .li d w => some { A with s := A.s.clobber, fp := setF A.fp d (some w) }
  | .itof d v => some { A with s := A.s.clobber, fp := setF A.fp d (some (Ieee.ofInt (untag (A.s.reg v)))) }
  | .ar o d a b => match A.fp a, A.fp b with
    | some x, some y => some { A with fp := setF A.fp d (some (arA o x y)) }
    | _, _ => none
  | .cmp le v a b => match A.fp a, A.fp b with
    | some x, some y => some { A with s := (A.s.set v (if fcmp le x y then 2 else 0)).clobber }
    | _, _ => none
  | .unbox d v => some { A with s := A.s.clobber, fp := setF A.fp d (some (fbits A.s.mem (A.s.reg v))) }
  | .ftoi d v => some { A with s := (A.s.set d (fix (toIntA (fbits A.s.mem (A.s.reg v))))).clobber }
  | .toi d f => (A.fp f).map fun x => { A with s := (A.s.set d (fix (toIntA x))).clobber }
  | .abs d s => (A.fp s).map fun x => { A with s := A.s.clobber, fp := setF A.fp d (some (Ieee.abs x)) }
  | .scale d v => (A.fp d).map fun x =>
      { A with s := A.s.clobber, fp := setF A.fp d (some (arA .mul x (pow2 (A.s.reg v)))) }
  | .box .. | .arB .. | .itofB .. => none

/-! ## The words -/

/-- `fpp`: F0-F5 are v2-v7, F6-F11 v16-v21. -/
def vf (f : Nat) : Nat := if f < 6 then f + 2 else f + 10

def eMovDX (d n : Nat) : UInt32 := enc (0x9E670000 + n * 32 + d)
def eMovXD (d n : Nat) : UInt32 := enc (0x9E660000 + n * 32 + d)
def eScvtf (d n : Nat) : UInt32 := enc (0x9E620000 + n * 32 + d)
def eFcvtzs (d n : Nat) : UInt32 := enc (0x9E780000 + n * 32 + d)
def eFabs (d n : Nat) : UInt32 := enc (0x1E60C000 + n * 32 + d)
def eFcmp (n m : Nat) : UInt32 := enc (0x1E602000 + m * 65536 + n * 32)
def eAr (o : FAr) (d n m : Nat) : UInt32 :=
  enc ((match o with | .add => 0x1E602800 | .sub => 0x1E603800 | .mul => 0x1E600800 | .div => 0x1E601800) + m * 65536 + n * 32 + d)
def eOrrV (d n m : Nat) : UInt32 := enc (0x4EA01C00 + m * 65536 + n * 32 + d)
/-- CSET X9 (CSINC X9, XZR, XZR, not the condition): 1 when `lt`, `le` -/
def eCset9 (le : Bool) : UInt32 := enc (0x9A9F07E9 + (if le then 8 else 5) * 4096)

/-- `a64-float-load-bits`: x9 = the double in the box at `p`, by x10. -/
def bitsT (p : Nat) : List UInt32 :=
  [eLdur 3 9 p 7, eLsr 9 9 1, eLsl 9 9 48] ++
  [eLdur 3 10 p 15, eLsr 10 10 1, eLsl 10 10 48, eLsr 10 10 16, eOrrReg 9 9 10] ++
  [eLdur 3 10 p 23, eLsr 10 10 1, eLsl 10 10 48, eLsr 10 10 32, eOrrReg 9 9 10] ++
  [eLdur 3 10 p 31, eLsr 10 10 1, eLsl 10 10 48, eLsr 10 10 48, eOrrReg 9 9 10]

variable [Loc]

def emitFp : FpOp → List UInt32
  | .mov d s => if d = s then [] else [eOrrV (vf d) (vf s) (vf s)]
  | .li d w => loadImm 9 w.toNat ++ [eMovDX (vf d) 9]
  | .itof d v => (ensureSrc v 16).1 ++ [eAsr 9 (ensureSrc v 16).2 1] ++ [eScvtf (vf d) 9]
  | .ar o d a b => [eAr o (vf d) (vf a) (vf b)]
  | .cmp le v a b => [eFcmp (vf a) (vf b)] ++ ([eCset9 le, eLsl (dregS 16 v) 9 1] ++ stored 16 v)
  | .unbox d v => (ensureSrc v 16).1 ++ bitsT (ensureSrc v 16).2 ++ [eMovDX (vf d) 9]
  | .ftoi d v => (ensureSrc v 16).1 ++ bitsT (ensureSrc v 16).2 ++ ([eMovDX 0 9] ++ ([eFcvtzs 9 0] ++ ([eLsl (dregS 16 d) 9 1] ++ stored 16 d)))
  | .toi d f => [eFcvtzs 9 (vf f)] ++ ([eLsl (dregS 16 d) 9 1] ++ stored 16 d)
  | .abs d s => [eFabs (vf d) (vf s)]
  | .scale d v => (ensureSrc v 16).1 ++ [eAsr 9 (ensureSrc v 16).2 1, eAddImm 9 9 1023, eLsl 9 9 52] ++ ([eMovDX 0 9] ++ [eAr .mul (vf d) (vf d) 0])
  | .box .. | .arB .. | .itofB .. => []

end A64proof
