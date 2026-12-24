import A64proof.Fp

/-!
# New boxes

The operations that put a word into a new heap object: a double (from an FP vreg, from the four boxed arithmetic
operations, from an integer), and a raw address (`sap-new`).  Each is some words that get the value ready, the mark
in the collector's start bitmap (`siteT`, as the other allocators), and the object, stored at VA.
-/

namespace A64proof
open Mvmproof

inductive BOp where
  /-- `fpd-box Vd Fs` -/
  | box (d f : Nat)
  /-- `fadd fsub fmul fdiv Vd Va Vb` -/
  | ar (o : FAr) (d a b : Nat)
  /-- `itof Vd Vs` -/
  | itof (d v : Nat)
  /-- `sap-new Vd Va`: Va's word goes in as it is -/
  | sap (d v : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace BOp

def dst : BOp → Nat
  | .box d _ | .ar _ d _ _ | .itof d _ | .sap d _ => d

def ok : BOp → Prop
  | .box d f => (okReg d ∧ d ≠ 17) ∧ f < 12
  | .ar _ d a b => (okReg d ∧ d ≠ 17) ∧ okReg a ∧ okReg b
  | .itof d v | .sap d v => (okReg d ∧ d ≠ 17) ∧ okReg v
instance (o : BOp) : Decidable o.ok := by cases o <;> (simp only [ok]; infer_instance)

def uses : BOp → List Nat
  | .box _ _ => [17]
  | .ar _ _ a b => [17, a, b]
  | .itof _ v | .sap _ v => [17, v]

/-- The boxes it reads. -/
def reads (s : S) : BOp → List UInt64
  | .ar _ _ a b => [s.reg a, s.reg b]
  | _ => []

/-- The object's bytes. -/
def size : BOp → Nat
  | .sap _ _ => 16
  | _ => 48

/-- The word that goes in. -/
def val (A : Act) : BOp → Option UInt64
  | .box _ f => A.fp f
  | .ar o _ a b => some (arA o (fbits A.s.mem (A.s.reg a)) (fbits A.s.mem (A.s.reg b)))
  | .itof _ v => some (Ieee.ofInt (untag (A.s.reg v)))
  | .sap _ v => some (A.s.reg v)

/-- The object at `a`: a double's (`boxMem`), or the header `#x116` and the word. -/
def put (g : Nat → UInt8) (a w : UInt64) : BOp → Nat → UInt8
  | .sap _ _ => write64 (write64 g a 0x116) (a + 8) w
  | _ => boxMem g a w

end BOp

/-- `Vd` := the new object, the allocation pointer moves past it. -/
def stepB (A : Act) (o : BOp) : Option Act :=
  (o.val A).map fun w => { A with s := { A.s.alloc o.dst (A.s.reg 17 + 9) o.size with mem := o.put A.s.mem (A.s.reg 17) w } }

/-- The vregs unknown after it. -/
def kB (o : BOp) (K : Nat → Bool) : Nat → Bool := kill K o.dst

/-- `a64-float-store-bits` with the header before: x9's double at x24. -/
def boxT : List UInt32 :=
  [eMovz 10 0x460 0, eStur 3 10 24 0] ++
  ([eLsr 10 9 48, eLsl 10 10 1, eStur 3 10 24 16] ++
  ([eLsl 10 9 16, eLsr 10 10 48, eLsl 10 10 1, eStur 3 10 24 24] ++
  ([eLsl 10 9 32, eLsr 10 10 48, eLsl 10 10 1, eStur 3 10 24 32] ++
  [eLsl 10 9 48, eLsr 10 10 48, eLsl 10 10 1, eStur 3 10 24 40])))

variable [Loc]

/-- Before the mark. -/
def preB : BOp → List UInt32
  | .box _ _ => []
  | .ar o _ a b => ((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++ (bitsT (ensureSrc a 16).2 ++ ([eMovDX 0 9] ++
      (bitsT (ensureSrc b 17).2 ++ ([eMovDX 1 9] ++ [eAr o 0 0 1]))))
  | .itof _ v => ((ensureSrc v 16).1 ++ [eAsr 9 (ensureSrc v 16).2 1]) ++ [eScvtf 0 9]
  | .sap _ v => (ensureSrc v 17).1

/-- After it: the object of a double in Dn. -/
def boxD (n d : Nat) : List UInt32 := [eMovXD 9 n] ++ (boxT ++ allocEnd d 9 [eAddImm 24 24 48])

def postB : BOp → List UInt32
  | .box d f => boxD (vf f) d
  | .ar _ d _ _ | .itof d _ => boxD 0 d
  | .sap d v => loadImm 16 0x116 ++ ([eStur 3 16 24 0, eStur 3 (ensureSrc v 17).2 24 8] ++ allocEnd d 9 [eAddImm 24 24 16])

def emitB (ms : Int) (o : BOp) : List UInt32 := preB o ++ (siteT ms ++ postB o)

end A64proof
