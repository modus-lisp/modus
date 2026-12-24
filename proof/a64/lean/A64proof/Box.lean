import A64proof.Fp

/-!
# New boxes

The operations that put a word into a new heap object: a double (from an FP vreg, from the four boxed arithmetic
operations, from an integer, a root), a single as a double (rounded, or from a packed array), and a raw address (`sap-new`).  Each is some words that get the value ready, the mark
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
  /-- `fsqrt Vd Vs` -/
  | sqrt (d v : Nat)
  /-- `fround32 Vd Vs`: rounded to a single, and a double again -/
  | fround (d v : Nat)
  /-- `f32-load Vd Va Vi`: the packed single at index `i` -/
  | f32load (d a i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- mvmproof's `boxMem` with the header `h`; `boxH 0x460` is `boxMem`. -/
def boxH (h : UInt64) (M : Nat → UInt8) (a w : UInt64) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 (write64 M a h) (a + 16) (part w 48)) (a + 24) (part w 32)) (a + 32) (part w 16))
    (a + 40) (part w 0)

namespace BOp

def dst : BOp → Nat
  | .box d _ | .ar _ d _ _ | .itof d _ | .sap d _ | .sqrt d _ | .fround d _ | .f32load d _ _ => d

def ok : BOp → Prop
  | .box d f => (okReg d ∧ d ≠ 17) ∧ f < 12
  | .ar _ d a b | .f32load d a b => (okReg d ∧ d ≠ 17) ∧ okReg a ∧ okReg b
  | .itof d v | .sap d v | .sqrt d v | .fround d v => (okReg d ∧ d ≠ 17) ∧ okReg v
instance (o : BOp) : Decidable o.ok := by cases o <;> (simp only [ok]; infer_instance)

def uses : BOp → List Nat
  | .box _ _ => [17]
  | .ar _ _ a b | .f32load _ a b => [17, a, b]
  | .itof _ v | .sap _ v | .sqrt _ v | .fround _ v => [17, v]

/-- The bytes it reads: address, count. -/
def reads (s : S) : BOp → List (UInt64 × Nat)
  | .ar _ _ a b => [(s.reg a + 7, 32), (s.reg b + 7, 32)]
  | .sqrt _ v | .fround _ v => [(s.reg v + 7, 32)]
  | .f32load _ a i => [(f32a s a i, 4)]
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
  | .sqrt _ v => some (sqrtA (fbits A.s.mem (A.s.reg v)))
  | .fround _ v => some (sToD (dToS (fbits A.s.mem (A.s.reg v))))
  | .f32load _ a i => some (sToD (readZ A.s.mem (f32a A.s a i) 4))

/-- A double's object header: a single's has another subtag. -/
def hdr : BOp → Nat
  | .fround _ _ | .f32load _ _ _ => 0x464
  | _ => 0x460

/-- The object at `a`: the header and a double's chunks, or the header `#x116` and the word. -/
def put (g : Nat → UInt8) (a w : UInt64) : BOp → Nat → UInt8
  | .sap _ _ => write64 (write64 g a 0x116) (a + 8) w
  | o => boxH (UInt64.ofNat o.hdr) g a w

end BOp

/-- `Vd` := the new object, the allocation pointer moves past it. -/
def stepB (A : Act) (o : BOp) : Option Act :=
  (o.val A).map fun w => { A with s := { A.s.alloc o.dst (A.s.reg 17 + 9) o.size with mem := o.put A.s.mem (A.s.reg 17) w } }

/-- The vregs unknown after it. -/
def kB (o : BOp) (K : Nat → Bool) : Nat → Bool := kill K o.dst

def eFsqrt (d n : Nat) : UInt32 := enc (0x1E61C000 + n * 32 + d)
def eCvtSD (d n : Nat) : UInt32 := enc (0x1E624000 + n * 32 + d)
def eCvtDS (d n : Nat) : UInt32 := enc (0x1E22C000 + n * 32 + d)
def eMovSW (d n : Nat) : UInt32 := enc (0x1E270000 + n * 32 + d)
def eMovWS (d n : Nat) : UInt32 := enc (0x1E260000 + n * 32 + d)

/-- `a64-float-store-bits` with the header before: x9's double at x24. -/
def boxT (h : Nat) : List UInt32 :=
  [eMovz 10 h 0, eStur 3 10 24 0] ++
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
  | .sqrt _ v | .fround _ v => (ensureSrc v 16).1
  | .f32load _ a i => (ensureSrc a 16).1 ++ (ensureSrc i 17).1

/-- After it: the object of a double in Dn. -/
def boxD (h n d : Nat) : List UInt32 := [eMovXD 9 n] ++ (boxT h ++ allocEnd d 9 [eAddImm 24 24 48])

def postB : BOp → List UInt32
  | .box d f => boxD 0x460 (vf f) d
  | .ar _ d _ _ | .itof d _ => boxD 0x460 0 d
  | .sqrt d v => (bitsT (ensureSrc v 16).2 ++ ([eMovDX 0 9] ++ [eFsqrt 0 0])) ++ boxD 0x460 0 d
  | .fround d v => (bitsT (ensureSrc v 16).2 ++ ([eMovDX 0 9] ++ ([eCvtSD 0 0] ++ [eCvtDS 0 0]))) ++ boxD 0x464 0 d
  | .f32load d a i => ([eAddLsl 9 (ensureSrc a 16).2 (ensureSrc i 17).2 1, eLdur 2 10 9 7] ++ ([eMovSW 0 10] ++ [eCvtDS 0 0])) ++ boxD 0x464 0 d
  | .sap d v => loadImm 16 0x116 ++ ([eStur 3 16 24 0, eStur 3 (ensureSrc v 17).2 24 8] ++ allocEnd d 9 [eAddImm 24 24 16])

def emitB (ms : Int) (o : BOp) : List UInt32 := preB o ++ (siteT ms ++ postB o)

end A64proof
