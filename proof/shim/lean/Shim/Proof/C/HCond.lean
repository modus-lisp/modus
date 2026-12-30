import Shim.Proof.C.HLd

/-!
# C: where the twins' RAX, RDX and flags may differ

At most instructions the host twins have the same RAX, RDX and flags (`Kd.eq`).  They may differ only for a few instructions
after a host's answer reaches them (GHCB-MSR's RDMSR and PAGE-STATE's or step 2's checks of it: `c1` .. `c5`; IO-INFO's loads of
the GHCB: `r0`, `r0j`) and at STOP's beginning, which an event can begin anywhere (`x` .. `z3`), until each is overwritten or
checked.  At a VMGEXIT the GHCB's MSR must be the same too (`eqM`): it is the request.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

inductive Kd where
  | eq | eqM | c1 | c2 | c3 | c4 | c5 | r0 | r0j | x | xa | y | z1 | z2 | z3
  deriving DecidableEq, Repr

def B32 (s1 s2 : S) (r : Nat) : Prop := (s1.reg r).toNat < 2 ^ 32 ∧ (s2.reg r).toNat < 2 ^ 32

def Kd.holds : Kd → S → S → Prop
  | .eq, s1, s2 => s2.reg 0 = s1.reg 0 ∧ s2.reg 2 = s1.reg 2 ∧ s2.fl = s1.fl
  | .eqM, s1, s2 => s2.reg 0 = s1.reg 0 ∧ s2.reg 2 = s1.reg 2 ∧ s2.fl = s1.fl ∧ s2.msr = s1.msr
  | .c1, s1, s2 => B32 s1 s2 0 ∧ B32 s1 s2 2 ∧ s2.fl = s1.fl
  | .c2, s1, s2 => B32 s1 s2 0 ∧ B32 s1 s2 2
  | .c3, s1, s2 => B32 s1 s2 2 ∧ (s1.fl.zf = true → s2.fl.zf = true → s2.reg 0 = s1.reg 0 ∧ s2.fl = s1.fl)
  | .c4, s1, s2 => B32 s1 s2 2 ∧ s2.reg 0 = s1.reg 0 ∧ s2.fl = s1.fl
  | .c5, s1, s2 => s2.reg 0 = s1.reg 0 ∧ (s1.fl.zf = true → s2.fl.zf = true → s2.reg 2 = s1.reg 2 ∧ s2.fl = s1.fl)
  | .r0, s1, s2 => s2.reg 2 = s1.reg 2 ∧ s2.fl = s1.fl
  | .r0j, s1, s2 => s2.reg 2 = s1.reg 2 ∧ (s1.fl.zf = true → s2.fl.zf = true → s2.fl = s1.fl)
  | .x, _, _ => True
  | .xa, s1, s2 => s2.reg 0 &&& 0xFF = s1.reg 0 &&& 0xFF
  | .y, s1, s2 => s2.fl = s1.fl
  | .z1, s1, s2 => s2.reg 0 = s1.reg 0
  | .z2, s1, s2 => s2.reg 0 = s1.reg 0 ∧ s2.fl = s1.fl
  | .z3, s1, s2 => s2.reg 0 = s1.reg 0 ∧ s2.reg 2 = s1.reg 2

def bA (o : Nat) : Nat := blobAt + o
def lA (o : Nat) : Nat := 0x17000 + o

def c1L : List Nat := [bA 0x27C, bA 0x256, bA 0x258, bA 0x6F, bA 0x71]
def r0L : List Nat := [bA 0x28CD, bA 0x28CF, bA 0x28D7, bA 0x28DF, bA 0x29CC, bA 0x29CF, bA 0x29BC,
  0x198CD, 0x198CF, 0x198D7, 0x198DF, 0x199CC, 0x199CF, 0x199BC, 0x19A05, 0x19A07, 0x199EB, 0x199EF, 0x19A0D,
  0x197DC, 0x197E3, 0x197F0, 0x19802, 0x19809, 0x19816, 0x1981D, 0x1982E, 0x19835, 0x197FA]
def xL : List Nat := [0x19706, 0x1970A, 0x1970F, 0x19713, 0x1971A, 0x19721]
def yL : List Nat := [0x19725, 0x1972B, 0x19950, 0x19954, 0x19958, 0x1995C, 0x19960, 0x19964, 0x19968, 0x1996C, 0x19970,
  0x19975, 0x1997A, 0x1997F, 0x19984, 0x19989, 0x1998E, 0x19993, 0x19998, 0x1983A]
def vmgL : List Nat := [bA 0x276, bA 0x28EE, 0x198EE]

/-- What the twins' RAX, RDX, flags and MSR are at the instruction at `pc`. -/
def kindAt (pc : Nat) : Kd :=
  if pc ∈ c1L then .c1
  else if pc = bA 0x25D then .c2
  else if pc = bA 0x260 ∨ pc = bA 0x76 then .c3
  else if pc = bA 0x266 ∨ pc = bA 0x7C then .c4
  else if pc = bA 0x268 ∨ pc = bA 0x7E then .c5
  else if pc ∈ r0L then .r0
  else if pc = bA 0x28D1 ∨ pc = 0x198D1 then .r0j
  else if 0x19000 ≤ pc ∧ pc < 0x19700 then (if (pc - 0x19000) % 7 = 0 then .x else .xa)
  else if pc = 0x19700 ∨ pc = 0x19701 ∨ pc = 0x19702 then .xa
  else if pc ∈ xL then .x
  else if pc ∈ yL then .y
  else if pc = 0x1999A then .z1
  else if pc = 0x1999C then .z2
  else if pc = 0x1999E then .z3
  else if pc ∈ vmgL then .eqM
  else .eq

/-- With RAX, RDX and the flags the same, every kind holds but `eqM`, which asks for the MSR too. -/
theorem holds_of_eq {k : Kd} {s1 s2 : S} (h0 : s2.reg 0 = s1.reg 0) (h2 : s2.reg 2 = s1.reg 2) (hf : s2.fl = s1.fl)
    (hm : k = .eqM → s2.msr = s1.msr) (hb : k = .c1 ∨ k = .c2 ∨ k = .c3 ∨ k = .c4 → B32 s1 s2 0 ∧ B32 s1 s2 2) :
    k.holds s1 s2 := by
  cases k <;> simp_all [Kd.holds]

end Shim.Proof.C
