import Shim.Proof.C.HStep

/-!
# C: host twins, what each instruction of the shim is

For each instruction of the listing that the shim runs: either it is one of those handled one by one (`specA`, `specT`, `specS`:
the host's answers and what follows them, STOP's beginning, MOV CR3, PVALIDATE, VMGEXIT, TERMINATE), or `gen_step` applies to it
(`genOK`): not RDMSR, VMGEXIT, PVALIDATE or MOV CR3, it loads nothing or is one of the loads `ldL` (each of private bytes, shown
one by one), the twins' RAX, RDX and flags are the same there, and so they are wherever it goes next (a return: `retL`, shown one
by one).  `HTab.lean` checks every instruction, by `decide`.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false

def isWr3 : I → Bool
  | .wrcr 3 _ => true
  | _ => false

def isRet : I → Bool
  | .k .ret => true
  | _ => false

/-- Blob offsets handled one by one: the host's answers and their checks, MOV CR3, PVALIDATE, the VMGEXITs, TERMINATE. -/
def specA : List Nat := [0x6F, 0x1DA, 0x71, 0x76, 0x7C, 0x7E, 0x15D, 0x1F2, 0x256, 0x258, 0x25D, 0x260, 0x266, 0x268, 0x276, 0x27A, 0x27C,
  0x28C5, 0x28CD, 0x28CF, 0x28D1, 0x28D7, 0x28DF, 0x28EE, 0x29BC, 0x29CC, 0x29CF,
  0x283C, 0x283F, 0x2842, 0x2847, 0x2849, 0x284E, 0x2850, 0x2854, 0x2855, 0x2856]
def specT : List Nat := [0x9039]
def specS : List Nat := [0x19700, 0x19701, 0x19702, 0x19706, 0x1970A, 0x1970F, 0x19713, 0x1971A, 0x19721, 0x19725, 0x1972B,
  0x19950, 0x19954, 0x19958, 0x1995C, 0x19960, 0x19964, 0x19968, 0x1996C, 0x19970, 0x19975, 0x1997A, 0x1997F, 0x19984, 0x19989,
  0x1998E, 0x19993, 0x19998, 0x1999A, 0x1999C, 0x1999E, 0x1983A,
  0x198C5, 0x198CD, 0x198CF, 0x198D1, 0x198D7, 0x198DF, 0x198EE, 0x199BC, 0x199CC, 0x199CF, 0x19A05, 0x19A07, 0x199EB, 0x199EF,
  0x19A0D, 0x197DC, 0x197E3, 0x197F0, 0x19802, 0x19809, 0x19816, 0x1981D, 0x1982E, 0x19835, 0x197FA,
  0x1983C, 0x1983F, 0x19842, 0x19847, 0x19849, 0x1984E, 0x19850, 0x19854, 0x19855, 0x19856]

/-- The loads `gen_step` is given, by address: each of private bytes. -/
def ldL : List Nat := [bA 0x007, bA 0x3F, bA 0x93, bA 0xB4, bA 0x160, bA 0x170, bA 0x204, bA 0x209, bA 0x22F, bA 0x24A, bA 0x26E,
  bA 0x28F2, bA 0x29D4, lA 0x900F, 0x19778, 0x197A9, 0x19822, 0x198F2, 0x199AE, 0x199D4, 0x199FC]
/-- The returns `gen_step` is given: where each goes is shown one by one. -/
def retL : List Nat := [bA 0x22F, bA 0x24A, bA 0x26E, bA 0x28F2, bA 0x29D4, 0x198F2, 0x199AE, 0x199D4]

def okE (q : Nat) : Bool := (kindAt q).impl

/-- Where an instruction at `pc`, `len` long, may go, but a return: its RAX, RDX and flags the same there. -/
def succOK (pc : Nat) (i : I) (len : Nat) : Bool :=
  match i with
  | .k (.jcc _ t) => okE (pc + len) && okE t.toNat
  | .k (.jmp t) | .k (.call t) => okE t.toNat
  | .rep _ => okE pc && okE (pc + len)
  | .k .ret => retL.contains pc
  | .jmpR _ => false
  | .wrmsr => okE (pc + len) || kindAt (pc + len) == .eqM
  | _ => okE (pc + len)

def genOK (pc : Nat) : Option (I × Nat) → Bool
  | some (i, len) => i != .rdmsr && i != .vmgexit && i != .pvalidate && !isWr3 i && (noLoad i || ldL.contains pc) &&
      kindAt pc == .eq && succOK pc i len
  | none => false

def clsA (x : Nat) (r : Option (I × Nat)) : Bool := specA.contains x || genOK (bA x) r
def clsT (x : Nat) (r : Option (I × Nat)) : Bool := specT.contains x || genOK (lA x) r
def clsS (x : Nat) (r : Option (I × Nat)) : Bool := specS.contains x || genOK x r

end Shim.Proof.C
