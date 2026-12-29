import Keyproof.Proof.Run

/-! # What makes a state's step safe for twins (`G`), and the relation between twins (`R`)

`Sec`: the bytes that may differ between twins: the keys, and the message's tag and payload, which the two message stores write.
A state is `G` if its instruction decodes from its first 16 bytes alone, those bytes are not `Sec`, and the instruction moves nothing
from a `Sec` byte or an XMM register into a general register, the flags or a store, but where the claim allows it. -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

def Sec (a : Nat) : Prop := KeyByte a ∨ (msgPage ≤ a ∧ a < msgPage + 16) ∨ (msgPage + 0x60 ≤ a ∧ a < msgPage + 0x1000)
instance (a : Nat) : Decidable (Sec a) := inferInstanceAs (Decidable (_ ∨ _))

def PubBytes (a : UInt64) (n : Nat) : Prop := ∀ i < n, ¬ Sec (a + .ofNat i).toNat
def SecBytes (a : UInt64) (n : Nat) : Prop := ∀ i < n, Sec (a + .ofNat i).toNat

/-- The two stores of a zero register (LISP-ERASE's), whose XMM0 is the same in both twins. -/
def zr : List UInt64 := [0x21074, 0x2107A]

def PubOpd (c : C) (next : UInt64) (w : W) : Opd → Prop
  | .mem a => PubBytes (c.ea next a) (w.bits / 8)
  | _ => True

def PubIns (c : C) (next : UInt64) : I → Prop
  | .mov w _ s => PubOpd c next w s
  | .alu _ w d s => PubOpd c next w d ∧ PubOpd c next w s
  | .shift _ w d _ => PubOpd c next w d
  | .incdec _ w d => PubOpd c next w d
  | .pop _ => PubBytes (c.reg 4) 8
  | .ret => PubBytes (c.reg 4) 8
  | .movdquSt a s => (c.rip ∈ stores ∧ SecBytes (c.ea next a) 16) ∨ (c.rip ∈ zr ∧ s = 0)
  | .xop .ptest d s _ => d = s ∧ zeroTests.lookup c.rip = some d ∧ (List.range 5).map c.fetch = ptestBytes d
  | .pmovmskb _ _ => False
  | _ => True

/-- Into a zero store only from the PXOR XMM0, XMM0 before it, or from the one before. -/
def IntoZ (H : Hw) (c : C) (next : UInt64) (ins : I) : Prop :=
  ∀ c' e, exec H next c ins = some (c', e) → c'.rip ∈ zr → ins = .xop .pxor 0 0 0 ∨ (c.rip ∈ zr ∧ ∃ a, ins = .movdquSt a 0)

def G (H : Hw) (c : C) : Prop :=
  ∃ ins len, (∀ f : Nat → UInt8, (∀ i < 16, f i = c.fetch i) → decode c.rip f = some (ins, len)) ∧ PubBytes c.rip 16 ∧
    PubIns c (c.rip + .ofNat len) ins ∧ IntoZ H c (c.rip + .ofNat len) ins

/-- Twins, as the run goes on: the same but in XMM registers and `Sec` bytes, and at a zero store the same XMM0. -/
structure Rb (c1 c2 : C) : Prop where
  rip : c1.rip = c2.rip
  reg : c1.reg = c2.reg
  fl : c1.fl = c2.fl
  ok : c1.ok = c2.ok
  mem : ∀ a : UInt64, ¬ Sec a.toNat → c1.mem a = c2.mem a

def R (c1 c2 : C) : Prop := Rb c1 c2 ∧ (c1.rip ∈ zr → c1.xmm 0 = c2.xmm 0)

end Keyproof.Proof
