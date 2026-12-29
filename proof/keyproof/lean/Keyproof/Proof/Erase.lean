import Keyproof.Proof.Gcm3
import Keyproof.Proof.Count4
import Keyproof.Proof.Forms

/-! # LISP-ERASE: the steps it needs that nothing else does -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 100000

/-- One of LISP-ERASE's two stores of XMM0 over a key. -/
theorem reach_zstore {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {len : Nat} {a : Addr}
    (hs : step1 H c = exec H next c (.movdquSt a 0) ∧ GDec c (.movdquSt a 0) len) (hnext : next = c.rip + .ofNat len)
    (hin : Inside c) (hok : RamOK c) (hsite : c.rip ∈ zr)
    (hb : ∀ i < 16, InRam (c.ea next a + .ofNat i).toNat ∧ NotCode (c.ea next a + .ofNat i))
    (k : CodeOK ({ c with rip := next, mem := wr c.mem (c.ea next a) 16 (c.xmm 0).toNat } : C) →
      ∃ c'', Reach H ({ c with rip := next, mem := wr c.mem (c.ea next a) 16 (c.xmm 0).toNat } : C) c'' ∧ P c'') (hc : CodeOK c) :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hst : ({ c with rip := next } : C).st (c.ea next a) 16 (c.xmm 0).toNat =
      some ({ ({ c with rip := next } : C) with mem := wr c.mem (c.ea next a) 16 (c.xmm 0).toNat }, stE (c.ea next a) 16 (c.xmm 0).toNat) :=
    st_ok (fun i hi => ⟨hok _ (hb i hi).1, (hb i hi).2⟩)
  have hx : exec H next c (.movdquSt a 0) = some ({ c with rip := next, mem := wr c.mem (c.ea next a) 16 (c.xmm 0).toNat },
      stE (c.ea next a) 16 (c.xmm 0).toNat) := by
    simp only [exec]; rw [show C.ea { c with rip := next } next a = c.ea next a from rfl, hst]
  refine reach_step hs hnext hin (Or.inr ⟨hsite, rfl⟩) (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  refine ⟨fun _ => Or.inr ⟨hsite, a, rfl⟩, k ?_⟩
  intro i hi
  simp only
  rw [wr_other]
  · exact hc i hi
  · intro hl
    have := (hb _ hl).2
    rw [UInt64.ofNat_toNat, u64_add_sub] at this
    exact code_addr i hi this

/-- The PXOR XMM0, XMM0 before the zero stores. -/
theorem reach_pxor0 {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {len : Nat}
    (hs : step1 H c = exec H next c (.xop .pxor 0 0 0) ∧ GDec c (.xop .pxor 0 0 0) len) (hnext : next = c.rip + .ofNat len)
    (hin : Inside c)
    (k : ∃ c'', Reach H ({ c with rip := next, xmm := fun q => if q = 0 then 0 else c.xmm q } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hx : exec H next c (.xop .pxor 0 0 0) = some ({ c with rip := next, xmm := fun q => if q = 0 then 0 else c.xmm q }, []) := by
    simp only [exec, C.setX, Option.some.injEq, Prod.mk.injEq, and_true]
    congr 1; funext q; by_cases h : q = 0
    · subst h; simp [bv_xor_self]
    · simp [h]
  refine reach_step hs hnext hin trivial (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun _ => Or.inl rfl, k⟩

end Keyproof.Proof
