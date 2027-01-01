import Keyproof.Proof.Key3

/-! # Branches, the message store, and a few facts the loops use -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- A conditional jump. -/
theorem reach_jcc {H : Hw} {P : C → Prop} {c : C} {next t : UInt64} {cc : Nat}
    (hs : step1 H c = exec H next c (.jcc cc t) ∧ GDec c (.jcc cc t) 6) (hnext : next = c.rip + .ofNat 6) (hin : Inside c)
    (hz1 : t ∉ zr) (hz2 : next ∉ zr)
    (k : ∃ c'', Reach H ({ c with rip := if cond c.fl cc then t else next } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  refine reach_step hs hnext hin trivial (fun c' e hx' => ?_) (by simp [exec])
  simp only [exec, Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  refine ⟨fun h => ?_, k⟩
  simp only at h
  split at h
  · exact absurd h hz1
  · exact absurd h hz2

/-- A jump. -/
theorem reach_jmp {H : Hw} {P : C → Prop} {c : C} {next t : UInt64} {len : Nat}
    (hs : step1 H c = exec H next c (.jmp t) ∧ GDec c (.jmp t) len) (hnext : next = c.rip + .ofNat len) (hin : Inside c)
    (hz1 : t ∉ zr) (k : ∃ c'', Reach H ({ c with rip := t } : C) c'' ∧ P c'') : ∃ c'', Reach H c c'' ∧ P c'' := by
  refine reach_step hs hnext hin trivial (fun c' e hx' => ?_) (by simp [exec])
  simp only [exec, Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun h => absurd h hz1, k⟩

/-- A MOVDQU store at one of the two message stores. -/
theorem reach_store {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {s len : Nat} {a : Addr}
    (hs : step1 H c = exec H next c (.movdquSt a s) ∧ GDec c (.movdquSt a s) len) (hnext : next = c.rip + .ofNat len)
    (hin : Inside c) (hok : RamOK c) (hsite : c.rip ∈ stores)
    (hb : ∀ i < 16, InRam (c.ea next a + .ofNat i).toNat ∧ Sec (c.ea next a + .ofNat i).toNat ∧ NotCode (c.ea next a + .ofNat i))
    (hz : next ∉ zr)
    (k : CodeOK ({ c with rip := next, mem := wr c.mem (c.ea next a) 16 (c.xmm s).toNat } : C) →
      ∃ c'', Reach H ({ c with rip := next, mem := wr c.mem (c.ea next a) 16 (c.xmm s).toNat } : C) c'' ∧ P c'') (hc : CodeOK c) :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hst : ({ c with rip := next } : C).st (c.ea next a) 16 (c.xmm s).toNat =
      some ({ ({ c with rip := next } : C) with mem := wr c.mem (c.ea next a) 16 (c.xmm s).toNat }, stE (c.ea next a) 16 (c.xmm s).toNat) :=
    st_ok (fun i hi => ⟨hok _ (hb i hi).1, (hb i hi).2.2⟩)
  have hx : exec H next c (.movdquSt a s) = some ({ c with rip := next, mem := wr c.mem (c.ea next a) 16 (c.xmm s).toNat },
      stE (c.ea next a) 16 (c.xmm s).toNat) := by
    simp only [exec]; rw [show C.ea { c with rip := next } next a = c.ea next a from rfl, hst]
  refine reach_step hs hnext hin (Or.inl ⟨hsite, fun i hi => (hb i hi).2.1⟩) (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  refine ⟨fun h => absurd h hz, k ?_⟩
  intro i hi
  simp only
  rw [wr_other]
  · exact hc i hi
  · intro hl
    have := (hb _ hl).2.2
    rw [UInt64.ofNat_toNat, u64_add_sub] at this
    exact code_addr i hi this

theorem test_zf (a : Nat) (u : Bool) : cond (aluVal .test .d a a u).2 4 = decide (a = 0) := by
  simp [aluVal, szp, cond, Nat.and_self]

theorem test_zf_q (a : Nat) (u : Bool) : cond (aluVal .test .q a a u).2 4 = decide (a = 0) := by
  simp [aluVal, szp, cond, Nat.and_self]

/-- The instruction bytes, as `G`'s zero test reads them. -/
theorem fetch_code {c : C} (hc : CodeOK c) (off : Nat) (hr : c.rip = UInt64.ofNat (0x21000 + off)) (hoff : off + 16 ≤ 1472) :
    ∀ i < 16, c.fetch i = (bytesAt off).getD i 0 := by
  intro i hi
  simp only [C.fetch, hr, bytesAt]
  rw [show UInt64.ofNat (0x21000 + off) + UInt64.ofNat i = 0x21000 + UInt64.ofNat (off + i) by
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega]
  rw [hc (off + i) (by omega)]
  simp [List.getD_eq_getElem?_getD, hi]

end Keyproof.Proof
