import Keyproof.Proof.Key

/-! # GCM-KEY: the key's halves, H, its reverse, H times x, and the constants -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false

/-- A MOVDQU load. -/
theorem reach_movdqu {H : Hw} {P : C → Prop} {c : C} {next : UInt64} {d len : Nat} {a : Addr}
    (hs : step1 H c = exec H next c (.movdquLd d a) ∧ GDec c (.movdquLd d a) len) (hnext : next = c.rip + .ofNat len)
    (hin : Inside c) (hok : RamOK c) (hram : ∀ i < 16, InRam (c.ea next a + .ofNat i).toNat) (hz : next ∉ zr)
    (k : ∃ c'', Reach H ({ c with rip := next, xmm := fun q => if q = d then BitVec.ofNat 128 (rd c.mem (c.ea next a) 16) else c.xmm q } : C) c'' ∧ P c'') :
    ∃ c'', Reach H c c'' ∧ P c'' := by
  have hld : ({ c with rip := next } : C).ld (c.ea next a) 16 = some (rd c.mem (c.ea next a) 16, ldE (c.ea next a) 16) :=
    ld_ok (fun i hi => hok _ (hram i hi))
  have hx : exec H next c (.movdquLd d a) = some ({ c with rip := next, xmm := fun q => if q = d then BitVec.ofNat 128 (rd c.mem (c.ea next a) 16) else c.xmm q }, ldE (c.ea next a) 16) := by
    simp only [exec]
    rw [show C.ea { c with rip := next } next a = c.ea next a from rfl, hld]; rfl
  refine reach_step hs hnext hin trivial (fun c' e hx' => ?_) (by rw [hx]; rfl)
  rw [hx] at hx'
  simp only [Option.some.injEq, Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  exact ⟨fun h => absurd h hz, k⟩

theorem rd_code {c : C} (hc : CodeOK c) (off n : Nat) (h : off + n ≤ 1472) :
    rd c.mem (0x21000 + UInt64.ofNat off) n = (List.range n).foldr (fun i acc => (Block.bytes.getD (off + i) 0).toNat + 256 * acc) 0 := by
  simp only [rd]
  apply foldr_congr_mem
  intro i hi b
  have hi' := List.mem_range.mp hi
  rw [show (0x21000 : UInt64) + UInt64.ofNat off + UInt64.ofNat i = 0x21000 + UInt64.ofNat (off + i) by
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega]
  rw [hc (off + i) (by omega)]

theorem ret_after (s : C) (t next : UInt64) (m : UInt64 → UInt8) (x : Nat → V) :
    retM (afterCall s t next) m x = { s with rip := next, mem := m, xmm := x } := by
  simp only [retM, afterCall, ite_true, rd_wr8', C.mk.injEq, true_and, and_true]
  funext q
  by_cases h : q = 4
  · subst h; simp [sub_add_8]
  · simp [h]

/-- A call of GCM-AES, and its return. -/
theorem reach_aes {H : Hw} {P : C → Prop} {s : C} {d : Nat} {next : UInt64}
    (hs : step1 H s = exec H next s (.call 0x213D5) ∧ GDec s (.call 0x213D5) 5) (hnext : next = s.rip + .ofNat 5) (hin : Inside s)
    (hc : CodeOK s) (hok : RamOK s) (hst : StackOK s d) (hd : 16 ≤ d) (hz : next ∉ zr)
    (k : ∀ x : Nat → V, x 0 = aesF H.ops (s.xmm 0) (s.xmm 8) (s.xmm 9) → (∀ q, 5 ≤ q → x q = s.xmm q) →
      CodeOK { s with mem := wr (wr s.mem (s.reg 4 - 8) 8 next.toNat) (s.reg 4 - 8 - 8) 8 (0x214B3 : UInt64).toNat } →
      ∃ c'', Reach H ({ s with rip := next, mem := wr (wr s.mem (s.reg 4 - 8) 8 next.toNat) (s.reg 4 - 8 - 8) 8 (0x214B3 : UInt64).toNat, xmm := x } : C) c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  refine reach_call hs hnext hin hok hst (by omega) (by simp [zr]) ?_
  have hcall := call_call 0x213D5 next hc hok hst (by omega) hz
  refine aes_spec H (afterCall s 0x213D5 next) (d - 8) rfl hcall (by omega) (fun c' ⟨x, hx, h0, h5⟩ => ?_)
  subst hx
  rw [ret_after]
  refine k x h0 h5 ?_
  intro i hi
  have h2 := code_wr hcall.code hcall.stack (by omega) (0x214B3 : UInt64).toNat i hi
  simpa [afterCall] using h2

/-- A call of GCM-DOT, and its return. -/
theorem reach_dot {H : Hw} {P : C → Prop} {s : C} {d : Nat} {next : UInt64}
    (hs : step1 H s = exec H next s (.call 0x21518) ∧ GDec s (.call 0x21518) 5) (hnext : next = s.rip + .ofNat 5) (hin : Inside s)
    (hc : CodeOK s) (hok : RamOK s) (hst : StackOK s d) (hd : 8 ≤ d) (hz : next ∉ zr)
    (k : ∀ x : Nat → V, x 0 = dotR H.ops (s.xmm 0) (s.xmm 10) (s.xmm 13) → (∀ q, 4 ≤ q → x q = s.xmm q) →
      CodeOK { s with mem := wr s.mem (s.reg 4 - 8) 8 next.toNat } →
      ∃ c'', Reach H ({ s with rip := next, mem := wr s.mem (s.reg 4 - 8) 8 next.toNat, xmm := x } : C) c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  refine reach_call hs hnext hin hok hst hd (by simp [zr]) ?_
  have hcall := call_call 0x21518 next hc hok hst hd hz
  refine dot_spec H (afterCall s 0x21518 next) (d - 8) rfl hcall (fun c' ⟨x, hx, h0, h4⟩ => ?_)
  subst hx
  rw [ret_after]
  exact k x h0 h4 (code_wr hc hst hd _)

/-- A call of GCM-WIPE, and its return. -/
theorem reach_wipe {H : Hw} {P : C → Prop} {s : C} {d : Nat} {next : UInt64}
    (hs : step1 H s = exec H next s (.call 0x21289) ∧ GDec s (.call 0x21289) 5) (hnext : next = s.rip + .ofNat 5) (hin : Inside s)
    (hc : CodeOK s) (hok : RamOK s) (hst : StackOK s d) (hd : 8 ≤ d) (hz : next ∉ zr)
    (k : ∀ x : Nat → V, (∀ q < 16, x q = 0) → CodeOK { s with mem := wr s.mem (s.reg 4 - 8) 8 next.toNat } →
      ∃ c'', Reach H ({ s with rip := next, mem := wr s.mem (s.reg 4 - 8) 8 next.toNat, xmm := x } : C) c'' ∧ P c'') :
    ∃ c'', Reach H s c'' ∧ P c'' := by
  refine reach_call hs hnext hin hok hst hd (by simp [zr]) ?_
  have hcall := call_call 0x21289 next hc hok hst hd hz
  refine wipe_spec H (afterCall s 0x21289 next) (d - 8) rfl hcall (fun c' ⟨x, hx, h0⟩ => ?_)
  subst hx
  rw [ret_after]
  exact k x h0 (code_wr hc hst hd _)

end Keyproof.Proof
