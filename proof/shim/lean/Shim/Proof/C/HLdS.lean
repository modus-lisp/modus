import Shim.Proof.C.HLdA

/-!
# C: the host twins, the loads of STOP

With STOP armed only the two shared regions are shared, so a load below 0xC000000 is of private bytes: STOP's words, its stack,
its strings and its table of digits.
-/

namespace Shim.Proof.C
open Shim Shim.Proof Snpfw

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {H : Hw} {sa s s' : S} {next : UInt64}

theorem nsh_S (hA : Armed H s) {x : UInt64} (hx : x.toNat < 0xC000000) : s.st.shared x = false :=
  hA.unshared (by unfold SharedRegion; omega)

theorem ldS_range (hA : Armed H s) {A : UInt64} {n : Nat} {e2 : List Keyproof.Acc}
    (hl : s'.log = s.log ++ recs s (ldAt A n ++ e2)) (hw : ∀ x ∈ e2, x.write = true) (h : A.toNat + n ≤ 0xC000000) :
    LdP s s' :=
  ldp_range hl hw (nsh_range (lo := 0) (hi := 0xC000000) (by omega) h (by decide) fun _ _ h2 => nsh_S hA h2)

/-- What STOP's invariant says at `pc`. -/
theorem atS (h : Shim.Stop.StopInv H sa s) {pc : Nat} (hr : s.rip = .ofNat pc) (hpc : pc < 2 ^ 64) :
    Armed H s ∧ Shim.Stop.Base H sa s ∧ ∃ l, Shim.Stop.Stk s l ∧ l.length ≤ 3 ∧ Shim.Stop.At pc l s := by
  obtain ⟨hb, l, hk, hl, ha⟩ := h
  rw [hr, tn hpc] at ha
  exact ⟨hb.armed, hb, l, hk, hl, ha⟩

theorem stk_rsp {l : List Nat} (hk : Shim.Stop.Stk s l) (hl : l.length ≤ 3) :
    ∃ b, (b = 0x1FFD8 ∨ b = 0x1FFD0) ∧ s.reg 4 = .ofNat (b - 8 * l.length) := by
  obtain ⟨b, hb, e, -⟩ := hk; exact ⟨b, hb, e⟩

/-- A load of `[RIP + disp]`. -/
theorem ldS_rel {w : Keyproof.W} {d : Nat} {disp : UInt64} {pc len : Nat} (hA : Armed H s) (hr : s.rip = .ofNat pc)
    (hb : pc + len + disp.toNat + 8 ≤ 0xC000000)
    (hx : exec H (s.rip + .ofNat len) s (.k (.mov w (.reg d) (.mem ⟨none, none, disp, true⟩))) = some s') : LdP s s' := by
  refine ldS_range hA (log_movld hx) (by simp) ?_
  have e : s.kc.ea (s.rip + .ofNat len) ⟨none, none, disp, true⟩ = .ofNat (pc + len + disp.toNat) := by
    simp only [Keyproof.C.ea, S.kc, hr]
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [e, tn (by omega)]
  have : w.bits / 8 ≤ 8 := by cases w <;> decide
  omega

/-- A load of `[RSP + disp]`, the stack STOP is on. -/
theorem ldS_rsp {w : Keyproof.W} {d : Nat} {disp : UInt64} {l : List Nat} (hA : Armed H s) (hk : Shim.Stop.Stk s l)
    (hl : l.length ≤ 3) (hd : disp.toNat ≤ 8)
    (hx : exec H next s (.k (.mov w (.reg d) (.mem ⟨some 4, none, disp, false⟩))) = some s') : LdP s s' := by
  refine ldS_range hA (log_movld hx) (by simp) ?_
  obtain ⟨b, hb, e⟩ := stk_rsp hk hl
  have e2 : s.kc.ea next ⟨some 4, none, disp, false⟩ = .ofNat (b - 8 * l.length + disp.toNat) := by
    simp only [Keyproof.C.ea, S.kc, e]
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [e2, tn (by omega)]
  have : w.bits / 8 ≤ 8 := by cases w <;> decide
  omega

theorem log_incm {inc : Bool} {w : Keyproof.W} {a : Keyproof.Addr}
    (h : exec H next s (.k (.incdec inc w (.mem a))) = some s') :
    ∃ e2, (∀ x ∈ e2, x.write = true) ∧ s'.log = s.log ++ recs s (ldAt (s.kc.ea next a) (w.bits / 8) ++ e2) := by
  simp only [exec, isSse, Bool.false_and, Bool.false_eq_true, if_false] at h
  obtain ⟨⟨c, e⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Keyproof.exec] at h2
  obtain ⟨⟨v, e1⟩, hg, h2⟩ := obind_some h2
  obtain ⟨⟨c3, e3⟩, hq, h2⟩ := obind_some h2
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h2
  simp only [Keyproof.C.get] at hg
  rw [ld_ldAt hg] at h2
  refine ⟨e3, Keyproof.put_writes hq, ?_⟩
  rw [← h2.2]; rfl

/-- 0x19713, `INC qword [RIP + 758]`: STOP's count of events. -/
theorem ldS_inc {pc len : Nat} {disp : UInt64} (hA : Armed H s) (hr : s.rip = .ofNat pc)
    (hb : pc + len + disp.toNat + 8 ≤ 0xC000000)
    (hx : exec H (s.rip + .ofNat len) s (.k (.incdec true .q (.mem ⟨none, none, disp, true⟩))) = some s') : LdP s s' := by
  obtain ⟨e2, hw, hl⟩ := log_incm hx
  refine ldS_range hA hl hw ?_
  have e : s.kc.ea (s.rip + .ofNat len) ⟨none, none, disp, true⟩ = .ofNat (pc + len + disp.toNat) := by
    simp only [Keyproof.C.ea, S.kc, hr]
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [e, tn (by omega)]
  simp [Keyproof.W.bits]; omega

/-- A return in STOP: its stack. -/
theorem ldS_ret {l : List Nat} (hA : Armed H s) (hk : Shim.Stop.Stk s l) (hl : l.length ≤ 3)
    (hx : exec H next s (.k .ret) = some s') : LdP s s' := by
  refine ldS_range hA (log_ret hx).1 (by simp) ?_
  obtain ⟨b, hb, e⟩ := stk_rsp hk hl
  rw [e, tn (by omega)]; omega

/-- A `MOVZX r32, byte [base]` (or `[base + index]`) of an address below 0xC000000. -/
theorem ldS_movzx {d : Nat} {a : Keyproof.Addr} (hA : Armed H s) (hb : (s.kc.ea next a).toNat < 0xC000000)
    (hx : exec H next s (.movzx d (.mem a)) = some s') : LdP s s' :=
  ldS_range hA (log_movzx hx) (by simp) (by omega)

theorem ea_rsi {next : UInt64} : s.kc.ea next ⟨some 6, none, 0, false⟩ = s.reg 6 := by
  simp [Keyproof.C.ea, S.kc]

theorem ea_digits {next : UInt64} (h2 : s.reg 2 = 0x19A20) (h0 : (s.reg 0).toNat < 16) :
    (s.kc.ea next ⟨some 2, some (0, 1), 0, false⟩).toNat < 0xC000000 := by
  simp only [Keyproof.C.ea, S.kc, h2]
  simp [UInt64.toNat_add, UInt64.toNat_mul]
  omega

end Shim.Proof.C
