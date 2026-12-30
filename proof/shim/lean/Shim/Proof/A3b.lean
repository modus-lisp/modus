import Shim.Proof.A3a

/-! # A3: the last step, in low RAM (listing 0x9000 .., at 0x20000 ..): what it fetches, and its register steps -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

section
variable {c : Nat} {m0 : UInt64 → UInt8} {x : UInt64} (h1 : 0x20000 ≤ x.toNat) (h2 : x.toNat < 0x22000)
include h1 h2

theorem m3_code : m3 m0 x = Bytes.byte (x.toNat - 0x17000) := by
  unfold m3 mC
  rw [ovl_out (by omega)]
  unfold m3b mZ zr
  rw [ovl_out (by omega)]
  unfold m3a mS
  rw [ovl_out (by omega)]
  unfold m2 mL
  rw [ovl_in (by omega)]
  rw [show 0x1000 + (x.toNat - 0x18000) = x.toNat - 0x17000 by omega]

theorem mW_code : mW c m0 x = Bytes.byte (x.toNat - 0x17000) := by
  unfold mW; rw [ovl_out (by unfold wipeEndAt low; omega)]
  unfold m5; simp only [mT5]; unfold mR4 zr; rw [ovl_out (by simp only [TakeC.lo]; omega)]
  unfold mR3 zr; rw [ovl_out (by simp only [TakeC.lo, validEnd_eq]; omega)]
  unfold mR2 zr; rw [ovl_out (by simp only [TakeC.lo]; omega)]
  unfold mR1 zr; rw [ovl_out (by simp only [TakeC.lo, kernelAt]; omega)]
  unfold m4; rw [ovl_out (by omega)]
  unfold mTb; rw [if_neg (by omega)]
  exact m3_code h1 h2

theorem mE_code : mE c m0 x = Bytes.byte (x.toNat - 0x17000) := by
  unfold mE; rw [stkOv_out _ _ (by unfold stkTop; omega)]; exact mW_code h1 h2

theorem mK_code (i : Nat) : mK c m0 i x = Bytes.byte (x.toNat - 0x17000) := by
  unfold mK; rw [ovl_out (by unfold kernelAt; omega)]; exact mE_code h1 h2

theorem mKZ_code (i : Nat) : mKZ c m0 i x = Bytes.byte (x.toNat - 0x17000) := by
  unfold mKZ zr; rw [ovl_out (by unfold kernelAt; omega)]; exact mK_code h1 h2 _
end

/-- The last step's points. -/
def Pt.isTail : Pt → Bool
  | .tail _ | .kmov _ | .kzero _ => true
  | _ => false

theorem memAt_code {c : Nat} {m0 : UInt64 → UInt8} {p : Pt} (hp : p.isTail = true) {x : UInt64} (h1 : 0x20000 ≤ x.toNat)
    (h2 : x.toNat < 0x22000) : memAt c p m0 x = Bytes.byte (x.toNat - 0x17000) := by
  cases p <;> simp [Pt.isTail] at hp
  · rename_i o; simp only [memAt]; split
    · exact mE_code h1 h2
    · split
      · exact mK_code h1 h2 _
      · exact mKZ_code h1 h2 _
  · exact mK_code h1 h2 _
  · exact mKZ_code h1 h2 _

variable {H : Hw} {s0 s s' : S}

theorem posOf_tail {p : Pt} (hp : p.isTail = true) : posOf p = 0x1DB := by cases p <;> simp_all [Pt.isTail, posOf]

/-- The decoding at a point of the last step, from `Decoded.lean`'s `dec_l_` lemma for its offset. -/
theorem decode_tail {p : Pt} {o : Nat} {i : I} {len : Nat} (hp : p.isTail = true) (hI : Inv H s0 p s)
    (hr : s.rip = .ofNat (low o)) (ho : 0x9000 ≤ o ∧ o + 16 ≤ 0xB000)
    (hdec : ∀ f, decode (.ofNat (low o)) (ov f (codeAt o)) = some (i, len)) : decode s.rip s.fetch = some (i, len) := by
  have hf : ∀ i < 16, s.st.mem (s.rip + .ofNat i) = Bytes.byte (o + i) := fun i hi => by
    rw [hr, u64_ofNat_add]
    have hx : (UInt64.ofNat (low o + i)).toNat = low o + i := by rw [UInt64.toNat_ofNat']; unfold low; omega
    rw [hI.mem _ (ghcb_out (by rw [hx]; unfold ghcb low; omega)), memAt_code hp (by rw [hx]; unfold low; omega)
      (by rw [hx]; unfold low; omega), hx, show low o + i - 0x17000 = o + i by unfold low; omega]
  rw [decode_at hf, hr]; exact hdec _

theorem priv_tail (hs : SF H s0) {p : Pt} (hp : p.isTail = true) (hI : Inv H s0 p s) {o len : Nat}
    (hr : s.rip = .ofNat (low o)) (ho : o + len ≤ 0xB000) : ∀ k < len, s.priv (s.rip + .ofNat k) = true := fun k hk => by
  rw [hr, u64_ofNat_add]
  exact priv_low hs hI (by rw [posOf_tail hp]; decide) (by rw [UInt64.toNat_ofNat']; unfold low; omega)

/-- The rule at a step of the last step. -/
theorem known_tail {p : Pt} {i : I} {len : Nat} (hd : decode s.rip s.fetch = some (i, len)) (hi : ∀ q, i ≠ .wrcr 3 q)
    (hk : Known H (.run s) (.run s')) : exec H (s.rip + .ofNat len) s i = some s' := known_exec hd hi hk

/-- A step of the last step that changes only registers and flags: `tstep2 DEC`, as `rstep`. -/
syntax "tstep2 " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tstep2 $hdec) => `(tactic| (
      have hd := decode_tail (by rfl) hI hI.rip (by decide) $hdec
      have he := known_exec hd (by intro q; simp) hk
      exec_simp at he
      subst he
      refine inv_reg hI (by simp [S.after]) (by simp [S.after]) ⟨[], by simp [S.after], by simp⟩ (by simp [Pt.valid, tailOffs, kzeroLen]) ?_
        (fun _ => by simpa [S.after, depthOf] using hI.rsp (by simp)) (fun _ h => by simp [posOf] at h) ?_
        (by simp (config := { decide := true }) only [memAt, mKZ, mK, zr, ovl_zero, if_true, if_false])
        rfl rfl rfl rfl rfl (intr_keep hs hI (by simp [S.after])) (df_keep hs hI (by simp [S.after])) (by simp [posOf])
      · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; decide
      · have hR := hI.regs
        clear hk hd
        simp only [RegsAt, tailRegs] at hR ⊢
        simp (config := { decide := true }) only [if_true, if_false, S.after, true_and, and_true, true_implies, ite_true,
          ite_false, false_implies, implies_true] at hR ⊢
        repeat' apply And.intro
        all_goals (first | rfl | trivial | exact hR | exact hR.1 | exact hR.2 | exact hR.2.1 | exact hR.2.2 | exact hR.2.2.1 | exact hR.2.2.2 | exact hR.2.2.2.1 | exact hR.2.2.2.2 | skip)))

theorem a3_9000 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9000) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x9005) s' := by
  tstep2 (fun f => by rw [code_9000]; exact dec_l_9000 f)

theorem a3_9005 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9005) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x900A) s' := by
  tstep2 (fun f => by rw [code_9005]; exact dec_l_9005 f)
theorem a3_900A (hs : SF H s0) (hI : Inv H s0 (.tail 0x900A) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.kmov 0) s' := by
  tstep2 (fun f => by rw [code_900A]; exact dec_l_900A f)
theorem a3_9011 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9011) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x9013) s' := by
  tstep2 (fun f => by rw [code_9011]; exact dec_l_9011 f)
theorem a3_9013 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9013) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.kzero 0) s' := by
  tstep2 (fun f => by rw [code_9013]; exact dec_l_9013 f)
theorem a3_901A (hs : SF H s0) (hI : Inv H s0 (.tail 0x901A) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x9020) s' := by
  tstep2 (fun f => by rw [code_901A]; exact dec_l_901A f)
theorem a3_9020 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9020) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x9026) s' := by
  tstep2 (fun f => by rw [code_9020]; exact dec_l_9020 f)
theorem a3_9026 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9026) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x902C) s' := by
  tstep2 (fun f => by rw [code_9026]; exact dec_l_9026 f)
theorem a3_902C (hs : SF H s0) (hI : Inv H s0 (.tail 0x902C) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x9031) s' := by
  tstep2 (fun f => by rw [code_902C]; exact dec_l_902C f)
theorem a3_9031 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9031) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x9034) s' := by
  tstep2 (fun f => by rw [code_9031]; exact dec_l_9031 f)
theorem a3_9034 (hs : SF H s0) (hI : Inv H s0 (.tail 0x9034) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.tail 0x9039) s' := by
  tstep2 (fun f => by rw [code_9034]; exact dec_l_9034 f)

end Shim.Proof
