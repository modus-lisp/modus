import Shim.Proof.A3f

/-! # A3: `a3_next`, the dispatch over A3's points (Closure's `a3_next`, the same statement), and `Hands` -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

variable {H : Hw} {s0 s s' : S}

namespace A3

/-- **A3**: from a point of step 5 after LIDT or of the last step, the step the model has a rule for goes to a point, or to the
kernel's first instruction as `AtKernel` says. -/
theorem a3_next {p : Pt} (hS : Start H s0) (hp : p.isA3 = true) (hI : Inv H s0 p s)
    (hk : Known H (.run s) (.run s')) : (∃ p', Inv H s0 p' s') ∨ AtKernel H s0 s' := by
  have hs := sf_of_start hS
  have hv := hI.valid
  cases p with
  | main o =>
    simp only [Pt.isA3, decide_eq_true_eq] at hp
    simp only [Pt.valid, mainOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exact .inl ⟨_, a3_0178 hs hI hk⟩
    · exact .inl ⟨_, a3_017E hs hI hk⟩
    · exact .inl ⟨_, a3_0184 hs hI hk⟩
    · exact .inl ⟨_, a3_0189 hs hI hk⟩
    · exact .inl ⟨_, a3_018F hs hI hk⟩
    · exact .inl ⟨_, a3_0195 hs hI hk⟩
    · exact .inl ⟨_, a3_019A hs hI hk⟩
    · exact .inl ⟨_, a3_01A0 hs hI hk⟩
    · exact .inl ⟨_, a3_01A6 hs hI hk⟩
    · exact .inl ⟨_, a3_01AB hs hI hk⟩
    · exact .inl ⟨_, a3_01B1 hs hI hk⟩
    · exact .inl ⟨_, a3_01B7 hs hI hk⟩
    · exact .inl ⟨_, a3_01BC hs hI hk⟩
    · exact .inl ⟨_, a3_01C3 hs hI hk⟩
    · exact .inl ⟨_, a3_01C8 hs hI hk⟩
    · exact .inl ⟨_, a3_01CD hs hI hk⟩
    · exact .inl ⟨_, a3_01D5 hs hI hk⟩
    · exact .inl ⟨_, a3_01DA hs hI hk⟩
  | tail o =>
    simp only [Pt.valid, tailOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨_, a3_9000 hs hI hk⟩
    · exact .inl ⟨_, a3_9005 hs hI hk⟩
    · exact .inl ⟨_, a3_900A hs hI hk⟩
    · exact .inl ⟨_, a3_9011 hs hI hk⟩
    · exact .inl ⟨_, a3_9013 hs hI hk⟩
    · exact .inl ⟨_, a3_901A hs hI hk⟩
    · exact .inl ⟨_, a3_9020 hs hI hk⟩
    · exact .inl ⟨_, a3_9026 hs hI hk⟩
    · exact .inl ⟨_, a3_902C hs hI hk⟩
    · exact .inl ⟨_, a3_9031 hs hI hk⟩
    · exact .inl ⟨_, a3_9034 hs hI hk⟩
    · exact .inr (a3_9039 hs hI hk)
  | kmov i =>
    simp only [Pt.valid, decide_eq_true_eq] at hv
    by_cases h : i < kernelSize
    · exact .inl ⟨_, a3_kmov hs h hI hk⟩
    · obtain rfl : i = kernelSize := by omega
      exact .inl ⟨_, a3_kmov_done hs hI hk⟩
  | kzero i =>
    simp only [Pt.valid, decide_eq_true_eq] at hv
    by_cases h : i < kzeroLen
    · exact .inl ⟨_, a3_kzero hs h hI hk⟩
    · obtain rfl : i = kzeroLen := by omega
      exact .inl ⟨_, a3_kzero_done hs hI hk⟩
  | _ => simp [Pt.isA3] at hp

end A3

namespace A3

/-- After LIDT, STOP is armed (Closure's `inv_armed`, the same statement). -/
theorem inv_armed {H : Hw} {s0 s : S} {p : Pt} (hS : Start H s0) (hI : Inv H s0 p s) (hp : 0x170 < posOf p) : Armed H s :=
  armed_of_inv (sf_of_start hS) hI hp

theorem block_len : Keyproof.Block.bytes.length ≤ 0x1000 := by decide +kernel

/-- At the kernel, private RAM is the guest's alone. -/
theorem priv_kernel {s0 s : S} (h : AtKernel H s0 s) {a : UInt64} (ha : InRam a.toNat) : s.priv a = true := by
  unfold S.priv
  have hpg := pageOf_toNat a
  have hr : s.st.rmp (pageOf a) = true := (h.pages (pageOf a)).mpr ⟨by rw [hpg]; omega, .inl (by rw [hpg]; unfold InRam at *; omega)⟩
  have hsh : s.st.shared a = false := by
    rw [Bool.eq_false_iff]; intro e; have := (h.armed.1.shared a).mp e; unfold SharedRegion InRam ramEnd at *; omega
  simp [hr, hsh]; unfold InRam at ha; omega

/-- **`Hands`**: at the kernel, the crypto block's bytes at 0x21000, and all of keyproof's `InRam` the guest's alone. -/
theorem hands : Hands := by
  intro H s0 s hS h
  have hs := sf_of_start hS
  refine ⟨fun i hi => ?_, fun a ha => priv_kernel h ha⟩
  have hl := block_len
  have e : (Keyproof.blockLo + UInt64.ofNat i).toNat = 0x21000 + i := by
    rw [show Keyproof.blockLo = UInt64.ofNat 0x21000 from rfl, u64_ofNat_add, UInt64.toNat_ofNat']; omega
  show s.st.mem _ = _
  rw [h.mem _ (priv_kernel h (by rw [e]; unfold InRam; omega)), e]
  unfold expected
  rw [if_neg (by omega), if_neg (by unfold CopyPage; omega), if_neg (by omega), if_neg (by unfold wipeEndAt low; omega),
    if_neg (by omega), if_pos (by omega), show 0x21000 + i - 0x17000 = 0xA000 + i by omega]
  exact block_bytes i hi

end A3

end Shim.Proof
