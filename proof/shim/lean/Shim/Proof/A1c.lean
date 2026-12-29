import Shim.Proof.A1b

/-!
# A1, step 4: the page tables, one store at a time

`mTb c m0 t` is memory after the first `t` of step 4's stores (`Points.lean`).  `tbAddr t`: where the `t`-th goes; one store
changes only its own word (`tbWord_succ`), so memory after it is memory before it but for those bytes (`mTb_succ8`, and
`mTb_succ4` for the patches, which store the high half of an entry).
-/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

/-- Where step 4's `t`-th store goes: the word's address (for the patches, the entry's; they store its high half). -/
def tbAddr (t : Nat) : Nat :=
  if t = 0 then 0x10000 else if t ≤ 4 then 0x11000 + 8 * (t - 1) else if t ≤ 2052 then 0x12000 + 8 * (t - 5)
  else if t = 2053 then 0x12300 else 0x14A00 + 8 * (t - 2054)

theorem tbAddr_eq (t : Nat) (ht : t < 2110) :
    (t = 0 ∧ tbAddr t = 0x10000) ∨ (1 ≤ t ∧ t ≤ 4 ∧ tbAddr t = 0x11000 + 8 * (t - 1)) ∨
    (5 ≤ t ∧ t ≤ 2052 ∧ tbAddr t = 0x12000 + 8 * (t - 5)) ∨ (t = 2053 ∧ tbAddr t = 0x12300) ∨
    (2054 ≤ t ∧ tbAddr t = 0x14A00 + 8 * (t - 2054)) := by
  unfold tbAddr
  by_cases h0 : t = 0
  · left; simp [h0]
  by_cases h1 : t ≤ 4
  · right; left; simp [h0, h1]; omega
  by_cases h2 : t ≤ 2052
  · right; right; left; simp [h0, h1, h2]; omega
  by_cases h3 : t = 2053
  · right; right; right; left; simp [h3]
  · right; right; right; right; simp [h0, h1, h2, h3]; omega

theorem tbPatched_succ {t j : Nat} (h : ¬ (t = 2053 ∧ j = 0x60) ∧ ¬ (2054 ≤ t ∧ j = 1344 + (t - 2054))) :
    tbPatched (t + 1) j = tbPatched t j := by
  unfold tbPatched
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem tbWord_succ (c : Nat) {t b : Nat} (ht : t < 2110) (hb : b ≠ tbAddr t) (hb8 : b % 8 = 0) :
    tbWord c (t + 1) b = tbWord c t b := by
  have ha := tbAddr_eq t ht
  unfold tbWord
  by_cases h1 : b = 0x10000
  · rw [if_pos h1, if_pos h1]; split <;> split <;> first | rfl | omega
  rw [if_neg h1, if_neg h1]
  by_cases h2 : 0x11000 ≤ b ∧ b < 0x11020
  · rw [if_pos h2, if_pos h2]; split <;> split <;> first | rfl | omega
  rw [if_neg h2, if_neg h2]
  by_cases h3 : 0x12000 ≤ b ∧ b < 0x16000
  · rw [if_pos h3, if_pos h3]; simp only
    rw [tbPatched_succ (by omega)]
    generalize (if tbPatched t ((b - 0x12000) / 8) = true then 0 else 2 ^ c) = z
    split <;> split <;> first | rfl | omega
  rw [if_neg h3, if_neg h3]


theorem tbAddr_in {t : Nat} (ht : t < 2110) : tbAddr t % 8 = 0 ∧ 0x10000 ≤ tbAddr t ∧ tbAddr t + 8 ≤ 0x16000 := by
  rcases tbAddr_eq t ht with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

/-- Memory after one more of step 4's quadword stores. -/
theorem mTb_succ8 (c : Nat) (m0 : UInt64 → UInt8) {t : Nat} (ht : t < 2110) (x : UInt64) :
    mTb c m0 (t + 1) x = if (x - .ofNat (tbAddr t)).toNat < 8 then wb (tbWord c (t + 1) (tbAddr t)) (x - .ofNat (tbAddr t)).toNat
      else mTb c m0 t x := by
  obtain ⟨a8, a1, a2⟩ := tbAddr_in ht
  have hA : (UInt64.ofNat (tbAddr t)).toNat = tbAddr t := by rw [UInt64.toNat_ofNat']; omega
  by_cases h : (x - UInt64.ofNat (tbAddr t)).toNat < 8
  · rw [if_pos h]
    have h' := (sub_toNat_lt (by rw [hA]; omega)).mp h
    rw [hA] at h'
    rw [sub_toNat_eq (by rw [hA]; omega), hA]
    unfold mTb; rw [if_pos (by omega), show x.toNat / 8 * 8 = tbAddr t by omega, show x.toNat % 8 = x.toNat - tbAddr t by omega]
  · rw [if_neg h]
    have h' : ¬ (tbAddr t ≤ x.toNat ∧ x.toNat < tbAddr t + 8) := by
      rw [← hA]; exact fun g => h ((sub_toNat_lt (by rw [hA]; omega)).mpr g)
    unfold mTb
    split
    · rw [tbWord_succ c ht (by omega) (by omega)]
    · rfl


variable {H : Hw} {s0 s s' : S}

/-- One of step 4's quadword stores of RAX to a table word, from `main o` to `main o'`. -/
theorem a1_tbstore {o o' t : Nat} (ht : t < 2053) (hs : SF H s0) (hI : Inv H s0 (.main o) s) (hk : Known H (.run s) (.run s'))
    (hdec : ∀ f, decode (.ofNat (blobAt + o)) (ov f (codeAt o)) =
      some (.k (.mov .q (.mem ⟨none, none, .ofNat (tbAddr t), false⟩) (.reg 0)), 8))
    (ho : o + 16 ≤ 0xFFE8) (hpo : 0x2B < o ∧ o ≤ 0x140) (ho' : o' = o + 8) (hvo : (Pt.main o').valid = true)
    (hpos : ∀ b ∈ [0x14, 0x1F, 0x15D, 0x160, 0x16D, 0x170], b < o' ↔ b < o)
    (hv : (s.reg 0).toNat = tbWord H.cpos (t + 1) (tbAddr t))
    (hstk : stkAt (.main o') = stkAt (.main o))
    (hm : phaseMem H.cpos s0.st.mem (.main o) = mTb H.cpos s0.st.mem t)
    (hm' : phaseMem H.cpos s0.st.mem (.main o') = mTb H.cpos s0.st.mem (t + 1))
    (hR : ∀ s : S, RegsAt H s0 (.main o') s) (hk' : kOf (.main o') = kOf (.main o)) (hr : rmpAt (.main o') s0.st.rmp = rmpAt (.main o) s0.st.rmp)
    (hsec : secAt (.main o') = secAt (.main o)) :
    Inv H s0 (.main o') s' := by
  subst ho'
  have hd := decode_main hs hI (by simp [posOf]; omega) hI.rip ho hdec
  have he := known_exec hd (by intro q; simp) hk
  obtain ⟨a8, a1, a2⟩ := tbAddr_in (show t < 2110 by omega)
  have ea : ∀ i < 8, (UInt64.ofNat (tbAddr t) + UInt64.ofNat i).toNat = tbAddr t + i := fun i hi => by
    rw [u64_ofNat_add, UInt64.toNat_ofNat']; omega
  have hp : ∀ i < 8, s.priv (UInt64.ofNat (tbAddr t) + .ofNat i) = true := fun i hi =>
    priv_low hs hI (by simp [posOf]; omega) (by rw [ea i hi]; omega)
  exec_simp at he
  simp only [Keyproof.C.ea, Bool.false_eq_true, ite_false, if_false] at he
  have hz : ((0 : UInt64) + 0 + 0 + UInt64.ofNat (tbAddr t)) = UInt64.ofNat (tbAddr t) := by simp
  rw [hz] at he
  rw [st_some (fun i hi => ⟨ok_priv (hp i hi), by rw [ea i hi]; unfold Keyproof.codePage; omega⟩)] at he
  simp at he
  subst he
  refine inv_store hs hI (fun x hx => ?_) (by simp [posOf]; omega) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, fun r hr => ?_⟩ hvo ?_ ?_ ?_ (hR _) hr
    (by unfold sharedAt; rw [if_neg (show ¬ (0x15D < posOf (.main (o + 8))) by simp [posOf]; omega), if_neg (show ¬ (0x15D < posOf (.main o)) by simp [posOf]; omega)]) hk' rfl hsec
    (intr_keep hs hI rfl) (df_keep hs hI rfl) (by simpa [posOf] using hpos)
  · rw [after_store8, memAt_of (by simp [posOf]; omega), hstk, hm']
    by_cases g : x.toNat < stkTop - 24 ∨ stkTop ≤ x.toNat
    · rw [stkOv_out _ _ g, mTb_succ8 _ _ (by omega)]
      split
      · rename_i h
        unfold wb; rw [hv]
      · rw [hI.mem x hx, memAt_of (by simp [posOf]; omega), stkOv_out _ _ g, hm]
    · have hn : ¬ (x - UInt64.ofNat (tbAddr t)).toNat < 8 := fun h => by
        have := (sub_toNat_lt (by rw [UInt64.toNat_ofNat']; omega)).mp h
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; unfold stkTop at g; omega
      rw [if_neg hn, hI.mem x hx, memAt_of (by simp [posOf]; omega)]
      exact stkOv_in _ _ _ (by omega)
  · obtain ⟨acc, hacc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hacc
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have := hp j (List.mem_range.mp hj); unfold S.priv at this; simp at this; exact this.1.2
  · show s.rip + 8 = _; rw [hI.rip]; simp only [addrOf]; rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, u64_ofNat_add]; rfl
  · intro _; exact hI.rsp (by simp; omega)
  · intro _ _; exact hI.r15 (by simp [posOf]; omega) (by simp [posOf]; omega)

end Shim.Proof
