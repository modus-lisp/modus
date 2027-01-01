import Shim.Proof.A3d

/-! # STOP armed from LIDT on (`armed_of_inv`): Closure's `inv_armed`, from the invariant -/

namespace Shim.Proof
open Shim Snpfw

set_option autoImplicit false

theorem sse0_bits : ∀ (i : Nat) (hi : i < 64) (b : Bool), ((b && !(12#64)[i] || (2#64)[i]) && (12#64)[i]) = (0#64)[i] := by
  decide
theorem sse0 (x : UInt64) : ((x &&& ~~~0xC) ||| 2) &&& 0xC = 0 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not, BitVec.getElem_and, BitVec.getElem_or,
    BitVec.getElem_not, UInt64.toBitVec_ofNat]
  exact sse0_bits i hi _
theorem sse4 (x : UInt64) : (x ||| 0x600) &&& 0x200 ≠ 0 := by
  intro h
  have := congrArg (fun y : UInt64 => y.toBitVec[9]) h
  simp at this

theorem wipe_bytes : ∀ i < 8, Bytes.byte (0x2A18 + i) = wb 0 i := by decide +kernel
theorem stopping_bytes : ∀ i < 8, Bytes.byte (0x2A10 + i) = wb 0 i := by decide +kernel

theorem m3_code' {m0 : UInt64 → UInt8} {x : UInt64} (h1 : 0x18000 ≤ x.toNat) (h2 : x.toNat < 0x1C000) :
    m3 m0 x = Bytes.byte (x.toNat - 0x17000) := by
  unfold m3 mC
  rw [ovl_out (by omega)]
  unfold m3b mZ zr
  rw [ovl_out (by omega)]
  unfold m3a mS
  rw [ovl_out (by omega)]
  unfold m2 mL
  rw [ovl_in (by omega)]
  rw [show 0x1000 + (x.toNat - 0x18000) = x.toNat - 0x17000 by omega]

theorem m4_code {c : Nat} {m0 : UInt64 → UInt8} {x : UInt64} (h1 : 0x18000 ≤ x.toNat) (h2 : x.toNat < 0x1C000) :
    m4 c m0 x = if x.toNat = 0x1A225 then 0x8B else Bytes.byte (x.toNat - 0x17000) := by
  unfold m4 ovl
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]; unfold mTb; rw [if_neg (by omega)]; exact m3_code' h1 h2

theorem m4_sec {c : Nat} {m0 : UInt64 → UInt8} {x : UInt64} (h1 : 0x811000 ≤ x.toNat) (h2 : x.toNat < 0x812000) :
    m4 c m0 x = 0 := by
  unfold m4; rw [ovl_out (by omega)]; unfold mTb; rw [if_neg (by omega)]
  unfold m3 mC; rw [ovl_out (by omega)]; unfold m3b mZ zr; rw [ovl_in (by omega)]

/-- The tables' words as step 4 left them are `tableWord`'s. -/
theorem tbWord_done (c a : Nat) (h : 0x10000 ≤ a ∧ a < 0x16000) (ha : a % 8 = 0) : tbWord c tbDone a = tableWord c a := by
  unfold tbWord tableWord
  by_cases h1 : a = 0x10000
  · rw [if_pos h1, if_pos h1, if_pos (by unfold tbDone; omega)]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : 0x11000 ≤ a ∧ a < 0x11020
  · rw [if_pos h2, if_pos h2, if_pos (by unfold tbDone; omega)]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : 0x12000 ≤ a ∧ a < 0x16000
  · rw [if_pos h3, if_pos h3]; simp only
    rw [if_pos (by unfold tbDone; omega), tbPatched_done _ (by omega)]
    simp only [decide_eq_true_eq]
  · rw [if_neg h3, if_neg h3]

variable {H : Hw} {s0 s : S}

theorem posOf_late_cases {p : Pt} (hv : p.valid = true) (hp : 0x1CD < posOf p) :
    p = .main 0x1D5 ∨ p = .main 0x1DA ∨ p.isTail = true := by
  induction p with
  | main o =>
    simp only [Pt.valid, mainOffs, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [posOf] at hp; simp only [Pt.main.injEq, Pt.isTail, Bool.false_eq_true, or_false]; omega
  | refuse q cd o ih =>
    exfalso
    simp only [Pt.valid, Bool.and_eq_true] at hv
    obtain ⟨⟨hq, hr⟩, -⟩ := hv
    simp only [posOf] at hp
    cases q with
    | main o => simp [RefuseFrom] at hr; simp only [posOf] at hp; omega
    | pv t => cases t <;> simp [posOf, TakeC.at] at hp
    | psc c => cases c with
      | take t => cases t <;> simp [posOf, TakeC.at] at hp
      | share c => cases c <;> simp [posOf, ShareC.at] at hp
    | io => simp [posOf] at hp
    | _ => simp [RefuseFrom] at hr
  | tail | kmov | kzero => simp [Pt.isTail]
  | take t | pv t | zpage t => cases t <;> simp [posOf, TakeC.at] at hp
  | share c => cases c <;> simp [posOf, ShareC.at] at hp
  | psc c => cases c with
    | take t => cases t <;> simp [posOf, TakeC.at] at hp
    | share c => cases c <;> simp [posOf, ShareC.at] at hp
  | msr c => cases c with
    | psc c => cases c with
      | take t => cases t <;> simp [posOf, TakeC.at] at hp
      | share c => cases c <;> simp [posOf, ShareC.at] at hp
    | ghcb => simp [posOf] at hp
  | _ => simp [posOf] at hp

theorem vAt_full {p : Pt} (hv : p.valid = true) (hp : 0x1CD < posOf p) (u : TakeC) : vAt p u = u.hi - u.lo := by
  rcases posOf_late_cases hv hp with rfl | rfl | ht
  · cases u <;> simp [vAt, TakeC.rank]
  · cases u <;> simp [vAt, TakeC.rank]
  · cases p <;> simp [Pt.isTail] at ht <;> cases u <;> simp [vAt, TakeC.rank]

/-- Once step 5 has taken all its ranges: every page of RAM from 1 MB but the shared regions is validated. -/
theorem rmp_full (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) (hfull : ∀ u : TakeC, vAt p u = u.hi - u.lo) {x : UInt64}
    (h1 : kernelAt ≤ x.toNat) (h2 : x.toNat < ramEnd) (h3 : ¬ SharedRegion x.toNat) : s.st.rmp (pageOf x) = true := by
  rw [hI.rmp]
  have hpg := pageOf_toNat x
  have tk : ∀ u : TakeC, u ∈ takes → u.lo ≤ (pageOf x).toNat → (pageOf x).toNat < u.hi →
      rmpAt p s0.st.rmp (pageOf x) = true := fun u hu hl hh => by
    unfold rmpAt
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
    refine .inr ⟨by rw [hpg]; omega, u, hu, hl, ?_⟩
    rw [hfull u]; cases u <;> simp [TakeC.lo, TakeC.hi] at hh ⊢ <;> omega
  unfold SharedRegion at h3; unfold ramEnd at h2 h3
  by_cases g1 : x.toNat < 0x800000
  · exact tk .r1 (by simp [takes]) (by rw [hpg]; simp [TakeC.lo, kernelAt] at *; omega) (by rw [hpg]; simp [TakeC.hi]; omega)
  by_cases g2 : x.toNat < 0x812000
  · unfold rmpAt; rw [(hs.pages _).mpr (.inl ⟨by rw [hpg]; omega, .inr ⟨by rw [hpg]; omega, by rw [hpg]; omega⟩⟩)]; rfl
  by_cases g3 : x.toNat < blobAt
  · exact tk .r2 (by simp [takes]) (by rw [hpg]; simp [TakeC.lo]; omega) (by rw [hpg]; simp [TakeC.hi]; omega)
  by_cases g4 : x.toNat < 0x3710000
  · unfold rmpAt; rw [(hs.pages _).mpr (.inr ⟨by rw [hpg]; omega, by rw [hpg]; unfold blobAt at *; omega, by rw [hpg, validEnd_eq]; omega⟩)]; rfl
  by_cases g5 : x.toNat < 0xC000000
  · exact tk .r3 (by simp [takes]) (by rw [hpg]; simp [TakeC.lo, validEnd_eq]; omega) (by rw [hpg]; simp [TakeC.hi]; omega)
  · exact tk .r4 (by simp [takes]) (by rw [hpg]; simp [TakeC.lo]; omega) (by rw [hpg]; simp [TakeC.hi]; omega)

/-- **STOP is armed at every point after LIDT** (Closure's `inv_armed`). -/
theorem armed_of_inv (hs : SF H s0) {p : Pt} (hI : Inv H s0 p s) (hp : 0x170 < posOf p) : Armed H s := by
  have hv := hI.valid
  have hmem : ∀ x : Nat, (x < 0x100000 ∨ (0x811000 ≤ x ∧ x < 0x812000 ∧ p.isTail = false)) →
      s.st.mem (.ofNat x) = if 0x1CD < posOf p ∧ wipeEndAt ≤ x ∧ x < wipeEndAt + 8 then wb ramEnd (x - wipeEndAt)
        else m4 H.cpos s0.st.mem (.ofNat x) := fun x hx => by
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    rw [hI.mem _ (ghcb_out (by rw [e]; unfold ghcb; omega)), memAt_late hv hp (by rw [e]; exact hx), e]
  have hcpos := hs.cpos
  have hpw : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hcpos.2
  have hpw2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hcpos.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.mapped, ?_, ?_, ?_⟩
  · have := hI.idtr; rw [if_pos hp] at this; exact this
  · have := hI.gdtr; rw [if_pos (by omega)] at this; exact this
  · have := hI.tr; rw [if_pos (by omega)] at this; exact this
  · rw [hI.same.1]; exact hs.cs
  · have h0 := hI.cr0; rw [if_pos (by omega)] at h0
    have h4 := hI.cr4; rw [if_pos (by omega)] at h4
    rw [h0, h4]; exact ⟨sse0 _, sse4 _⟩
  · have := hI.cr3; rw [if_pos (by omega)] at this
    rw [this]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, show (0x10000 : UInt64).toNat = 0x10000 from rfl, cbit, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64), Nat.or_two_pow_eq_add_of_lt (by omega : 0x10000 < 2 ^ H.cpos),
      Nat.mod_eq_of_lt (by omega)]
  · intro x h1 h2
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
    rw [hI.mem _ (ghcb_out (by rw [e]; unfold ghcb; omega))]
    by_cases ht : p.isTail = true
    · rw [memAt_t_tail ht (by rw [e]; omega), e]
      unfold tableByte wb; rw [tbWord_done _ _ (by omega) (by omega)]
    · rw [memAt_t ⟨by rw [e]; omega, by rw [e]; omega⟩ hv (by omega) (posOf_le hv ht), e]
      unfold tableByte wb; rw [tbWord_done _ _ (by omega) (by omega)]
  · intro x; rw [hI.shared]; unfold sharedAt; rw [if_pos (by omega)]; simp
  · intro x hx
    rw [hmem x (.inl (by unfold stoppingAt wipeEndAt low at hx; omega)), if_neg (by unfold stoppingAt at hx; unfold wipeEndAt low at hx ⊢; omega),
      m4_code (by rw [UInt64.toNat_ofNat']; unfold stoppingAt wipeEndAt low at hx; omega)
        (by rw [UInt64.toNat_ofNat']; unfold stoppingAt wipeEndAt low at hx; omega)]
    have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; unfold stoppingAt wipeEndAt low at hx; omega
    rw [e]
  · intro g hg1 hg2
    rw [hI.rmp]; unfold rmpAt
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
    refine .inr ⟨hg1, .low, by simp [takes], by simp [TakeC.lo], ?_⟩
    rw [vAt_low hv (by omega)]; simp [TakeC.lo]; exact hg2
  · by_cases hw : 0x1CD < posOf p
    · right
      refine ⟨?_, fun x h1 h2 => ?_⟩
      · unfold wipeEnd
        refine word_wb (by unfold ramEnd; omega) fun i hi => ?_
        rw [hmem _ (.inl (by unfold wipeEndAt low; omega)), if_pos ⟨hw, by omega, by omega⟩, show wipeEndAt + i - wipeEndAt = i by omega]
      · unfold S.ok
        have hx : x.toNat < 2 ^ 32 := by unfold ramEnd at h2; omega
        by_cases g : SharedRegion x.toNat
        · rw [hI.shared]; unfold sharedAt; rw [if_pos (by omega)]; simp [hx, g]
        · rw [rmp_full hs hI (vAt_full hv hw) h1 h2 g]; simp [hx]
    · left
      have nt : p.isTail = false := by
        cases h : p.isTail
        · rfl
        · exact absurd (posOf_tail h) (by omega)
      refine ⟨?_, fun i hi => ?_⟩
      · unfold wipeEnd
        refine word_wb (by omega) fun i hi => ?_
        rw [hmem _ (.inl (by unfold wipeEndAt low; omega)), if_neg (by omega),
          m4_code (by rw [UInt64.toNat_ofNat']; unfold wipeEndAt low; omega) (by rw [UInt64.toNat_ofNat']; unfold wipeEndAt low; omega),
          if_neg (by rw [UInt64.toNat_ofNat']; unfold wipeEndAt low; omega), UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by unfold wipeEndAt low; omega), show wipeEndAt + i - 0x17000 = 0x2A18 + i by unfold wipeEndAt low; omega]
        exact wipe_bytes i hi
      · rw [hmem _ (.inr ⟨by omega, by omega, nt⟩), if_neg (by omega),
          m4_sec (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)]

end Shim.Proof
