import Shim.Proof.A1f

/-! # A1: the shim's CR3 (0x15D)

The model's rule for a CR3 write (`Known.cr3`) takes the new tables' word for what is shared; the shim's tables say the two shared
regions, so that is what the model has from then on (`sharedAt`). -/

namespace Shim.Proof
open Shim Snpfw Stage0

set_option autoImplicit false

/-- The shim's tables, from memory holding what step 4 wrote. -/
theorem shimTables_of {c : Nat} {m : UInt64 → UInt8} (hc : 32 ≤ c ∧ c < 52)
    (hm : ∀ x : UInt64, 0x10000 ≤ x.toNat → x.toNat < 0x16000 → m x = wb (tbWord c tbDone (x.toNat / 8 * 8)) (x.toNat % 8)) :
    ShimTables c m := by
  have w : ∀ a, 0x10000 ≤ a → a + 8 ≤ 0x16000 → a % 8 = 0 → word m a = tbWord c tbDone a := fun a h1 h2 h3 => by
    refine word_wb ?_ fun i hi => ?_
    · exact tbWord_lt hc.2 _ _
    · rw [hm _ (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : a + i < 2 ^ 64), show (a + i) / 8 * 8 = a by omega, show (a + i) % 8 = i by omega]
  exact ⟨by rw [w _ (by decide) (by decide) (by decide)]; unfold tbWord tbDone; simp,
    fun i hi => by
      rw [w _ (by omega) (by omega) (by omega)]; unfold tbWord tbDone
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), show (0x11000 + 8 * i - 0x11000) / 8 = i by omega],
    fun k hk => by rw [w _ (by omega) (by omega) (by omega)]; exact tbWord_pd _ k hk⟩

theorem cr3_low {c : Nat} (hc : 32 ≤ c ∧ c < 52) : UInt32.ofNat ((0x10000 ||| cbit c).toNat % 2 ^ c) = 0x10000 := by
  have hp : 2 ^ c < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hc.2
  have hp2 : 2 ^ 32 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc.1
  rw [UInt64.toNat_or, show (0x10000 : UInt64).toNat = 0x10000 from rfl]
  unfold cbit
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ c < 2 ^ 64),
    Nat.or_two_pow_eq_add_of_lt (by omega : 0x10000 < 2 ^ c), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- What `Known.cr3` lets the new tables say is shared, when they are the shim's: the two shared regions. -/
theorem shared_of_tables {H : Hw} {m : UInt64 → UInt8} {sh : UInt64 → Bool} (hc : 32 ≤ H.cpos ∧ H.cpos < 52)
    (t : ShimTables H.cpos m) (ht : Tables H m (0x10000 ||| cbit H.cpos) sh) : sh = fun x => decide (SharedRegion x.toNat) := by
  funext x
  by_cases hx : x.toNat < 2 ^ 32
  · have h1 := ht.2.2.2.2 x hx
    rw [cr3_low hc, walk_shim hc.1 t hx] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h1
    cases g : sh x <;> rw [g] at h1 <;> cases g2 : decide (SharedRegion x.toNat) <;> rw [g2] at h1 <;> simp_all
  · rw [ht.2.2.2.1 x (by omega)]
    symm; simp only [decide_eq_false_iff_not]; unfold SharedRegion ramEnd; omega

variable {H : Hw} {s0 s s' : S}

/-- **MOV CR3, RAX**: the shim's tables in force, the two regions shared. -/
theorem a1_015D (hs : SF H s0) (hI : Inv H s0 (.main 0x15D) s) (hk : Known H (.run s) (.run s')) : Inv H s0 (.main 0x160) s' := by
  have hd := decode_main hs hI (by simp [posOf]) hI.rip (by decide) (fun f => by rw [code_015D]; exact dec_b_015D f)
  have h0 : s.reg 0 = 0x10000 ||| cbit H.cpos := by have := hI.regs; simp [RegsAt, mainRegs] at this; exact this
  have hmem : memAt H.cpos (.main 0x160) s0.st.mem = memAt H.cpos (.main 0x15D) s0.st.mem := by
    simp (config := { decide := true }) only [memAt, phaseMem, stkAt, mainMem, if_true, if_false]
  have hm : ∀ x : UInt64, 0x10000 ≤ x.toNat → x.toNat < 0x16000 →
      s.st.mem x = wb (tbWord H.cpos tbDone (x.toNat / 8 * 8)) (x.toNat % 8) := fun x h1 h2 => by
    rw [hI.mem x (ghcb_out (by unfold ghcb; omega)), ← hmem, memAt_t ⟨h1, h2⟩ (by simp [Pt.valid, mainOffs]) (by simp [posOf])
      (by simp [posOf])]
  have tT : ShimTables H.cpos s.st.mem := shimTables_of hs.cpos hm
  cases hk with
  | step _ hd' _ _ he =>
    rw [hd] at hd'; cases hd'
    simp [exec] at he
  | cr3 hM hd' hp ht =>
    rename_i q len sh
    rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq, I.wrcr.injEq, true_and] at hd'
    obtain ⟨rfl, rfl⟩ := hd'
    rw [h0] at ht
    have hsh := shared_of_tables hs.cpos tT ht
    subst hsh
    have r15 := hI.r15
    have hrsp := hI.rsp
    refine ⟨by simp [Pt.valid, mainOffs], ?_, fun _ => hrsp (by simp), fun _ _ => r15 (by simp [posOf]) (by simp [posOf]),
      by simp [RegsAt, mainRegs], fun x hx => by rw [hmem]; exact hI.mem x hx, hI.rmp, by simp [sharedAt, posOf], hI.trace,
      hI.host, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.same, hI.shStores, hI.secrets, ?_⟩
    · show s.rip + _ = _; rw [hI.rip]; simp only [addrOf]; rw [u64_ofNat_add]
    · exact mapped_shim hs.cpos hm (by simp [h0]) rfl
    · have := hI.cr0; simp only [posOf] at this ⊢; exact this
    · have := hI.cr4; simp only [posOf] at this ⊢; exact this
    · simp [posOf, h0]
    · have := hI.gdtr; simp only [posOf] at this ⊢; exact this
    · have := hI.tr; simp only [posOf] at this ⊢; exact this
    · have := hI.idtr; simp only [posOf] at this ⊢; exact this
    · have := hI.intr; simp only [posOf] at this ⊢; exact this
    · have := hI.df; simp only [posOf] at this ⊢; exact this
    · show secLoaded s = _; rw [hI.secLoads]; simp [secAt, posOf]

end Shim.Proof
