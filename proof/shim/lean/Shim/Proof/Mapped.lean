import Shim.Proof.Walk
import Shim.Proof.Step

/-!
# The tables in force say what the model takes them to (`Mapped`), from the rest of the invariant

Before the shim's CR3 they are stage 0's, which nothing the shim stores touches (`mapped_s0`); after it, the shim's, which are what
step 4 wrote (`mapped_shim`).  So `Inv.mapped` follows from the memory, the shared bytes and CR3 (`mapped_of`).
-/

namespace Shim.Proof
open Shim Snpfw Stage0

set_option autoImplicit false

theorem word_congr' {m m' : UInt64 → UInt8} {a : Nat} (h : ∀ i < 8, m (.ofNat (a + i)) = m' (.ofNat (a + i))) : word m a = word m' a := by
  unfold word
  simp only [List.range, List.range.loop, List.foldr, h _ (by decide : 0 < 8), h _ (by decide : 1 < 8), h _ (by decide : 2 < 8),
    h _ (by decide : 3 < 8), h _ (by decide : 4 < 8), h _ (by decide : 5 < 8), h _ (by decide : 6 < 8), h _ (by decide : 7 < 8)]

theorem mapped_s0 {H : Hw} {s0 s : S} (hs : SF H s0)
    (hm : ∀ x : UInt64, 0x800000 ≤ x.toNat → x.toNat < 0x806000 → s.st.mem x = s0.st.mem x)
    (hcr3 : s.cr3 = s0.cr3) (hsh : s.st.shared = s0.st.shared) : Mapped H s := by
  intro x hx
  have e : ∀ a, 0x800000 ≤ a → a + 8 ≤ 0x806000 → word s.st.mem a = word s0.st.mem a := fun a h1 h2 =>
    word_congr' fun i hi => hm _ (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega)
  have t : Stage0.Tables H.cpos s.st.mem := ⟨by rw [e _ (by decide) (by decide)]; exact hs.tables.l4,
    fun i hi => by rw [e _ (by omega) (by omega)]; exact hs.tables.l3 i hi,
    fun k hk => by rw [e _ (by omega) (by omega)]; exact hs.tables.l2 k hk⟩
  have hc : (UInt32.ofNat (s.cr3.toNat % 2 ^ H.cpos)) = 0x800000 := by
    rw [hcr3, hs.cr3]
    have : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hs.cpos.1
    have h8 : (0x800000 : UInt64).toNat = 0x800000 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega : 0x800000 < 2 ^ H.cpos)]; rfl
  rw [hc, walk_stage0 hs.cpos.1 t hx, hsh]
  congr 3
  rw [Bool.eq_iff_iff, decide_eq_true_eq, hs.shared x hx]

theorem tbPatched_done (k : Nat) (hk : k < 2048) : tbPatched tbDone k = decide (SharedRegion (0x200000 * k)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]; unfold tbPatched tbDone SharedRegion ramEnd; simp; omega

theorem tbWord_pd (c k : Nat) (hk : k < 2048) :
    tbWord c tbDone (0x12000 + 8 * k) = 0xE3 + 0x200000 * k + if SharedRegion (0x200000 * k) then 0 else 2 ^ c := by
  unfold tbWord
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only
  rw [if_pos (by unfold tbDone; omega), show (0x12000 + 8 * k - 0x12000) / 8 = k by omega, tbPatched_done k hk]
  by_cases h : SharedRegion (0x200000 * k) <;> simp [h]

theorem tbWord_lt {c : Nat} (hc : c < 52) (t a : Nat) : tbWord c t a < 2 ^ 64 := by
  have hp : 2 ^ c < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hc
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have h52 : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  rw [h64]; rw [h52] at hp
  unfold tbWord
  by_cases h1 : a = 0x10000
  · rw [if_pos h1]; split <;> omega
  rw [if_neg h1]
  by_cases h2 : 0x11000 ≤ a ∧ a < 0x11020
  · rw [if_pos h2]; split <;> omega
  rw [if_neg h2]
  by_cases h3 : 0x12000 ≤ a ∧ a < 0x16000
  · rw [if_pos h3]
    have hb : ∀ b : Bool, (if b = true then 0 else 2 ^ c) ≤ 2 ^ c := by intro b; cases b <;> simp
    have := hb (tbPatched t ((a - 0x12000) / 8))
    simp only
    generalize (if tbPatched t ((a - 0x12000) / 8) = true then 0 else 2 ^ c) = z at this ⊢
    split <;> omega
  rw [if_neg h3]; omega

set_option maxRecDepth 65536 in
/-- The shim's tables, as step 4 left them, walk to the identity. -/
theorem mapped_shim {H : Hw} {s : S} (hc : 32 ≤ H.cpos ∧ H.cpos < 52)
    (hm : ∀ x : UInt64, 0x10000 ≤ x.toNat → x.toNat < 0x16000 → s.st.mem x = wb (tbWord H.cpos tbDone (x.toNat / 8 * 8)) (x.toNat % 8))
    (hcr3 : s.cr3 = 0x10000 ||| cbit H.cpos) (hsh : s.st.shared = fun x => decide (SharedRegion x.toNat)) : Mapped H s := by
  have hp : 2 ^ H.cpos < 2 ^ 52 := Nat.pow_lt_pow_right (by decide : 1 < 2) hc.2
  have hp2 : 2 ^ 32 ≤ 2 ^ H.cpos := Nat.pow_le_pow_right (by decide) hc.1
  have w : ∀ a, 0x10000 ≤ a → a + 8 ≤ 0x16000 → a % 8 = 0 → word s.st.mem a = tbWord H.cpos tbDone a := fun a h1 h2 h3 => by
    refine word_wb ?_ fun i hi => ?_
    · exact tbWord_lt hc.2 _ _
    · rw [hm _ (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : a + i < 2 ^ 64), show (a + i) / 8 * 8 = a by omega, show (a + i) % 8 = i by omega]
  have t : ShimTables H.cpos s.st.mem := ⟨by rw [w _ (by decide) (by decide) (by decide)]; unfold tbWord tbDone; simp,
    fun i hi => by
      rw [w _ (by omega) (by omega) (by omega)]; unfold tbWord tbDone
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), show (0x11000 + 8 * i - 0x11000) / 8 = i by omega],
    fun k hk => by rw [w _ (by omega) (by omega) (by omega)]; exact tbWord_pd _ k hk⟩
  intro x hx
  have e : UInt32.ofNat (s.cr3.toNat % 2 ^ H.cpos) = 0x10000 := by
    rw [hcr3, UInt64.toNat_or, show (0x10000 : UInt64).toNat = 0x10000 from rfl]
    unfold cbit
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 2 ^ H.cpos < 2 ^ 64),
      Nat.or_two_pow_eq_add_of_lt (by omega : 0x10000 < 2 ^ H.cpos), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [e, walk_shim hc.1 t hx, hsh]


section
variable {c : Nat} {m0 : UInt64 → UInt8} {x : UInt64} (h : 0x10000 ≤ x.toNat ∧ x.toNat < 0x16000)
include h

/-- One layer after step 4, at a byte of the tables. -/
syntax "tstep" : tactic
macro_rules
  | `(tactic| tstep) => `(tactic| rw [ovl_out (by (try simp only [TakeC.lo, TakeC.hi, kernelAt, validEnd_eq, wipeEndAt, low, stkTop, blobAt]); omega)])

theorem mTbD_t : mTb c m0 tbDone x = wb (tbWord c tbDone (x.toNat / 8 * 8)) (x.toNat % 8) := by unfold mTb; rw [if_pos h]
theorem m4_t : m4 c m0 x = mTb c m0 tbDone x := by unfold m4; tstep
theorem mR1_t (n : Nat) : mR1 c m0 n x = mTb c m0 tbDone x := by
  unfold mR1 zr; tstep; exact m4_t h
theorem mR2_t (n : Nat) : mR2 c m0 n x = mTb c m0 tbDone x := by
  unfold mR2 zr; tstep; exact mR1_t h _
theorem mR3_t (n : Nat) : mR3 c m0 n x = mTb c m0 tbDone x := by
  unfold mR3 zr; tstep; exact mR2_t h _
theorem mR4_t (n : Nat) : mR4 c m0 n x = mTb c m0 tbDone x := by
  unfold mR4 zr; tstep; exact mR3_t h _
theorem m5_t : m5 c m0 x = mTb c m0 tbDone x := mR4_t h _
theorem mT5_t {t : TakeC} (ht : t ≠ .low) (n : Nat) : mT5 c m0 t n x = mTb c m0 tbDone x := by
  cases t
  · exact absurd rfl ht
  · exact mR1_t h n
  · exact mR2_t h n
  · exact mR3_t h n
  · exact mR4_t h n
theorem mW_t : mW c m0 x = mTb c m0 tbDone x := by unfold mW; tstep; exact m5_t h
theorem stkOv_t {w : Nat × Nat × Nat} {m : UInt64 → UInt8} : stkOv w m x = m x := by unfold stkOv; tstep; tstep; tstep

/-- **After step 4, the tables are what it wrote**, at every point of step 5 (the last step's too: `mE`). -/
theorem memAt_t {p : Pt} (hp : p.valid = true) (h1 : 0x15D < posOf p) (h2 : posOf p ≤ 0x1DA) :
    memAt c p m0 x = wb (tbWord c tbDone (x.toNat / 8 * 8)) (x.toNat % 8) := by
  rw [memAt_of h2, stkOv_t h, ← mTbD_t (m0 := m0) h]
  induction p with
  | main o =>
    simp only [posOf] at h1 h2
    simp only [phaseMem, mainMem]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    by_cases g1 : o ≤ 0x16D
    · rw [if_pos g1]
    rw [if_neg g1]
    by_cases g2 : o ≤ 0x184
    · rw [if_pos g2]; exact m4_t h
    rw [if_neg g2]
    by_cases g3 : o ≤ 0x195
    · rw [if_pos g3]; exact mR1_t h _
    rw [if_neg g3]
    by_cases g4 : o ≤ 0x1A6
    · rw [if_pos g4]; exact mR2_t h _
    rw [if_neg g4]
    by_cases g5 : o ≤ 0x1B7
    · rw [if_pos g5]; exact mR3_t h _
    rw [if_neg g5]
    by_cases g6 : o ≤ 0x1CD
    · rw [if_pos g6]; exact m5_t h
    rw [if_neg g6]; exact mW_t h
  | take t k o | pv t k o _ | zpage t k o =>
    have ht : t ≠ .low := by rintro rfl; simp [posOf, TakeC.at] at h1
    exact mT5_t h ht _
  | psc cc k o =>
    cases cc with
    | take t =>
      have ht : t ≠ .low := by rintro rfl; simp [posOf, TakeC.at] at h1
      exact mT5_t h ht _
    | share c => cases c <;> simp [posOf, ShareC.at] at h1
  | msr cc k o =>
    cases cc with
    | psc cc =>
      cases cc with
      | take t =>
        have ht : t ≠ .low := by rintro rfl; simp [posOf, TakeC.at] at h1
        exact mT5_t h ht _
      | share c => cases c <;> simp [posOf, ShareC.at] at h1
    | ghcb => simp [posOf] at h1
  | share c => cases c <;> simp [posOf, ShareC.at] at h1
  | puts | putc | io | exit => exact m5_t h
  | refuse q cd o ih =>
    simp only [Pt.valid, Bool.and_eq_true] at hp
    exact ih hp.1.1 h1 h2
  | _ => simp [posOf] at h1 h2 <;> omega

end

/-- **`Inv.mapped` from the rest**: the memory, the shared bytes and CR3 at a point of steps 0 to 5. -/
theorem mapped_of {H : Hw} {s0 s : S} {p : Pt} (hs : SF H s0) (hv : p.valid = true) (hp2 : posOf p ≤ 0x1DA)
    (hmem : ∀ x : UInt64, ¬ GhcbPage x → s.st.mem x = memAt H.cpos p s0.st.mem x)
    (hsh : s.st.shared = sharedAt p s0.st.shared)
    (hcr3 : s.cr3 = if 0x15D < posOf p then 0x10000 ||| cbit H.cpos else s0.cr3) : Mapped H s := by
  by_cases h : 0x15D < posOf p
  · rw [if_pos h] at hcr3
    refine mapped_shim hs.cpos (fun x h1 h2 => ?_) hcr3 (by rw [hsh]; unfold sharedAt; rw [if_pos h])
    rw [hmem x (ghcb_out (by unfold ghcb; omega)), memAt_t ⟨h1, h2⟩ hv h hp2]
  · rw [if_neg h] at hcr3
    refine mapped_s0 hs (fun x h1 h2 => ?_) hcr3 (by rw [hsh]; unfold sharedAt; rw [if_neg h])
    rw [hmem x (ghcb_out (by unfold ghcb; omega)), memAt_q (by unfold Quiet; omega) hv hp2]

end Shim.Proof
