import A64proof.Proofs.Cmp
import A64proof.Proofs.Move

/-!
# Compares against an immediate: `cmp-imm test-imm`

`cmp-imm`: `cmp #i` for 0..4095, `cmn #-i` for -4095..-1, else the immediate into x17 and
`cmp x17`.  `test-imm`: `tst #mask` when the positive immediate is one bit or a low run of ones,
else x17 and `tst x17`.  Either way Z and N ≠ V are `CC.cmp` / `CC.test` against `sx32 imm`.
-/

namespace A64proof
open Mvmproof

/-! ## The TST bitmask -/

theorem dec_tstImm {n immr imms : Nat} (hn : n < 32) (hr : immr < 64) (hs : imms < 64) :
    decode (eTstImm n immr imms).toNat = (decodeBitMasks 1 imms immr).map fun w => .logic .ands 31 n (.imm w) := by
  unfold eTstImm
  rw [enc_toNat (by omega)]
  unfold decode
  repeat (first | rw [if_pos (by simp only [fld_def]; omega)] | rw [if_neg (by simp only [fld_def]; omega)])
  simp only [fld_def]
  have h1 : (0xF2000000 + 4194304 + immr * 65536 + imms * 1024 + n * 32 + 31) / 2 ^ 22 % 2 ^ 1 = 1 := by omega
  have h2 : (0xF2000000 + 4194304 + immr * 65536 + imms * 1024 + n * 32 + 31) / 2 ^ 10 % 2 ^ 6 = imms := by omega
  have h3 : (0xF2000000 + 4194304 + immr * 65536 + imms * 1024 + n * 32 + 31) / 2 ^ 16 % 2 ^ 6 = immr := by omega
  have h4 : (0xF2000000 + 4194304 + immr * 65536 + imms * 1024 + n * 32 + 31) / 2 ^ 0 % 2 ^ 5 = 31 := by omega
  have h5 : (0xF2000000 + 4194304 + immr * 65536 + imms * 1024 + n * 32 + 31) / 2 ^ 5 % 2 ^ 5 = n := by omega
  have h6 : (0xF2000000 + 4194304 + immr * 65536 + imms * 1024 + n * 32 + 31) / 2 ^ 29 % 2 ^ 2 = 3 := by omega
  simp only [h1, h2, h3, h4, h5, h6]; rfl

theorem bm_pow : ∀ k < 31, decodeBitMasks 1 0 ((64 - k) % 64) = some (UInt64.ofNat (2 ^ k)) := by decide
theorem bm_low : ∀ m < 32, 0 < m → decodeBitMasks 1 (m - 1) 0 = some (UInt64.ofNat (2 ^ m - 1)) := by decide

theorem log2_lt31 {i : Nat} (hi : i < 2 ^ 31) (h0 : i ≠ 0) : i.log2 < 31 := by
  have := Nat.log2_self_le h0
  refine Nat.lt_of_not_le fun h => ?_
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega

/-- Bit `k` of `x` and `y`, both in `[2^k, 2^(k+1))`, is in `x &&& y`. -/
theorem and_ne_zero {x y k : Nat} (hx : 2 ^ k ≤ x) (hx' : x < 2 ^ (k + 1)) (hy : 2 ^ k ≤ y) (hy' : y < 2 ^ (k + 1)) :
    x &&& y ≠ 0 := fun h => by
  have := congrArg (·.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hx hx',
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hy hy', Nat.zero_testBit] at this
  cases this

theorem tstMask_ok {i r s : Nat} (hi : i < 2 ^ 31) (h : tstMask i = some (r, s)) :
    r < 64 ∧ s < 64 ∧ decodeBitMasks 1 s r = some (UInt64.ofNat i) := by
  unfold tstMask at h
  split at h
  · rename_i hp
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have hk := log2_lt31 hi (by omega)
      have h1 := Nat.log2_self_le (n := i) (by omega)
      have h2 := Nat.lt_log2_self (n := i)
      have he : i = 2 ^ i.log2 := by
        refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => and_ne_zero h1 h2 (y := i - 1) (by omega) (by omega) hp.2) h1
      refine ⟨Nat.mod_lt _ (by decide), by decide, ?_⟩
      rw [bm_pow _ hk, ← he]
    · cases h
  · split at h
    · rename_i hp
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have hk := log2_lt31 hi (by omega)
        have h1 := Nat.log2_self_le (n := i) (by omega)
        have h2 := Nat.lt_log2_self (n := i)
        have he : i = 2 ^ (i.log2 + 1) - 1 := by
          refine Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun hlt =>
            and_ne_zero h1 h2 (y := i + 1) (by omega) (by omega) hp.2)
        refine ⟨by decide, by omega, ?_⟩
        rw [bm_low _ (by omega) (by omega), ← he]
      · cases h
    · cases h

/-! ## The immediate's value -/

theorem sx32_toNat (u : UInt32) :
    (sx32 u).toNat = if u.toNat < 2 ^ 31 then u.toNat else u.toNat + 0xFFFFFFFF00000000 := by
  have := u.toNat_lt
  unfold sx32; split
  · simp
  · rw [toNat_add]; simp; omega

theorem imm32s_cases (u : UInt32) :
    (u.toNat < 2 ^ 31 ∧ imm32s u = u.toNat) ∨ (2 ^ 31 ≤ u.toNat ∧ imm32s u = (u.toNat : Int) - 2 ^ 32) := by
  unfold imm32s; split
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem sx32_load (u : UInt32) : ((imm32s u) % 2 ^ 64).toNat < 2 ^ 64 ∧
    UInt64.ofNat ((imm32s u) % 2 ^ 64).toNat = sx32 u := by
  have := u.toNat_lt
  refine ⟨by omega, UInt64.toNat_inj.mp ?_⟩
  rw [UInt64.toNat_ofNat', sx32_toNat]
  rcases imm32s_cases u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> split <;> omega

theorem sx32_pos {u : UInt32} (h : 0 < imm32s u) : (imm32s u).toNat < 2 ^ 31 ∧
    UInt64.ofNat (imm32s u).toNat = sx32 u := by
  have := u.toNat_lt
  rcases imm32s_cases u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at h ⊢
  · refine ⟨by omega, UInt64.toNat_inj.mp ?_⟩
    rw [UInt64.toNat_ofNat', sx32_toNat, if_pos h1]; omega
  · omega

theorem sx32_neg {u : UInt32} (h : -4095 ≤ imm32s u ∧ imm32s u ≤ -1) : 0 < (-imm32s u).toNat ∧
    (-imm32s u).toNat < 4096 ∧ 0 - UInt64.ofNat (-imm32s u).toNat = sx32 u := by
  have := u.toNat_lt
  rcases imm32s_cases u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at h ⊢
  · omega
  · refine ⟨by omega, by omega, UInt64.toNat_inj.mp ?_⟩
    rw [toNat_sub, UInt64.toNat_ofNat', sx32_toNat, if_neg (by omega)]; simp; omega

/-- CMN #y sets the flags CMP #-y would, for 0 < y < 2^63. -/
theorem addF_eq_subF {x y : UInt64} (h0 : 0 < y.toNat) (h1 : y.toNat < 2 ^ 63) : addF x y = subF x (0 - y) := by
  have hy : (0 - y).toNat = 2 ^ 64 - y.toNat := by rw [toNat_sub]; simp; omega
  have he : x - (0 - y) = x + y := UInt64.toNat_inj.mp (by rw [toNat_sub, toNat_add, hy]; omega)
  have hiy : ival (0 - y) = - ival y := by
    rw [ival_eq, ival_eq, hy, if_neg (by omega), if_pos h1]; omega
  unfold addF subF; rw [awc_add, awc_sub, he, hiy, toNat_not, hy]
  simp only [Prod.mk.injEq, true_and]
  constructor
  · simp only [decide_eq_decide]; omega
  · simp only [decide_eq_decide]; omega

/-! ## The templates -/

/-- An operand into its register, then a tail that sets the flags from that register. -/
theorem seg_f1 {a : Nat} (ha : okReg a) {t : List UInt32} {g : UInt64 → Bool × Bool × Bool × Bool}
    (ht : Seg t (fun m m' => Same m m' ∧ m'.fl = g (m.reg (ensureSrc a 16).2))) :
    Seg ((ensureSrc a 16).1 ++ t) (fun m m' => Same m m' ∧ m'.fl = g (vget m a)) := by
  refine ((seg_ensure ha (Or.inl rfl)).seq ht).mono ?_
  rintro m m2 ⟨m1, ⟨a1, a2, a3, a4, -⟩, ⟨b1, b2, b3⟩, hf⟩
  rw [a1] at hf
  refine ⟨⟨fun r h16 h17 => ?_, by rw [b2, a3], by rw [b3, a4]⟩, hf⟩
  rw [b1 r h16 h17, a2 r h16]

/-- One flag-setting instruction is `Same`. -/
theorem seg_fw {w : UInt32} {i : I} {g : A → Bool × Bool × Bool × Bool} (hd : decode w.toNat = some i)
    (he : ∀ m, exec i m = m.next.setNZCV (g m)) (hb : ∀ off, i ≠ .b off := by intro _ h; cases h)
    (hc : ∀ c off, i ≠ .bcond c off := by intro _ _ h; cases h) :
    Seg [w] (fun m m' => Same m m' ∧ m'.fl = g m) :=
  (seg_w hd hb hc).mono fun m m' e => by subst e; rw [he]; exact ⟨⟨fun _ _ _ => rfl, rfl, rfl⟩, rfl⟩

/-- The immediate into x17, then a two-register flag op. -/
theorem seg_viaLoad {e : Nat → Nat → UInt32} {g : UInt64 → UInt64 → Bool × Bool × Bool × Bool} (he : OpF e g)
    {p v : Nat} (hp : p < 27) (hp17 : p ≠ 17) (hv : v < 2 ^ 64) :
    Seg (loadImm 17 v ++ [e p 17]) (fun m m' => Same m m' ∧ m'.fl = g (m.reg p) (UInt64.ofNat v)) := by
  refine ((seg_loadImm (by decide) hv).seq (he p 17 hp (by decide))).mono ?_
  rintro m m2 ⟨m1, ⟨a1, a2, a3, -⟩, rfl⟩
  refine ⟨⟨fun r _ h17 => ?_, a2, a3⟩, ?_⟩
  · show m1.reg r = m.reg r; rw [a1]; simp [upd, h17]
  · show g (m1.reg p) (m1.reg 17) = _; rw [a1]; simp [upd, hp17]

def cmpTail (p : Nat) (imm : UInt32) : List UInt32 :=
  let i := imm32s imm
  if 0 ≤ i ∧ i ≤ 4095 then [eSubsImm 31 p i.toNat]
  else if -4095 ≤ i ∧ i ≤ -1 then [eAddsImm 31 p (-i).toNat]
  else loadImm 17 (i % 2 ^ 64).toNat ++ [eSubsReg 31 p 17]

def testTail (p : Nat) (imm : UInt32) : List UInt32 :=
  let i := imm32s imm
  match (if 0 < i then tstMask i.toNat else none) with
  | some (r, s) => [eTstImm p r s]
  | none => loadImm 17 (i % 2 ^ 64).toNat ++ [eAndsReg 31 p 17]

theorem emit_cmpImm (a : Nat) (imm : UInt32) :
    emit (.cmpImm a imm) = (ensureSrc a 16).1 ++ cmpTail (ensureSrc a 16).2 imm := by
  simp only [emit, cmpTail]
  split <;> (try split) <;> first | rfl | simp

theorem emit_testImm (a : Nat) (imm : UInt32) :
    emit (.testImm a imm) = (ensureSrc a 16).1 ++ testTail (ensureSrc a 16).2 imm := by
  obtain ⟨c, p, hq⟩ : ∃ c p, ensureSrc a 16 = (c, p) := ⟨_, _, rfl⟩
  unfold emit testTail
  rw [hq]; dsimp only
  split <;> rename_i h <;> simp [h, hq]

theorem seg_cmpTail {p : Nat} (hp : p < 27) (hp17 : p ≠ 17) (imm : UInt32) :
    Seg (cmpTail p imm) (fun m m' => Same m m' ∧ m'.fl = subF (m.reg p) (sx32 imm)) := by
  unfold cmpTail; dsimp only
  split
  · rename_i h
    have hx : UInt64.ofNat (imm32s imm).toNat = sx32 imm := by
      rcases Int.lt_or_eq_of_le h.1 with h' | h'
      · exact (sx32_pos h').2
      · rw [← h']; have := sx32_load imm; rw [← h'] at this; exact this.2
    rw [← hx]
    exact seg_fw (dec_subsImm (by decide) (by omega) (by omega)) fun m => ex_cmpI (by omega)
  split
  · rename_i _ h
    obtain ⟨h0, h1, hx⟩ := sx32_neg h
    rw [← hx]
    refine (seg_fw (dec_addsImm (by decide) (by omega) h1) fun m => ex_cmnI (by omega)).mono fun m m' ⟨hs, hf⟩ =>
      ⟨hs, by rw [hf, addF_eq_subF (by simp; omega) (by simp; omega)]⟩
  · rw [← (sx32_load imm).2]
    exact seg_viaLoad op_cmp hp hp17 (sx32_load imm).1

theorem seg_testTail {p : Nat} (hp : p < 27) (hp17 : p ≠ 17) (imm : UInt32) :
    Seg (testTail p imm) (fun m m' => Same m m' ∧ m'.fl = andF (m.reg p &&& sx32 imm)) := by
  unfold testTail; dsimp only
  split
  · rename_i r s hm
    split at hm
    · rename_i h0
      obtain ⟨hlt, hx⟩ := sx32_pos h0
      obtain ⟨hr, hs, hb⟩ := tstMask_ok hlt hm
      have hd := dec_tstImm (n := p) (by omega) hr hs
      rw [hb, hx] at hd
      exact seg_fw hd fun m => by rw [ex_tstI, rz_of (by omega)]
    · cases hm
  · rw [← (sx32_load imm).2]
    exact seg_viaLoad op_tst hp hp17 (sx32_load imm).1

theorem cmpImm_impl {a : Nat} (ha : okReg a) (imm : UInt32) : ImplC (.cmpImm a imm) [a] := by
  intro k s s' hst hk
  simp only [Mvmproof.step, Res.next.injEq] at hst; subst hst
  rw [emit_cmpImm]
  refine (seg_f1 (g := fun x => subF x (sx32 imm)) ha (seg_cmpTail (ensure_ne17 a).2 (ensure_ne17 a).1 imm)).mono fun m m' ⟨hs, hf⟩ hv => ?_
  rw [hv a ha (hk a (by simp))] at hf
  refine ⟨fun v hv' hk' => by rw [hs.vget]; exact hv v hv' hk', ⟨fun c hc => ?_, fun bb h => by cases h⟩, hs.frame⟩
  simp only [Option.some.injEq] at hc; subst hc; exact subF_cc _ _ m' hf

theorem testImm_impl {a : Nat} (ha : okReg a) (imm : UInt32) : ImplC (.testImm a imm) [a] := by
  intro k s s' hst hk
  simp only [Mvmproof.step, Res.next.injEq] at hst; subst hst
  rw [emit_testImm]
  refine (seg_f1 (g := fun x => andF (x &&& sx32 imm)) ha (seg_testTail (ensure_ne17 a).2 (ensure_ne17 a).1 imm)).mono fun m m' ⟨hs, hf⟩ hv => ?_
  rw [hv a ha (hk a (by simp))] at hf
  refine ⟨fun v hv' hk' => by rw [hs.vget]; exact hv v hv' hk', ⟨fun c hc => ?_, fun bb h => by cases h⟩, hs.frame⟩
  simp only [Option.some.injEq] at hc; subst hc; exact andF_cc _ _ m' hf

end A64proof
