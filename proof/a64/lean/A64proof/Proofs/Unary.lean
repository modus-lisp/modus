import A64proof.Proofs.Alu

/-!
# The one-operand family: `neg shl shr sar inc dec`

`rr e d r`: Vs into its register (x16 if spilled), one instruction `e dd ps`, the spill store.
`inc`/`dec` are `rr` with Vs = Vd.  Shifts by 64 or more are `movz dd, #0` (`shl`, `shr`) and
`asr #63` (`sar`), as on modus branch `a64-shift-counts` (`docs/divergence.md` 1).
-/

namespace A64proof
open Mvmproof

/-- An instruction that writes `f x` to `dd` from `pa`; flags kept. -/
def OpRR (e : Nat → Nat → UInt32) (f : UInt64 → UInt64) : Prop :=
  ∀ dd pa, dd < 27 → pa < 27 → Seg [e dd pa] (fun m m' => m' = m.put dd (f (m.reg pa)))

theorem seg_rr {e : Nat → Nat → UInt32} {f : UInt64 → UInt64} (he : OpRR e f) {d r : Nat}
    (hd : okReg d) (hr : okReg r) :
    Seg (rr e d r) (fun m m' => Wr d (f (vget m r)) m m' ∧ m'.fl = m.fl) := by
  unfold rr
  have hA := seg_ensure hr (Or.inl rfl) (sc := 16)
  have hO := he (dreg d) (ensureSrc r 16).2 (dreg_ok d).1 (ensure_ne17 r).2
  refine ((hA.seq hO).seq (seg_store hd)).mono ?_
  rintro m m4 ⟨m3, ⟨m1, ⟨a1, a2, a3, a4, a5⟩, rfl⟩, ⟨s1, s2, s3, s4⟩⟩
  have e29 : m1.reg 29 = m.reg 29 := a2 29 (by decide)
  rw [a1] at s1 s2 s3 s4
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [s3]; exact a5⟩
  · intro q h16 _ hdd
    rw [s1]; simp only [A.put, upd, hdd, if_false]; rw [a2 q h16]
  · rw [s2]; exact a4
  · intro p hp
    have hdp : dreg d = p := by simp [dreg, hp]
    have hn : (phys d).isNone = false := by simp [hp]
    rw [s4, hn, if_neg (by simp), s1]; simp only [A.put, upd, hdp, if_true]
    exact ⟨trivial, a3⟩
  · intro hp
    have hdp : dreg d = 16 := by simp [dreg, hp]
    have hn : (phys d).isNone = true := by simp [hp]
    rw [s4, hn, if_pos rfl]; simp only [A.put, upd, hdp, if_true, vslot, a3]
    rw [e29]; simp

theorem opR1 {e : Nat → Nat → UInt32} {i : Nat → Nat → I}
    (hd : ∀ dd pa, dd < 32 → pa < 32 → decode (e dd pa).toNat = some (i dd pa))
    (hb : ∀ dd pa off, i dd pa ≠ .b off) (hc : ∀ dd pa c off, i dd pa ≠ .bcond c off)
    {f : UInt64 → UInt64} (hx : ∀ dd pa m, dd < 27 → pa < 27 → exec (i dd pa) m = m.put dd (f (m.reg pa))) :
    OpRR e f := fun dd pa h1 h2 =>
  (seg_one (hd dd pa (by omega) (by omega)) (exec_pc_of (hb dd pa) (hc dd pa))).mono
    fun m m' h => by rw [h, hx dd pa m h1 h2]

/-- An `rr` op that writes `f Vs` to Vd and clobbers the flags. -/
theorem rr_impl {o : Op} {e : Nat → Nat → UInt32} {f : UInt64 → UInt64} (he : OpRR e f)
    {d r : Nat} (hd : okReg d) (hr : okReg r) (hem : emit o = rr e d r)
    (hs : ∀ s, Mvmproof.step s o = .next (s.set d (f (s.reg r))).clobber) : Impl o [r] (some d) := by
  intro k s s' hst hk
  rw [hs] at hst; cases hst
  rw [hem]
  refine (seg_rr he hd hr).mono fun m m' ⟨hw, _⟩ hv _ => ?_
  rw [hv r hr (hk r (by simp))] at hw
  exact ⟨fun v hv' hk' => vrep_wr hd hv hw v hv' hk', flagsOk_none _ rfl rfl, hw.frame hd⟩

/-! ## The instructions -/

theorem op_neg : OpRR (fun pd p => eSubReg pd 31 p) (fun x => 0 - x) :=
  opR1 (fun _ _ h1 h2 => dec_subReg h1 (by decide) h2) (by intros; simp) (by intros; simp)
    fun dd pa m h1 h2 => by
      rw [ex_subR (by omega)]; simp only [A.rz, if_true]; rw [if_neg (by omega)]

theorem op_movz0 : OpRR (fun pd _ => eMovz pd 0 0) (fun _ => 0) :=
  opR1 (fun _ _ h1 _ => dec_movz h1 (by decide) (by decide)) (by intros; simp) (by intros; simp)
    fun dd pa m h1 _ => by rw [ex_movz (by omega)]; rfl

theorem op_lsl {n : Nat} (h0 : 0 < n) (h64 : n < 64) : OpRR (fun pd p => eLsl pd p n) (· <<< n.toUInt64) :=
  opR1 (fun _ _ h1 h2 => dec_lsl h1 h2 h0 h64) (by intros; simp) (by intros; simp)
    fun dd pa m h1 h2 => by rw [ex_lsl (by omega), rz_of (by omega)]

theorem op_lsl0 : OpRR (fun pd p => eLsl pd p 0) (fun x => x) :=
  opR1 (fun _ _ h1 h2 => dec_lsl0 h1 h2) (by intros; simp) (by intros; simp)
    fun dd pa m h1 h2 => by rw [ex_lsr (by omega), rz_of (by omega)]; simp

theorem op_lsr {n : Nat} (h64 : n < 64) : OpRR (fun pd p => eLsr pd p n) (· >>> n.toUInt64) :=
  opR1 (fun _ _ h1 h2 => dec_lsr h1 h2 h64) (by intros; simp) (by intros; simp)
    fun dd pa m h1 h2 => by rw [ex_lsr (by omega), rz_of (by omega)]

theorem op_asr {n : Nat} (h64 : n < 64) : OpRR (fun pd p => eAsr pd p n) (sarW · n) :=
  opR1 (fun _ _ h1 h2 => dec_asr h1 h2 h64) (by intros; simp) (by intros; simp)
    fun dd pa m h1 h2 => by rw [ex_asr (by omega), rz_of (by omega)]

theorem op_addI2 : OpRR (fun pd p => eAddImm pd p 2) (· + 2) :=
  opR1 (fun _ _ h1 h2 => dec_addImm h1 h2 (by decide)) (by intros; simp) (by intros; simp)
    fun dd pa m h1 h2 => by rw [ex_addI (by omega) (by omega)]; rfl

theorem op_subI2 : OpRR (fun pd p => eSubImm pd p 2) (· - 2) :=
  opR1 (fun _ _ h1 h2 => dec_subImm h1 h2 (by decide)) (by intros; simp) (by intros; simp)
    fun dd pa m h1 h2 => by rw [ex_subI (by omega) (by omega)]; rfl

/-! ## The ops -/

variable {d r : Nat}

theorem neg_impl (hd : okReg d) (hr : okReg r) : Impl (.neg d r) [r] (some d) :=
  rr_impl op_neg hd hr rfl fun _ => rfl

theorem shl_impl (hd : okReg d) (hr : okReg r) (n : Nat) : Impl (.shl d r n) [r] (some d) := by
  by_cases h64 : 64 ≤ n
  · refine rr_impl op_movz0 hd hr ?_ fun s => ?_
    · simp only [emit, rr, if_pos h64]
    · simp [Mvmproof.step, shlW, show ¬ n < 64 by omega]
  · by_cases h0 : n = 0
    · subst h0
      refine rr_impl op_lsl0 hd hr ?_ fun s => ?_
      · simp only [emit, rr, if_neg h64]
      · simp [Mvmproof.step, shlW]
    · refine rr_impl (op_lsl (n := n) (by omega) (by omega)) hd hr ?_ fun s => ?_
      · simp only [emit, rr, if_neg h64]
      · simp [Mvmproof.step, shlW, show n < 64 by omega]

theorem shr_impl (hd : okReg d) (hr : okReg r) (n : Nat) : Impl (.shr d r n) [r] (some d) := by
  by_cases h64 : 64 ≤ n
  · refine rr_impl op_movz0 hd hr ?_ fun s => ?_
    · simp only [emit, rr, if_pos h64]
    · simp [Mvmproof.step, shrW, show ¬ n < 64 by omega]
  · refine rr_impl (op_lsr (n := n) (by omega)) hd hr ?_ fun s => ?_
    · simp only [emit, rr, if_neg h64]
    · simp [Mvmproof.step, shrW, show n < 64 by omega]

theorem sarW_min (w : UInt64) (n : Nat) : sarW w (min n 63) = sarW w n := by
  simp [sarW]

theorem sar_impl (hd : okReg d) (hr : okReg r) (n : Nat) : Impl (.sar d r n) [r] (some d) := by
  refine rr_impl (op_asr (n := min n 63) (by omega)) hd hr rfl fun s => ?_
  simp [Mvmproof.step, sarW_min]

theorem ensure_dreg (d : Nat) : (ensureSrc d 16).2 = dreg d := by
  unfold ensureSrc dreg; cases phys d <;> rfl

theorem emit_inc (d : Nat) : emit (.inc d) = rr (fun pd p => eAddImm pd p 2) d d := by
  simp only [emit, rr]; rw [ensure_dreg]

theorem emit_dec (d : Nat) : emit (.dec d) = rr (fun pd p => eSubImm pd p 2) d d := by
  simp only [emit, rr]; rw [ensure_dreg]

theorem inc_impl (hd : okReg d) : Impl (.inc d) [d] (some d) :=
  rr_impl op_addI2 hd hd (emit_inc d) fun _ => rfl

theorem dec_impl (hd : okReg d) : Impl (.dec d) [d] (some d) :=
  rr_impl op_subI2 hd hd (emit_dec d) fun _ => rfl

end A64proof
