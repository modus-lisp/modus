import Mvmproof.Proofs.Alu

/-!
# Two-operand ops: `neg shl shr sar`

`loadV s dd ++ body ++ storeScratch d`: Vs into Vd's working register, an in-place operation,
the spill store.  A shift of 64 or more is a `mov dd, 0` for `shl` and `shr` (x64 masks the
count to 6 bits; the translator's `:shl` used to forget it: bug 4 in `docs/divergence.md`).
-/

namespace Mvmproof
variable [Gca]

theorem seg_loadV {v p : Nat} (hp : p < 16) :
    Seg (loadV v p) (fun m m1 => Upd p (vget m v) m m1) := by
  unfold loadV
  split
  · rename_i q hq
    split
    · rename_i he; subst he
      refine Seg.nil.mono fun m m1 h => ?_
      subst h; rw [vget_phys hq]; exact ⟨(upd_self _ _).symm, rfl, rfl, rfl, rfl, rfl⟩
    · refine (seg_movRR hp (phys_lt hq)).mono fun m m1 h => ?_
      rw [vget_phys hq]
      exact ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩
  · rename_i hq
    refine (seg_load hp _).mono fun m m1 h => ?_
    rw [vget_spill hq]
    exact ⟨by rw [h]; rfl, by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩

/-- The spill store, from a state whose only change since `m` is Vd's working register (and
perhaps a pushed word). -/
theorem seg_finish {d : Nat} (hd : okReg d) :
    Seg (storeScratch d) (fun m2 m3 => ∀ (m : X) (s : S) (w : UInt64), Rep s m → StackOk m →
      m2.reg = upd m.reg (dest d) w → StackW m m2 →
      VRep (clob d) (s.set d w) m3 ∧ (m3.zf, m3.sf, m3.cf, m3.of) = (m2.zf, m2.sf, m2.cf, m2.of) ∧
      Frame m m3) := by
  cases hpd : phys d with
  | some pd =>
    have hdd : dest d = pd := by simp [dest, hpd]
    have hss : storeScratch d = [] := by simp [storeScratch, phys_some_not_spilled hpd]
    rw [hss]
    refine Seg.nil.mono fun m2 m3 h3 m s w hr hst r2 w2 => ?_
    subst h3
    rw [hdd] at r2
    have h5 : m3.reg 5 = m.reg 5 := by rw [r2, upd_ne (by have := (phys_ne hpd).2.1; omega)]
    refine ⟨?_, rfl, Frame.stackw ?_ h5 ?_ w2⟩
    · exact vrep_mono (vrep_congr (vrep_reg (m' := { m with reg := m3.reg }) hr.1 hpd r2 rfl)
        fun v hv => vget_sw hst h5 w2 hv) fun _ _ => rfl
    · rw [r2, upd_ne (by have := (phys_ne hpd).1; omega)]
    · rw [r2, upd_ne (by have := (phys_ne hpd).2.2; omega)]
  | none =>
    have hsd := phys_none hd hpd
    have hdd : dest d = 0 := by simp [dest, hpd]
    have hss : storeScratch d = eStore (spillDisp d) 0 := by simp [storeScratch, storeV, hsd, hpd]
    rw [hss]
    refine (seg_store (by decide : R16 0) _).mono fun m2 m3 h3 m s w hr hst r2 w2 => ?_
    rw [hdd] at r2
    have h5 : m2.reg 5 = m.reg 5 := by rw [r2, upd_ne (by decide)]
    have r3 : m3.reg = m2.reg := by rw [h3]
    have mem3 : m3.mem = write64 m2.mem (vslot m2 d) w := by
      have e0 : m2.reg 0 = w := by rw [r2, upd_eq]
      rw [h3]; show write64 _ _ (m2.reg 0) = _; rw [e0]; rfl
    have hv2 := vrep_congr (vrep_clob (m' := { m with reg := m2.reg }) hr.1
      (show phys 16 = some 0 from rfl) r2 rfl) fun v hv => vget_sw hst h5 w2 hv
    refine ⟨vrep_mono (vrep_slot hv2 hsd r3 mem3) (fun v hk => by simpa [clob, hsd] using hk),
      by rw [h3], (Frame.stackw ?_ h5 ?_ w2).trans (Frame.slot hsd r3 mem3)⟩
    · rw [r2, upd_ne (by decide)]
    · rw [r2, upd_ne (by decide)]

/-- A template `loadV r dd ++ body ++ storeScratch d` whose body replaces `dd` by `f dd`, for
an op whose spec is `d := f r` with the flags clobbered. -/
theorem unary_impl {o : Op} {d r : Nat} (hd : okReg d) (hr : okReg r) {body : List UInt8}
    {f : UInt64 → UInt64}
    (hb : Seg body (fun m m' => m'.reg = upd m.reg (dest d) (f (m.reg (dest d))) ∧ m'.mem = m.mem))
    (he : emit o = loadV r (dest d) ++ body ++ storeScratch d)
    (hs : ∀ s, step s o = .next (s.set d (f (s.reg r))).clobber) : Impl (clob d) o := by
  unfold Impl; rw [he]
  refine (((seg_loadV (dest_lt d)).seq hb).seq (seg_finish hd)).mono ?_
  rintro m m3 ⟨m2, ⟨m1, ⟨r1, mem1, -⟩, r2, mem2⟩, h3⟩ s s' hst hrep hso
  rw [hs, Res.next.injEq] at hst; subst hst
  have va : vget m r = s.reg r := hrep.1 r hr rfl
  obtain ⟨hv, -, hf⟩ := h3 m s (f (s.reg r)) hrep hso
    (by rw [r2, r1, upd_eq, upd_upd, va]) (.inl (mem2.trans mem1))
  refine ⟨hv, ?_, hf⟩
  unfold FlagsOk
  exact ⟨fun c hc => by simp [S.clobber] at hc, fun v hv' => by simp [S.clobber] at hv'⟩

/-! ## The bodies -/

theorem seg_shImm (k : Sh) {d : Nat} (hd : R16 d) {n : Nat} (hn : n < 256) :
    Seg (eShImm k.ext d n) (fun m m' =>
      m'.reg = upd m.reg d (k.val (m.reg d) (UInt8.ofNat n).toUInt64) ∧ m'.mem = m.mem) := by
  have hl : (eShImm k.ext d n).length = if n = 1 then 3 else 4 := by unfold eShImm; split <;> rfl
  exact Seg.one (fun h rest => by rw [hl]; exact decode_shImm h rest k hd hn)
    (fun m => ⟨_, .shImm (zf := m.zf) (sf := m.sf) (cf := m.cf) (of := m.of)⟩)
    (fun _ _ hx => by cases hx; rfl) (fun _ _ hx => by cases hx; exact ⟨rfl, rfl⟩)

/-- A count below 64 survives the byte encoding and the 6-bit mask. -/
theorem count_ok : ∀ n : Nat, n < 64 → (UInt8.ofNat n).toUInt64 &&& 63 = n.toUInt64 := by
  decide

theorem neg_impl {d r : Nat} (hd : okReg d) (hr : okReg r) : Impl (clob d) (.neg d r) :=
  unary_impl (f := fun w => 0 - w) hd hr
    ((seg_neg (dest_lt d)).mono fun m m' h => ⟨by rw [h]; rfl, by rw [h]; rfl⟩) rfl fun _ => rfl

theorem shl_impl {d r n : Nat} (hd : okReg d) (hr : okReg r) : Impl (clob d) (.shl d r n) := by
  by_cases hn : 64 ≤ n
  · refine unary_impl (f := fun w => shlW w n) hd hr ((seg_movImm (dest_lt d) 0).mono
      fun m m' h => ⟨by rw [h]; simp [shlW, show ¬ n < 64 by omega], by rw [h]⟩) ?_ fun _ => rfl
    simp [emit, hn]
  · refine unary_impl (f := fun w => shlW w n) hd hr ((seg_shImm .shl (dest_lt d) (n := n) (by omega)).mono
      fun m m' h => ⟨by rw [h.1]; simp only [Sh.val, count_ok n (by omega), shlW,
        show n < 64 by omega, ↓reduceIte], h.2⟩) ?_ fun _ => rfl
    simp [emit, hn]; rfl

theorem sar_impl {d r n : Nat} (hd : okReg d) (hr : okReg r) : Impl (clob d) (.sar d r n) :=
  unary_impl (f := fun w => sarW w n) hd hr
    ((seg_shImm .sar (dest_lt d) (by omega)).mono fun m m' h => ⟨by
      rw [h.1]; simp only [Sh.val, count_ok (min n 63) (by omega), sarW], h.2⟩) rfl fun _ => rfl

theorem shr_impl {d r n : Nat} (hd : okReg d) (hr : okReg r) : Impl (clob d) (.shr d r n) := by
  by_cases hn : 64 ≤ n
  · refine unary_impl (f := fun w => shrW w n) hd hr ((seg_movImm (dest_lt d) 0).mono
      fun m m' h => ⟨by rw [h]; simp [shrW, show ¬ n < 64 by omega], by rw [h]⟩) ?_ fun _ => rfl
    simp [emit, hn]
  · refine unary_impl (f := fun w => shrW w n) hd hr ((seg_shImm .shr (dest_lt d) (n := n) (by omega)).mono
      fun m m' h => ⟨by rw [h.1]; simp only [Sh.val, count_ok n (by omega), shrW,
        show n < 64 by omega, ↓reduceIte], h.2⟩) ?_ fun _ => rfl
    simp [emit, hn]; rfl

end Mvmproof
