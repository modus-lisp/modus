import A64proof.Proofs.Ops

/-!
# The three-operand ALU family: `add sub adds subs band bor bxor`

`rrr e d a b` is Va into its register (x16 if spilled), Vb into its register (x17 if spilled),
one instruction `e dd pa pb`, and the spill store.  `seg_rrr`: for every register pattern it
writes `f Va Vb` to Vd and leaves the flags `g` says.  `Impl o`: the template implements `o`.
-/

namespace A64proof
open Mvmproof

/-- `emit o` implements `o`: from any state that represents `s`, with the operands `o` reads
live, it runs to its end, and there the state represents the spec's result, with the
destination (if any) live and its other name dead. -/
def Impl (o : Op) (reads : List Nat) (dst : Option Nat) : Prop :=
  ∀ (k : Nat → Bool) (s s' : S), Mvmproof.step s o = .next s' → (∀ r ∈ reads, k r = false) →
    Seg (emit o) (fun m m' => VRep k s m → FlagsOk s m →
      VRep (match dst with | some d => kill k d | none => k) s' m' ∧ FlagsOk s' m' ∧ Frame m m')

theorem flagsOk_none {s : S} (m : A) (hc : s.cc = none) (hv : s.v = none) : FlagsOk s m :=
  ⟨fun c h => (by rw [hc] at h; cases h), fun b h => (by rw [hv] at h; cases h)⟩

theorem flagsOk_v {s : S} {m : A} (hc : s.cc = none) (hv : ∀ b, s.v = some b → m.v = b) : FlagsOk s m :=
  ⟨fun c h => (by rw [hc] at h; cases h), hv⟩

/-- `vget` sees only memory, x29 and the vreg's own register. -/
theorem vget_congr {m m' : A} {v : Nat} (hm : m'.mem = m.mem) (h29 : m'.reg 29 = m.reg 29)
    (hp : ∀ p, phys v = some p → m'.reg p = m.reg p) : vget m' v = vget m v := by
  unfold vget
  cases h : phys v with
  | some p => exact hp p h
  | none => simp only; rw [hm, vslot_eq h29]

theorem ensure_ne17 (v : Nat) : (ensureSrc v 16).2 ≠ 17 ∧ (ensureSrc v 16).2 < 27 := by
  rcases ensure_reg v 16 with h | h
  · rw [h]; decide
  · have := phys_ok h; exact ⟨this.2.2.1, this.1⟩

theorem ensure_lt (v sc : Nat) (hsc : sc < 27) : (ensureSrc v sc).2 < 27 := by
  rcases ensure_reg v sc with h | h
  · rw [h]; exact hsc
  · exact (phys_ok h).1

/-- An instruction that writes `f x y` to `dd` from `pa`, `pb`, and leaves flags `g x y fl`. -/
def OpRRR (e : Nat → Nat → Nat → UInt32) (f : UInt64 → UInt64 → UInt64)
    (g : UInt64 → UInt64 → Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool) : Prop :=
  ∀ dd pa pb, dd < 27 → pa < 27 → pb < 27 →
    Seg [e dd pa pb] (fun m m' => m' = (m.put dd (f (m.reg pa) (m.reg pb))).setNZCV (g (m.reg pa) (m.reg pb) m.fl))

theorem seg_rrr {e : Nat → Nat → Nat → UInt32} {f : UInt64 → UInt64 → UInt64}
    {g : UInt64 → UInt64 → Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool} (he : OpRRR e f g)
    {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) :
    Seg (rrr e d a b) (fun m m' => Wr d (f (vget m a) (vget m b)) m m' ∧
      m'.fl = g (vget m a) (vget m b) m.fl) := by
  unfold rrr
  have hA := seg_ensure ha (Or.inl rfl) (sc := 16)
  have hB := seg_ensure hb (Or.inr rfl) (sc := 17)
  have hO := he (dreg d) (ensureSrc a 16).2 (ensureSrc b 17).2 (dreg_ok d).1 (ensure_ne17 a).2
    (ensure_lt b 17 (by decide))
  refine (((hA.seq hB).seq hO).seq (seg_store hd)).mono ?_
  rintro m m4 ⟨m3, ⟨m2, ⟨m1, ⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩⟩, rfl⟩, ⟨s1, s2, s3, s4⟩⟩
  -- what the operand registers hold
  have hpa := ensure_ne17 a
  have e29 : m1.reg 29 = m.reg 29 := a2 29 (by decide)
  have hvb : vget m1 b = vget m b := vget_congr a3 e29 fun p hp => a2 p (phys_ok hp).2.1
  have hra : m2.reg (ensureSrc a 16).2 = vget m a := by rw [b2 _ hpa.1, a1]
  have hrb : m2.reg (ensureSrc b 17).2 = vget m b := by rw [b1, hvb]
  rw [hra, hrb] at s1 s2 s3 s4
  have hfl : m4.fl = g (vget m a) (vget m b) m.fl := by
    have h2 : m2.fl = m.fl := by rw [b5, a5]
    rw [s3]; simp only [A.fl, A.setNZCV] at h2 ⊢; rw [h2]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hfl⟩
  · intro r h16 h17 hdd
    rw [s1]; simp only [A.setNZCV, A.put, upd, hdd, if_false]; rw [b2 r h17, a2 r h16]
  · rw [s2]; simp only [A.setNZCV, A.put]; rw [b4, a4]
  · intro p hp
    have hdp : dreg d = p := by simp [dreg, hp]
    have hn : (phys d).isNone = false := by simp [hp]
    rw [s4, hn, if_neg (by simp), s1]; simp only [A.setNZCV, A.put, upd, hdp, if_true]
    exact ⟨trivial, by rw [b3, a3]⟩
  · intro hp
    have hdp : dreg d = 16 := by simp [dreg, hp]
    have hn : (phys d).isNone = true := by simp [hp]
    rw [s4, hn, if_pos rfl]; simp only [A.setNZCV, A.put, upd, hdp, if_true, vslot, b3, a3]
    rw [show m2.reg 29 = m.reg 29 by rw [b2 29 (by decide), e29]]; simp

/-! ## The seven ops -/

theorem opR {e : Nat → Nat → Nat → UInt32} {i : Nat → Nat → Nat → I}
    (hd : ∀ dd pa pb, dd < 32 → pa < 32 → pb < 32 → decode (e dd pa pb).toNat = some (i dd pa pb))
    (hb : ∀ dd pa pb off, i dd pa pb ≠ .b off) (hc : ∀ dd pa pb c off, i dd pa pb ≠ .bcond c off)
    {f : UInt64 → UInt64 → UInt64}
    {g : UInt64 → UInt64 → Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool}
    (hx : ∀ dd pa pb m, dd < 27 → pa < 27 → pb < 27 →
      exec (i dd pa pb) m = (m.put dd (f (m.reg pa) (m.reg pb))).setNZCV (g (m.reg pa) (m.reg pb) m.fl)) :
    OpRRR e f g := fun dd pa pb h1 h2 h3 =>
  (seg_one (hd dd pa pb (by omega) (by omega) (by omega)) (exec_pc_of (hb dd pa pb) (hc dd pa pb))).mono
    fun m m' h => by rw [h, hx dd pa pb m h1 h2 h3]

/-- Flags kept. -/
def keepF : UInt64 → UInt64 → Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool := fun _ _ fl => fl

theorem put_fl (m : A) (d : Nat) (w : UInt64) : (m.put d w).setNZCV m.fl = m.put d w := rfl

theorem op_add : OpRRR eAddReg (· + ·) keepF :=
  opR (fun _ _ _ h1 h2 h3 => dec_addReg h1 h2 h3) (by intros; simp) (by intros; simp)
    fun dd pa pb m h1 h2 h3 => by rw [ex_addR (by omega), rz_of (by omega), rz_of (by omega)]; rfl
theorem op_sub : OpRRR eSubReg (· - ·) keepF :=
  opR (fun _ _ _ h1 h2 h3 => dec_subReg h1 h2 h3) (by intros; simp) (by intros; simp)
    fun dd pa pb m h1 h2 h3 => by rw [ex_subR (by omega), rz_of (by omega), rz_of (by omega)]; rfl
theorem op_and : OpRRR eAndReg (· &&& ·) keepF :=
  opR (fun _ _ _ h1 h2 h3 => dec_andReg h1 h2 h3) (by intros; simp) (by intros; simp)
    fun dd pa pb m h1 h2 h3 => by rw [ex_andR (by omega), rz_of (by omega), rz_of (by omega)]; rfl
theorem op_orr : OpRRR eOrrReg (· ||| ·) keepF :=
  opR (fun _ _ _ h1 h2 h3 => dec_orrReg h1 h2 h3) (by intros; simp) (by intros; simp)
    fun dd pa pb m h1 h2 h3 => by rw [ex_orrR (by omega), rz_of (by omega), rz_of (by omega)]; rfl
theorem op_eor : OpRRR eEorReg (· ^^^ ·) keepF :=
  opR (fun _ _ _ h1 h2 h3 => dec_eorReg h1 h2 h3) (by intros; simp) (by intros; simp)
    fun dd pa pb m h1 h2 h3 => by rw [ex_eorR (by omega), rz_of (by omega), rz_of (by omega)]; rfl
theorem op_adds : OpRRR eAddsReg (· + ·) (fun x y _ => addF x y) :=
  opR (fun _ _ _ h1 h2 h3 => dec_addsReg h1 h2 h3) (by intros; simp) (by intros; simp)
    fun dd pa pb m h1 h2 h3 => by rw [ex_addsR (by omega), rz_of (by omega), rz_of (by omega)]
theorem op_subs : OpRRR eSubsReg (· - ·) (fun x y _ => subF x y) :=
  opR (fun _ _ _ h1 h2 h3 => dec_subsReg h1 h2 h3) (by intros; simp) (by intros; simp)
    fun dd pa pb m h1 h2 h3 => by rw [ex_subsR (by omega), rz_of (by omega), rz_of (by omega)]

/-- The flag-clobbering ops: the result in Vd, the flags undefined. -/
theorem rrr_clob_impl {o : Op} {e : Nat → Nat → Nat → UInt32} {f : UInt64 → UInt64 → UInt64}
    {g : UInt64 → UInt64 → Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool} (he : OpRRR e f g)
    {d a b : Nat} (hd : okReg d) (ha : okReg a) (hb : okReg b) (hem : emit o = rrr e d a b)
    (hs : ∀ s, Mvmproof.step s o = .next (s.set d (f (s.reg a) (s.reg b))).clobber) : Impl o [a, b] (some d) := by
  intro k s s' hst hr
  rw [hs] at hst; cases hst
  rw [hem]
  refine (seg_rrr he hd ha hb).mono fun m m' ⟨hw, _⟩ hv _ => ?_
  have ea := hv a ha (hr a (by simp)); have eb := hv b hb (hr b (by simp))
  rw [ea, eb] at hw
  exact ⟨fun v hv' hk => vrep_wr hd hv hw v hv' hk, flagsOk_none _ rfl rfl,
    hw.frame hd⟩

variable {d a b : Nat}

theorem add_impl (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (.add d a b) [a, b] (some d) :=
  rrr_clob_impl op_add hd ha hb rfl fun _ => rfl
theorem sub_impl (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (.sub d a b) [a, b] (some d) :=
  rrr_clob_impl op_sub hd ha hb rfl fun _ => rfl
theorem band_impl (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (.band d a b) [a, b] (some d) :=
  rrr_clob_impl op_and hd ha hb rfl fun _ => rfl
theorem bor_impl (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (.bor d a b) [a, b] (some d) :=
  rrr_clob_impl op_orr hd ha hb rfl fun _ => rfl
theorem bxor_impl (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (.bxor d a b) [a, b] (some d) :=
  rrr_clob_impl op_eor hd ha hb rfl fun _ => rfl

theorem adds_impl (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (.adds d a b) [a, b] (some d) := by
  intro k s s' hst hr
  simp only [Mvmproof.step, Res.next.injEq] at hst; subst hst
  refine (seg_rrr op_adds hd ha hb).mono fun m m' ⟨hw, hfl⟩ hv _ => ?_
  have ea := hv a ha (hr a (by simp)); have eb := hv b hb (hr b (by simp))
  rw [ea, eb] at hw hfl
  refine ⟨fun v hv' hk => vrep_wr hd hv hw v hv' hk, flagsOk_v rfl fun bb h => ?_, hw.frame hd⟩
  simp only [Option.some.injEq] at h; subst h
  have : m'.v = m'.fl.2.2.2 := rfl
  rw [this, hfl, addF, awc_add]; exact add_ov _ _

theorem subs_impl (hd : okReg d) (ha : okReg a) (hb : okReg b) : Impl (.subs d a b) [a, b] (some d) := by
  intro k s s' hst hr
  simp only [Mvmproof.step, Res.next.injEq] at hst; subst hst
  refine (seg_rrr op_subs hd ha hb).mono fun m m' ⟨hw, hfl⟩ hv _ => ?_
  have ea := hv a ha (hr a (by simp)); have eb := hv b hb (hr b (by simp))
  rw [ea, eb] at hw hfl
  refine ⟨fun v hv' hk => vrep_wr hd hv hw v hv' hk, flagsOk_v rfl fun bb h => ?_, hw.frame hd⟩
  simp only [Option.some.injEq] at h; subst h
  have : m'.v = m'.fl.2.2.2 := rfl
  rw [this, hfl, subF, awc_sub]; exact sub_ov _ _

end A64proof
