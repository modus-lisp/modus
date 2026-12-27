import A64proof.Proofs.Unary

/-!
# Compares and branches: `cmp test bnull bnnull`, `br beq bne blt bge ble bgt bvs`

`cmp`/`test`: both operands into registers, then `subs xzr` / `ands xzr`; Z and N ≠ V are the
spec's `cc`.  The conditional branches are one `b.cond` whose offset the fixup pass fills;
`BImpl o pre c`: the template is `pre` then `b.cond c`, and after `pre` the state represents the
spec's result and condition `c` holds exactly when the spec jumps.
-/

namespace A64proof
open Mvmproof

variable [Loc]

/-- An instruction that sets the flags to `g x y` from `pa`, `pb` and writes nothing. -/
def OpF (e : Nat → Nat → UInt32) (g : UInt64 → UInt64 → Bool × Bool × Bool × Bool) : Prop :=
  ∀ pa pb, pa < 27 → pb < 27 → Seg [e pa pb] (fun m m' => m' = m.next.setNZCV (g (m.reg pa) (m.reg pb)))

/-- Nothing a vreg can see changed. -/
def Same (m m' : A) : Prop := (∀ r, r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp

theorem Same.vget {m m' : A} (h : Same m m') (v : Nat) : vget m' v = vget m v :=
  vget_congr h.2.1 (h.1 29 (by decide) (by decide)) fun p hp => h.1 p (phys_ok hp).2.1 (phys_ok hp).2.2.1

theorem Same.frame {m m' : A} (h : Same m m') : Frame m m' :=
  ⟨fun r hk => h.1 r (by unfold keep at hk; omega) (by unfold keep at hk; omega), h.2.2, fun x _ _ => by
    rw [h.2.1]⟩

theorem seg_ff {e : Nat → Nat → UInt32} {g : UInt64 → UInt64 → Bool × Bool × Bool × Bool} (he : OpF e g)
    {a b : Nat} (ha : okReg a) (hb : okReg b) :
    Seg ((ensureSrc a 16).1 ++ (ensureSrc b 17).1 ++ [e (ensureSrc a 16).2 (ensureSrc b 17).2])
      (fun m m' => Same m m' ∧ m'.fl = g (vget m a) (vget m b)) := by
  have hA := seg_ensure ha (Or.inl rfl) (sc := 16)
  have hB := seg_ensure hb (Or.inr rfl) (sc := 17)
  have hO := he (ensureSrc a 16).2 (ensureSrc b 17).2 (ensure_ne17 a).2 (ensure_lt b 17 (by decide))
  refine ((hA.seq hB).seq hO).mono ?_
  rintro m m3 ⟨m2, ⟨m1, ⟨a1, a2, a3, a4, -⟩, ⟨b1, b2, b3, b4, -⟩⟩, rfl⟩
  have e29 : m1.reg 29 = m.reg 29 := a2 29 (by decide)
  have hvb : vget m1 b = vget m b := vget_congr a3 e29 fun p hp => a2 p (phys_ok hp).2.1
  have hra : m2.reg (ensureSrc a 16).2 = vget m a := by rw [b2 _ (ensure_ne17 a).1, a1]
  have hrb : m2.reg (ensureSrc b 17).2 = vget m b := by rw [b1, hvb]
  rw [hra, hrb]
  refine ⟨⟨fun r h16 h17 => ?_, ?_, ?_⟩, rfl⟩
  · show m2.reg r = m.reg r; rw [b2 r h17, a2 r h16]
  · show m2.mem = m.mem; rw [b3, a3]
  · show m2.sp = m.sp; rw [b4, a4]

theorem op_cmp : OpF (fun pa pb => eSubsReg 31 pa pb) subF := fun pa pb h1 h2 =>
  (seg_w (dec_subsReg (by decide) (by omega) (by omega))).mono fun m m' e => by
    subst e; rw [ex_cmpR, rz_of (by omega), rz_of (by omega)]

theorem op_tst : OpF (fun pa pb => eAndsReg 31 pa pb) (fun x y => andF (x &&& y)) := fun pa pb h1 h2 =>
  (seg_w (dec_andsReg (by decide) (by omega) (by omega))).mono fun m m' e => by
    subst e; rw [ex_tstR, rz_of (by omega), rz_of (by omega)]

/-- SUBS's flags are `CC.cmp`. -/
theorem subF_cc (x y : UInt64) (m : A) (h : m.fl = subF x y) : m.z = (CC.cmp x y).eq ∧ (m.n != m.v) = (CC.cmp x y).lt := by
  simp only [subF, awc_sub, A.fl, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨by rw [h2, sub_eq_zero_beq]; rfl, by rw [h1, h4, sub_lt]; rfl⟩

/-- ANDS's flags are `CC.test`. -/
theorem andF_cc (x y : UInt64) (m : A) (h : m.fl = andF (x &&& y)) :
    m.z = (CC.test x y).eq ∧ (m.n != m.v) = (CC.test x y).lt := by
  simp only [andF, A.fl, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨by rw [h2]; rfl, by rw [h1, h4]; simp [CC.test]⟩

/-- `emit o` implements a compare: the flags are the spec's `cc`, nothing else changes. -/
def ImplC (o : Op) (reads : List Nat) : Prop :=
  ∀ (k : Nat → Bool) (s s' : S), Mvmproof.step s o = .next s' → (∀ r ∈ reads, k r = false) →
    Seg (emit o) (fun m m' => VRep k s m → VRep k s' m' ∧ FlagsOk s' m' ∧ Frame m m')

theorem cmp_impl {a b : Nat} (ha : okReg a) (hb : okReg b) : ImplC (.cmp a b) [a, b] := by
  intro k s s' hst hk
  simp only [Mvmproof.step, Res.next.injEq] at hst; subst hst
  refine (seg_ff op_cmp ha hb).mono fun m m' ⟨hs, hf⟩ hv => ?_
  rw [hv a ha (hk a (by simp)), hv b hb (hk b (by simp))] at hf
  refine ⟨fun v hv' hk' => by rw [hs.vget]; exact hv v hv' hk', ⟨fun c hc => ?_, fun bb h => by cases h⟩, hs.frame⟩
  simp only [Option.some.injEq] at hc; subst hc; exact subF_cc _ _ m' hf

theorem test_impl {a b : Nat} (ha : okReg a) (hb : okReg b) : ImplC (.test a b) [a, b] := by
  intro k s s' hst hk
  simp only [Mvmproof.step, Res.next.injEq] at hst; subst hst
  refine (seg_ff op_tst ha hb).mono fun m m' ⟨hs, hf⟩ hv => ?_
  rw [hv a ha (hk a (by simp)), hv b hb (hk b (by simp))] at hf
  refine ⟨fun v hv' hk' => by rw [hs.vget]; exact hv v hv' hk', ⟨fun c hc => ?_, fun bb h => by cases h⟩, hs.frame⟩
  simp only [Option.some.injEq] at hc; subst hc; exact andF_cc _ _ m' hf

/-! ## Branches -/

/-- The jump flag of a result. -/
def resJumps : Res → Bool
  | .jump _ => true
  | _ => false

/-- The state after a branch, either way. -/
def resState : Res → Option S
  | .jump s | .next s => some s
  | _ => none

/-- `emit o` is `pre` then `b.cond c`; after `pre` the state represents the spec's result, and
`c` holds exactly when the spec jumps. -/
def BImpl (o : Op) (pre : List UInt32) (c : Nat) (reads : List Nat) : Prop :=
  emit o = pre ++ [eBcond c] ∧
  ∀ (k : Nat → Bool) (s s' : S), resState (Mvmproof.step s o) = some s' → (∀ r ∈ reads, k r = false) →
    Seg pre (fun m m' => VRep k s m → FlagsOk s m →
      VRep k s' m' ∧ FlagsOk s' m' ∧ Frame m m' ∧ m'.cond c = resJumps (Mvmproof.step s o))

theorem frame_refl (m : A) : Frame m m := ⟨fun _ _ => rfl, rfl, fun _ _ _ => rfl⟩

theorem branch_state {s s' : S} {c : Option Bool} (h : resState (branch s c) = some s') :
    s' = s ∧ ∃ b, c = some b ∧ resJumps (branch s c) = b := by
  unfold branch at h ⊢
  rcases c with _ | _ | _ <;> simp [resState, resJumps] at h ⊢ <;> exact h.symm

/-- A flag branch: no code before the `b.cond`. -/
theorem bflag {o : Op} {c : Nat} (he : emit o = [eBcond c]) (f : CC → Bool)
    (hs : ∀ s, Mvmproof.step s o = branch s (s.cc.map f))
    (hc : ∀ (m : A) (cc : CC), m.z = cc.eq → (m.n != m.v) = cc.lt → m.cond c = f cc) : BImpl o [] c [] := by
  refine ⟨he, fun k s s' hst _ => seg_nil.mono fun m m' e hv hf => ?_⟩
  subst e
  rw [hs] at hst ⊢
  obtain ⟨rfl, b, hb, hj⟩ := branch_state hst
  refine ⟨hv, hf, frame_refl m', ?_⟩
  rw [hj]
  cases hcc : s'.cc with
  | none => rw [hcc] at hb; cases hb
  | some cc =>
    rw [hcc] at hb; simp only [Option.map_some, Option.some.injEq] at hb; subst hb
    obtain ⟨h1, h2⟩ := hf.1 cc hcc
    exact hc m' cc h1 h2

theorem beq_impl : BImpl .beq [] 0 [] :=
  bflag rfl (·.eq) (fun _ => rfl) fun m cc h1 _ => by simp [A.cond, h1]
theorem bne_impl : BImpl .bne [] 1 [] :=
  bflag rfl (! ·.eq) (fun _ => rfl) fun m cc h1 _ => by simp [A.cond, h1]
theorem blt_impl : BImpl .blt [] 11 [] :=
  bflag rfl (·.lt) (fun _ => rfl) fun m cc _ h2 => by
    rw [← h2]; simp only [A.cond]; cases m.n <;> cases m.v <;> rfl
theorem bge_impl : BImpl .bge [] 10 [] :=
  bflag rfl (! ·.lt) (fun _ => rfl) fun m cc _ h2 => by
    rw [← h2]; simp only [A.cond]; cases m.n <;> cases m.v <;> rfl
theorem ble_impl : BImpl .ble [] 13 [] :=
  bflag rfl (fun c => c.eq || c.lt) (fun _ => rfl) fun m cc h1 h2 => by
    rw [← h1, ← h2]; simp only [A.cond]; cases m.n <;> cases m.v <;> cases m.z <;> rfl
theorem bgt_impl : BImpl .bgt [] 12 [] :=
  bflag rfl (fun c => !c.eq && !c.lt) (fun _ => rfl) fun m cc h1 h2 => by
    rw [← h1, ← h2]; simp only [A.cond]; cases m.n <;> cases m.v <;> cases m.z <;> rfl

theorem bvs_impl : BImpl .bvs [] 6 [] := by
  refine ⟨rfl, fun k s s' hst _ => seg_nil.mono fun m m' e hv hf => ?_⟩
  subst e
  simp only [Mvmproof.step] at hst ⊢
  obtain ⟨rfl, b, hb, hj⟩ := branch_state hst
  refine ⟨hv, hf, frame_refl m', ?_⟩
  rw [hj, ← hf.2 b hb]; rfl

/-- `br`: one `b`, always taken. -/
theorem br_emit : emit .br = [eB] := rfl
theorem br_step (s : S) : Mvmproof.step s .br = .jump s := rfl

/-- `bnull` / `bnnull`: the operand into a register, `cmp` against VN, `b.eq` / `b.ne`. -/
theorem bnull_gen {o : Op} {r c : Nat} (hr : okReg r) (f : Bool → Bool)
    (he : emit o = (ensureSrc r 16).1 ++ [eSubsReg 31 (ensureSrc r 16).2 26] ++ [eBcond c])
    (hs : ∀ s, Mvmproof.step s o = branch s.clobber (some (f (s.reg r == s.reg 19))))
    (hc : ∀ m : A, m.cond c = f m.z) : BImpl o ((ensureSrc r 16).1 ++ [eSubsReg 31 (ensureSrc r 16).2 26]) c [r, 19] := by
  refine ⟨he, fun k s s' hst hk => ?_⟩
  rw [hs] at hst ⊢
  obtain ⟨rfl, b, hb, hj⟩ := branch_state hst
  simp only [Option.some.injEq] at hb; subst hb
  have hA := seg_ensure hr (Or.inl rfl) (sc := 16)
  refine (hA.seq (op_cmp (ensureSrc r 16).2 26 (ensure_ne17 r).2 (by decide))).mono ?_
  rintro m m2 ⟨m1, ⟨a1, a2, a3, a4, -⟩, rfl⟩ hv _
  have hs1 : Same m (m1.next.setNZCV (subF (m1.reg (ensureSrc r 16).2) (m1.reg 26))) :=
    ⟨fun q h16 _ => a2 q h16, a3, a4⟩
  have h26 : m1.reg 26 = s.reg 19 := by
    rw [a2 26 (by decide)]; exact hv 19 (by decide) (hk 19 (by simp))
  refine ⟨fun v hv' hk' => by rw [hs1.vget]; exact hv v hv' hk', flagsOk_none _ rfl rfl, hs1.frame, ?_⟩
  rw [hj, hc, a1, hv r hr (hk r (by simp)), h26]
  have : (m1.next.setNZCV (subF (s.reg r) (s.reg 19))).z = (s.reg r - s.reg 19 == 0) := by
    simp only [A.setNZCV, subF, awc_sub]
  rw [this, sub_eq_zero_beq]

theorem bnull_impl {r : Nat} (hr : okReg r) :
    BImpl (.bnull r) ((ensureSrc r 16).1 ++ [eSubsReg 31 (ensureSrc r 16).2 26]) 0 [r, 19] :=
  bnull_gen hr id (by simp [emit]) (fun _ => rfl) fun m => by simp [A.cond]

theorem bnnull_impl {r : Nat} (hr : okReg r) :
    BImpl (.bnnull r) ((ensureSrc r 16).1 ++ [eSubsReg 31 (ensureSrc r 16).2 26]) 1 [r, 19] :=
  bnull_gen hr (! ·) (by simp [emit]) (fun s => by simp [Mvmproof.step, bne]) fun m => by simp [A.cond]

end A64proof
