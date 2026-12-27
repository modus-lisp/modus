import A64proof.Proofs.Trap

/-!
# `trap #x0530`: the arguments past the fourth to their slots

`copy_ok`: the trap's words copy as many of the caller's pushed words as `copyN` says of the nargs dword to the slots from 4 on
(`enterSlots`), and lose the flags only.  The run is an induction on the count left (`copy_loop`).
-/
namespace A64proof
open Mvmproof

/-! ## The words -/

theorem dec_cbzwTo {t k : Nat} (ht : t < 32) (hk : k < 1024) : decode (eCbzwTo t k).toNat = some (.cbzw t k) := by
  unfold eCbzwTo; dec1
  rw [show fld (0x34000000 + k * 32 + t) 5 19 = k by simp only [fld_def]; omega,
    show fld (0x34000000 + k * 32 + t) 0 5 = t by simp only [fld_def]; omega]
  unfold sext; rw [if_pos (by omega)]

variable [Loc] {c : Ctx} {K : Nat → Bool} {B : Act} {m m' : A} {code : List UInt32} {base : Nat}

/-- LT and LE after a compare. -/
theorem cond_11 {m : A} {x y : UInt64} (h : m.fl = subF x y) : m.cond 11 = slt x y := by
  have h2 := (subF_cc x y m h).2
  have : m.cond 11 = (m.n != m.v) := by simp [A.cond, bne]
  rw [this, h2]; rfl

theorem cond_13 {m : A} {x y : UInt64} (h : m.fl = subF x y) : m.cond 13 = (x == y || slt x y) := by
  obtain ⟨h1, h2⟩ := subF_cc x y m h
  have : m.cond 13 = (m.z || (m.n != m.v)) := by
    simp only [A.cond]; cases m.z <;> cases m.n <;> cases m.v <;> rfl
  rw [this, h1, h2]; rfl

theorem reach_cbzw {t k n i j : Nat} {r : List UInt32} (ht : t < 31) (hk : k < 1024) (hn : n < 2 ^ 32) (h : m.reg t = UInt64.ofNat n)
    (hp : m.pc.toNat = base + 4 * i) (hc : (eCbzwTo t k :: r) <+: code.drop i) (hj : (if n = 0 then i + k else i + 1) = j) (hb : base + 4 * j < 2 ^ 64) :
    Reach code base j m (fun m' => m' = { m with pc := m'.pc }) := by
  have e : (m.rz t).toNat % 2 ^ 32 = n := by rw [rz_of ht, h, UInt64.toNat_ofNat']; omega
  refine (reach_1 (j := j) (dec_cbzwTo (by omega) hk) hp hc ?_).mono fun m1 e1 => ?_
  · simp only [exec, e]
    split
    · rename_i h; rw [if_pos h] at hj; exact pc_off hp (by omega) hb
    · rename_i h; rw [if_neg h] at hj; subst hj; exact pc_next hp hb
  · subst e1; simp only [exec]; split <;> rfl

/-! ## One word -/

theorem seg_word : Seg [eLdr 16 10 0, eStr 16 11 0, eAddImm 10 10 16, eSubImm 11 11 8, eSubImm 9 9 1] (fun m m' =>
    Fx [9, 10, 11, 16] m m' ∧ m'.fl = m.fl ∧ m'.mem = write64 m.mem (m.reg 11) (read64 m.mem (m.reg 10)) ∧
    m'.reg 9 = m.reg 9 - UInt64.ofNat 1 ∧ m'.reg 10 = m.reg 10 + UInt64.ofNat 16 ∧ m'.reg 11 = m.reg 11 - UInt64.ofNat 8) := by
  refine (seg_cons (dec_ldr (t := 16) (n := 10) (off := 0) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_str (t := 16) (n := 11) (off := 0) (by decide) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_addImm (d := 10) (n := 10) (i := 16) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_subImm (d := 11) (n := 11) (i := 8) (by decide) (by decide) (by decide)) <|
    seg_w (dec_subImm (d := 9) (n := 9) (i := 1) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
  rw [ex_ldr (by decide) (by decide), ex_str' (by decide) (by decide), ex_addI (by decide) (by decide), ex_subI (by decide) (by decide),
    ex_subI (by decide) (by decide)] at h
  subst h
  have z : ∀ a : UInt64, a + UInt64.ofNat 0 = a := fun a => by rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, A.st, upd, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  all_goals simp [A.put, A.st, upd, z]

/-! ## The loop -/

theorem copy_loop {i : Nat} (hc : (eCbzwTo 9 7 :: ([eLdr 16 10 0, eStr 16 11 0, eAddImm 10 10 16, eSubImm 11 11 8, eSubImm 9 9 1] ++ [eB26 (-6)])) <+: code.drop i)
    (hb : base + 4 * (i + 7) < 2 ^ 64) : ∀ (r k : Nat) (m : A), (r ≠ 0 → 4 + k + r ≤ nslots) → r < 2 ^ 32 →
    ARep c K { B with slot := enterSlots B.up B.slot k } m → m.pc.toNat = base + 4 * i → m.reg 9 = UInt64.ofNat r →
    m.reg 10 = m.reg 29 + UInt64.ofNat (Loc.L + 112 + 16 * k) → m.reg 11 + UInt64.ofNat (8 * k) = m.reg 29 + UInt64.ofNat (fslot 4) →
    Reach code base (i + 7) m (ARep c K { B with slot := enterSlots B.up B.slot (k + r) })
  | 0, k, m, _, hr, hA, hp, h9, _, _ =>
    (reach_cbzw (j := i + 7) (by decide) (by decide) hr h9 hp hc (by simp) hb).mono fun m1 e => by
      rw [e]; exact hA.same (fun _ _ => rfl) rfl rfl (flagsOk_keep rfl rfl rfl hA.flags) rfl rfl
  | r + 1, k, m, hk, hr, hA, hp, h9, h10, h11 => by
    have hk := hk (by omega)
    have c1 := prefix_right (t := [eCbzwTo 9 7]) hc
    have c2 := prefix_right (t := [eLdr 16 10 0, eStr 16 11 0, eAddImm 10 10 16, eSubImm 11 11 8, eSubImm 9 9 1]) c1
    refine (reach_cbzw (j := i + 1) (by decide) (by decide) hr h9 hp hc (by simp) (by omega)).trans fun m1 hp1 e1 => ?_
    refine (seg_word.reach (i := i + 1) hp1 (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans c1)).trans
      fun m2 hp2 ⟨a1, a2, a3, a4, a5, a6⟩ => ?_
    have x6 : exec (.b (-6)) m2 = { m2 with pc := m2.pc + UInt64.ofInt (4 * (-6)) } := rfl
    refine (reach_1 (j := i) (dec_b26 (off := -6) (by decide) (by decide)) hp2 c2 (by
      rw [x6]; exact pc_off hp2 (by simp only [List.length_cons, List.length_nil]; omega) (by omega))).trans fun m3 hp3 e3 => ?_
    rw [x6] at e3
    have g : ∀ q, q ∉ [9, 10, 11, 16] → m3.reg q = m.reg q := fun q hq => by rw [e3]; exact (a1.1 q hq).trans (by rw [e1])
    have r29 := g 29 (by decide)
    have q9 : m3.reg 9 = UInt64.ofNat r := by
      rw [e3]; show m2.reg 9 = _
      rw [a4, e1]; show m.reg 9 - _ = _
      rw [h9]; exact u64_eq (by rw [toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega)
    have q10 : m3.reg 10 = m3.reg 29 + UInt64.ofNat (Loc.L + 112 + 16 * (k + 1)) := by
      rw [r29, e3]; show m2.reg 10 = _
      rw [a5, e1]; show m.reg 10 + _ = _
      rw [h10, UInt64.add_assoc, ← UInt64.ofNat_add]; rfl
    have q11 : m3.reg 11 + UInt64.ofNat (8 * (k + 1)) = m3.reg 29 + UInt64.ofNat (fslot 4) := by
      rw [r29, ← h11, e3]; show m2.reg 11 + _ = _
      rw [a6, e1]; show m.reg 11 - _ + _ = _
      rw [show 8 * (k + 1) = 8 + 8 * k by omega, UInt64.ofNat_add, ← UInt64.add_assoc, UInt64.sub_add_cancel]
    have hs : 4 + k < nslots := by omega
    have dst : m.reg 11 = m.reg 29 + UInt64.ofNat (fslot (4 + k)) := by
      have e : fslot 4 = fslot (4 + k) + 8 * k := by have := (fslot_ok hs).2.2; have := (fslot_ok (i := 4) (by omega)).2.2; omega
      rw [e, UInt64.ofNat_add, ← UInt64.add_assoc] at h11
      exact (UInt64.add_left_inj _).mp h11
    have A1 := hA.arg (m' := { m with mem := write64 m.mem (m.reg 11) (read64 m.mem (m.reg 10)) }) hs (a := m.reg 10)
      (fun hlt => by
        have f1 := hA.fp; have f2 := hA.top; have f4 := hA.env.hi
        have f2 : c.e.sp.toNat + 16 * B.up.length ≤ c.hi := f2
        rw [h10, off_nat (by omega)]; omega)
      (fun _ _ _ => rfl) rfl rfl (by rw [← dst])
    have f1 : m1.fl = m.fl := by rw [e1]; rfl
    have fpc : ∀ (x : A) (p : UInt64), ({ x with pc := p } : A).fl = x.fl := fun _ _ => rfl
    have f3 : m3.fl = m2.fl := by rw [e3]; exact fpc _ _
    have F3 : FlagsOk B.s m3 := flagsOk_keep (s := B.s) rfl rfl (f3.trans (a2.trans f1)) hA.flags
    have A3 := A1.same (m' := m3) (s' := B.s) (fun q hq => g q (by unfold Live at hq; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
      (by rw [e3]; exact a1.2.trans (by rw [e1])) (by rw [e3]; exact a3.trans (by rw [e1])) F3 rfl rfl
    have := copy_loop hc hb r (k + 1) m3 (fun _ => by omega) (by omega) A3 hp3 q9 q10 q11
    rwa [show k + 1 + r = k + (r + 1) by omega] at this

/-! ## The trap -/

theorem copyN_eq {w : UInt64} (h : w.toNat < 2 ^ 31) : copyN w = if w.toNat < 5 then 0 else min w.toNat 121 - 4 := by
  have e : w.toUInt32.toNat = w.toNat := by rw [UInt64.toNat_toUInt32]; omega
  unfold copyN; simp only [e]
  by_cases h5 : w.toNat < 5
  · rw [if_pos (.inl h5), if_pos h5]
  · rw [if_neg (by omega), if_neg h5]

theorem copy_ok {i j : Nat} (hA : ARep c K B m) (ht : m.tp = c.fs) (hO : ∀ i : Nat, i < 4 → c.O (c.fs + nargsA + i.toUInt64))
    (hw : (readZ B.s.mem (c.fs + nargsA) 4).toNat < 2 ^ 31) (hk : copyN (readZ B.s.mem (c.fs + nargsA) 4) ≠ 0 → 4 + copyN (readZ B.s.mem (c.fs + nargsA) 4) ≤ nslots)
    (hI : HasAt code i copyT j) (hb : base + 4 * j < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i) :
    Reach code base j m (ARep c K { B with s := B.s.clobber, slot := enterSlots B.up B.slot (copyN (readZ B.s.mem (c.fs + nargsA) 4)) }) := by
  obtain ⟨rfl, hI⟩ := hI
  have hl : copyT.length = 19 := rfl
  rw [hl] at hb ⊢
  have p1 := prefix_right hI
  have p2 := prefix_right p1
  have p3 := prefix_right (t := [eBcondTo 11 14]) p2
  have p4 := prefix_right (t := [eSubsImm 31 9 121]) p3
  have p5 := prefix_right (t := [eBcondTo 13 2]) p4
  have p6 := prefix_right (t := [eMovz 9 121 0]) p5
  have p7 := prefix_right (t := [eSubImm 9 9 4, eAddImm 10 29 (Loc.L + 112), eAddImm 11 29 (fslot 4)]) p6
  have hr := hA.readO hO
  rw [copyN_eq hw] at hk ⊢
  generalize readZ B.s.mem (c.fs + nargsA) 4 = w at hw hr hk ⊢
  have sl : ∀ k : Nat, k < 2 ^ 32 → slt w (UInt64.ofNat k) = decide (w.toNat < k) := fun k hk => by
    have e : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; omega
    rw [slt_lt (by omega) (by omega), e]
  -- the count
  refine ((seg_tls18 (d := 17) (sc := 9) (off := 0x150) (by decide) (by decide) (by decide) (by decide) (by decide)).reach hp
    (by simp only [tls18T, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans hI)).trans fun m1 hp1 h => ?_
  obtain ⟨a1, a2, -, a3⟩ := h hA.r18
  refine ((((seg_ldurS (sz := 2) (t := 9) (n := 17) (by decide) (by decide) (by decide)).seq
    (seg_w (dec_subsImm (d := 31) (n := 9) (i := 5) (by decide) (by decide) (by decide)))).reach (i := i + 3) hp1
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p1))).trans fun m2 hp2 ⟨m2', e2', e2⟩ => ?_
  have r17 : m1.reg 17 = c.fs + nargsA := by rw [a3, ht]; rfl
  rw [r17, a2, show 2 ^ 2 = 4 from rfl, hr] at e2'
  rw [ex_cmpI (by decide)] at e2
  have r9' : m2'.reg 9 = w := by rw [e2']; simp [A.put, upd]
  have fl2 : m2.fl = subF w (UInt64.ofNat 5) := by rw [e2, ← r9']; rfl
  have r9 : m2.reg 9 = w := by rw [e2]; exact r9'
  have x2 : Fx [9, 17] m m2 ∧ m2.mem = m.mem := by
    refine ⟨a1.trans (Y := [9]) ⟨fun r hr => ?_, by rw [e2, e2']; rfl⟩ (by decide) (by decide), by rw [e2, e2']; exact a2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [e2]; show m2'.reg r = _; rw [e2']; simp [A.put, upd, hr]
  -- under 5
  by_cases h5 : w.toNat < 5
  · rw [if_pos h5]
    refine (reach_bcond (j := i + 19) (cc := 11) (off := (14 : Nat)) (dec_bcondTo (by decide) (by decide)) (i := i + 5) hp2 p2 (by
      rw [cond_11 fl2, sl 5 (by decide), decide_eq_true h5]; simp; omega) hb).mono fun m3 e3 => ?_
    exact hA.same (s' := B.s.clobber) (fun q hq => by rw [e3]; exact x2.1.1 q (by unfold Live at hq; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
      (by rw [e3]; exact x2.1.2) (by rw [e3]; exact x2.2) (flagsOk_none _ rfl rfl) rfl rfl
  rw [if_neg h5] at hk ⊢
  refine (reach_bcond (j := i + 6) (cc := 11) (off := (14 : Nat)) (dec_bcondTo (by decide) (by decide)) (i := i + 5) hp2 p2 (by
    rw [cond_11 fl2, sl 5 (by decide), decide_eq_false h5]; simp; omega) (by omega)).trans fun m3 hp3 e3 => ?_
  -- at most 121
  refine ((seg_w (dec_subsImm (d := 31) (n := 9) (i := 121) (by decide) (by decide) (by decide))).reach (i := i + 6) hp3
    (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans p3)).trans fun m4 hp4 e4 => ?_
  rw [ex_cmpI (by decide)] at e4
  have q9 : m3.reg 9 = w := by rw [e3]; exact r9
  have fl4 : m4.fl = subF w (UInt64.ofNat 121) := by rw [e4, ← q9]; rfl
  have x4 : Fx [9, 17] m m4 ∧ m4.mem = m.mem ∧ m4.reg 9 = w := by
    rw [e4, e3]; exact ⟨⟨x2.1.1, x2.1.2⟩, x2.2, r9⟩
  have le : m4.cond 13 = decide (w.toNat ≤ 121) := by
    have e : (UInt64.ofNat 121).toNat = 121 := rfl
    rw [cond_13 fl4, sl 121 (by decide)]
    by_cases h : w.toNat = 121
    · have : w = UInt64.ofNat 121 := u64_eq (by rw [h, e])
      subst this; decide
    · have : (w == UInt64.ofNat 121) = false := by
        rw [beq_eq_false_iff_ne]; intro h'; exact h (by rw [h', e])
      rw [this, Bool.false_or]; exact decide_eq_decide.mpr (by omega)
  have cap : Reach code base (i + 9) m4 (fun m' => Fx [9, 17] m m' ∧ m'.mem = m.mem ∧ m'.reg 9 = UInt64.ofNat (min w.toNat 121)) := by
    by_cases h : w.toNat ≤ 121
    · refine (reach_bcond (j := i + 9) (cc := 13) (off := (2 : Nat)) (dec_bcondTo (by decide) (by decide)) (i := i + 7) hp4 p4 (by
        rw [le, decide_eq_true h]; simp; omega) (by omega)).mono fun m5 e5 => ?_
      rw [e5]
      exact ⟨x4.1, x4.2.1, x4.2.2.trans (u64_eq (by rw [Nat.min_eq_left h, UInt64.toNat_ofNat']; omega))⟩
    · refine (reach_bcond (j := i + 8) (cc := 13) (off := (2 : Nat)) (dec_bcondTo (by decide) (by decide)) (i := i + 7) hp4 p4 (by
        rw [le, decide_eq_false h]; simp; omega) (by omega)).trans fun m5 hp5 e5 => ?_
      refine ((seg_w (dec_movz (d := 9) (i := 121) (hw := 0) (by decide) (by decide) (by decide))).reach (i := i + 8) hp5
        (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans p5)).mono fun m6 e6 => ?_
      rw [ex_movz (by decide)] at e6
      rw [e6, Nat.min_eq_right (by omega), e5]
      refine ⟨⟨fun r hr => ?_, x4.1.2⟩, x4.2.1, by simp [A.put, upd]⟩
      have : r ≠ 9 := fun h => hr (by rw [h]; decide)
      simp only [A.put, upd, if_neg this]; exact x4.1.1 r hr
  refine cap.trans fun m5 hp5 ⟨x5, y5, z5⟩ => ?_
  -- the pointers
  have hL := Loc.lo; have hH := Loc.hi
  have n5 : 5 ≤ min w.toNat 121 := by omega
  have hk := hk (by omega)
  have hf := fslot_ok (i := 4) (by omega)
  refine ((seg_cons (dec_subImm (d := 9) (n := 9) (i := 4) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_addImm (d := 10) (n := 29) (i := Loc.L + 112) (by decide) (by decide) (by omega)) <|
    seg_w (dec_addImm (d := 11) (n := 29) (i := fslot 4) (by decide) (by decide) (by omega))).reach (i := i + 9) hp5
    (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p6)).trans fun m6 hp6 e6 => ?_
  rw [ex_subI (by decide) (by decide), ex_addI (by decide) (by decide), ex_addI (by decide) (by decide)] at e6
  have A6 := hA.same (m' := m6) (s' := B.s.clobber) (fun q hq => by
      unfold Live at hq
      rw [e6]; simp only [A.put, upd, if_neg (show q ≠ 9 by omega), if_neg (show q ≠ 10 by omega), if_neg (show q ≠ 11 by omega)]
      exact x5.1 q (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    (by rw [e6]; exact x5.2) (by rw [e6]; exact y5) (flagsOk_none _ rfl rfl) rfl rfl
  have := copy_loop (B := { B with s := B.s.clobber }) (i := i + 12) p7 (by omega) (min w.toNat 121 - 4) 0 m6 (fun _ => by omega) (by omega) A6 hp6
    (by rw [e6]; simp only [A.put, upd, if_true, Nat.reduceEqDiff, if_false]; rw [z5]
        exact u64_eq (by rw [toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega))
    (by rw [e6]; simp [A.put, upd]) (by rw [e6]; simp [A.put, upd])
  rwa [Nat.zero_add] at this

end A64proof
