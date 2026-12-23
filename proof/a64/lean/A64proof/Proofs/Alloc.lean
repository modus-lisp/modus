import A64proof.Proofs.Bits

/-!
# Slice 5: the allocators' straight code

`AllocR d tag sz M m m'`: Vd holds VA + `tag`, VA has moved `sz` bytes, memory is `M` (and Vd's
spill slot, when it has one); the scratch registers x9-x17 and the flags are lost.
-/

namespace A64proof
open Mvmproof

variable [Loc]

variable {m : A}

/-! ## Instructions -/

theorem dec_stp0 {t t2 n : Nat} (ht : t < 32) (ht2 : t2 < 32) (hn : n < 32) :
    decode (eStp0 t t2 n).toNat = some (.stp t t2 n 0) := by
  unfold eStp0; dec1
  simp only [fld_def, Option.some.injEq, I.stp.injEq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [show (0xA9000000 + t2 * 1024 + n * 32 + t) / 2 ^ 15 % 2 ^ 7 = 0 by omega]; decide

/-- STUR of XZR: a zero word. -/
theorem ex_sturz {n : Nat} {off : Int} (hn : n < 31) : exec (.stur 3 31 n off) m =
    { m with pc := m.pc + 4, mem := write64 m.mem (m.reg n + UInt64.ofInt off) 0 } := by
  simp only [exec, rs_of hn]; rfl

theorem sext_lt {o : Nat} (h : o ≤ 255) : UInt64.ofInt (sext o 9) = UInt64.ofNat o := by
  unfold sext; rw [if_pos (by omega)]; exact ofInt_nat o

/-! ## Zeros -/

theorem zeroW_front (g : Nat → UInt8) (a : UInt64) : ∀ k, zeroW g a (k + 1) = zeroW (write64 g a 0) (a + 8) k
  | 0 => by show write64 g (a + UInt64.ofNat (8 * 0)) 0 = _; rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero]; rfl
  | k + 1 => by
    show write64 (zeroW g a (k + 1)) _ 0 = write64 (zeroW (write64 g a 0) (a + 8) k) _ 0
    rw [zeroW_front g a k, UInt64.add_assoc]
    congr 2
    apply UInt64.toNat_inj.mp
    simp only [toNat_add, UInt64.toNat_ofNat']
    rw [show (8 : UInt64).toNat = 8 from rfl]; omega

theorem write64_val (g : Nat → UInt8) (a x : UInt64) :
    write64 g a 0 x.toNat = if (x - a).toNat < 8 then 0 else g x.toNat := by
  rw [← writeN_8]; unfold writeN
  rw [UInt64.ofNat_toNat]
  by_cases h : (x - a).toNat < 8
  · rw [if_pos ⟨h, x.toNat_lt⟩, if_pos h]; simp
  · rw [if_neg (fun h' => h h'.1), if_neg h]

/-- `k` zero words, byte by byte. -/
theorem zeroW_val (g : Nat → UInt8) (a x : UInt64) : ∀ k, 8 * k ≤ 2 ^ 64 →
    zeroW g a k x.toNat = if (x - a).toNat < 8 * k then 0 else g x.toNat
  | 0, _ => by simp [zeroW]
  | k + 1, h => by
    show write64 (zeroW g a k) _ 0 _ = _
    rw [write64_val, zeroW_val g a x k (by omega)]
    have e : (x - (a + UInt64.ofNat (8 * k))).toNat < 8 ↔ 8 * k ≤ (x - a).toNat ∧ (x - a).toNat < 8 * k + 8 := by
      simp only [toNat_sub, toNat_add, UInt64.toNat_ofNat']
      have := x.toNat_lt; have := a.toNat_lt; omega
    by_cases h1 : (x - a).toNat < 8 * k
    · rw [if_neg (by omega), if_pos h1, if_pos (by omega)]
    · by_cases h2 : (x - a).toNat < 8 * k + 8
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg h1, if_neg (by omega)]

/-! ## The end of an allocator -/

def AllocR (d tag : Nat) (sz : UInt64) (M : Nat → UInt8) (m m' : A) : Prop :=
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → r ≠ 24 → r ≠ dreg d → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
  m'.reg 24 = m.reg 24 + sz ∧
  (∀ p, phys d = some p → m'.reg p = m.reg 24 + UInt64.ofNat tag ∧ m'.mem = M) ∧
  (phys d = none → m'.mem = write64 M (vslot m d) (m.reg 24 + UInt64.ofNat tag))

theorem dreg_24 {d : Nat} (hd17 : d ≠ 17) : dreg d ≠ 24 ∧ dreg d ≠ 9 := by
  unfold dreg; cases h : phys d with
  | none => decide
  | some p =>
    rcases phys_cases h with ⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|
      ⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩|⟨h1, rfl⟩ <;>
      simp_all

/-- `mv` adds `sz` to x24. -/
def MoveR (sz : A → UInt64) (m m' : A) : Prop :=
  m'.reg 24 = m.reg 24 + sz m ∧ (∀ r, r ≠ 24 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.mem = m.mem ∧ m'.sp = m.sp

theorem seg_allocEnd {d tag : Nat} {mv : List UInt32} {sz : A → UInt64} (hd : okReg d) (hd17 : d ≠ 17) (ht : tag < 4096)
    (hmv : Seg mv (MoveR sz)) (hs : ∀ m w, sz (m.put (dreg d) w) = sz m) :
    Seg (allocEnd d tag mv) (fun m m' => AllocR d tag (sz m) m.mem m m') := by
  have h1 := dreg_ok d
  have h2 := dreg_24 hd17
  refine (seg_cons (dec_addImm (by omega) (by decide) ht) (hmv.seq (seg_store hd))).mono ?_
  rintro m m' ⟨m2, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩
  rw [ex_addI (by omega) (by decide)] at b1 b2 b3 b4
  rw [hs] at b1
  have hd' : m2.reg (dreg d) = m.reg 24 + UInt64.ofNat tag := by
    rw [b2 _ h2.1 h1.2.1]; simp [A.put, upd]
  have h29 : m2.reg 29 = m.reg 29 := by
    rw [b2 29 (by decide) (by decide)]; simp [A.put, upd]; intro h; omega
  refine ⟨fun r r1 r2 r3 => ?_, by rw [c2, b4]; rfl, ?_, fun p hp => ?_, fun hp => ?_⟩
  · rw [c1, b2 r r2 (by omega)]; simp [A.put, upd, r3]
  · rw [c1, b1]; simp [A.put, upd, Ne.symm h2.1]
  · have : dreg d = p := by simp [dreg, hp]
    rw [c1, ← this, hd', c4, hp, b3]; exact ⟨rfl, rfl⟩
  · have : dreg d = 16 := by simp [dreg, hp]
    rw [c4, hp, b3, vslot_eq h29, ← this, hd']; rfl

/-- More code in front, which keeps x24, x29 and all but the scratch. -/
theorem AllocR.after {d tag : Nat} {sz : UInt64} {M : Nat → UInt8} {m m1 m' : A} (h : AllocR d tag sz M m1 m')
    (hr : ∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → m1.reg r = m.reg r) (hs : m1.sp = m.sp) : AllocR d tag sz M m m' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  have e24 := hr 24 (by decide)
  rw [e24] at a3 a4 a5; rw [vslot_eq (hr 29 (by decide))] at a5
  exact ⟨fun r r1 r2 r3 => by rw [a1 r r1 r2 r3, hr r r1], by rw [a2, hs], a3, a4, a5⟩

/-- `add x24, x24, #n`. -/
theorem seg_moveI {n : Nat} (hn : n < 4096) : Seg [eAddImm 24 24 n] (MoveR fun _ => UInt64.ofNat n) := by
  refine (seg_w (dec_addImm (by decide) (by decide) hn)).mono fun m m' h => ?_
  rw [ex_addI (by decide) (by decide)] at h; subst h
  exact ⟨by simp [A.put, upd], fun r h1 _ => by simp [A.put, upd, h1], rfl, rfl⟩

/-- `add x24, x24, x17`. -/
theorem seg_moveR : Seg [eAddReg 24 24 17] (MoveR fun m => m.reg 17) := by
  refine (seg_w (dec_addReg (by decide) (by decide) (by decide))).mono fun m m' h => ?_
  rw [ex_addR (by decide)] at h; subst h
  exact ⟨by simp [A.put, upd, A.rz], fun r h1 _ => by simp [A.put, upd, h1], rfl, rfl⟩

/-! ## Conses -/

theorem seg_consT {pa pb d : Nat} (ha : pa < 31) (hb : pb < 31) (hd : okReg d) (hd17 : d ≠ 17) :
    Seg (eStp0 pa pb 24 :: allocEnd d 1 [eAddImm 24 24 16]) (fun m m' =>
      AllocR d 1 16 (write64 (write64 m.mem (m.reg 24) (m.reg pa)) (m.reg 24 + 8) (m.reg pb)) m m') := by
  refine (seg_cons (dec_stp0 (by omega) (by omega) (by decide))
    (seg_allocEnd hd hd17 (by decide) (seg_moveI (n := 16) (by decide)) (fun _ _ => rfl))).mono fun m m' h => ?_
  have e0 : m.reg 24 + UInt64.ofInt 0 = m.reg 24 := by rw [show UInt64.ofInt 0 = 0 by decide, UInt64.add_zero]
  simp only [exec, rs_of (m := m) (show 24 < 31 by decide), rz_of (m := m) ha, rz_of (m := m) hb, e0] at h
  exact h.after (fun _ _ => rfl) rfl

theorem seg_allocConsT {d : Nat} (hd : okReg d) (hd17 : d ≠ 17) :
    Seg (eStur 3 31 24 0 :: eStur 3 31 24 8 :: allocEnd d 1 [eAddImm 24 24 16]) (fun m m' =>
      AllocR d 1 16 (write64 (write64 m.mem (m.reg 24) 0) (m.reg 24 + 8) 0) m m') := by
  refine (seg_cons (dec_stur (by decide) (by decide) (by decide) (by decide)) (seg_cons (dec_stur (by decide) (by decide) (by decide) (by decide))
    (seg_allocEnd hd hd17 (by decide) (seg_moveI (n := 16) (by decide)) (fun _ _ => rfl)))).mono fun m m' h => ?_
  rw [ex_sturz (by decide), ex_sturz (by decide), sext_lt (by decide), sext_lt (by decide)] at h
  have e0 : m.reg 24 + UInt64.ofNat 0 = m.reg 24 := UInt64.add_zero _
  simp only [e0] at h
  exact h.after (fun _ _ => rfl) rfl

/-! ## Objects of a fixed size -/

theorem seg_zerosAt : ∀ k, 8 * k ≤ 255 → Seg ((List.range k).map fun i => eStur 3 31 24 (8 + 8 * i)) (fun m m' =>
    m'.reg = m.reg ∧ m'.sp = m.sp ∧ m'.mem = zeroW m.mem (m.reg 24 + 8) k)
  | 0, _ => seg_nil.mono fun m m' h => by subst h; exact ⟨rfl, rfl, rfl⟩
  | k + 1, h => by
    rw [List.range_succ, List.map_append]
    refine ((seg_zerosAt k (by omega)).seq (seg_w (dec_stur (by decide) (by decide) (by decide) (by omega)))).mono ?_
    rintro m m' ⟨m1, ⟨a1, a2, a3⟩, e⟩
    rw [ex_sturz (by decide), sext_lt (by omega)] at e; subst e
    refine ⟨a1, a2, ?_⟩
    show write64 m1.mem (m1.reg 24 + _) 0 = write64 _ _ 0
    rw [a3, a1, UInt64.add_assoc, UInt64.ofNat_add]; rfl

theorem seg_zeroWalk : ∀ k, Seg (zeroWalk k) (fun m m' =>
    (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = zeroW m.mem (m.reg 16) k)
  | 0 => seg_nil.mono fun m m' h => by subst h; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | 1 => by
    refine (seg_w (dec_stur (by decide) (by decide) (by decide) (by decide))).mono fun m m' e => ?_
    rw [ex_sturz (by decide), sext_lt (by decide)] at e; subst e
    exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | k + 2 => by
    refine (seg_cons (dec_stur (by decide) (by decide) (by decide) (by decide)) (seg_cons (dec_addImm (i := 8) (by decide) (by decide) (by decide))
      (seg_zeroWalk (k + 1)))).mono fun m m' ⟨a1, a2, a3⟩ => ?_
    rw [ex_sturz (by decide), ex_addI (by decide) (by decide), sext_lt (by decide)] at a1 a2 a3
    refine ⟨fun r hr => by rw [a1 r hr]; simp [A.put, upd, hr], a2, ?_⟩
    rw [a3, zeroW_front m.mem]
    simp only [A.put, upd, if_true]
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; rfl

theorem seg_objZeros (n : Nat) : Seg (objZeros n) (fun m m' =>
    (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = zeroW m.mem (m.reg 24 + 8) (n + 1)) := by
  unfold objZeros; split
  · exact (seg_zerosAt (n + 1) (by omega)).mono fun m m' ⟨a1, a2, a3⟩ => ⟨fun r _ => by rw [a1], a2, a3⟩
  · refine (seg_cons (dec_addImm (i := 8) (by decide) (by decide) (by decide)) (seg_zeroWalk (n + 1))).mono fun m m' ⟨a1, a2, a3⟩ => ?_
    rw [ex_addI (by decide) (by decide)] at a1 a2 a3
    refine ⟨fun r hr => by rw [a1 r hr]; simp [A.put, upd, hr], a2, ?_⟩
    rw [a3]; simp [A.put, upd]

theorem seg_objMove {n : Nat} (hn : n < 65536) : Seg (objMove n) (MoveR fun _ => UInt64.ofNat (objSize n)) := by
  unfold objMove; split
  · exact seg_moveI (by omega)
  · refine ((seg_loadImm (rd := 17) (by decide) (by unfold objSize; omega)).seq seg_moveR).mono ?_
    rintro m m' ⟨m1, ⟨a1, a2, a3, -⟩, b1, b2, b3, b4⟩
    refine ⟨by rw [b1]; show m1.reg 24 + m1.reg 17 = _; rw [a1]; simp [upd], fun r h1 h2 => by rw [b2 r h1 h2, a1]; simp [upd, h2], by rw [b3, a2], by rw [b4, a3]⟩

theorem seg_objT {n st d : Nat} (hn : n < 65536) (hst : st < 256) (hd : okReg d) (hd17 : d ≠ 17) :
    Seg (loadImm 16 (256 * n + st) ++ (eStur 3 16 24 0 :: (objZeros n ++ allocEnd d 9 (objMove n)))) (fun m m' =>
      AllocR d 9 (UInt64.ofNat (objSize n)) (zeroW (write64 m.mem (m.reg 24) (objHeader n st)) (m.reg 24 + 8) (n + 1)) m m') := by
  refine ((seg_loadImm (rd := 16) (by decide) (by omega)).seq (seg_cons (dec_stur (by decide) (by decide) (by decide) (by decide))
    ((seg_objZeros n).seq (seg_allocEnd hd hd17 (by decide) (seg_objMove hn) (fun _ _ => rfl))))).mono ?_
  rintro m m' ⟨m1, ⟨a1, a2, a3, -⟩, m2, ⟨b1, b2, b3⟩, h⟩
  rw [ex_stur (by decide) (by decide), sext_lt (by decide)] at b1 b2 b3
  have e24 : m1.reg 24 = m.reg 24 := by rw [a1]; simp [upd]
  have e16 : m1.reg 16 = objHeader n st := by rw [a1]; simp [upd, objHeader]
  have e0 : m.reg 24 + UInt64.ofNat 0 = m.reg 24 := UInt64.add_zero _
  simp only [e24, e16, e0, a2] at b3
  rw [b3] at h
  exact h.after (fun r hr => by rw [b1 r (by omega)]; show m1.reg r = _; rw [a1]; simp [upd, show r ≠ 16 by omega]) (by rw [b2]; exact a3)

end A64proof
