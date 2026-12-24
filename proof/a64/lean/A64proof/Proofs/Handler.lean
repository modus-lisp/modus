import A64proof.Program
import A64proof.Proofs.Cold
import A64proof.Proofs.Win

/-!
# The handler traps' words, run

`push_ok`, `pop_ok`: the two routines, from their first word back to x30, are `pushM` and `popM` on memory.
`keep_ok`: a call of one, x30 kept in the thread's word.
-/
namespace A64proof
open Mvmproof

variable [Loc]

/-- Nothing but the registers `X` (and memory, and the flags). -/
def Fx (X : List Nat) (m m' : A) : Prop := (∀ r, r ∉ X → m'.reg r = m.reg r) ∧ m'.sp = m.sp

omit [Loc] in
theorem Fx.trans {X Y Z : List Nat} {a b d : A} (h1 : Fx X a b) (h2 : Fx Y b d) (hx : ∀ r ∈ X, r ∈ Z) (hy : ∀ r ∈ Y, r ∈ Z) : Fx Z a d :=
  ⟨fun r hr => (h2.1 r fun h => hr (hy r h)).trans (h1.1 r fun h => hr (hx r h)), h2.2.trans h1.2⟩

/-! ## The new words -/

omit [Loc] in
theorem dec_cbnzTo {t k : Nat} (ht : t < 32) (hk : k < 1024) : decode (eCbnzTo t k).toNat = some (.cbnz t k) := by
  unfold eCbnzTo; dec1
  rw [show fld (0xB5000000 + k * 32 + t) 5 19 = k by simp only [fld_def]; omega,
    show fld (0xB5000000 + k * 32 + t) 0 5 = t by simp only [fld_def]; omega]
  congr 2; unfold sext; split <;> omega

omit [Loc] in
theorem dec_adr17 : decode (eAdr 17 3).toNat = some (.adr 17 12) := by decide
omit [Loc] in
theorem dec_br16 : decode (eBr 16).toNat = some (.brr 16) := by decide

/-- GE after a compare. -/
theorem cond_10 {m : A} {x y : UInt64} (h : m.fl = subF x y) : m.cond 10 = !slt x y := by
  have h2 := (subF_cc x y m h).2
  have : m.cond 10 = !(m.n != m.v) := by simp [A.cond, bne]
  rw [this, h2]; rfl

theorem slt_170 {k : Nat} (hk : k < 170) : slt (UInt64.ofNat k) (UInt64.ofNat 170) = true := by
  have e : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; omega
  have e' : (UInt64.ofNat 170).toNat = 170 := rfl
  rw [slt_lt (by omega) (by omega), e, e']; simpa using hk

/-! ## The pieces -/

omit [Loc] in
theorem at_comm (fs : UInt64) (o : Nat) : UInt64.ofNat o + fs = at' fs o := UInt64.add_comm _ _
omit [Loc] in
theorem at_at (fs : UInt64) (o p : Nat) : at' fs o + UInt64.ofNat p = at' fs (o + p) := by
  unfold at'; rw [UInt64.add_assoc, UInt64.ofNat_add]
omit [Loc] in
theorem at_0 (fs : UInt64) (o : Nat) : at' fs o + UInt64.ofNat 0 = at' fs o := at_at fs o 0

theorem seg_tls {d sc lo hi : Nat} (hd : d < 31) (hs : sc < 31) (hne : d ≠ sc) (hl : lo < 65536) (hh : hi < 65536) :
    Seg (tlsT d sc lo hi) (fun m m' => Fx [d, sc] m m' ∧ m'.mem = m.mem ∧ m'.reg d = at' m.tp (lo + 65536 * hi)) := by
  refine (seg_cons (dec_movz (d := d) (i := lo) (hw := 0) (by omega) hl (by decide)) <|
    seg_cons (dec_movk (d := d) (i := hi) (hw := 1) (by omega) hh (by decide)) <|
    seg_cons (dec_mrsTp (t := sc) (by omega)) <| seg_w (dec_addReg (d := d) (n := d) (m := sc) (by omega) (by omega) (by omega))).mono fun m m' h => ?_
  rw [ex_movz hd, ex_movk hd, ex_mrsTp hs, ex_addR hd, rz_of hd, rz_of hs] at h
  subst h
  refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, upd, hr.1, hr.2]
  · simp only [A.put, upd, if_true, if_neg hne]
    rw [← at_comm]; congr 1; congr 1
    rw [UInt64.toNat_ofNat', show 16 * 0 = 0 from rfl, show 16 * 1 = 16 from rfl]; omega

theorem seg_tls18 {d sc off : Nat} (hd : d < 31) (hs : sc < 31) (hne : d ≠ sc) (h18 : sc ≠ 18) (ho : off < 4096) :
    Seg (tls18T d sc off) (fun m m' => m.reg 18 = 0x10000000 → Fx [d, sc] m m' ∧ m'.mem = m.mem ∧ m'.fl = m.fl ∧ m'.reg d = at' m.tp (0x10000000 + off)) := by
  refine (seg_cons (dec_addImm (d := d) (n := 18) (i := off) (by omega) (by decide) ho) <|
    seg_cons (dec_mrsTp (t := sc) (by omega)) <| seg_w (dec_addReg (d := d) (n := d) (m := sc) (by omega) (by omega) (by omega))).mono fun m m' h e18 => ?_
  rw [ex_addI hd (by decide), ex_mrsTp hs, ex_addR hd, rz_of hd, rz_of hs] at h
  subst h
  refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, upd, hr.1, hr.2]
  · simp only [A.put, upd, if_true, if_neg hne]
    rw [e18, show (0x10000000 : UInt64) = UInt64.ofNat 0x10000000 from rfl, ← UInt64.ofNat_add]; exact at_comm _ _

theorem seg_copy3 {s d t : Nat} (hs : s < 31) (hd : d < 31) (ht : t < 31) (hts : t ≠ s) (htd : t ≠ d) :
    Seg (copy3T s d t) (fun m m' => ∀ fs a b, m.reg s = at' fs a → m.reg d = at' fs b → a < 2 ^ 31 → b < 2 ^ 31 → a + 24 ≤ b ∨ b + 24 ≤ a →
      Fx [t] m m' ∧ m'.fl = m.fl ∧ m'.mem = copyM fs a b m.mem) := by
  have L : ∀ {o}, o < 32768 → o % 8 = 0 → decode (eLdr t s o).toNat = some (.ldr t s o) := fun h1 h2 => dec_ldr (by omega) (by omega) h1 h2
  have T : ∀ {o}, o < 32768 → o % 8 = 0 → decode (eStr t d o).toNat = some (.str t d o) := fun h1 h2 => dec_str (by omega) (by omega) h1 h2
  refine (seg_cons (L (o := 0) (by decide) rfl) <| seg_cons (T (o := 0) (by decide) rfl) <| seg_cons (L (o := 8) (by decide) rfl) <|
    seg_cons (T (o := 8) (by decide) rfl) <| seg_cons (L (o := 16) (by decide) rfl) <| seg_w (T (o := 16) (by decide) rfl)).mono
    fun m m' h fs a b ha hb a1 b1 hab => ?_
  rw [ex_ldr ht hs, ex_str' ht hd, ex_ldr ht hs, ex_str' ht hd, ex_ldr ht hs, ex_str' ht hd] at h
  subst h
  refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp [A.put, A.st, upd, hr]
  · simp only [A.put, A.st, upd, if_true, if_neg (Ne.symm hts), if_neg (Ne.symm htd), ha, hb, at_at, Nat.add_zero]
    unfold copyM
    rw [at_ne _ (by omega) (by omega) (by omega), at_ne _ (o := b + 8) (p := a + 16) (by omega) (by omega) (by omega), at_ne _ (by omega) (by omega) (by omega)]

theorem seg_dep : Seg depT (fun m m' => Fx [9, 10] m m' ∧ m'.mem = m.mem ∧ m'.reg 9 = at' m.tp hDep ∧ m'.reg 10 = read64 m.mem (at' m.tp hDep)) := by
  refine (seg_cons (dec_movz (d := 9) (i := 0x1001) (hw := 1) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_mrsTp (t := 10) (by decide)) <| seg_cons (dec_addReg (d := 9) (n := 9) (m := 10) (by decide) (by decide) (by decide)) <|
    seg_w (dec_ldr (t := 10) (n := 9) (off := 0) (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => ?_
  rw [ex_movz (by decide), ex_mrsTp (by decide), ex_addR (by decide), ex_ldr (by decide) (by decide), rz_of (by decide), rz_of (by decide)] at h
  subst h
  have e : UInt64.ofNat (0x1001 * 2 ^ (16 * 1)) + m.tp = at' m.tp hDep := at_comm _ _
  refine ⟨⟨fun r hr => ?_, rfl⟩, rfl, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [A.put, upd, hr.1, hr.2]
  · simp only [A.put, upd, if_true, Nat.reduceEqDiff, if_false]; exact e
  · simp only [A.put, upd, if_true, Nat.reduceEqDiff, if_false]; rw [e, at_0]

theorem seg_frm : Seg frmT (fun m m' => ∀ k, k < 171 → m.reg 9 = at' m.tp hDep → m.reg 10 = UInt64.ofNat k →
    Fx [11, 12, 13] m m' ∧ m'.mem = m.mem ∧ m'.reg 11 = at' m.tp (hFrm k) ∧ m'.reg 12 = at' m.tp hArm) := by
  refine ((seg_cons (dec_addImm (d := 11) (n := 9) (i := 8) (by decide) (by decide) (by decide)) <|
    seg_cons (dec_addLsl (d := 11) (n := 11) (m := 10) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide)) <|
    seg_w (dec_addLsl (d := 11) (n := 11) (m := 10) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide))).tp.seq
    (seg_tls (d := 12) (sc := 13) (lo := 0x180) (hi := 0x1000) (by decide) (by decide) (by decide) (by decide) (by decide))).mono ?_
  rintro m m' ⟨m1, ⟨h, ht⟩, ⟨a1, a2⟩, a3, a4⟩ k hk h9 h10
  rw [ex_addI (by decide) (by decide), ex_addlsl (by decide) (by decide) (by decide), ex_addlsl (by decide) (by decide) (by decide)] at h
  have sh : ∀ j : Nat, j < 8 → UInt64.ofNat k <<< j.toUInt64 = UInt64.ofNat (k * 2 ^ j) := fun j hj => u64_eq (by
    have ej : j.toUInt64.toNat = j := by show (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; omega
    have : k * 2 ^ j < 171 * 2 ^ 8 := Nat.mul_lt_mul_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
    rw [UInt64.toNat_shiftLeft, ej, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show j < 64 by omega),
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)])
  have r11 : m1.reg 11 = at' m.tp (hFrm k) := by
    rw [h]; simp only [A.put, upd, if_true, Nat.reduceEqDiff, if_false, h9, h10]
    rw [sh 4 (by decide), sh 3 (by decide), at_at, at_at, at_at]; congr 1; unfold hDep hFrm; omega
  refine ⟨⟨fun r hr => ?_, a2.trans (by rw [h]; rfl)⟩, a3.trans (by rw [h]; rfl), (a1 11 (by decide)).trans r11, by rw [a4, ht]; rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [a1 r (by simp [hr.2.1, hr.2.2]), h]; simp [A.put, upd, hr.1]

/-! ## The routines -/

section
variable {code : List UInt32} {base b s : Nat} {m : A}

/-- A `ret`. -/
theorem reach_back {c : List UInt32} {i : Nat} (hc : (eRet :: c) <+: code.drop i) (hp : m.pc.toNat = base + 4 * i) (h30 : (m.reg 30).toNat = base + 4 * b) :
    Reach code base b m (fun m' => m' = { m with pc := m'.pc }) :=
  (reach_1 (j := b) dec_ret hp hc (by show (m.rz 30).toNat = _; exact h30)).mono fun m1 e => by rw [e]; rfl

/-- `cmp x10, #170; b.ge`, not taken. -/
theorem reach_170 {c : List UInt32} {i t k : Nat} (ht : t < 1024) (hc : (eSubsImm 31 10 170 :: eBcondTo 10 t :: c) <+: code.drop i)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 2) < 2 ^ 64) (hk : k < 170) (h10 : m.reg 10 = UInt64.ofNat k) :
    Reach code base (i + 2) m (fun m' => m'.reg = m.reg ∧ m'.sp = m.sp ∧ m'.mem = m.mem) := by
  have h1 := (seg_w (dec_subsImm (d := 31) (n := 10) (i := 170) (by decide) (by decide) (by decide))).reach hp
    (by simp only [List.length_singleton]; omega) ((List.prefix_append [_] _).trans hc)
  refine h1.trans fun m1 hp1 e => ?_
  rw [ex_cmpI (by decide)] at e
  have fl : m1.fl = subF (UInt64.ofNat k) (UInt64.ofNat 170) := by rw [e, ← h10]; rfl
  refine (reach_bcond (j := i + 2) (cc := 10) (off := t) (dec_bcondTo (by decide) ht) hp1 (prefix_right (t := [eSubsImm 31 10 170]) hc) (by
    rw [cond_10 fl, slt_170 hk]; simp; omega) hb).mono fun m2 e2 => ?_
  rw [e2, e]; exact ⟨rfl, rfl, rfl⟩

theorem push_ok {k : Nat} (hc : hPushT <+: code.drop s) (hs : base + 4 * (s + 21) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * s)
    (h30 : (m.reg 30).toNat = base + 4 * b) (hk : k < 170) (hd : read64 m.mem (at' m.tp hDep) = UInt64.ofNat k) :
    Reach code base b m (fun m' => Fx [9, 10, 11, 12, 13] m m' ∧ m'.mem = pushM m.tp k m.mem) := by
  have p0 : depT ++ (eSubsImm 31 10 170 :: eBcondTo 10 17 :: (frmT ++ (copy3T 12 11 13 ++ ([eAddImm 10 10 1, eStr 10 9 0] ++ [eRet])))) <+: code.drop s := by
    simpa [hPushT] using hc
  have p1 := prefix_right p0
  have p2 := prefix_right (t := [eSubsImm 31 10 170, eBcondTo 10 17]) p1
  have p3 := prefix_right (t := frmT) p2
  have p4 := prefix_right p3
  have p5 := prefix_right p4
  refine (seg_dep.reach hp (by simp only [depT, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p0)).trans' fun m1 hp1 ⟨a1, a2, a3, a4⟩ t1 => ?_
  rw [hd] at a4
  refine (reach_170 (by decide) p1 hp1 (by simp only [depT, List.length_cons, List.length_nil]; omega) hk a4).trans' fun m2 hp2 ⟨b1, b2, b3⟩ t2 => ?_
  refine (seg_frm.reach hp2 (by simp only [depT, frmT, tlsT, List.length_cons, List.length_nil, List.length_append]; omega) ((List.prefix_append _ _).trans p2)).trans' fun m3 hp3 h t3 => ?_
  obtain ⟨c1, c2, c3, c4⟩ := h k (by omega) (by rw [b1, a3, t2, t1]) (by rw [b1]; exact a4)
  refine ((seg_copy3 (s := 12) (d := 11) (t := 13) (by decide) (by decide) (by decide) (by decide) (by decide)).reach hp3
    (by simp only [depT, frmT, tlsT, copy3T, List.length_cons, List.length_nil, List.length_append]; omega) ((List.prefix_append _ _).trans p3)).trans' fun m4 hp4 h t4 => ?_
  obtain ⟨d1, -, d2⟩ := h _ _ _ c4 c3 (by unfold hArm; omega) (by unfold hFrm; omega) (by unfold hArm hFrm; omega)
  refine ((seg_cons (dec_addImm (d := 10) (n := 10) (i := 1) (by decide) (by decide) (by decide)) <|
    seg_w (dec_str (t := 10) (n := 9) (off := 0) (by decide) (by decide) (by decide) (by decide))).reach hp4
    (by simp only [depT, frmT, tlsT, copy3T, List.length_cons, List.length_nil, List.length_append]; omega) ((List.prefix_append _ _).trans p4)).trans' fun m5 hp5 e t5 => ?_
  rw [ex_addI (by decide) (by decide), ex_str' (by decide) (by decide)] at e
  have r9 : m4.reg 9 = at' m.tp hDep := by rw [d1.1 9 (by decide), c1.1 9 (by decide), b1, a3]
  have r10 : m4.reg 10 = UInt64.ofNat k := by rw [d1.1 10 (by decide), c1.1 10 (by decide), b1, a4]
  have f5 : Fx [10] m4 m5 := by
    subst e; exact ⟨fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [A.put, A.st, upd, hr], rfl⟩
  have m5m : m5.mem = pushM m.tp k m.mem := by
    rw [e]; simp only [A.put, A.st, upd, if_true, Nat.reduceEqDiff, if_false]
    rw [r9, r10, at_0, d2, c2, b3, a2, t2, t1, ← UInt64.ofNat_add]; rfl
  have fx : Fx [9, 10, 11, 12, 13] m m5 :=
    (((a1.trans (Y := []) (Z := [9, 10]) ⟨fun r _ => by rw [b1], b2⟩ (by decide) (by decide)).trans c1 (Z := [9, 10, 11, 12, 13]) (by decide) (by decide)).trans d1
      (Z := [9, 10, 11, 12, 13]) (by decide) (by decide)).trans f5 (by decide) (by decide)
  refine (reach_back p5 hp5 (by rw [fx.1 30 (by decide)]; exact h30)).mono fun m6 e6 => ?_
  rw [e6]; exact ⟨fx, m5m⟩

theorem pop_ok {k : Nat} (hc : hPopT <+: code.drop s) (hs : base + 4 * (s + 31) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * s)
    (h30 : (m.reg 30).toNat = base + 4 * b) (hk : k < 170) (hd : read64 m.mem (at' m.tp hDep) = UInt64.ofNat (k + 1)) :
    Reach code base b m (fun m' => Fx [9, 10, 11, 12, 13] m m' ∧ m'.mem = popM m.tp k m.mem) := by
  have p0 : depT ++ ([eCbnzTo 10 9] ++ ((tlsT 12 13 0x180 0x1000 ++ [eStr 31 12 0, eStr 31 12 8, eStr 31 12 16, eRet]) ++ ([eSubImm 10 10 1, eStr 10 9 0] ++
      (eSubsImm 31 10 170 :: eBcondTo 10 15 :: (frmT ++ (copy3T 11 12 13 ++ [eRet])))))) <+: code.drop s := by
    simpa [hPopT] using hc
  have p1 := prefix_right p0
  have p2 := prefix_right p1
  have p3 := prefix_right p2
  have p4 := prefix_right p3
  have p5 := prefix_right (t := [eSubsImm 31 10 170, eBcondTo 10 15]) p4
  have p6 := prefix_right (t := frmT) p5
  have p7 := prefix_right p6
  refine (seg_dep.reach hp (by simp only [depT, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p0)).trans' fun m1 hp1 ⟨a1, a2, a3, a4⟩ t1 => ?_
  rw [hd] at a4
  have hne : m1.rz 10 ≠ 0 := by
    rw [rz_of (by decide), a4]; intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat'] at this; simp at this; omega
  have ex : exec (.cbnz 10 (9 : Nat)) m1 = { m1 with pc := m1.pc + UInt64.ofInt (4 * ((9 : Nat) : Int)) } := by simp only [exec]; rw [if_neg hne]
  refine (reach_1 (j := s + depT.length + [eCbnzTo 10 9].length + (tlsT 12 13 0x180 0x1000 ++ [eStr 31 12 0, eStr 31 12 8, eStr 31 12 16, eRet]).length)
    (dec_cbnzTo (t := 10) (k := 9) (by decide) (by decide)) hp1 p1 (by
      rw [ex]; exact pc_off hp1 (by simp only [depT, tlsT, List.length_cons, List.length_nil, List.length_append]; omega) (by simp only [depT, tlsT, List.length_cons, List.length_nil, List.length_append]; omega))).trans' fun m2 hp2 e2 t2 => ?_
  rw [ex] at e2
  refine ((seg_cons (dec_subImm (d := 10) (n := 10) (i := 1) (by decide) (by decide) (by decide)) <|
    seg_w (dec_str (t := 10) (n := 9) (off := 0) (by decide) (by decide) (by decide) (by decide))).reach hp2
    (by simp only [depT, tlsT, List.length_cons, List.length_nil, List.length_append]; omega) ((List.prefix_append _ _).trans p3)).trans' fun m3 hp3 e3 t3 => ?_
  rw [ex_subI (by decide) (by decide), ex_str' (by decide) (by decide)] at e3
  have r9 : m2.reg 9 = at' m.tp hDep := by rw [e2]; exact a3
  have r10 : m2.reg 10 - UInt64.ofNat 1 = UInt64.ofNat k := by
    rw [e2]; show m1.reg 10 - _ = _
    rw [a4]; exact u64_eq (by rw [toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega)
  have f3 : Fx [10] m1 m3 := by
    subst e3; subst e2; exact ⟨fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [A.put, A.st, upd, hr], rfl⟩
  have q10 : m3.reg 10 = UInt64.ofNat k := by rw [e3]; simp only [A.put, A.st, upd, if_true]; exact r10
  have q9 : m3.reg 9 = at' m.tp hDep := by rw [f3.1 9 (by decide)]; exact a3
  have m3m : m3.mem = write64 m.mem (at' m.tp hDep) (UInt64.ofNat k) := by
    rw [e3]; simp only [A.put, A.st, upd, if_true, Nat.reduceEqDiff, if_false]
    rw [r9, r10, at_0, e2]; show write64 m1.mem _ _ = _; rw [a2]
  refine (reach_170 (by decide) p4 hp3 (by simp only [depT, tlsT, List.length_cons, List.length_nil, List.length_append]; omega) hk q10).trans' fun m4 hp4 ⟨b1, b2, b3⟩ t4 => ?_
  refine (seg_frm.reach hp4 (by simp only [depT, frmT, tlsT, List.length_cons, List.length_nil, List.length_append]; omega) ((List.prefix_append _ _).trans p5)).trans' fun m5 hp5 h t5 => ?_
  have tt : m4.tp = m.tp := t4.trans (t3.trans (t2.trans t1))
  obtain ⟨c1, c2, c3, c4⟩ := h k (by omega) (by rw [b1, q9, tt]) (by rw [b1]; exact q10)
  refine ((seg_copy3 (s := 11) (d := 12) (t := 13) (by decide) (by decide) (by decide) (by decide) (by decide)).reach hp5
    (by simp only [depT, frmT, tlsT, copy3T, List.length_cons, List.length_nil, List.length_append]; omega) ((List.prefix_append _ _).trans p6)).trans' fun m6 hp6 h t6 => ?_
  obtain ⟨d1, -, d2⟩ := h _ _ _ c3 c4 (by unfold hFrm; omega) (by unfold hArm; omega) (by unfold hArm hFrm; omega)
  have fx : Fx [9, 10, 11, 12, 13] m m6 :=
    (((a1.trans f3 (Z := [9, 10]) (by decide) (by decide)).trans (Y := []) (Z := [9, 10]) ⟨fun r _ => by rw [b1], b2⟩ (by decide) (by decide)).trans c1
      (Z := [9, 10, 11, 12, 13]) (by decide) (by decide)).trans d1 (by decide) (by decide)
  refine (reach_back p7 hp6 (by rw [fx.1 30 (by decide)]; exact h30)).mono fun m7 e7 => ?_
  rw [e7]; exact ⟨fx, by show m6.mem = _; rw [d2, c2, b3, m3m, tt]; rfl⟩

/-! ## A call of one, x30 kept -/

/-- The call itself. -/
theorem callH_ok {i off : Nat} {T H : List UInt32} {v : Option UInt64} (hK : CallH code base i off T v H) (hc : H <+: code.drop i) (hb : base + 4 * (i + H.length) < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * i) (ho : off < 4096) (h18 : m.reg 18 = 0x10000000) (hv : ∀ w, v = some w → read64 m.mem (0x10000000 + UInt64.ofNat off) = w) :
    ∃ s, T <+: code.drop s ∧ base + 4 * (s + T.length) < 2 ^ 64 ∧
      Reach code base s m (fun m' => Fx [16, 30] m m' ∧ m'.mem = m.mem ∧ (m'.reg 30).toNat = base + 4 * (i + H.length)) := by
  cases v with
  | none =>
    obtain ⟨k, rfl, ⟨k1, k2⟩, s, hs, hTc, hTb⟩ := hK
    simp only [List.length_singleton] at hb ⊢
    refine ⟨s, hTc, hTb, (reach_1 (j := s) (dec_bl k1 k2) hp hc (pc_off hp hs (by omega))).mono fun m1 e => ⟨⟨fun r hr => ?_, by rw [e]; rfl⟩, by rw [e]; rfl, ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [e]; show upd m.reg 30 _ r = _; simp [upd, hr.2]
    · rw [e]; show (upd m.reg 30 (m.pc + 4) 30).toNat = _
      simp only [upd, if_true]; exact pc_next hp hb
  | some w =>
    obtain ⟨rfl, s, hs, hTc, hTb⟩ := hK
    simp only [viaT, List.length_cons, List.length_nil] at hb ⊢
    refine ⟨s, hTc, hTb, ((seg_cons (dec_addImm (d := 16) (n := 18) (i := off) (by decide) (by decide) ho) <|
      seg_w (dec_ldr (t := 16) (n := 16) (off := 0) (by decide) (by decide) (by decide) (by decide))).reach hp
      (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_, _] _).trans hc)).trans fun m1 hp1 e => ?_⟩
    rw [ex_addI (by decide) (by decide), ex_ldr (by decide) (by decide)] at e
    have r16 : m1.reg 16 = w := by
      rw [e]; simp only [A.put, upd, if_true]; rw [h18]
      exact (congrArg (read64 m.mem) (UInt64.add_zero _)).trans (hv w rfl)
    refine (reach_1 (j := s) (dec_blr (n := 16) (by decide)) hp1 (prefix_right (t := [eAddImm 16 18 off, eLdr 16 16 0]) hc)
      (by show (m1.reg 16).toNat = _; rw [r16]; exact hs)).mono fun m2 e2 => ⟨⟨fun r hr => ?_, by rw [e2, e]; rfl⟩, by rw [e2, e]; rfl, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [e2]; show upd m1.reg 30 _ r = _; rw [e]; simp [A.put, upd, hr.1, hr.2]
    · rw [e2]; show (upd m1.reg 30 (m1.pc + 4) 30).toNat = _
      simp only [upd, if_true]; exact pc_next hp1 hb

theorem keep_ok {i off : Nat} {T H : List UInt32} {v : Option UInt64} (F : (Nat → UInt8) → Nat → UInt8) (hF : ∀ M x, ¬ Hw m.tp x → F M x.toNat = M x.toNat)
    (hK : CallH code base (i + 5) off T v H) (hc : keepT H <+: code.drop i) (hb : base + 4 * (i + 5 + H.length + 5) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * i)
    (ho : off < 4096) (h18 : m.reg 18 = 0x10000000) (hv : ∀ w, v = some w → read64 (write64 m.mem (at' m.tp 0x1000FFF0) (m.reg 30)) (0x10000000 + UInt64.ofNat off) = w)
    (hT : ∀ s b (m1 : A), T <+: code.drop s → base + 4 * (s + T.length) < 2 ^ 64 → m1.pc.toNat = base + 4 * s → (m1.reg 30).toNat = base + 4 * b → m1.tp = m.tp →
      m1.mem = write64 m.mem (at' m.tp 0x1000FFF0) (m.reg 30) →
      Reach code base b m1 (fun m' => Fx [9, 10, 11, 12, 13] m1 m' ∧ m'.mem = F m1.mem)) :
    Reach code base (i + 5 + H.length + 5) m (fun m' => Fx [9, 10, 11, 12, 13, 16] m m' ∧ m'.mem = F (write64 m.mem (at' m.tp 0x1000FFF0) (m.reg 30))) := by
  have p0 : tlsT 16 9 0xFFF0 0x1000 ++ ([eStr 30 16 0] ++ (H ++ (tlsT 16 9 0xFFF0 0x1000 ++ [eLdr 30 16 0]))) <+: code.drop i := by simpa [keepT] using hc
  have p1 := prefix_right p0
  have p2 := prefix_right p1
  have p3 := prefix_right p2
  have p4 := prefix_right p3
  have tl := seg_tls (d := 16) (sc := 9) (lo := 0xFFF0) (hi := 0x1000) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine (tl.reach hp (by simp only [tlsT, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p0)).trans' fun m1 hp1 ⟨a1, a2, a3⟩ t1 => ?_
  refine ((seg_w (dec_str (t := 30) (n := 16) (off := 0) (by decide) (by decide) (by decide) (by decide))).reach hp1
    (by simp only [tlsT, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p1)).trans' fun m2 hp2 e2 t2 => ?_
  rw [ex_str' (by decide) (by decide), a3, at_0, a2, a1.1 30 (by decide)] at e2
  have hi5 : i + (tlsT 16 9 0xFFF0 0x1000).length + [eStr 30 16 0].length = i + 5 := rfl
  rw [hi5] at p2 p3 hp2
  have mm2 : m2.mem = write64 m.mem (at' m.tp 0x1000FFF0) (m.reg 30) := by rw [e2]; rfl
  obtain ⟨s, hTc, hTb, hR⟩ := callH_ok hK ((List.prefix_append _ _).trans p2) (by omega) hp2 ho
    (by rw [e2]; exact (a1.1 18 (by decide)).trans h18) (by rw [mm2]; exact hv)
  refine hR.trans' fun m3 hp3 ⟨e3, e3m, r30⟩ t3 => ?_
  have mm3 : m3.mem = write64 m.mem (at' m.tp 0x1000FFF0) (m.reg 30) := e3m.trans mm2
  have tt : m3.tp = m.tp := t3.trans (t2.trans t1)
  have f3 : Fx [9, 16, 30] m m3 := by
    refine a1.trans (Y := [16, 30]) (b := m1) ⟨fun r hr => ?_, by rw [e3.2, e2]; rfl⟩ (by decide) (by decide)
    rw [e3.1 r hr, e2]; rfl
  refine (hT s (i + 5 + H.length) m3 hTc hTb hp3 r30 tt mm3).trans' fun m4 hp4 ⟨b1, b2⟩ t4 => ?_
  refine (tl.reach hp4 (by simp only [tlsT, List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans p3)).trans' fun m5 hp5 ⟨c1, c2, c3⟩ t5 => ?_
  refine ((seg_w (dec_ldr (t := 30) (n := 16) (off := 0) (by decide) (by decide) (by decide) (by decide))).reach (i := i + 5 + H.length + 4) hp5
    (by simp only [List.length_singleton]; omega) p4).mono fun m6 e6 => ?_
  rw [ex_ldr (by decide) (by decide), c3, at_0, c2, b2, t4, tt] at e6
  have m6m : m6.mem = F (write64 m.mem (at' m.tp 0x1000FFF0) (m.reg 30)) := by rw [e6]; show m5.mem = _; rw [c2, b2, mm3]
  have rd : read64 (F m3.mem) (at' m.tp 0x1000FFF0) = m.reg 30 := by
    rw [mm3]
    refine (read64_agree fun j hj => hF _ _ ?_).trans (read64_write64 _ _ _)
    rw [hw_iff, at_sub m.tp (by omega)]; omega
  rw [rd] at e6
  have f5 := ((f3.trans b1 (Z := [9, 10, 11, 12, 13, 16, 30]) (by decide) (by decide)).trans c1 (Z := [9, 10, 11, 12, 13, 16, 30]) (by decide) (by decide))
  refine ⟨⟨fun r hr => ?_, by rw [e6]; exact f5.2⟩, m6m⟩
  by_cases h : r = 30
  · subst h; rw [e6]; simp [A.put, upd]
  · rw [e6]; show upd m5.reg 30 _ r = _; simp only [upd, if_neg h]
    exact f5.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; omega)
end

end A64proof
