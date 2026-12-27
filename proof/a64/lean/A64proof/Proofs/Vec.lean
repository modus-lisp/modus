import A64proof.Proofs.Alloc

/-!
# Slice 5: the vectors with a run-time count

The zero loop, and the two templates around it: a word per element (`:alloc-array`,
`:alloc-string`) and packed elements (`:alloc-u8`, `:alloc-f32`).
-/

namespace A64proof
open Mvmproof

variable [Loc]

variable {code : List UInt32} {base i j : Nat} {m : A}

/-! ## The loop -/

theorem reach_zloop {cur lim : Nat} (h1 : cur < 31) (h2 : lim < 31) (hne : lim ≠ cur) (hb : base + 4 * (i + 4) < 2 ^ 64)
    (hc : zeroLoop cur lim <+: code.drop i) : ∀ (k : Nat) (m : A), m.pc.toNat = base + 4 * i →
    (m.reg lim).toNat = (m.reg cur).toNat + 8 * (k + 1) →
    Reach code base (i + 4) m (fun m' => (∀ r, r ≠ cur → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
      m'.mem = zeroW m.mem (m.reg cur) (k + 1)) := by
  have hc3 : [eBcondBack 3 3] <+: code.drop (i + 3) := prefix_right (t := [eStur 3 31 cur 0, eAddImm cur cur 8, eSubsReg 31 cur lim]) hc
  have hc0 : [eStur 3 31 cur 0, eAddImm cur cur 8, eSubsReg 31 cur lim] <+: code.drop i := (List.prefix_append _ [eBcondBack 3 3]).trans hc
  have it : Seg [eStur 3 31 cur 0, eAddImm cur cur 8, eSubsReg 31 cur lim] (fun m m' =>
      (∀ r, r ≠ cur → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.reg cur = m.reg cur + 8 ∧
      m'.mem = write64 m.mem (m.reg cur) 0 ∧ m'.fl = subF (m.reg cur + 8) (m.reg lim)) := by
    refine (seg_cons (dec_stur (by decide) (by decide) (by omega) (by decide)) (seg_cons (dec_addImm (i := 8) (by omega) (by omega) (by decide))
      (seg_w (dec_subsReg (by decide) (by omega) (by omega))))).mono fun m m' e => ?_
    rw [ex_sturz h1, ex_addI h1 h1, ex_cmpR, sext_lt (by decide)] at e; subst e
    have e0 : m.reg cur + UInt64.ofNat 0 = m.reg cur := UInt64.add_zero _
    refine ⟨fun r hr => ?_, rfl, ?_, ?_, ?_⟩
    · simp [A.put, A.next, A.setNZCV, upd, hr]
    · simp [A.put, A.next, A.setNZCV, upd]
    · simp [A.put, A.next, A.setNZCV]
    · rw [rz_of h1, rz_of h2]; simp [A.put, A.next, A.setNZCV, upd, A.fl, hne]
  intro k
  induction k with
  | zero =>
    intro m hp hl
    refine (it.reach hp (by simp only [List.length_cons, List.length_nil]; omega) hc0).trans fun m1 hp1 ⟨a1, a2, a3, a4, a5⟩ => ?_
    change _ = base + 4 * (i + 3) at hp1
    have h8 : (m.reg cur + 8).toNat = (m.reg cur).toNat + 8 := by
      rw [toNat_add]; have := (m.reg lim).toNat_lt; show ((m.reg cur).toNat + 8) % _ = _; omega
    refine (reach_bcond (j := i + 4) (dec_bcondBack (by decide) (by decide) (by decide)) hp1 hc3
      (by rw [cond_3 a5, if_neg (by rw [decide_eq_true (by omega)]; decide)]; simp; omega) hb).mono fun m2 e => ?_
    rw [e]; refine ⟨a1, a2, ?_⟩
    show m1.mem = _; rw [a4, zeroW_front]; rfl
  | succ k ih =>
    intro m hp hl
    refine (it.reach hp (by simp only [List.length_cons, List.length_nil]; omega) hc0).trans fun m1 hp1 ⟨a1, a2, a3, a4, a5⟩ => ?_
    change _ = base + 4 * (i + 3) at hp1
    have h8 : (m.reg cur + 8).toNat = (m.reg cur).toNat + 8 := by
      rw [toNat_add]; have := (m.reg lim).toNat_lt; show ((m.reg cur).toNat + 8) % _ = _; omega
    refine (reach_bcond (j := i) (dec_bcondBack (by decide) (by decide) (by decide)) hp1 hc3
      (by rw [cond_3 a5, if_pos (by rw [decide_eq_false (by omega)]; rfl)]; simp; omega) (by omega)).trans fun m2 hp2 e => ?_
    have r2 : ∀ r, m2.reg r = m1.reg r := fun r => by rw [e]
    have mm2 : m2.mem = m1.mem := by rw [e]
    refine (ih m2 hp2 (by rw [r2, r2, a1 lim hne, a3, h8]; omega)).mono fun m3 ⟨b1, b2, b3⟩ => ?_
    refine ⟨fun r hr => by rw [b1 r hr, r2, a1 r hr], by rw [b2, e]; exact a2, ?_⟩
    rw [b3, mm2, r2, a3, a4, zeroW_front m.mem]

/-! ## Arithmetic -/

theorem shl_n (x : UInt64) (k : Nat) (hk : k < 64) : (x <<< k.toUInt64).toNat = x.toNat * 2 ^ k % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, show k.toUInt64.toNat = k by show (UInt64.ofNat k).toNat = k; rw [UInt64.toNat_ofNat']; omega,
    Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
theorem shr_n (x : UInt64) (k : Nat) (hk : k < 64) : (x >>> k.toUInt64).toNat = x.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, show k.toUInt64.toNat = k by show (UInt64.ofNat k).toNat = k; rw [UInt64.toNat_ofNat']; omega,
    Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
theorem ofNat_n {k : Nat} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; omega

theorem header_eq {w : UInt64} {st : Nat} (hw : w.toNat < 2 ^ 56) (hs : st < 256) :
    (w <<< (8 : Nat).toUInt64) ||| UInt64.ofNat st = objHeader w.toNat st := by
  apply UInt64.toNat_inj.mp
  unfold objHeader
  rw [UInt64.toNat_or, shl_n _ _ (by decide), ofNat_n (by omega), ofNat_n (by omega), Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hs, Nat.shiftLeft_eq]
  omega

/-- Rounding down to a multiple of `2^k`. -/
theorem round_n (x : UInt64) (k : Nat) (hk : k < 64) : ((x >>> k.toUInt64) <<< k.toUInt64).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  rw [shl_n _ _ hk, shr_n _ _ hk, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.toNat_lt

/-! ## The templates -/

/-- The template after the mark, by kind. -/
def vecT (k : Vec) (pn d : Nat) : List UInt32 := match k with
  | .array => wordVecT 0x32 pn d
  | .string => wordVecT 0x31 pn d
  | .u8 => packVecT false pn d
  | .f32 => packVecT true pn d

/-- What a vector's template leaves in memory, from `g`: the header, the padding word, the elements' words. -/
def vecM (g : Nat → UInt8) (va : UInt64) (n st es : Nat) : Nat → UInt8 :=
  zeroW (write64 g va (objHeader n st)) (va + 8) ((es * n + 7) / 8 + 1)

theorem reach_wordVec {st pn d n : Nat} (hst : st < 256) (hpn : pn < 31) (h16 : pn ≠ 16) (h9 : pn ≠ 9)
    (hd : okReg d) (hd17 : d ≠ 17) (hn : (m.reg pn).toNat = n) (hn56 : n < 2 ^ 56)
    (hva : (m.reg 24).toNat + 16 * ((8 * n + 31) / 16) < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (wordVecT st pn d).length) < 2 ^ 64)
    (hc : wordVecT st pn d <+: code.drop i) :
    Reach code base (i + (wordVecT st pn d).length) m
      (AllocR d 9 (UInt64.ofNat (16 * ((8 * n + 31) / 16))) (vecM m.mem (m.reg 24) n st 8) m) := by
  have hpre : Seg [eLsl 16 pn 8, eMovz 9 st 0, eOrrReg 16 16 9, eStur 3 16 24 0, eAddImm 16 24 8, eAddImm 9 pn 1, eLsl 9 9 3, eAddReg 9 16 9]
      (fun m m' => (∀ r, r ≠ 9 → r ≠ 16 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.reg 16 = m.reg 24 + 8 ∧
        m'.reg 9 = m.reg 24 + 8 + ((m.reg pn + 1) <<< (3 : Nat).toUInt64) ∧
        m'.mem = write64 m.mem (m.reg 24) ((m.reg pn <<< (8 : Nat).toUInt64) ||| UInt64.ofNat st)) := by
    refine (seg_cons (dec_lsl (by decide) (by omega) (by decide) (by decide)) (seg_cons (dec_movz (by decide) (by omega) (by decide))
      (seg_cons (dec_orrReg (by decide) (by decide) (by decide)) (seg_cons (dec_stur (by decide) (by decide) (by decide) (by decide))
        (seg_cons (dec_addImm (i := 8) (by decide) (by decide) (by decide)) (seg_cons (dec_addImm (i := 1) (by decide) (by omega) (by decide))
          (seg_cons (dec_lsl (by decide) (by decide) (by decide) (by decide)) (seg_w (dec_addReg (by decide) (by decide) (by decide)))))))))).mono ?_
    intro m m' e
    rw [ex_lsl (by decide), ex_movz (by decide), ex_orrR (by decide), ex_stur (by decide) (by decide), ex_addI (by decide) hpn,
      ex_addI (by decide) (by decide), ex_lsl (by decide), ex_addR (by decide), rz_of hpn, sext_lt (by decide)] at e
    subst e
    refine ⟨fun r r1 r2 => ?_, rfl, ?_, ?_, ?_⟩
    · simp [A.put, upd, r1, r2]
    · simp [A.put, upd]
    · simp [A.put, upd, A.rz, h16, h9]
    · simp [A.put, upd, A.rz, writeN_8]
  have hfin : Seg ([eAddImm 17 pn 3, eLsr 17 17 1, eLsl 17 17 4] ++ allocEnd d 9 [eAddReg 24 24 17]) (fun m m' =>
      AllocR d 9 (((m.reg pn + 3) >>> (1 : Nat).toUInt64) <<< (4 : Nat).toUInt64) m.mem m m') := by
    refine (seg_cons (dec_addImm (i := 3) (by decide) (by omega) (by decide)) (seg_cons (dec_lsr (by decide) (by decide) (by decide))
      (seg_cons (dec_lsl (by decide) (by decide) (by decide) (by decide)) (seg_allocEnd hd hd17 (by decide) seg_moveR (fun m w => ?_))))).mono ?_
    · simp [A.put, upd, Ne.symm (dreg_ok d).2.1]
    · intro m m' h
      rw [ex_addI (by decide) hpn, ex_lsr (by decide), ex_lsl (by decide)] at h
      have h' := h.after (m := m) (fun r hr => by simp [A.put, upd, show r ≠ 17 by omega]) rfl
      simpa [A.put, upd, A.rz] using h'
  have hc1 := prefix_right hc
  have hc2 := prefix_right (t := zeroLoop 16 9) hc1
  have hl : (wordVecT st pn d).length = 8 + (4 + ([eAddImm 17 pn 3, eLsr 17 17 1, eLsl 17 17 4] ++ allocEnd d 9 [eAddReg 24 24 17]).length) := by
    unfold wordVecT; rw [List.length_append, List.length_append]; rfl
  rw [hl, ← Nat.add_assoc, ← Nat.add_assoc] at hb ⊢
  refine (hpre.reach hp (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans hc)).trans
    fun m1 hp1 ⟨a1, a2, a3, a4, a5⟩ => ?_
  have vlt := (m.reg 24).toNat_lt
  have e8 : (m.reg 24 + 8).toNat = (m.reg 24).toNat + 8 := by
    rw [toNat_add]; show ((m.reg 24).toNat + 8) % _ = _; omega
  have e1 : (m.reg pn + 1).toNat = n + 1 := by rw [toNat_add, hn]; show (n + 1) % _ = _; omega
  have e3 : (m.reg pn + 3).toNat = n + 3 := by rw [toNat_add, hn]; show (n + 3) % _ = _; omega
  refine (reach_zloop (i := i + 8) (by decide) (by decide) (by decide) (by omega) ((List.prefix_append _ _).trans hc1) n m1 hp1
    (by rw [a3, a4, toNat_add, e8, shl_n _ _ (by decide), e1]; omega)).trans fun m2 hp2 ⟨b1, b2, b3⟩ => ?_
  have r2 : ∀ r, r ≠ 9 → r ≠ 16 → m2.reg r = m.reg r := fun r h1 h2 => by rw [b1 r h2, a1 r h1 h2]
  refine (hfin.reach hp2 hb hc2).mono fun m3 h => ?_
  have hsz : ((m2.reg pn + 3) >>> (1 : Nat).toUInt64) <<< (4 : Nat).toUInt64 = UInt64.ofNat (16 * ((8 * n + 31) / 16)) := by
    apply UInt64.toNat_inj.mp
    rw [r2 pn h9 h16, shl_n _ _ (by decide), shr_n _ _ (by decide), e3, ofNat_n (by omega)]; omega
  have hm : m2.mem = vecM m.mem (m.reg 24) n st 8 := by
    rw [b3, a5, a3, header_eq (by omega) hst, hn]; unfold vecM
    rw [show (8 * n + 7) / 8 = n by omega]
  rw [hsz, hm] at h
  exact h.after (fun r hr => r2 r (by omega) (by omega)) (by rw [b2, a2])

theorem reach_packVec {pn d n : Nat} (f32 : Bool) (hpn : pn < 31)
    (hd : okReg d) (hd17 : d ≠ 17) (hn : (sarW (m.reg pn) 1).toNat = n) (hn56 : n < 2 ^ 56)
    (hva : (m.reg 24).toNat + 16 * (((if f32 then 4 else 1) * n + 31) / 16) < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (packVecT f32 pn d).length) < 2 ^ 64)
    (hc : packVecT f32 pn d <+: code.drop i) :
    Reach code base (i + (packVecT f32 pn d).length) m
      (AllocR d 9 (UInt64.ofNat (16 * (((if f32 then 4 else 1) * n + 31) / 16)))
        (vecM m.mem (m.reg 24) n (if f32 then 0x12 else 0x11) (if f32 then 4 else 1)) m) := by
  generalize hst : (if f32 then 0x12 else 0x11 : Nat) = st at *
  have hst' : st < 256 := by subst hst; split <;> decide
  have h1 : Seg [eAsr 9 pn 1, eLsl 16 9 8, eMovz 10 st 0, eOrrReg 16 16 10, eStur 3 16 24 0] (fun m m' =>
      (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 16 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.reg 9 = sarW (m.reg pn) 1 ∧
      m'.mem = write64 m.mem (m.reg 24) ((sarW (m.reg pn) 1 <<< (8 : Nat).toUInt64) ||| UInt64.ofNat st)) := by
    refine (seg_cons (dec_asr (by decide) (by omega) (by decide)) (seg_cons (dec_lsl (by decide) (by decide) (by decide) (by decide))
      (seg_cons (dec_movz (by decide) (by omega) (by decide)) (seg_cons (dec_orrReg (by decide) (by decide) (by decide))
        (seg_w (dec_stur (by decide) (by decide) (by decide) (by decide))))))).mono ?_
    intro m m' e
    rw [ex_asr (by decide), ex_lsl (by decide), ex_movz (by decide), ex_orrR (by decide), ex_stur (by decide) (by decide), rz_of hpn,
      sext_lt (by decide)] at e
    subst e
    refine ⟨fun r r1 r2 r3 => ?_, rfl, ?_, ?_⟩
    · simp [A.put, upd, r1, r2, r3]
    · simp [A.put, upd]
    · simp [A.put, upd, A.rz, writeN_8]
  have h2 : Seg (if f32 then [eLsl 9 9 2] else []) (fun m m' =>
      (∀ r, r ≠ 9 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧
      ((m.reg 9).toNat < 2 ^ 56 → (m'.reg 9).toNat = (if f32 then 4 else 1) * (m.reg 9).toNat)) := by
    split
    · refine (seg_w (dec_lsl (by decide) (by decide) (by decide) (by decide))).mono fun m m' e => ?_
      rw [ex_lsl (by decide)] at e; subst e
      refine ⟨fun r hr => by simp [A.put, upd, hr], rfl, rfl, fun hl => ?_⟩
      simp only [A.put, upd, if_true, rz_of (m := m) (show 9 < 31 by decide)]
      rw [shl_n _ _ (by decide)]; omega
    · exact seg_nil.mono fun m m' e => by subst e; exact ⟨fun _ _ => rfl, rfl, rfl, fun _ => by omega⟩
  have h3 : Seg [eAddImm 16 9 7, eLsr 16 16 3, eLsl 16 16 3, eAddReg 16 24 16, eAddImm 16 16 16, eAddImm 10 24 8] (fun m m' =>
      (∀ r, r ≠ 10 → r ≠ 16 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.reg 10 = m.reg 24 + 8 ∧
      m'.reg 16 = m.reg 24 + (((m.reg 9 + 7) >>> (3 : Nat).toUInt64) <<< (3 : Nat).toUInt64) + 16) := by
    refine (seg_cons (dec_addImm (i := 7) (by decide) (by decide) (by decide)) (seg_cons (dec_lsr (by decide) (by decide) (by decide))
      (seg_cons (dec_lsl (by decide) (by decide) (by decide) (by decide)) (seg_cons (dec_addReg (by decide) (by decide) (by decide))
        (seg_cons (dec_addImm (i := 16) (by decide) (by decide) (by decide)) (seg_w (dec_addImm (i := 8) (by decide) (by decide) (by decide)))))))).mono ?_
    intro m m' e
    rw [ex_addI (by decide) (by decide), ex_lsr (by decide), ex_lsl (by decide), ex_addR (by decide), ex_addI (by decide) (by decide),
      ex_addI (by decide) (by decide)] at e
    subst e
    refine ⟨fun r r1 r2 => ?_, rfl, rfl, ?_, ?_⟩
    · simp [A.put, upd, r1, r2]
    · simp [A.put, upd]
    · simp [A.put, upd, A.rz]
  have hmv : Seg [eAddImm 17 9 31, eLsr 17 17 4, eLsl 17 17 4, eAddReg 24 24 17]
      (MoveR fun m => ((m.reg 9 + 31) >>> (4 : Nat).toUInt64) <<< (4 : Nat).toUInt64) := by
    refine (seg_cons (dec_addImm (i := 31) (by decide) (by decide) (by decide)) (seg_cons (dec_lsr (by decide) (by decide) (by decide))
      (seg_cons (dec_lsl (by decide) (by decide) (by decide) (by decide)) (seg_w (dec_addReg (by decide) (by decide) (by decide)))))).mono ?_
    intro m m' e
    rw [ex_addI (by decide) (by decide), ex_lsr (by decide), ex_lsl (by decide), ex_addR (by decide)] at e
    subst e
    refine ⟨?_, fun r r1 r2 => ?_, rfl, rfl⟩
    · simp [A.put, upd, A.rz]
    · simp [A.put, upd, r1, r2]
  have hfin := seg_allocEnd (tag := 9) hd hd17 (by decide) hmv (fun m w => by simp [A.put, upd, Ne.symm (dreg_24 hd17).2])
  -- the pieces in the code
  have hform : packVecT f32 pn d = (([eAsr 9 pn 1, eLsl 16 9 8, eMovz 10 st 0, eOrrReg 16 16 10, eStur 3 16 24 0] ++
      (if f32 then [eLsl 9 9 2] else [])) ++ [eAddImm 16 9 7, eLsr 16 16 3, eLsl 16 16 3, eAddReg 16 24 16, eAddImm 16 16 16, eAddImm 10 24 8]) ++
        (zeroLoop 10 16 ++ allocEnd d 9 [eAddImm 17 9 31, eLsr 17 17 4, eLsl 17 17 4, eAddReg 24 24 17]) := by
    subst hst; rw [List.append_assoc, List.append_assoc]; rfl
  rw [hform] at hb hc ⊢
  have hc1 := prefix_right hc
  have hc2 := prefix_right hc1
  rw [List.length_append, List.length_append (as := zeroLoop 10 16), ← Nat.add_assoc, ← Nat.add_assoc] at hb ⊢
  refine (((h1.seq h2).seq h3).reach hp (by omega) ((List.prefix_append _ _).trans hc)).trans
    fun m3 hp3 ⟨m2, ⟨m1, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, c1, c2, c3, c4, c5⟩ => ?_
  generalize (_ ++ _ : List UInt32).length = L at *
  have hz : (zeroLoop 10 16).length = 4 := rfl
  rw [hz] at hb hc2 ⊢
  have h4 : (if f32 then 4 else 1 : Nat) ≤ 4 := by split <;> decide
  generalize (if f32 then 4 else 1 : Nat) = es at *
  have hes : es * n < 2 ^ 60 := by have := Nat.mul_le_mul_right n h4; omega
  have vlt := (m.reg 24).toNat_lt
  have r2 : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 16 → m2.reg r = m.reg r := fun r q1 q2 q3 => by rw [b1 r q1, a1 r q1 q2 q3]
  have r3 : ∀ r, r ≠ 9 → r ≠ 10 → r ≠ 16 → m3.reg r = m.reg r := fun r q1 q2 q3 => by rw [c1 r q2 q3, r2 r q1 q2 q3]
  have e9 : (m2.reg 9).toNat = es * n := by rw [b4 (by rw [a3, hn]; exact hn56), a3, hn]
  have e93 : m3.reg 9 = m2.reg 9 := c1 9 (by decide) (by decide)
  have e8 : (m.reg 24 + 8).toNat = (m.reg 24).toNat + 8 := by
    rw [toNat_add]; show ((m.reg 24).toNat + 8) % _ = _; omega
  have e7 : (m2.reg 9 + 7).toNat = es * n + 7 := by rw [toNat_add, e9]; show (es * n + 7) % _ = _; omega
  have e31 : (m2.reg 9 + 31).toNat = es * n + 31 := by rw [toNat_add, e9]; show (es * n + 31) % _ = _; omega
  rw [r2 24 (by decide) (by decide) (by decide)] at c4 c5
  refine (reach_zloop (by decide) (by decide) (by decide) (by omega) ((List.prefix_append _ _).trans hc1) ((es * n + 7) / 8) m3 hp3
    (by
      rw [c4, c5, e8, toNat_add, toNat_add, round_n _ _ (by decide), e7]
      show (((m.reg 24).toNat + _) % _ + 16) % _ = _; omega)).trans fun m4 hp4 ⟨d1, d2, d3⟩ => ?_
  refine (hfin.reach hp4 hb hc2).mono fun m5 h => ?_
  have hsz : ((m4.reg 9 + 31) >>> (4 : Nat).toUInt64) <<< (4 : Nat).toUInt64 = UInt64.ofNat (16 * ((es * n + 31) / 16)) := by
    apply UInt64.toNat_inj.mp
    rw [d1 9 (by decide), e93, round_n _ _ (by decide), e31, ofNat_n (by omega)]; omega
  have hm : m4.mem = vecM m.mem (m.reg 24) n st es := by
    rw [d3, c3, c4, b3, a4, header_eq (by omega) hst', hn]; rfl
  rw [hsz, hm] at h
  exact h.after (fun r hr => by rw [d1 r (by omega), r3 r (by omega) (by omega) (by omega)]) (by rw [d2, c2, b2, a2])

theorem reach_vecT {k : Vec} {pn d : Nat} (hpn : pn < 31) (h16 : pn ≠ 16) (h9 : pn ≠ 9) (hd : okReg d) (hd17 : d ≠ 17)
    (hn56 : k.count (m.reg pn) < 2 ^ 56) (hva : (m.reg 24).toNat + k.bytes (k.count (m.reg pn)) < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + (vecT k pn d).length) < 2 ^ 64)
    (hc : vecT k pn d <+: code.drop i) :
    Reach code base (i + (vecT k pn d).length) m
      (AllocR d 9 (UInt64.ofNat (k.bytes (k.count (m.reg pn))))
        (vecM m.mem (m.reg 24) (k.count (m.reg pn)) k.subtag k.esize) m) := by
  cases k with
  | array => exact reach_wordVec (by decide) hpn h16 h9 hd hd17 rfl hn56 hva hp hb hc
  | string => exact reach_wordVec (by decide) hpn h16 h9 hd hd17 rfl hn56 hva hp hb hc
  | u8 => exact reach_packVec false hpn hd hd17 rfl hn56 hva hp hb hc
  | f32 => exact reach_packVec true hpn hd hd17 rfl hn56 hva hp hb hc

end A64proof
