import A64proof.Proofs.Barrier

/-!
# Slice 5: the collector's bitmaps

Every allocation sets the bit of its first 16-byte granule in the object-start bitmap, and a cons
in the cons-kind bitmap too.  The site is `ADR x15` and a `B` to a routine at the end of the unit;
the routine returns with `BR x15`.  `reach_site`: the site leaves memory `mark`ed and changes only
x9-x13, x15 and the flags.
-/

namespace A64proof
open Mvmproof

variable [Loc]

variable {code : List UInt32} {base i j : Nat} {m : A} {Q Q' : A → Prop}

/-! ## The instructions -/

theorem dec_b26 {off : Int} (h1 : -2 ^ 25 ≤ off) (h2 : off < 2 ^ 25) : decode (eB26 off).toNat = some (.b off) := by
  unfold eB26
  have hk : (off % 2 ^ 26).toNat < 2 ^ 26 := by omega
  generalize hkk : (off % 2 ^ 26).toNat = k at hk
  dec1
  rw [show fld (0x14000000 + k) 0 26 = k by simp only [fld_def]; omega]
  congr 2; unfold sext; split <;> omega

theorem dec_adr8 : decode (eAdr8 15).toNat = some (.adr 15 8) := by decide
theorem dec_br15 : decode (eBr 15).toNat = some (.brr 15) := by decide
theorem dec_and7 : decode (eAnd7 9 9).toNat = some (.logic .and 9 9 (.imm 7)) := by decide
theorem dec_lslv12 : decode (eLslv 12 12 9).toNat = some (.lslv 12 12 9) := by decide
theorem dec_ldrb13 : decode (eLdrb0 13 11).toNat = some (.ldrb 13 11 0) := by decide

/-! ## The marks -/

/-- A config word of the collector's, at `#x10000000 + cfg`: it is stored doubled, as a fixnum. -/
def cw (g : Nat → UInt8) (cfg : Nat) : UInt64 := sarW (read64 g (0x10000000 + UInt64.ofNat cfg)) 1

/-- The byte that has `a`'s bit, in the bitmap named by `cfg`: a bit for 16 bytes, from the page base. -/
def bitAt (g : Nat → UInt8) (cfg : Nat) (a : UInt64) : UInt64 := cw g cfg + (a - cw g 0xE00) >>> 7
def bitMask (g : Nat → UInt8) (a : UInt64) : UInt64 := (1 : UInt64) <<< (((a - cw g 0xE00) >>> 4) &&& 7)

/-- `g` with `a`'s bit set, when there is a bitmap. -/
def mark (cfg : Nat) (g : Nat → UInt8) (a : UInt64) : Nat → UInt8 :=
  if cw g cfg = 0 then g else writeN g (bitAt g cfg a) (readZ g (bitAt g cfg a) 1 ||| bitMask g a) 1

/-- What a site does. -/
def BitR (cfg : Nat) (m m' : A) : Prop :=
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 13) → r ≠ 15 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = mark cfg m.mem (m.reg 24)

/-! ## The routine -/

theorem seg_bit1 {cfg : Nat} (hcfg : cfg < 4096) :
    Seg [eAddImm 10 18 cfg, eLdr 11 10 0, eAsr 11 11 1, eSubsImm 31 11 0] (fun m m' => m.reg 18 = 0x10000000 →
      (∀ r, r ≠ 10 → r ≠ 11 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.reg 11 = cw m.mem cfg ∧
      m'.fl = subF (cw m.mem cfg) 0) := by
  refine (seg_cons (dec_addImm (by decide) (by decide) hcfg) (seg_cons (dec_ldr (by decide) (by decide) (by decide) (by decide))
    (seg_cons (dec_asr (by decide) (by decide) (by decide)) (seg_w (dec_subsImm (i := 0) (by decide) (by decide) (by decide)))))).mono ?_
  intro m m' h h18
  rw [ex_addI (by decide) (by decide), ex_ldr (by decide) (by decide), ex_asr (by decide), ex_cmpI (by decide), h18] at h
  subst h
  have e0 : UInt64.ofNat 0 = 0 := rfl
  refine ⟨fun r h1 h2 => ?_, rfl, rfl, ?_, ?_⟩
  · simp [A.put, A.next, A.setNZCV, upd, h1, h2]
  · simp [A.put, A.next, A.setNZCV, upd, A.rz, cw]
  · simp [A.put, A.next, A.setNZCV, upd, A.rz, A.fl, cw]

def bit2 : List UInt32 :=
  [eAddImm 10 18 0xE00, eLdr 9 10 0, eAsr 9 9 1, eSubReg 9 24 9, eLsr 10 9 7, eAddReg 11 11 10, eLsr 9 9 4,
   eAnd7 9 9, eMovz 12 1 0, eLslv 12 12 9, eLdrb0 13 11, eOrrReg 13 13 12, eStrb0 13 11]

theorem bitSub_eq (cfg : Nat) : bitSub cfg =
    [eAddImm 10 18 cfg, eLdr 11 10 0, eAsr 11 11 1, eSubsImm 31 11 0] ++ ([eBcondTo 0 14] ++ (bit2 ++ [eBr 15])) := rfl

theorem seg_bit2 : Seg bit2 (fun m m' => m.reg 18 = 0x10000000 →
    (∀ r, ¬ (9 ≤ r ∧ r ≤ 13) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
    m'.mem = writeN m.mem (m.reg 11 + (m.reg 24 - cw m.mem 0xE00) >>> 7)
      (readZ m.mem (m.reg 11 + (m.reg 24 - cw m.mem 0xE00) >>> 7) 1 ||| bitMask m.mem (m.reg 24)) 1) := by
  -- the page offset
  have h1 : Seg [eAddImm 10 18 0xE00, eLdr 9 10 0, eAsr 9 9 1, eSubReg 9 24 9] (fun m m' => m.reg 18 = 0x10000000 →
      (∀ r, ¬ (9 ≤ r ∧ r ≤ 10) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.reg 9 = m.reg 24 - cw m.mem 0xE00) := by
    refine (seg_cons (dec_addImm (i := 0xE00) (by decide) (by decide) (by decide)) (seg_cons (dec_ldr (by decide) (by decide) (by decide) (by decide))
      (seg_cons (dec_asr (by decide) (by decide) (by decide)) (seg_w (dec_subReg (by decide) (by decide) (by decide)))))).mono ?_
    intro m m' h h18
    rw [ex_addI (by decide) (by decide), ex_ldr (by decide) (by decide), ex_asr (by decide), ex_subR (by decide), h18] at h
    subst h
    refine ⟨fun r h1 => ?_, rfl, rfl, ?_⟩
    · have a : r ≠ 9 := by omega
      have b : r ≠ 10 := by omega
      simp [A.put, upd, a, b]
    · simp [A.put, upd, A.rz, cw]
  -- the byte's address and the mask
  have h2 : Seg [eLsr 10 9 7, eAddReg 11 11 10, eLsr 9 9 4, eAnd7 9 9, eMovz 12 1 0, eLslv 12 12 9] (fun m m' =>
      (∀ r, ¬ (9 ≤ r ∧ r ≤ 12) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧
      m'.reg 11 = m.reg 11 + m.reg 9 >>> 7 ∧ m'.reg 12 = (1 : UInt64) <<< ((m.reg 9 >>> 4) &&& 7)) := by
    refine (seg_cons (dec_lsr (by decide) (by decide) (by decide)) (seg_cons (dec_addReg (by decide) (by decide) (by decide))
      (seg_cons (dec_lsr (by decide) (by decide) (by decide)) (seg_cons dec_and7
        (seg_cons (dec_movz (by decide) (by decide) (by decide)) (seg_w dec_lslv12)))))).mono ?_
    intro m m' h
    rw [ex_lsr (by decide), ex_addR (by decide), ex_lsr (by decide), ex_movz (by decide)] at h
    subst h
    refine ⟨fun r h1 => ?_, rfl, rfl, ?_, ?_⟩
    · have a : r ≠ 9 := by omega
      have b : r ≠ 10 := by omega
      have c : r ≠ 11 := by omega
      have d : r ≠ 12 := by omega
      simp [exec, A.put, A.ws, A.wz, upd, a, b, c, d]
    · simp [exec, A.put, A.ws, A.wz, upd, A.rz]
    · simp [exec, A.put, A.ws, A.wz, upd, A.rz, Op2.val, LOp.val, UInt64.and_assoc]
  -- the byte
  have h3 : Seg [eLdrb0 13 11, eOrrReg 13 13 12, eStrb0 13 11] (fun m m' =>
      (∀ r, r ≠ 13 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧
      m'.mem = writeN m.mem (m.reg 11) (readZ m.mem (m.reg 11) 1 ||| m.reg 12) 1) := by
    refine (seg_cons dec_ldrb13 (seg_cons (dec_orrReg (by decide) (by decide) (by decide))
      (seg_w (dec_strb0 (by decide) (by decide))))).mono ?_
    intro m m' h
    rw [ex_orrR (by decide)] at h
    subst h
    refine ⟨fun r h1 => ?_, rfl, ?_⟩
    · simp [exec, A.put, A.wz, upd, h1]
    · simp [exec, A.put, A.wz, upd, A.rz, A.rs]
  refine (h1.seq (h2.seq h3)).mono ?_
  rintro m m' ⟨m1, a, m2, ⟨b1, b2, b3, b4, b5⟩, c1, c2, c3⟩ h18
  obtain ⟨a1, a2, a3, a4⟩ := a h18
  refine ⟨fun r hr => ?_, by rw [c2, b2, a2], ?_⟩
  · rw [c1 r (by omega), b1 r (by omega), a1 r (by omega)]
  · rw [c3, b3, a3, b4, b5, a4, a1 11 (by decide)]; rfl

/-- The routine, back to where x15 points. -/
theorem reach_bitSub {cfg k : Nat} (hcfg : cfg < 4096) (hc : bitSub cfg <+: code.drop j) (hb : base + 4 * (j + 19) < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * j) (h18 : m.reg 18 = 0x10000000) (h15 : (m.reg 15).toNat = base + 4 * k) :
    Reach code base k m (BitR cfg m) := by
  rw [bitSub_eq] at hc
  have c4 := prefix_right hc
  have c5 := prefix_right c4
  have c18 := prefix_right c5
  change _ <+: code.drop (j + 4) at c4
  change _ <+: code.drop (j + 4 + 1) at c5
  change _ <+: code.drop (j + 4 + 1 + 13) at c18
  refine ((seg_bit1 hcfg).reach hp (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append _ _).trans hc)).trans
    fun m1 hp1 h1 => ?_
  change _ = base + 4 * (j + 4) at hp1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 h18
  have back : ∀ m2 : A, m2.pc.toNat = base + 4 * (j + 4 + 1 + 13) → m2.reg 15 = m.reg 15 → BitR cfg m m2 →
      Reach code base k m2 (BitR cfg m) := fun m2 hp2 e15 hR =>
    (reach_1 (j := k) dec_br15 hp2 c18 (by simp only [exec]; rw [rz_of (by decide), e15]; exact h15)).mono fun m3 e3 => by
      rw [e3]; exact hR
  by_cases h0 : cw m.mem cfg = 0
  · refine (reach_bcond (j := j + 4 + 1 + 13) (dec_bcondTo (by decide) (by decide)) hp1 c4
      (by rw [cond_0 a5, h0]; simp; omega) (by omega)).trans fun m2 hp2 e2 => ?_
    refine back m2 hp2 (by rw [e2]; exact a1 15 (by decide) (by decide)) ?_
    rw [e2]
    exact ⟨fun r h1 _ => a1 r (by omega) (by omega), a2, by unfold mark; rw [if_pos h0]; exact a3⟩
  · refine (reach_bcond (j := j + 4 + 1) (dec_bcondTo (by decide) (by decide)) hp1 c4
      (by rw [cond_0 a5, if_neg (by simpa using h0)]; omega) (by omega)).trans fun m2 hp2 e2 => ?_
    have r2 : ∀ r, m2.reg r = m1.reg r := fun r => by rw [e2]
    have mm2 : m2.mem = m.mem := by rw [e2]; exact a3
    refine (seg_bit2.reach hp2 (by show base + 4 * (j + 4 + 1 + 13) < _; omega) ((List.prefix_append _ _).trans c5)).trans fun m3 hp3 h3 => ?_
    change _ = base + 4 * (j + 4 + 1 + 13) at hp3
    obtain ⟨b1, b2, b3⟩ := h3 (by rw [r2, a1 18 (by decide) (by decide), h18])
    have k3 : ∀ r, ¬ (9 ≤ r ∧ r ≤ 13) → m3.reg r = m.reg r := fun r hr => by
      rw [b1 r hr, r2, a1 r (by omega) (by omega)]
    refine back m3 hp3 (k3 15 (by decide)) ⟨fun r h1 _ => k3 r h1, by rw [b2, e2]; exact a2, ?_⟩
    rw [b3, mm2, r2, r2, a4, a1 24 (by decide) (by decide)]
    unfold mark bitAt; rw [if_neg h0]

/-! ## The site -/

/-- The `B` at word `i` with offset `c` goes to the routine for `cfg`. -/
def LinkedB (code : List UInt32) (base i cfg : Nat) (c : Int) : Prop :=
  ∃ j : Nat, bitSub cfg <+: code.drop j ∧ base + 4 * (j + 19) < 2 ^ 64 ∧ (i : Int) + c = j ∧ -2 ^ 25 ≤ c ∧ c < 2 ^ 25

theorem reach_site {cfg : Nat} {c : Int} (hcfg : cfg < 4096) (hl : LinkedB code base (i + 1) cfg c)
    (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 2) < 2 ^ 64) (hc : siteT c <+: code.drop i)
    (h18 : m.reg 18 = 0x10000000) : Reach code base (i + 2) m (BitR cfg m) := by
  obtain ⟨j, hs, hjb, hje, h1, h2⟩ := hl
  have c1 : [eB26 c] <+: code.drop (i + 1) := prefix_right (t := [eAdr8 15]) hc
  refine ((seg_w dec_adr8).reach hp (by simp only [List.length_cons, List.length_nil]; omega) ((List.prefix_append [_] [_]).trans hc)).trans
    fun m1 hp1 e1 => ?_
  change _ = base + 4 * (i + 1) at hp1
  have r1 : ∀ r, r ≠ 15 → m1.reg r = m.reg r := fun r hr => by rw [e1]; simp [exec, A.wz, upd, hr]
  have r15 : (m1.reg 15).toNat = base + 4 * (i + 2) := by
    have : m1.reg 15 = m.pc + UInt64.ofInt (4 * (2 : Int)) := by rw [e1]; simp [exec, A.wz, upd]
    rw [this]; exact pc_off hp (by omega) hb
  have mm1 : m1.mem = m.mem := by rw [e1]; rfl
  have ms1 : m1.sp = m.sp := by rw [e1]; rfl
  refine (reach_1 (j := j) (dec_b26 h1 h2) hp1 c1 (pc_off hp1 (by omega) (by omega))).trans fun m2 hp2 e2 => ?_
  have r2 : ∀ r, m2.reg r = m1.reg r := fun r => by rw [e2]; rfl
  have mm2 : m2.mem = m.mem := by rw [e2]; exact mm1
  refine (reach_bitSub hcfg hs hjb hp2 (by rw [r2, r1 18 (by decide), h18]) (by rw [r2]; exact r15)).mono fun m3 ⟨b1, b2, b3⟩ => ?_
  exact ⟨fun r h1 h2 => by rw [b1 r h1 h2, r2, r1 r h2], by rw [b2, e2]; exact ms1, by rw [b3, mm2, r2, r1 24 (by decide)]⟩

/-! ## What a mark changes -/

/-- `x` is outside the three config words. -/
def NotCfg (x : UInt64) : Prop := ∀ cfg, cfg = 0xE00 ∨ cfg = 0xE18 ∨ cfg = 0xE40 → 8 ≤ (x - (0x10000000 + UInt64.ofNat cfg)).toNat

theorem cw_eq {g g' : Nat → UInt8} (h : ∀ x : UInt64, ¬ NotCfg x → g' x.toNat = g x.toNat) {cfg : Nat}
    (hc : cfg = 0xE00 ∨ cfg = 0xE18 ∨ cfg = 0xE40) : cw g' cfg = cw g cfg := by
  unfold cw; congr 1
  refine read64_agree fun i hi => h _ fun hn => ?_
  have := hn cfg hc
  rw [add_sub_left'] at this
  have e : (i.toUInt64).toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
  omega

theorem mark_out {cfg : Nat} {g : Nat → UInt8} {a x : UInt64} (h : cw g cfg ≠ 0 → x ≠ bitAt g cfg a) :
    mark cfg g a x.toNat = g x.toNat := by
  unfold mark; split
  · rfl
  · rename_i h0
    refine writeN_out _ (Nat.le_of_not_lt fun hlt => h h0 ?_)
    apply UInt64.toNat_inj.mp
    rw [toNat_sub] at hlt
    have := x.toNat_lt; have := (bitAt g cfg a).toNat_lt; omega

/-- The bit is set, and the byte's other bits stay. -/
theorem mark_byte {cfg : Nat} {g : Nat → UInt8} {a : UInt64} (h : cw g cfg ≠ 0) :
    mark cfg g a (bitAt g cfg a).toNat = g (bitAt g cfg a).toNat ||| (bitMask g a).toUInt8 := by
  unfold mark; rw [if_neg h]; unfold writeN
  rw [UInt64.ofNat_toNat, if_pos ⟨by simp, UInt64.toNat_lt _⟩]
  generalize bitAt g cfg a = x
  have e : readZ g x 1 = UInt64.ofNat (g x.toNat).toNat := by
    show UInt64.ofNat ((g (x + 0).toNat).toNat + 256 * 0) = _
    rw [UInt64.add_zero]; rfl
  rw [e, UInt64.sub_self]
  apply UInt8.toNat_inj.mp
  simp [Nat.or_mod_two_pow (n := 8)]

end A64proof
