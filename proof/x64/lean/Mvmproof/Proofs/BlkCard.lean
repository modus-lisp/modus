import Mvmproof.Proofs.BlkLoop

/-! # The card-range routine

It writes only card bytes, those of the range; every register is kept. -/
namespace Mvmproof
variable [Gca]
set_option maxRecDepth 8000

/-- The memories agree but for the bytes of `C`. -/
def SameC (C : UInt64 → Prop) (M M' : Nat → UInt8) : Prop := ∀ x : Nat, (∀ y, C y → y.toNat ≠ x) → M' x = M x
theorem SameC.refl {C : UInt64 → Prop} {M : Nat → UInt8} : SameC C M M := fun _ _ => rfl
theorem SameC.mark {C : UInt64 → Prop} {M M' : Nat → UInt8} (h : SameC C M M') {a v : UInt64} (ha : C a) : SameC C M (writeN M' a v 1) :=
  fun x hx => by rw [writeN1_other _ _ _ (fun e => hx a ha e.symm)]; exact h x hx

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

theorem Stk.abs {R : Nat → UInt64} (h : SAt sp M cap (R, st) m) {A : UInt64} (ho : ∀ i : Nat, i < 8 → Off sp cap (A + i.toUInt64).toNat) :
    read64 m.mem A = read64 M A := by rw [← readZ_8, ← readZ_8]; exact Stk.readZ h ho

theorem Stk.congrM {M' : Nat → UInt8} (h : Stk sp M cap st m) (e : ∀ x, Off sp cap x → M x = M' x) : Stk sp M' cap st m :=
  ⟨h.regs, h.rsp, h.words, h.len, fun x hx => (h.oth x hx).trans (e x hx)⟩

/-- The store loop: cards `lo` to `hi`. -/
theorem card_loop {C : UInt64 → Prop} {M0 : Nat → UInt8} {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = cardBodyT ++ rest)
    (hc : 8 * cap ≤ sp.toNat) (hC : ∀ x, C x → Off sp cap x.toNat) :
    ∀ (n : Nat) (M : Nat → UInt8) (m : X), m.rip = a + 116 → (m.reg 7).toNat + 1 < 2 ^ 64 → (m.reg 7).toNat + 1 - (m.reg 0).toNat = n → Stk sp M cap st m → SameC C M0 M →
      (∀ k : UInt64, (m.reg 0).toNat ≤ k.toNat → k.toNat ≤ (m.reg 7).toNat → C (m.reg 1 + k)) →
      Reaches code base (fun m' => m'.rip = a + 138 ∧ (∃ M', Stk sp M' cap st m' ∧ SameC C M0 M') ∧ ∀ p, p ≠ 0 → m'.reg p = m.reg p) m := by
  intro n
  induction n with
  | zero =>
    intro M m hm h7 hn hS hM hk
    refine stepAt hdr hb (o := 116) (by decide) (i := .alu .cmp 0 7) rfl hm ⟨_, .cmp⟩ ?_
    intro _ hx
    cases hx with
    | alu h => exact absurd rfl h
    | cmp =>
    refine jccAt hdr hb (o := 119) (cc := .a) (t := (a + 119 : Nat) + 6 + 13) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
    · exact .done ⟨by show ((a + 119 : Nat) + 6 + 13 : Int).toNat = _; omega, ⟨M, hS.reg rfl rfl, hM⟩, fun _ _ => rfl⟩
    · rw [cmp_a] at h; have h' : ¬ (m.reg 7).toNat < (m.reg 0).toNat := of_decide_eq_false h
      omega
  | succ n ih =>
    intro M m hm h7 hn hS hM hk
    have e1 : (m.reg 0 + 1).toNat = (m.reg 0).toNat + 1 := add_nat (n := 1) (by omega)
    have hCk := hk (m.reg 0) (Nat.le_refl _) (by omega)
    refine stepAt hdr hb (o := 116) (by decide) (i := .alu .cmp 0 7) rfl hm ⟨_, .cmp⟩ ?_
    intro _ hx
    cases hx with
    | alu h => exact absurd rfl h
    | cmp =>
    refine jccAt hdr hb (o := 119) (cc := .a) (t := (a + 119 : Nat) + 6 + 13) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
    · rw [cmp_a] at h; have h' : (m.reg 7).toNat < (m.reg 0).toNat := of_decide_eq_true h
      omega
    stp hdr hb 125 (.storeImm8X 1 0 0 0) .storeImm8X
    stp hdr hb 129 (.aluImm .add 0 1) (.aluImm (by decide))
    stp hdr hb 133 (.jmp ((a + 133 : Nat) + 5 - 22)) .jmp
    have hS' : Stk sp (writeN M (m.reg 1 + m.reg 0) 0 1) cap st { m with rip := 0, mem := writeN m.mem (m.reg 1 + m.reg 0) 0 1 } :=
      hS.write hc rfl (fun i hi => by obtain rfl : i = 0 := by omega
                                      rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero]; exact hC _ hCk) rfl
    refine Reaches.mono (ih (writeN M (m.reg 1 + m.reg 0) 0 1) _ (by show ((a + 133 : Nat) + 5 - 22 : Int).toNat = _; omega) h7 ?_ (hS'.reg rfl ?_) (hM.mark hCk) ?_)
      fun m2 ⟨r2, s2, k2⟩ => ⟨r2, s2, fun p hp => (k2 p hp).trans (upd_ne hp _)⟩
    · show (m.reg 7).toNat + 1 - (m.reg 0 + 1).toNat = n
      omega
    · show writeN m.mem (m.reg 1 + (m.reg 0 <<< UInt64.ofNat 0)) _ 1 = _
      rw [shl0]; rfl
    · intro k h1 h2
      have h1' : (m.reg 0 + 1).toNat ≤ k.toNat := h1
      exact hk k (by omega) h2

theorem shr9 (x : UInt64) : (x >>> (UInt8.toUInt64 9 &&& 63)).toNat = x.toNat / 512 := by
  rw [UInt64.toNat_shiftRight]; show x.toNat >>> 9 = _; rw [Nat.shiftRight_eq_div_pow]

/-- Card `k` of a range is some byte's. -/
theorem card_of {C : UInt64 → Prop} {area nc cards d len k : UInt64} (hl : 0 < len.toNat) (ht : d.toNat + len.toNat < 2 ^ 64) (ha : area.toNat < d.toNat + len.toNat)
    (hC : ∀ i : Nat, i < len.toNat → (d + UInt64.ofNat i - area) >>> 9 < nc → C ((d + UInt64.ofNat i - area) >>> 9 + cards))
    (h1 : (max d.toNat area.toNat - area.toNat) / 512 ≤ k.toNat) (h2 : k.toNat ≤ (d.toNat + len.toNat - 1 - area.toNat) / 512) (h3 : k.toNat < nc.toNat) :
    C (cards + k) := by
  -- the byte: the first of the range in card k
  have hx : ∃ i, i < len.toNat ∧ area.toNat ≤ d.toNat + i ∧ (d.toNat + i - area.toNat) / 512 = k.toNat := by
    by_cases hm : d.toNat ≤ area.toNat + 512 * k.toNat
    · exact ⟨area.toNat + 512 * k.toNat - d.toNat, by omega, by omega, by omega⟩
    · exact ⟨0, hl, by omega, by omega⟩
  obtain ⟨i, hi, h4, h5⟩ := hx
  have e : (d + UInt64.ofNat i - area) >>> 9 = k := by
    apply u64_eq
    rw [UInt64.toNat_shiftRight, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [add_nat (by omega)]; exact h4)), add_nat (by omega)]
    show _ >>> 9 = _
    rw [Nat.shiftRight_eq_div_pow]; exact h5
  have := hC i hi
  rw [e] at this
  rw [UInt64.add_comm]; exact this (UInt64.lt_iff_toNat_lt.mpr h3)

set_option maxHeartbeats 2000000 in
theorem card_h {C : UInt64 → Prop} (hc : 8 * cap ≤ sp.toNat) (hl : st.length + 4 ≤ cap) {R : Nat → UInt64} (hC : ∀ x, C x → Off sp cap x.toNat)
    (hcfg : ∀ A ∈ [cardsA, areaA, ncardsA], ∀ i : Nat, i < 8 → Off sp cap (A + i.toUInt64).toNat)
    (ht : (R 0).toNat + (R 2).toNat < 2 ^ 64) (hin : ∀ i : Nat, i < (R 2).toNat → CardIn C M (R 0 + UInt64.ofNat i)) :
    Hoare cardBodyT (SAt sp M cap (R, st)) (fun m' => ∃ M', SAt sp M' cap (R, st) m' ∧ SameC C M M') := by
  intro code rest base a hb hdr m hm hS
  -- the pops, from `a + 138`
  have out : ∀ (m1 : X) (R1 : Nat → UInt64) (M' : Nat → UInt8), m1.rip = a + 138 → SAt sp M' cap (R1, R 7 :: R 2 :: R 0 :: R 1 :: st) m1 → SameC C M M' →
      (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 4 → p ≠ 7 → R1 p = R p) →
      Reaches code base (fun m' => m'.rip = a + cardBodyT.length ∧ ∃ M', SAt sp M' cap (R, st) m' ∧ SameC C M M') m1 := by
    intro m1 R1 M' r1 s1 c1 k1
    have hd2 := drop_at (pre := cardBodyT.take 138) (tl := cardBodyT.drop 138 ++ rest) hb hdr
    have H := sl_hoare (M := M') (is := [.pop 7, .pop 2, .pop 0, .pop 1]) (show Dec (cardBodyT.drop 138) _ by dec) hc
      (show slRun sp cap _ (R1, R 7 :: R 2 :: R 0 :: R 1 :: st) = some (upd (upd (upd (upd R1 7 (R 7)) 2 (R 2)) 0 (R 0)) 1 (R 1), st) by simp [slRun, slStep])
    refine (H code rest base (a + 138) (by omega) hd2 m1 r1 s1).mono fun m2 ⟨r2, s2⟩ => ⟨r2, M', s2.regEq fun p p4 => ?_, c1⟩
    simp only [upd]
    split
    · rename_i h; rw [h]
    split
    · rename_i h; rw [h]
    split
    · rename_i h; rw [h]
    split
    · rename_i h; rw [h]
    exact (k1 p ‹_› ‹_› ‹_› p4 ‹_›).symm
  refine stepAt hdr hb (o := 0) (by decide) (i := .test 2 2) (len := 3) rfl hm ⟨_, .test⟩ ?_
  intro _ hx; cases hx
  refine jccAt hdr hb (o := 3) (cc := .e) (t := (a + 3 : Nat) + 6 + 133) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
  · exact .done ⟨by show ((a + 3 : Nat) + 6 + 133 : Int).toNat = a + 142; omega, M, ⟨hS.regs, hS.rsp, hS.words, hS.len, hS.oth⟩, .refl⟩
  have hlen : 0 < (R 2).toNat := by
    have h' : (Alu.flags .and (m.reg 2) (m.reg 2)).1 = false := h
    rw [test_z, hS.regs 2 (by decide)] at h'
    exact Nat.pos_of_ne_zero (of_decide_eq_false h')
  -- the pushes
  have hd1 := drop_at (pre := cardBodyT.take 9) (tl := (cardBodyT.drop 9).take 4 ++ (cardBodyT.drop 13 ++ rest)) hb hdr
  refine Reaches.trans (sl_hoare (is := [.push 1, .push 0, .push 2, .push 7]) (show Dec ((cardBodyT.drop 9).take 4) _ by dec) hc
      (show slRun sp cap _ (R, st) = some (R, R 7 :: R 2 :: R 0 :: R 1 :: st) by
        simp only [slRun, slStep, List.length_cons, Option.bind_some]
        simp [show st.length < cap by omega, show st.length + 1 < cap by omega, show st.length + 1 + 1 < cap by omega, show st.length + 1 + 1 + 1 < cap by omega])
      code _ base (a + 9) (by omega) hd1 _ rfl ⟨hS.regs, hS.rsp, hS.words, hS.len, hS.oth⟩) ?_
  intro m1 ⟨r1, s1⟩
  have r1 : m1.rip = a + 13 := r1
  have ec := Stk.abs s1 (hcfg cardsA (by simp))
  have ea := Stk.abs s1 (hcfg areaA (by simp))
  have en := Stk.abs s1 (hcfg ncardsA (by simp))
  have g := s1.regs
  dsimp only at g
  have K := s1.stk
  have O : ∀ (m2 : X), m2.rip = a + 138 → (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 7 → m2.reg p = m1.reg p) → m2.mem = m1.mem →
      Reaches code base (fun m' => m'.rip = a + cardBodyT.length ∧ ∃ M', SAt sp M' cap (R, st) m' ∧ SameC C M M') m2 := fun m2 r2 k2 e2 =>
    out m2 m2.reg M r2 (K.reg (k2 4 (by decide) (by decide) (by decide) (by decide)) e2) .refl fun p p0 p1 p2 p4 p7 => (k2 p p0 p1 p2 p7).trans (g p p4)
  have g0 := g 0 (by decide); have g2 := g 2 (by decide); have g7 := g 7 (by decide)
  generalize hA : read64 M areaA = area at ea
  generalize hK : read64 M cardsA = cards at ec
  generalize hN : read64 M ncardsA = nc at en
  -- from the store loop on
  have fin : ∀ m3 : X, m3.rip = a + 116 → area.toNat < (R 0).toNat + (R 2).toNat → (m3.reg 0).toNat = (max (R 0).toNat area.toNat - area.toNat) / 512 →
      (m3.reg 7).toNat ≤ ((R 0).toNat + (R 2).toNat - 1 - area.toNat) / 512 → (m3.reg 7).toNat < nc.toNat → m3.reg 1 = cards →
      (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 7 → m3.reg p = m1.reg p) → m3.mem = m1.mem →
      Reaches code base (fun m' => m'.rip = a + cardBodyT.length ∧ ∃ M', SAt sp M' cap (R, st) m' ∧ SameC C M M') m3 := by
    intro m3 r3 har v0 v7 v7' v1 k3 e3
    have := toNat_lt64 nc
    refine (card_loop (C := C) (M0 := M) hb hdr hc hC _ M m3 r3 (by omega) rfl (K.reg (k3 4 (by decide) (by decide) (by decide) (by decide)) e3) .refl ?_).trans
      fun m4 ⟨r4, ⟨M', s4, c4⟩, k4⟩ => out m4 m4.reg M' r4 s4 c4 fun p p0 p1 p2 p4 p7 => (k4 p p0).trans ((k3 p p0 p1 p2 p7).trans (g p p4))
    intro k h1 h2
    rw [v1]
    refine card_of (area := area) (nc := nc) (d := R 0) (len := R 2) hlen ht har (fun i hi hlt => ?_) (by omega) (by omega) (by omega)
    have := hin i hi
    unfold CardIn cardIx at this
    rw [hA, hK, hN] at this
    exact this hlt
  -- the last card cut to the count, from `a + 83`
  have clip : ∀ m2 : X, m2.rip = a + 83 → area.toNat < (R 0).toNat + (R 2).toNat → (m2.reg 0).toNat = (max (R 0).toNat area.toNat - area.toNat) / 512 →
      (m2.reg 7).toNat = ((R 0).toNat + (R 2).toNat - 1 - area.toNat) / 512 → m2.reg 1 = cards →
      (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 7 → m2.reg p = m1.reg p) → m2.mem = m1.mem →
      Reaches code base (fun m' => m'.rip = a + cardBodyT.length ∧ ∃ M', SAt sp M' cap (R, st) m' ∧ SameC C M M') m2 := by
    intro m2 r2 har v0 v7 v1 k2 e2
    have en2 : read64 m2.mem ncardsA = nc := by rw [e2]; exact en
    stp hdr hb 83 (.loadAbs 2 ncardsA) .loadAbs
    rw [en2]
    stp hdr hb 91 (.test 2 2) .test
    refine jccAt hdr hb (o := 94) (cc := .e) (t := (a + 94 : Nat) + 6 + 38) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
    · exact O _ (by show ((a + 94 : Nat) + 6 + 38 : Int).toNat = _; omega) (fun p p0 p1 p2 p7 => by rw [← k2 p p0 p1 p2 p7]; simp [X.setFlags, upd, p0, p1, p2, p7]) e2
    have h0 : 0 < nc.toNat := by
      have h' : (Alu.flags .and nc nc).1 = false := h
      rw [test_z] at h'
      exact Nat.pos_of_ne_zero (of_decide_eq_false h')
    have q2 : (nc - 1).toNat = nc.toNat - 1 := down_toNat (n := 1) h0
    stp hdr hb 100 (.aluImm .sub 2 1) (.aluImm (by decide))
    refine stepAt hdr hb (o := 104) (by decide) (i := .alu .cmp 7 2) rfl rfl ⟨_, .cmp⟩ ?_
    intro _ hx
    cases hx with
    | alu h => exact absurd rfl h
    | cmp =>
    refine jccAt hdr hb (o := 107) (cc := .be) (t := (a + 107 : Nat) + 6 + 3) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
    · rw [cmp_be] at h
      have h' : (m2.reg 7).toNat ≤ (nc - 1).toNat := of_decide_eq_true h
      exact fin _ (by show ((a + 107 : Nat) + 6 + 3 : Int).toNat = _; omega) har v0 (Nat.le_of_eq v7) (by show (m2.reg 7).toNat < _; omega) v1 (fun p p0 p1 p2 p7 => by rw [← k2 p p0 p1 p2 p7]; simp [X.setFlags, upd, p0, p1, p2, p7]) e2
    · rw [cmp_be] at h
      have h' : ¬ (m2.reg 7).toNat ≤ (nc - 1).toNat := of_decide_eq_false h
      stp hdr hb 113 (.movRR 7 2) .movRR
      exact fin _ rfl har v0 (by show (nc - 1).toNat ≤ _; omega) (by show (nc - 1).toNat < _; omega) v1 (fun p p0 p1 p2 p7 => by rw [← k2 p p0 p1 p2 p7]; simp [X.setFlags, upd, p0, p1, p2, p7]) e2
  -- the bounds, from `a + 65`
  have mid : ∀ m2 : X, m2.rip = a + 65 → area.toNat < (R 0).toNat + (R 2).toNat → (m2.reg 0).toNat = max (R 0).toNat area.toNat →
      (m2.reg 7).toNat = (R 0).toNat + (R 2).toNat → m2.reg 2 = area → m2.reg 1 = cards →
      (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 7 → m2.reg p = m1.reg p) → m2.mem = m1.mem →
      Reaches code base (fun m' => m'.rip = a + cardBodyT.length ∧ ∃ M', SAt sp M' cap (R, st) m' ∧ SameC C M M') m2 := by
    intro m2 r2 har v0 v7 v2 v1 k2 e2
    have q7 : (m2.reg 7 - 1 - m2.reg 2).toNat = (R 0).toNat + (R 2).toNat - 1 - area.toNat := by
      have h1 : (m2.reg 7 - 1).toNat = (m2.reg 7).toNat - 1 := down_toNat (n := 1) (by omega)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1, v2]; omega)), h1, v2, v7]
    have q0 : (m2.reg 0 - m2.reg 2).toNat = max (R 0).toNat area.toNat - area.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [v2]; omega)), v2, v0]
    stp hdr hb 65 (.aluImm .sub 7 1) (.aluImm (by decide))
    stp hdr hb 69 (.alu .sub 7 2) (.alu (by decide))
    stp hdr hb 72 (.shImm .shr 7 9) (.shImm (zf := false) (sf := false) (cf := false) (of := false))
    stp hdr hb 76 (.alu .sub 0 2) (.alu (by decide))
    stp hdr hb 79 (.shImm .shr 0 9) (.shImm (zf := false) (sf := false) (cf := false) (of := false))
    refine clip _ rfl har ?_ ?_ v1 (fun p p0 p1 p2 p7 => by rw [← k2 p p0 p1 p2 p7]; simp [X.setFlags, upd, p0, p1, p2, p7]) e2
    · rw [← q0, ← shr9]; simp [X.setFlags, upd, Alu.val, Sh.val]
    · rw [← q7, ← shr9]; simp [X.setFlags, upd, Alu.val, Sh.val]
  -- the range's ends, from `a + 36`
  have ends : ∀ m2 : X, m2.rip = a + 36 → m2.reg 0 = R 0 → (m2.reg 7).toNat = (R 0).toNat + (R 2).toNat → m2.reg 1 = cards →
      (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 7 → m2.reg p = m1.reg p) → m2.mem = m1.mem →
      Reaches code base (fun m' => m'.rip = a + cardBodyT.length ∧ ∃ M', SAt sp M' cap (R, st) m' ∧ SameC C M M') m2 := by
    intro m2 r2 v0 v7 v1 k2 e2
    have ea2 : read64 m2.mem areaA = area := by rw [e2]; exact ea
    stp hdr hb 36 (.loadAbs 2 areaA) .loadAbs
    rw [ea2]
    refine stepAt hdr hb (o := 44) (by decide) (i := .alu .cmp 7 2) rfl rfl ⟨_, .cmp⟩ ?_
    intro _ hx
    cases hx with
    | alu h => exact absurd rfl h
    | cmp =>
    refine jccAt hdr hb (o := 47) (cc := .be) (t := (a + 47 : Nat) + 6 + 85) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
    · exact O _ (by show ((a + 47 : Nat) + 6 + 85 : Int).toNat = _; omega) (fun p p0 p1 p2 p7 => by rw [← k2 p p0 p1 p2 p7]; simp [X.setFlags, upd, p0, p1, p2, p7]) e2
    rw [cmp_be] at h
    have har : ¬ (m2.reg 7).toNat ≤ area.toNat := of_decide_eq_false h
    rw [v7] at har
    refine stepAt hdr hb (o := 53) (by decide) (i := .alu .cmp 0 2) rfl rfl ⟨_, .cmp⟩ ?_
    intro _ hx
    cases hx with
    | alu h => exact absurd rfl h
    | cmp =>
    refine jccAt hdr hb (o := 56) (cc := .ae) (t := (a + 56 : Nat) + 6 + 3) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
    · rw [cmp_ae] at h
      have h' : area.toNat ≤ (m2.reg 0).toNat := of_decide_eq_true h
      exact mid _ (by show ((a + 56 : Nat) + 6 + 3 : Int).toNat = _; omega) (by omega) (by show (m2.reg 0).toNat = _; rw [v0] at *; omega) v7 rfl v1
        (fun p p0 p1 p2 p7 => by rw [← k2 p p0 p1 p2 p7]; simp [X.setFlags, upd, p0, p1, p2, p7]) e2
    · rw [cmp_ae] at h
      have h' : ¬ area.toNat ≤ (m2.reg 0).toNat := of_decide_eq_false h
      stp hdr hb 62 (.movRR 0 2) .movRR
      exact mid _ rfl (by omega) (by show area.toNat = _; rw [v0] at *; omega) v7 rfl v1
        (fun p p0 p1 p2 p7 => by rw [← k2 p p0 p1 p2 p7]; simp [X.setFlags, upd, p0, p1, p2, p7]) e2
  stp hdr hb 13 (.loadAbs 1 cardsA) .loadAbs
  rw [ec]
  stp hdr hb 21 (.test 1 1) .test
  refine jccAt hdr hb (o := 24) (cc := .e) (t := (a + 24 : Nat) + 6 + 108) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
  · exact O _ (by show ((a + 24 : Nat) + 6 + 108 : Int).toNat = _; omega) (fun p p0 p1 p2 p7 => by simp [X.setFlags, upd, p1]) rfl
  have q7 : (m1.reg 0 + m1.reg 2).toNat = (R 0).toNat + (R 2).toNat := by rw [UInt64.toNat_add, g0, g2]; exact Nat.mod_eq_of_lt ht
  stp hdr hb 30 (.movRR 7 0) .movRR
  stp hdr hb 33 (.alu .add 7 2) (.alu (by decide))
  exact ends _ rfl g0 q7 rfl (fun p p0 p1 p2 p7 => by simp [X.setFlags, upd, p1, p7]) rfl
end
end Mvmproof
