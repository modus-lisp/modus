import Mvmproof.Proofs.BlkKern
import Mvmproof.Proofs.Guard

/-! # The word move and the word fill, with and without the collector

With it, they ask whether other threads run (`soloT`; one thread, so no), and call the
card-range routine before the first word moves. -/
namespace Mvmproof
variable [Gca]
set_option maxRecDepth 4000

section
variable {sp : UInt64} {M M' : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

/-- A fixnum count of words in bytes. -/
theorem cnt_bytes {n : UInt64} {a : Nat} (he : n &&& 1 = 0) (h : a + 8 * (sarW n 1).toNat < 2 ^ 64) : (n <<< 2).toNat = 8 * (sarW n 1).toNat := by
  have h2 := sarW_half (w := n) (by omega)
  have h1 : n.toNat % 2 = 0 := by
    have := congrArg UInt64.toNat he
    rw [UInt64.toNat_and] at this
    rwa [show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  have := toNat_lt64 n
  rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]
  rw [h2] at h ⊢
  omega

theorem move0_h {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d di s si n : Nat}
    (hv : ∀ v ∈ [d, di, s, si, n], okReg v) (hcl : (BOp.move d di s si n 0).Clear m0) (he : vget m0 n &&& 1 = 0) :
    Hoare (emitB false g r (.move d di s si n 0)) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.move d di s si n 0).mem (vget m0) m0.mem) 12 (m0.reg, [])) := by
  have e : emitB false g r (.move d di s si n 0) = (pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) ++
      ([0x48, 0x8D, 0x74, 0x86, 0x07, 0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xC1, 0xE1, 0x02] ++ (memmoveT ++ popT [7, 6, 2, 1, 0])) := by
    simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc]
  have q := cnt_bytes he hcl.1.top
  rw [e]
  refine (mv_open hc hs hv).seq ?_
  refine mv_tail (R1 := upd (upd (upd (mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n)) 6 (elW (vget m0 s) (vget m0 si)))
      7 (elW (vget m0 d) (vget m0 di))) 1 (vget m0 n <<< 2)) hc
    (sl_hoare (is := [.leaX 6 6 0 2 7, .leaX 7 7 2 2 7, .shImm .shl 1 2])
      (show Dec [0x48, 0x8D, 0x74, 0x86, 0x07, 0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xC1, 0xE1, 0x02] _ by dec) hc ?_) ?_ ?_
  · simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte]
    rfl
  · intro p p0 p1 p2 p6 p7
    rw [upd_ne p1, upd_ne p7, upd_ne p6, mvR_kept p0 p1 p2 p6 p7]
  · intro Q hQ
    have q1 : Q 1 = vget m0 n <<< 2 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = elW (vget m0 s) (vget m0 si) := (hQ 6 (by decide)).trans (by simp [upd])
    have q7 : Q 7 = elW (vget m0 d) (vget m0 di) := (hQ 7 (by decide)).trans (by simp [upd])
    have := memmove_h (M := m0.mem) (st := mvS m0.reg) (R := Q) hc (by rw [q7, q1, q]; exact hcl.1) (by rw [q6, q1, q]; exact hcl.2)
    rw [q1, q6, q7, q] at this
    exact this

theorem fill0_h {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {a i n v : Nat}
    (hv : ∀ u ∈ [a, i, n, v], okReg u) (hcl : (BOp.fill a i n v 0).Clear m0) :
    Hoare (emitB false g r (.fill a i n v 0)) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.fill a i n v 0).mem (vget m0) m0.mem) 12 (m0.reg, [])) := by
  have e : emitB false g r (.fill a i n v 0) = (pushT [0, 1, 2, 7] ++ stageB [a, i, n, v] ++ popT [0, 1, 2, 7]) ++
      ([0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xD1, 0xF9] ++ ([0xF3, 0x48, 0xAB] ++ popT [7, 2, 1, 0])) := by
    simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc]
  have hA : Hoare [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xD1, 0xF9]
      (SAt (m0.reg 4) m0.mem 12 (flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v), flS m0.reg)) (SAt (m0.reg 4) m0.mem 12
        (upd (upd (flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v)) 7 (elW (vget m0 a) (vget m0 i))) 1 (sarW (vget m0 n) 1), flS m0.reg)) :=
    sl_hoare (is := [.leaX 7 7 2 2 7, .shImm .sar 1 1]) (by dec) hc (by
      simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte]
      rfl)
  rw [e]
  refine (fl_open hc hs hv).seq (hA.seq (fl_tail hc ?_ ?_))
  · intro p p0 p1 p2 p7
    rw [upd_ne p1, upd_ne p7, flR_kept p0 p1 p2 p7]
  · intro Q hQ
    have q0 : Q 0 = vget m0 v := (hQ 0 (by decide)).trans (by simp [upd, flR])
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q7 : Q 7 = elW (vget m0 a) (vget m0 i) := (hQ 7 (by decide)).trans (by simp [upd])
    have := stos8_h (M := m0.mem) (st := flS m0.reg) (R := Q) hc (by rw [q7, q1]; exact hcl.1)
    rw [q0, q1, q7] at this
    exact this

/-! ## The call of the card-range routine -/

theorem callCard {C : UInt64 → Prop} {code rest : List UInt8} {base a T : Nat} {off : Int} (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) (hb : base ≤ a)
    (hd : code.drop (a - base) = eCallTo off ++ rest) (hT : ((a + 5 : Nat) : Int) + off = T) (hR : RangeAt code base T) (ha : a + 5 < 2 ^ 64)
    (hc : 8 * cap ≤ sp.toNat) (hl : st.length + 5 ≤ cap) {R : Nat → UInt64} (hC : ∀ x, C x → Off sp cap x.toNat)
    (hcfg : ∀ A ∈ [cardsA, areaA, ncardsA], ∀ i : Nat, i < 8 → Off sp cap (A + i.toUInt64).toNat)
    (ht : (R 0).toNat + (R 2).toNat < 2 ^ 64) (hin : ∀ i : Nat, i < (R 2).toNat → CardIn C M (R 0 + UInt64.ofNat i))
    (hm : m.rip = a) (hS : SAt sp M cap (R, st) m) :
    Reaches code base (fun m' => m'.rip = a + 5 ∧ ∃ M', SAt sp M' cap (R, st) m' ∧ SameC C M M') m := by
  obtain ⟨hnT, hbT, rest', hdT⟩ := hR
  unfold cardRangeT at hdT
  rw [List.append_assoc] at hdT
  refine Reaches.atF hm hb (by rw [hd]; exact fetch_call a rest h1 h2) ⟨_, .call (by rw [hT]; exact hnT)⟩ fun m1 hx => ?_
  cases hx
  have hS1 := hS.pushW hc (w := UInt64.ofNat (a + 5)) (m' := { m with rip := (((a + 5 : Nat) : Int) + off).toNat, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat (a + 5)) }) (by omega) rfl rfl
  refine (card_h (C := C) hc (by simp only [List.length_cons]; omega) hC hcfg ht hin code _ base T hbT hdT _ (by rw [hT]; rfl) hS1).trans ?_
  intro m2 ⟨r2, M', s2, c2⟩
  refine Reaches.atF r2 (by omega) (by rw [drop_at hbT hdT]; exact fetch_ret _ rest') ⟨_, .ret⟩ fun m3 hx => ?_
  cases hx
  have rsp := s2.rsp
  simp only [List.length_cons] at rsp
  have hw : read64 m2.mem (m2.reg 4) = UInt64.ofNat (a + 5) := by rw [rsp]; exact s2.words.1
  refine .done ⟨by show (read64 _ _).toNat = _; rw [hw, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt ha, M', ?_, c2⟩
  refine ⟨fun p hp => by show upd _ _ _ p = _; rw [upd_ne hp]; exact s2.regs p hp, ?_, s2.words.2, Nat.le_of_succ_le s2.len, s2.oth⟩
  show upd m2.reg 4 (m2.reg 4 + 8) 4 = _
  rw [upd_eq, rsp, show 8 * (st.length + 1) = 8 * st.length + 8 by omega, UInt64.ofNat_add, ← sub_sub']
  exact UInt64.sub_add_cancel _ _

/-! ## With the collector -/

theorem SameC.moveB {C : UInt64 → Prop} {d s : UInt64} {n : Nat} (h : SameC C M M') (hd : d.toNat + n < 2 ^ 64) (hs : s.toNat + n < 2 ^ 64)
    (hC : ∀ i, i < n → ∀ y, C y → y.toNat ≠ s.toNat + i) : SameC C (moveB M d s n) (moveB M' d s n) := fun x hx => by
  rw [moveB_nat _ hd hs, moveB_nat _ hd hs]
  unfold movedN
  split
  · exact h _ (hC _ (by omega))
  · exact h x hx

theorem SameC.stos {C : UInt64 → Prop} {v : UInt64} {w n : Nat} {a : UInt64} (h : SameC C M M') : SameC C (stosUp M a v w n) (stosUp M' a v w n) := by
  induction n generalizing M M' a with
  | zero => exact h
  | succ n ih => exact ih (M := writeN M a v w) (M' := writeN M' a v w) fun x hx => writeN_eq _ _ _ (h x hx)

/-- What the machine must have for the marks. -/
structure Marks (C : UInt64 → Prop) (m : X) (o : BOp) : Prop where
  off : ∀ x, C x → Off (m.reg 4) 12 x.toNat
  cfg : ∀ A ∈ [cardsA, areaA, ncardsA, livesA], ∀ i : Nat, i < 8 → Off (m.reg 4) 12 (A + i.toUInt64).toNat
  guard : bareM = false → (read64 m.mem livesA).toUInt32 = 0 ∨ (∀ A ∈ guardWords, ∀ i : Nat, i < 8 → Off (m.reg 4) 12 (m.fs + A + i.toUInt64).toNat) ∧
    o.lets m.mem m.fs (vget m)
  card : ∀ i : Nat, i < (o.wr (vget m)).2 → CardIn C m.mem ((o.wr (vget m)).1 + UInt64.ofNat i)
  rd : ∀ i : Nat, i < (o.rd (vget m)).2 → ∀ y, C y → y.toNat ≠ (o.rd (vget m)).1.toNat + i

/-- The two halves about the call. -/
theorem gc_glue {C : UInt64 → Prop} {o : BOp} {m0 : X} {g r : Int} {R1 : Nat → UInt64} {code rest : List UInt8} {base a T : Nat}
    (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hM : Marks C m0 o) (hbar : o.barrier = true) (hl : st.length + 5 ≤ 12)
    (hpre : HAt code base a (o.pre true g) (fun m => SAt (m0.reg 4) m0.mem 12 (m0.reg, []) m ∧ m.fs = m0.fs) (fun m => SAt (m0.reg 4) m0.mem 12 (R1, st) m ∧ m.fs = m0.fs))
    (hpost : ∀ M', SameC C m0.mem M' → Hoare (o.post true) (SAt (m0.reg 4) M' 12 (R1, st))
      (fun m' => ∃ M2, SAt (m0.reg 4) M2 12 (m0.reg, []) m' ∧ SameC C (o.mem (vget m0) m0.mem) M2))
    (h0 : R1 0 = (o.wr (vget m0)).1) (h2 : (R1 2).toNat = (o.wr (vget m0)).2) (ht : (o.wr (vget m0)).1.toNat + (o.wr (vget m0)).2 < 2 ^ 64)
    (r1 : -2 ^ 31 ≤ r) (r2 : r < 2 ^ 31) (hb : base ≤ a) (hd : code.drop (a - base) = emitB true g r o ++ rest)
    (hT : ((a + (o.pre true g).length + 5 : Nat) : Int) + r = T) (hR : RangeAt code base T) (ha : a + (emitB true g r o).length < 2 ^ 64)
    (hm : m0.rip = a) (hS : SAt (m0.reg 4) m0.mem 12 (m0.reg, []) m0) :
    Reaches code base (fun m' => m'.rip = a + (emitB true g r o).length ∧ ∃ M2, SAt (m0.reg 4) M2 12 (m0.reg, []) m' ∧ SameC C (o.mem (vget m0) m0.mem) M2) m0 := by
  have e : emitB true g r o = o.pre true g ++ (eCallTo r ++ o.post true) := by simp [emitB, hbar]
  have l5 : (eCallTo r).length = 5 := rfl
  have hlen : (emitB true g r o).length = (o.pre true g).length + (5 + (o.post true).length) := by rw [e, List.length_append, List.length_append, l5]
  rw [e, List.append_assoc] at hd
  refine (hpre hb _ hd m0 hm ⟨hS, rfl⟩).trans fun m1 ⟨p1, s1, _⟩ => ?_
  have hd1 := drop_at hb hd
  rw [List.append_assoc] at hd1
  refine (callCard (C := C) r1 r2 (by omega) hd1 hT hR (by omega) hc hl hM.off (fun A hA => hM.cfg A (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; rcases hA with h | h | h <;> simp [h]))
    (by rw [h0, h2]; exact ht) (by rw [h0, h2]; exact hM.card) p1 s1).trans fun m2 ⟨p2, M', s2, c2⟩ => ?_
  have hd2 := drop_at (by omega) hd1
  rw [l5] at hd2
  refine (hpost M' c2 code rest base _ (by omega) hd2 m2 p2 s2).mono fun m3 ⟨p3, q3⟩ => ⟨by rw [p3, hlen]; omega, q3⟩

theorem move0_gc {C : UInt64 → Prop} {m0 : X} {g r : Int} {d di s si n : Nat} {code rest : List UInt8} {base a T : Nat}
    (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) (hv : ∀ v ∈ [d, di, s, si, n], okReg v)
    (hcl : (BOp.move d di s si n 0).Clear m0) (he : vget m0 n &&& 1 = 0) (hM : Marks C m0 (.move d di s si n 0))
    (r1 : -2 ^ 31 ≤ r) (r2 : r < 2 ^ 31) (hb : base ≤ a) (hd : code.drop (a - base) = emitB true g r (.move d di s si n 0) ++ rest)
    (hT : ((a + ((BOp.move d di s si n 0).pre true g).length + 5 : Nat) : Int) + r = T) (hR : RangeAt code base T)
    (hgd : bareM = false → rel32 g ∧ ∃ T' : Nat, ((a + guardAt (.move d di s si n 0) + 4 : Nat) : Int) + g = T' ∧ GuardAt code base T')
    (ha : a + (emitB true g r (.move d di s si n 0)).length < 2 ^ 64)
    (hm : m0.rip = a) (hS : SAt (m0.reg 4) m0.mem 12 (m0.reg, []) m0) :
    Reaches code base (fun m' => m'.rip = a + (emitB true g r (.move d di s si n 0)).length ∧
      ∃ M2, SAt (m0.reg 4) M2 12 (m0.reg, []) m' ∧ SameC C ((BOp.move d di s si n 0).mem (vget m0) m0.mem) M2) m0 := by
  have q := cnt_bytes he hcl.1.top
  have hpre : HAt code base a ((BOp.move d di s si n 0).pre true g) (fun m => SAt (m0.reg 4) m0.mem 12 (m0.reg, []) m ∧ m.fs = m0.fs) (fun m => SAt (m0.reg 4) m0.mem 12
      (upd (upd (upd (upd (upd (mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n)) 6 (elW (vget m0 s) (vget m0 si)))
        7 (elW (vget m0 d) (vget m0 di))) 1 (vget m0 n <<< 2)) 0 (elW (vget m0 d) (vget m0 di))) 2 (vget m0 n <<< 2), vget m0 di :: vget m0 si :: mvS m0.reg) m ∧ m.fs = m0.fs) := by
    have a1 : Hoare [0x48, 0x8D, 0x74, 0x86, 0x07] (SAt (m0.reg 4) m0.mem 12 (mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n), mvS m0.reg))
        (SAt (m0.reg 4) m0.mem 12 (upd (mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n)) 6 (elW (vget m0 s) (vget m0 si)), mvS m0.reg)) :=
      sl_hoare (is := [.leaX 6 6 0 2 7]) (by dec) hc rfl
    cases hB : bareM with
    | true =>
      have e : (BOp.move d di s si n 0).pre true g = ((pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) ++ [0x48, 0x8D, 0x74, 0x86, 0x07]) ++
          [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xC1, 0xE1, 0x02, 0x50, 0x52, 0x48, 0x89, 0xF8, 0x48, 0x89, 0xCA] := by
        simp [BOp.pre, cardPreT, hB, List.append_assoc]
      rw [e]
      exact (((mv_open hc hs hv).seq a1).hat _).seq ((sl_hoare (is := [.leaX 7 7 2 2 7, .shImm .shl 1 2, .push 0, .push 2, .movRR 0 7, .movRR 2 1])
        (show Dec [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xC1, 0xE1, 0x02, 0x50, 0x52, 0x48, 0x89, 0xF8, 0x48, 0x89, 0xCA] _ by dec) hc rfl).hat _)
    | false =>
      obtain ⟨⟨g1, g2⟩, T', hT', hG⟩ := hgd hB
      have e : (BOp.move d di s si n 0).pre true g = ((pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) ++ [0x48, 0x8D, 0x74, 0x86, 0x07]) ++
          ((soloT ++ (eJccTo 4 (40 : Nat) ++ guardsT g)) ++
            [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xC1, 0xE1, 0x02, 0x50, 0x52, 0x48, 0x89, 0xF8, 0x48, 0x89, 0xCA]) := by
        simp [BOp.pre, cardPreT, hB, List.append_assoc]
      have le : (emitB true g r (.move d di s si n 0)).length = ((BOp.move d di s si n 0).pre true g).length + (5 + ((BOp.move d di s si n 0).post true).length) := by
        simp [emitB, BOp.barrier, eCallTo, le32_length]; omega
      have lf : ((BOp.move d di s si n 0).pre false 0).length = ((pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) ++ [0x48, 0x8D, 0x74, 0x86, 0x07]).length + 9 := by
        simp only [BOp.pre, List.length_append]; rfl
      have l54 : (soloT ++ (eJccTo 4 (40 : Nat) ++ guardsT g)).length = 54 := rfl
      unfold guardAt at hT'; dsimp only at hT'; rw [lf] at hT'
      rw [le, e, List.length_append, List.length_append (as := soloT ++ (eJccTo 4 (40 : Nat) ++ guardsT g)), l54] at ha
      rw [e]
      refine (((mv_open hc hs hv).seq a1).hat _).seq
        ((guards_h g1 g2 (by rw [← hT']; omega) hG (by omega) hc (by simp [mvS]) (hM.cfg livesA (by simp)) (fun i hi => ?_)
          ((hM.guard hB).imp id fun h => ⟨h.1, fun i hi => ?_⟩)).seq ((sl_hoare (is := [.leaX 7 7 2 2 7, .shImm .shl 1 2, .push 0, .push 2, .movRR 0 7, .movRR 2 1])
            (show Dec [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xC1, 0xE1, 0x02, 0x50, 0x52, 0x48, 0x89, 0xF8, 0x48, 0x89, 0xCA] _ by dec) hc rfl).hat _))
      · exact hcl.2.at i hi
      · exact h.2 i hi
  refine gc_glue hc hM rfl (by simp [mvS]) hpre (fun M' c' => ?_) (by simp [upd, BOp.wr]) (by simp only [upd_eq]; exact q) hcl.1.top r1 r2 hb hd hT hR ha hm hS
  have e2 : (BOp.move d di s si n 0).post true = [0x5A, 0x58] ++ (memmoveT ++ popT [7, 6, 2, 1, 0]) := by simp [BOp.post, List.append_assoc]
  rw [e2]
  have hA : Hoare [0x5A, 0x58] (SAt (m0.reg 4) M' 12
      (upd (upd (upd (upd (upd (mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n)) 6 (elW (vget m0 s) (vget m0 si)))
        7 (elW (vget m0 d) (vget m0 di))) 1 (vget m0 n <<< 2)) 0 (elW (vget m0 d) (vget m0 di))) 2 (vget m0 n <<< 2), vget m0 di :: vget m0 si :: mvS m0.reg))
      (SAt (m0.reg 4) M' 12 (upd (upd (upd (upd (upd (upd (upd (mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n)) 6 (elW (vget m0 s) (vget m0 si)))
        7 (elW (vget m0 d) (vget m0 di))) 1 (vget m0 n <<< 2)) 0 (elW (vget m0 d) (vget m0 di))) 2 (vget m0 n <<< 2)) 2 (vget m0 di)) 0 (vget m0 si), mvS m0.reg)) :=
    sl_hoare (is := [.pop 2, .pop 0]) (by dec) hc rfl
  refine (hA.seq (mv_loop (M' := moveB M' (elW (vget m0 d) (vget m0 di)) (elW (vget m0 s) (vget m0 si)) (8 * (sarW (vget m0 n) 1).toNat)) hc ?_ ?_)).conseq
    (fun _ h => h) fun m' h => ⟨_, h, c'.moveB hcl.1.top hcl.2.top hM.rd⟩
  · intro p p0 p1 p2 p6 p7
    rw [upd_ne p0, upd_ne p2, upd_ne p2, upd_ne p0, upd_ne p1, upd_ne p7, upd_ne p6, mvR_kept p0 p1 p2 p6 p7]
  · intro Q hQ
    have q1 : Q 1 = vget m0 n <<< 2 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = elW (vget m0 s) (vget m0 si) := (hQ 6 (by decide)).trans (by simp [upd])
    have q7 : Q 7 = elW (vget m0 d) (vget m0 di) := (hQ 7 (by decide)).trans (by simp [upd])
    have := memmove_h (M := M') (st := mvS m0.reg) (R := Q) hc (by rw [q7, q1, q]; exact hcl.1) (by rw [q6, q1, q]; exact hcl.2)
    rw [q1, q6, q7, q] at this
    exact this

theorem fill0_gc {C : UInt64 → Prop} {m0 : X} {g r : Int} {a i n v : Nat} {code rest : List UInt8} {base A T : Nat}
    (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) (hv : ∀ u ∈ [a, i, n, v], okReg u)
    (hcl : (BOp.fill a i n v 0).Clear m0) (hM : Marks C m0 (.fill a i n v 0))
    (r1 : -2 ^ 31 ≤ r) (r2 : r < 2 ^ 31) (hb : base ≤ A) (hd : code.drop (A - base) = emitB true g r (.fill a i n v 0) ++ rest)
    (hT : ((A + ((BOp.fill a i n v 0).pre true g).length + 5 : Nat) : Int) + r = T) (hR : RangeAt code base T)
    (hgd : bareM = false → rel32 g ∧ ∃ T' : Nat, ((A + guardAt (.fill a i n v 0) + 4 : Nat) : Int) + g = T' ∧ GuardAt code base T')
    (ha : A + (emitB true g r (.fill a i n v 0)).length < 2 ^ 64)
    (hm : m0.rip = A) (hS : SAt (m0.reg 4) m0.mem 12 (m0.reg, []) m0) :
    Reaches code base (fun m' => m'.rip = A + (emitB true g r (.fill a i n v 0)).length ∧
      ∃ M2, SAt (m0.reg 4) M2 12 (m0.reg, []) m' ∧ SameC C ((BOp.fill a i n v 0).mem (vget m0) m0.mem) M2) m0 := by
  have q : ((sarW (vget m0 n) 1 <<< UInt64.ofNat 3) + 0).toNat = 8 * (sarW (vget m0 n) 1).toNat := by
    have : (elW (vget m0 a) (vget m0 i)).toNat + 8 * (sarW (vget m0 n) 1).toNat < 2 ^ 64 := hcl.1.top
    rw [UInt64.add_zero, UInt64.toNat_shiftLeft, show (UInt64.ofNat 3).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]
    omega
  have hpre : HAt code base A ((BOp.fill a i n v 0).pre true g) (fun m => SAt (m0.reg 4) m0.mem 12 (m0.reg, []) m ∧ m.fs = m0.fs) (fun m => SAt (m0.reg 4) m0.mem 12
      (upd (upd (upd (upd (flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v)) 7 (elW (vget m0 a) (vget m0 i))) 1 (sarW (vget m0 n) 1)) 0 (elW (vget m0 a) (vget m0 i))) 2 ((sarW (vget m0 n) 1 <<< UInt64.ofNat 3) + 0), vget m0 i :: vget m0 v :: flS m0.reg) m ∧ m.fs = m0.fs) := by
    cases hB : bareM with
    | true =>
      have e : (BOp.fill a i n v 0).pre true g = (pushT [0, 1, 2, 7] ++ stageB [a, i, n, v] ++ popT [0, 1, 2, 7]) ++
          [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xD1, 0xF9, 0x50, 0x52, 0x48, 0x89, 0xF8, 0x48, 0x8D, 0x14, 0xCD, 0, 0, 0, 0] := by
        simp [BOp.pre, cardPreT, hB, List.append_assoc]
      rw [e]
      exact ((fl_open hc hs hv).hat _).seq
        ((sl_hoare (is := [.leaX 7 7 2 2 7, .shImm .sar 1 1, .push 0, .push 2, .movRR 0 7, .leaI 2 1 3 0])
          (show Dec [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xD1, 0xF9, 0x50, 0x52, 0x48, 0x89, 0xF8, 0x48, 0x8D, 0x14, 0xCD, 0, 0, 0, 0] _ by
            dec; exact .cons 8 (by decide) (fun _ _ => rfl) .nil) hc rfl).hat _)
    | false =>
      obtain ⟨⟨g1, g2⟩, T', hT', hG⟩ := hgd hB
      have e : (BOp.fill a i n v 0).pre true g = (pushT [0, 1, 2, 7] ++ stageB [a, i, n, v] ++ popT [0, 1, 2, 7]) ++
          ((soloT ++ (eJccTo 4 (11 : Nat) ++ guard1T g)) ++
            [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xD1, 0xF9, 0x50, 0x52, 0x48, 0x89, 0xF8, 0x48, 0x8D, 0x14, 0xCD, 0, 0, 0, 0]) := by
        simp [BOp.pre, cardPreT, hB, List.append_assoc]
      have le : (emitB true g r (.fill a i n v 0)).length = ((BOp.fill a i n v 0).pre true g).length + (5 + ((BOp.fill a i n v 0).post true).length) := by
        simp [emitB, BOp.barrier, eCallTo, le32_length]; omega
      have lf : ((BOp.fill a i n v 0).pre false 0).length = (pushT [0, 1, 2, 7] ++ stageB [a, i, n, v] ++ popT [0, 1, 2, 7]).length + 8 := by
        simp only [BOp.pre, List.length_append]; rfl
      have l25 : (soloT ++ (eJccTo 4 (11 : Nat) ++ guard1T g)).length = 25 := rfl
      unfold guardAt at hT'; dsimp only at hT'; rw [lf] at hT'
      rw [le, e, List.length_append, List.length_append (as := soloT ++ (eJccTo 4 (11 : Nat) ++ guard1T g)), l25] at ha
      rw [e]
      have hg := hM.guard hB
      simp only [BOp.lets] at hg
      have e7 : flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v) 7 = vget m0 a := rfl
      have e0 : flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v) 0 = vget m0 v := by simp [flR, upd]
      exact ((fl_open hc hs hv).hat _).seq
        ((guard1_h g1 g2 (by rw [← hT']; omega) hG (by omega) hc (by simp [flS]) (hM.cfg livesA (by simp)) (by rw [e7, e0]; exact hg)).seq
          ((sl_hoare (is := [.leaX 7 7 2 2 7, .shImm .sar 1 1, .push 0, .push 2, .movRR 0 7, .leaI 2 1 3 0])
            (show Dec [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xD1, 0xF9, 0x50, 0x52, 0x48, 0x89, 0xF8, 0x48, 0x8D, 0x14, 0xCD, 0, 0, 0, 0] _ by
              dec; exact .cons 8 (by decide) (fun _ _ => rfl) .nil) hc rfl).hat _))
  refine gc_glue hc hM rfl (by simp [flS]) hpre (fun M' c' => ?_) (by simp [upd, BOp.wr]) (by simp only [upd_eq]; exact q) hcl.1.top r1 r2 hb hd hT hR ha hm hS
  have e2 : (BOp.fill a i n v 0).post true = [0x5A, 0x58] ++ ([0xF3, 0x48, 0xAB] ++ popT [7, 2, 1, 0]) := by simp [BOp.post, List.append_assoc]
  rw [e2]
  have hA : Hoare [0x5A, 0x58] (SAt (m0.reg 4) M' 12 (upd (upd (upd (upd (flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v)) 7 (elW (vget m0 a) (vget m0 i))) 1 (sarW (vget m0 n) 1)) 0 (elW (vget m0 a) (vget m0 i))) 2 ((sarW (vget m0 n) 1 <<< UInt64.ofNat 3) + 0), vget m0 i :: vget m0 v :: flS m0.reg))
      (SAt (m0.reg 4) M' 12 (upd (upd (upd (upd (upd (upd (flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v)) 7 (elW (vget m0 a) (vget m0 i))) 1 (sarW (vget m0 n) 1)) 0 (elW (vget m0 a) (vget m0 i))) 2 ((sarW (vget m0 n) 1 <<< UInt64.ofNat 3) + 0)) 2 (vget m0 i)) 0 (vget m0 v), flS m0.reg)) :=
    sl_hoare (is := [.pop 2, .pop 0]) (by dec) hc rfl
  refine (hA.seq (fl_tail (M' := stosUp M' (elW (vget m0 a) (vget m0 i)) (vget m0 v) 8 (sarW (vget m0 n) 1).toNat) hc ?_ ?_)).conseq
    (fun _ h => h) fun m' h => ⟨_, h, c'.stos⟩
  · intro p p0 p1 p2 p7
    rw [upd_ne p0, upd_ne p2, upd_ne p2, upd_ne p0, upd_ne p1, upd_ne p7, flR_kept p0 p1 p2 p7]
  · intro Q hQ
    have q0 : Q 0 = vget m0 v := (hQ 0 (by decide)).trans (by simp [upd])
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q7 : Q 7 = elW (vget m0 a) (vget m0 i) := (hQ 7 (by decide)).trans (by simp [upd])
    have := stos8_h (M := M') (st := flS m0.reg) (R := Q) hc (by rw [q7, q1]; exact hcl.1)
    rw [q0, q1, q7] at this
    exact this
end
end Mvmproof
