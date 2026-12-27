import Mvmproof.Proofs.BlkTmpl

/-! # The whole code of the byte fill and of the kernels -/
namespace Mvmproof
variable [Gca]

section
variable {sp : UInt64} {M M' : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

/-! ## Fills -/

/-- RAX v, RCX n, RDX i, RDI a. -/
def flR (R : Nat → UInt64) (a i n v : UInt64) : Nat → UInt64 := upd (upd (upd (upd R 0 v) 1 n) 2 i) 7 a
def flS (R : Nat → UInt64) : List UInt64 := [R 7, R 2, R 1, R 0]

theorem fl_open {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {a i n v : Nat} (hv : ∀ u ∈ [a, i, n, v], okReg u) :
    Hoare (pushT [0, 1, 2, 7] ++ stageB [a, i, n, v] ++ popT [0, 1, 2, 7]) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) m0.mem 12 (flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v), flS m0.reg)) := by
  have h1 : Hoare (pushT [0, 1, 2, 7]) (SAt (m0.reg 4) m0.mem 12 (m0.reg, [])) (SAt (m0.reg 4) m0.mem 12 (m0.reg, flS m0.reg)) :=
    sl_hoare (is := [.push 0, .push 1, .push 2, .push 7]) (show Dec (pushT [0, 1, 2, 7]) _ by dec) hc (by simp [slRun, slStep, flS])
  refine (h1.seq (stage_h (st := flS m0.reg) hc hs hv (by simp [flS]) (by simp))).seq (l2 := popT [0, 1, 2, 7]) ?_
  intro code rest base a' hb hd m hm ⟨b, h⟩
  refine (sl_hoare (is := [.pop 0, .pop 1, .pop 2, .pop 7]) (show Dec (popT [0, 1, 2, 7]) _ by dec) hc
    (show slRun _ 12 _ (upd m0.reg 0 b, vget m0 v :: vget m0 n :: vget m0 i :: vget m0 a :: flS m0.reg) =
      some (upd (upd (upd (upd (upd m0.reg 0 b) 0 (vget m0 v)) 1 (vget m0 n)) 2 (vget m0 i)) 7 (vget m0 a), flS m0.reg) by
      simp [slRun, slStep]) code rest base a' hb hd m hm h).mono fun m2 ⟨r2, s2⟩ => ⟨r2, s2.regEq fun p _ => ?_⟩
  simp only [flR, upd]
  repeat' split
  all_goals rfl

theorem fl_close {R R2 : Nat → UInt64} (hc : 8 * 12 ≤ sp.toNat) (hk : ∀ p, p ≠ 4 → p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 7 → R2 p = R p) :
    Hoare (popT [7, 2, 1, 0]) (SAt sp M 12 (R2, flS R)) (SAt sp M 12 (R, [])) := by
  refine (sl_hoare (is := [.pop 7, .pop 2, .pop 1, .pop 0]) (show Dec (popT [7, 2, 1, 0]) _ by dec) hc
    (show slRun _ 12 _ (R2, flS R) = some (upd (upd (upd (upd R2 7 (R 7)) 2 (R 2)) 1 (R 1)) 0 (R 0), []) by simp [slRun, slStep, flS])).conseq
    (fun _ h => h) fun m2 s2 => s2.regEq fun p p4 => ?_
  simp only [upd]
  repeat' split
  all_goals first | (rename_i h; rw [h]; done) | exact (hk p p4 ‹_› ‹_› ‹_› ‹_›).symm

theorem flR_kept {R : Nat → UInt64} {a i n v : UInt64} {p : Nat} (p0 : p ≠ 0) (p1 : p ≠ 1) (p2 : p ≠ 2) (p7 : p ≠ 7) :
    flR R a i n v p = R p := by simp [flR, upd, p0, p1, p2, p7]

/-- A fill's tail. -/
theorem fl_tail {R R1 : Nat → UInt64} {T : List UInt8} (hc : 8 * 12 ≤ sp.toNat) (hk : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 7 → R1 p = R p)
    (hT : ∀ Q, (∀ p, p ≠ 4 → Q p = R1 p) → Hoare T (fun m => m.reg = Q ∧ Stk sp M 12 (flS R) m)
      (fun m' => Stk sp M' 12 (flS R) m' ∧ ∀ p, p ≠ 1 → p ≠ 7 → m'.reg p = Q p)) :
    Hoare (T ++ popT [7, 2, 1, 0]) (SAt sp M 12 (R1, flS R)) (SAt sp M' 12 (R, [])) := by
  have h2 := core_of (K := fun p => p ≠ 1 ∧ p ≠ 7) fun Q hQ => (hT Q hQ).conseq (fun _ h => h) fun m' ⟨a, b⟩ => ⟨a, fun p ⟨a, b'⟩ => b p a b'⟩
  refine h2.seq ?_
  intro code rest base a hb hd m hm ⟨R2, s2, k2⟩
  exact fl_close hc (fun p p4 p0 p1 p2 p7 => (k2 p p4 ⟨p1, p7⟩).trans (hk p p0 p1 p2 p7)) code rest base a hb hd m hm s2

theorem fill1_h {gc : Bool} {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {a i n v k : Nat} (h0 : k ≠ 0)
    (hv : ∀ u ∈ [a, i, n, v], okReg u) (hcl : (BOp.fill a i n v k).Clear m0) :
    Hoare (emitB gc g r (.fill a i n v k)) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.fill a i n v k).mem (vget m0) m0.mem) 12 (m0.reg, [])) := by
  have e : emitB gc g r (.fill a i n v k) = (pushT [0, 1, 2, 7] ++ stageB [a, i, n, v] ++ popT [0, 1, 2, 7]) ++
      ([0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x7C, 0x17, 0x07, 0x48, 0xD1, 0xF9, 0x48, 0xD1, 0xF8] ++ ([0xF3, 0xAA] ++ popT [7, 2, 1, 0])) := by
    cases gc <;> simp [emitB, BOp.pre, BOp.post, BOp.barrier, h0, List.append_assoc]
  have ew : (BOp.fill a i n v k).wr (vget m0) = (elB (vget m0 a) (vget m0 i), (sarW (vget m0 n) 1).toNat) := by simp [BOp.wr, h0]
  have em : (BOp.fill a i n v k).mem (vget m0) m0.mem = stosUp m0.mem (elB (vget m0 a) (vget m0 i)) (sarW (vget m0 v) 1) 1 (sarW (vget m0 n) 1).toNat := by
    simp [BOp.mem, h0, ew]
  have hcl1 := hcl.1
  rw [ew] at hcl1
  rw [e, em]
  have hA : Hoare [0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x7C, 0x17, 0x07, 0x48, 0xD1, 0xF9, 0x48, 0xD1, 0xF8]
      (SAt (m0.reg 4) m0.mem 12 (flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v), flS m0.reg)) (SAt (m0.reg 4) m0.mem 12 (upd (upd (upd (upd (flR m0.reg (vget m0 a) (vget m0 i) (vget m0 n) (vget m0 v)) 2 (sarW (vget m0 i) 1))
      7 (elB (vget m0 a) (vget m0 i))) 1 (sarW (vget m0 n) 1)) 0 (sarW (vget m0 v) 1), flS m0.reg)) :=
    sl_hoare (is := [.shImm .sar 2 1, .leaX 7 7 2 0 7, .shImm .sar 1 1, .shImm .sar 0 1]) (by dec) hc (by
      simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte, shl0]
      simp [flR, upd, elB]
      try rfl)
  refine (fl_open hc hs hv).seq (hA.seq (fl_tail hc ?_ ?_))
  · intro p p0 p1 p2 p7
    rw [upd_ne p0, upd_ne p1, upd_ne p7, upd_ne p2, flR_kept p0 p1 p2 p7]
  · intro Q hQ
    have q0 : Q 0 = sarW (vget m0 v) 1 := (hQ 0 (by decide)).trans (by simp [upd])
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q7 : Q 7 = elB (vget m0 a) (vget m0 i) := (hQ 7 (by decide)).trans (by simp [upd])
    have := stos1_h (M := m0.mem) (st := flS m0.reg) (R := Q) hc (by rw [q7, q1]; exact hcl1)
    rw [q0, q1, q7] at this
    exact this

/-! ## Kernels -/

theorem and16z (x : UInt64) : (x.toUInt32 &&& 0xFFFF).toUInt64 = x &&& 0xFFFF := by
  apply u64_eq
  rw [UInt32.toNat_toUInt64, UInt32.toNat_and, UInt64.toNat_and, UInt64.toNat_toUInt32]
  rw [show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from rfl, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- RCX n, RDX v, RAX i, RSI s. -/
def knR (R : Nat → UInt64) (s i v n : UInt64) : Nat → UInt64 := upd (upd (upd (upd R 1 n) 2 v) 0 i) 6 s
def knS (R : Nat → UInt64) : List UInt64 := [R 11, R 10, R 9, R 8, R 7, R 6, R 2, R 1]

theorem kn_open {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {s i v n : Nat} (hv : ∀ u ∈ [s, i, v, n], okReg u) :
    Hoare (pushT [1, 2, 6, 7, 8, 9, 10, 11] ++ stageB [s, i, v, n] ++ popT [1, 2, 0, 6]) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) m0.mem 12 (knR m0.reg (vget m0 s) (vget m0 i) (vget m0 v) (vget m0 n), knS m0.reg)) := by
  have h1 : Hoare (pushT [1, 2, 6, 7, 8, 9, 10, 11]) (SAt (m0.reg 4) m0.mem 12 (m0.reg, [])) (SAt (m0.reg 4) m0.mem 12 (m0.reg, knS m0.reg)) :=
    sl_hoare (is := [.push 1, .push 2, .push 6, .push 7, .push 8, .push 9, .push 10, .push 11]) (show Dec (pushT [1, 2, 6, 7, 8, 9, 10, 11]) _ by dec) hc
      (by simp [slRun, slStep, knS])
  refine (h1.seq (stage_h (st := knS m0.reg) hc hs hv (by simp [knS]) (by simp))).seq (l2 := popT [1, 2, 0, 6]) ?_
  intro code rest base a' hb hd m hm ⟨b, h⟩
  refine (sl_hoare (is := [.pop 1, .pop 2, .pop 0, .pop 6]) (show Dec (popT [1, 2, 0, 6]) _ by dec) hc
    (show slRun _ 12 _ (upd m0.reg 0 b, vget m0 n :: vget m0 v :: vget m0 i :: vget m0 s :: knS m0.reg) =
      some (upd (upd (upd (upd (upd m0.reg 0 b) 1 (vget m0 n)) 2 (vget m0 v)) 0 (vget m0 i)) 6 (vget m0 s), knS m0.reg) by
      simp [slRun, slStep]) code rest base a' hb hd m hm h).mono fun m2 ⟨r2, s2⟩ => ⟨r2, s2.regEq fun p _ => ?_⟩
  simp only [knR, upd]
  repeat' split
  all_goals rfl

theorem kn_close {R R2 : Nat → UInt64} {x : UInt64} (hc : 8 * 12 ≤ sp.toNat) (h0 : R2 0 = x)
    (hk : ∀ p, p ≠ 4 → p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 7 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → R2 p = R p) :
    Hoare ([0x48, 0xD1, 0xE0] ++ popT [11, 10, 9, 8, 7, 6, 2, 1]) (SAt sp M 12 (R2, knS R)) (SAt sp M 12 (upd R 0 (x <<< 1), [])) := by
  subst h0
  refine (sl_hoare (is := [.shImm .shl 0 1, .pop 11, .pop 10, .pop 9, .pop 8, .pop 7, .pop 6, .pop 2, .pop 1])
    (show Dec ([0x48, 0xD1, 0xE0] ++ popT [11, 10, 9, 8, 7, 6, 2, 1]) _ by dec) hc
    (show slRun _ 12 _ (R2, knS R) = some (upd (upd (upd (upd (upd (upd (upd (upd (upd R2 0 (R2 0 <<< 1)) 11 (R 11)) 10 (R 10)) 9 (R 9)) 8 (R 8)) 7 (R 7)) 6 (R 6)) 2 (R 2)) 1 (R 1), []) by
      simp [slRun, slStep, knS, Sh.val])).conseq (fun _ h => h) fun m2 s2 => s2.regEq fun p p4 => ?_
  simp only [upd]
  by_cases p0 : p = 0
  · subst p0; rfl
  rw [ite_eq_right p0]
  repeat' split
  all_goals first | (rename_i h; rw [h]; done) | exact (hk p p4 p0 ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›).symm

theorem knR_kept {R : Nat → UInt64} {s i v n : UInt64} {p : Nat} (p0 : p ≠ 0) (p1 : p ≠ 1) (p2 : p ≠ 2) (p6 : p ≠ 6) :
    knR R s i v n p = R p := by simp [knR, upd, p0, p1, p2, p6]

/-- A kernel's code but for the store of the result, from the addresses on. -/
theorem kn_tail {R R1 : Nat → UInt64} {A T : List UInt8} {s i v n x : UInt64} (hc : 8 * 12 ≤ sp.toNat)
    (hA : Hoare A (SAt sp M 12 (knR R s i v n, knS R)) (SAt sp M 12 (R1, knS R)))
    (hk : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 10 → R1 p = R p)
    (hT : ∀ Q, (∀ p, p ≠ 4 → Q p = R1 p) → Hoare T (fun m => m.reg = Q ∧ Stk sp M 12 (knS R) m)
      (fun m' => Stk sp M' 12 (knS R) m' ∧ m'.reg 0 = x ∧ ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 11 → m'.reg p = Q p)) :
    Hoare (A ++ (T ++ ([0x48, 0xD1, 0xE0] ++ popT [11, 10, 9, 8, 7, 6, 2, 1]))) (SAt sp M 12 (knR R s i v n, knS R)) (SAt sp M' 12 (upd R 0 (x <<< 1), [])) := by
  have h2 : Hoare T (SAt sp M 12 (R1, knS R)) (fun m' => ∃ R2, SAt sp M' 12 (R2, knS R) m' ∧ R2 0 = x ∧
      ∀ p, p ≠ 4 → p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 11 → R2 p = R1 p) := by
    intro code rest base a hb hd m hm hp
    exact (hT m.reg hp.regs code rest base a hb hd m hm ⟨rfl, hp.stk⟩).mono fun m2 ⟨r2, s2, x2, k2⟩ =>
      ⟨r2, m2.reg, s2, x2, fun p p4 p0 p1 p2 p6 p8 p9 p11 => (k2 p p0 p1 p2 p6 p8 p9 p11).trans (hp.regs p p4)⟩
  refine hA.seq (h2.seq ?_)
  intro code rest base a hb hd m hm ⟨R2, s2, x2, k2⟩
  exact kn_close hc x2 (fun p p4 p0 p1 p2 p6 p7 p8 p9 p10 p11 => (k2 p p4 p0 p1 p2 p6 p8 p9 p11).trans (hk p p0 p1 p2 p6 p8 p9 p10)) code rest base a hb hd m hm s2

theorem kern0_h {gc : Bool} {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d s i v n : Nat}
    (hv : ∀ u ∈ [s, i, v, n], okReg u) (hcl : (BOp.kern d s i v n 0).Clear m0) :
    ∃ l, emitB gc g r (.kern d s i v n 0) = l ++ storeV d 0 ∧ Hoare l (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.kern d s i v n 0).mem (vget m0) m0.mem) 12 (upd m0.reg 0 (kernVal (vget m0) m0.mem (.kern d s i v n 0)), [])) := by
  refine ⟨(pushT [1, 2, 6, 7, 8, 9, 10, 11] ++ stageB [s, i, v, n] ++ popT [1, 2, 0, 6]) ++
    ([0x48, 0xD1, 0xF9, 0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x74, 0x46, 0x07, 0x31, 0xC0] ++
      (runT ++ ([0x48, 0xD1, 0xE0] ++ popT [11, 10, 9, 8, 7, 6, 2, 1]))),
    by cases gc <;> simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc], ?_⟩
  refine (kn_open hc hs hv).seq (kn_tail (R1 := upd (upd (upd (upd ((knR m0.reg (vget m0 s) (vget m0 i) (vget m0 v) (vget m0 n))) 1 (sarW (vget m0 n) 1)) 2 (sarW (vget m0 v) 1)) 6 (elL (vget m0 s) (vget m0 i))) 0 (0)) hc
    (sl_hoare (is := [.shImm .sar 1 1, .shImm .sar 2 1, .leaX 6 6 0 1 7, .xor32 0 0]) (by dec) hc ?_) ?_ ?_)
  · simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte, shl0, reduceCtorEq, xor32_self]
    simp [knR, upd, elL]
    try rfl
  · intro p p0 p1 p2 p6 p8 p9 p10
    rw [upd_ne p0, upd_ne p6, upd_ne p2, upd_ne p1, knR_kept p0 p1 p2 p6]
  · intro Q hQ
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = ((BOp.kern d s i v n 0).rd (vget m0)).1 := (hQ 6 (by decide)).trans (by simp [upd, BOp.rd])
    have q0 : Q 0 = 0 := (hQ 0 (by decide)).trans (by simp [upd])
    have q2 : Q 2 = sarW (vget m0 v) 1 := (hQ 2 (by decide)).trans (by simp [upd])
    have := run_h (M := m0.mem) (st := knS m0.reg) (R := Q) q0 (by rw [q6, q1]; exact hcl.2)
    rw [q1, q2, q6] at this
    exact this.conseq (fun _ h => h) fun m' ⟨a, b, c⟩ => ⟨a, b, fun p p0 _ _ _ _ _ _ => c p p0⟩

theorem kern1_h {gc : Bool} {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d s i v n : Nat}
    (hv : ∀ u ∈ [s, i, v, n], okReg u) (hcl : (BOp.kern d s i v n 1).Clear m0) :
    ∃ l, emitB gc g r (.kern d s i v n 1) = l ++ storeV d 0 ∧ Hoare l (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.kern d s i v n 1).mem (vget m0) m0.mem) 12 (upd m0.reg 0 (kernVal (vget m0) m0.mem (.kern d s i v n 1)), [])) := by
  refine ⟨(pushT [1, 2, 6, 7, 8, 9, 10, 11] ++ stageB [s, i, v, n] ++ popT [1, 2, 0, 6]) ++
    ([0x48, 0xD1, 0xFA, 0x49, 0x89, 0xD0, 0x41, 0x81, 0xE0, 0xFF, 0xFF, 0x00, 0x00, 0x48, 0xC1, 0xEA, 0x10,
        0x49, 0x89, 0xD1, 0x48, 0xD1, 0xF9, 0x48, 0xD1, 0xF8, 0x48, 0x8D, 0x74, 0x06, 0x07,
        0x41, 0xBA, 0xF1, 0xFF, 0x00, 0x00] ++
      (adlerT ++ ([0x48, 0xD1, 0xE0] ++ popT [11, 10, 9, 8, 7, 6, 2, 1]))),
    by cases gc <;> simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc], ?_⟩
  refine (kn_open hc hs hv).seq (kn_tail (R1 := upd (upd (upd (upd (upd (upd (upd (upd (upd ((knR m0.reg (vget m0 s) (vget m0 i) (vget m0 v) (vget m0 n))) 2 (sarW (vget m0 v) 1)) 8 (sarW (vget m0 v) 1)) 8 (sarW (vget m0 v) 1 &&& 0xFFFF)) 2 (sarW (vget m0 v) 1 >>> 16)) 9 (sarW (vget m0 v) 1 >>> 16)) 1 (sarW (vget m0 n) 1)) 0 (sarW (vget m0 i) 1)) 6 (elB (vget m0 s) (vget m0 i))) 10 (65521)) hc
    (sl_hoare (is := [.shImm .sar 2 1, .movRR 8 2, .and32 8 0xFFFF, .shImm .shr 2 16, .movRR 9 2, .shImm .sar 1 1, .shImm .sar 0 1, .leaX 6 6 0 0 7, .movImmZ 10 65521]) (by dec) hc ?_) ?_ ?_)
  · simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte, shl0, and16z]
    rfl
  · intro p p0 p1 p2 p6 p8 p9 p10
    rw [upd_ne p10, upd_ne p6, upd_ne p0, upd_ne p1, upd_ne p9, upd_ne p2, upd_ne p8, upd_ne p8, upd_ne p2, knR_kept p0 p1 p2 p6]
  · intro Q hQ
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = ((BOp.kern d s i v n 1).rd (vget m0)).1 := (hQ 6 (by decide)).trans (by simp [upd, BOp.rd])
    have q8 : Q 8 = sarW (vget m0 v) 1 &&& 0xFFFF := (hQ 8 (by decide)).trans (by simp [upd])
    have q9 : Q 9 = sarW (vget m0 v) 1 >>> 16 := (hQ 9 (by decide)).trans (by simp [upd])
    have q10 : Q 10 = 65521 := (hQ 10 (by decide)).trans (by simp [upd])
    have := adler_h (M := m0.mem) (st := knS m0.reg) (R := Q) (by rw [q6, q1]; exact hcl.2) q10
      (by rw [q8, UInt64.toNat_and]; exact Nat.and_le_right)
      (by rw [q9, UInt64.toNat_shiftRight]; show _ >>> 16 < _; rw [Nat.shiftRight_eq_div_pow]; have := toNat_lt64 (sarW (vget m0 v) 1); omega)
    rw [q1, q6, q8, q9] at this
    exact this

theorem kern2_h {gc : Bool} {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d s i v n : Nat}
    (hv : ∀ u ∈ [s, i, v, n], okReg u) (hcl : (BOp.kern d s i v n 2).Clear m0) :
    ∃ l, emitB gc g r (.kern d s i v n 2) = l ++ storeV d 0 ∧ Hoare l (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.kern d s i v n 2).mem (vget m0) m0.mem) 12 (upd m0.reg 0 (kernVal (vget m0) m0.mem (.kern d s i v n 2)), [])) := by
  refine ⟨(pushT [1, 2, 6, 7, 8, 9, 10, 11] ++ stageB [s, i, v, n] ++ popT [1, 2, 0, 6]) ++
    ([0x48, 0x8D, 0x74, 0x86, 0x07, 0x48, 0xD1, 0xF9, 0x49, 0xC7, 0xC0, 0xFE, 0xFF, 0xFF, 0xFF] ++
      (rebaseT ++ ([0x48, 0xD1, 0xE0] ++ popT [11, 10, 9, 8, 7, 6, 2, 1]))),
    by cases gc <;> simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc], ?_⟩
  rw [show kernVal (vget m0) m0.mem (.kern d s i v n 2) = (0 : UInt64) <<< 1 from rfl]
  refine (kn_open hc hs hv).seq (kn_tail (R1 := upd (upd (upd ((knR m0.reg (vget m0 s) (vget m0 i) (vget m0 v) (vget m0 n))) 6 (elW (vget m0 s) (vget m0 i))) 1 (sarW (vget m0 n) 1)) 8 (0xFFFFFFFFFFFFFFFE)) hc
    (sl_hoare (is := [.leaX 6 6 0 2 7, .shImm .sar 1 1, .movImm32 8 0xFFFFFFFFFFFFFFFE])
      (show Dec [0x48, 0x8D, 0x74, 0x86, 0x07, 0x48, 0xD1, 0xF9, 0x49, 0xC7, 0xC0, 0xFE, 0xFF, 0xFF, 0xFF] _ by dec) hc ?_) ?_ ?_)
  · simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte, shl0, reduceCtorEq, xor32_self]
    simp [knR, upd, elW]
    try rfl
  · intro p p0 p1 p2 p6 p8 p9 p10
    rw [upd_ne p8, upd_ne p1, upd_ne p6, knR_kept p0 p1 p2 p6]
  · intro Q hQ
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = ((BOp.kern d s i v n 2).rd (vget m0)).1 := (hQ 6 (by decide)).trans (by simp [upd, BOp.rd])
    have q8 : Q 8 = 0xFFFFFFFFFFFFFFFE := (hQ 8 (by decide)).trans (by simp [upd])
    have q2 : Q 2 = vget m0 v := (hQ 2 (by decide)).trans (by simp [upd, knR])
    have := rebase_h (M := m0.mem) (st := knS m0.reg) (R := Q) hc q8 (by rw [q6, q1]; exact hcl.2)
    rw [q1, q2, q6] at this
    exact this.conseq (fun _ h => h) fun m' ⟨a, b, c⟩ => ⟨a, b, fun p p0 p1 _ p6 _ p9 _ => c p p0 p1 p6 p9⟩

end
end Mvmproof
