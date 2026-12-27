import Mvmproof.Proofs.BlkStage
import Mvmproof.Proofs.BlkFill
import Mvmproof.Proofs.BlkPix
import Mvmproof.Proofs.BlkRebase
import Mvmproof.Proofs.BlkRun
import Mvmproof.Proofs.BlkAdler
import Mvmproof.Proofs.BlkCard

/-!
# The block operations' whole code

`stageB`, the addresses, the loop, the registers back.  At most 12 words are pushed.
-/
namespace Mvmproof
variable [Gca]

section
variable {sp : UInt64} {M M' : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

theorem Hoare.ofReg {l : List UInt8} {P Q : X → Prop} (h : ∀ R, Hoare l (fun m => m.reg = R ∧ P m) Q) : Hoare l P Q :=
  fun code rest base a hb hd m hm hp => h m.reg code rest base a hb hd m hm ⟨rfl, hp⟩

/-- A loop's triple as one between lines. -/
theorem core_of {T : List UInt8} {R1 : Nat → UInt64} {K : Nat → Prop} (h : ∀ R, (∀ p, p ≠ 4 → R p = R1 p) →
      Hoare T (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp M' cap st m' ∧ ∀ p, K p → m'.reg p = R p)) :
    Hoare T (SAt sp M cap (R1, st)) (fun m' => ∃ R2, SAt sp M' cap (R2, st) m' ∧ ∀ p, p ≠ 4 → K p → R2 p = R1 p) :=
  fun code rest base a hb hd m hm hp => (h m.reg hp.regs code rest base a hb hd m hm ⟨rfl, hp.stk⟩).mono fun m2 ⟨r2, s2, k2⟩ =>
    ⟨r2, m2.reg, s2, fun p p4 hK => (k2 p hK).trans (hp.regs p p4)⟩

/-- The registers of a move after its operands: RCX n, RAX si, RSI s, RDX di, RDI d. -/
def mvR (R : Nat → UInt64) (d di s si n : UInt64) : Nat → UInt64 := upd (upd (upd (upd (upd R 1 n) 0 si) 6 s) 2 di) 7 d
/-- What it pushed. -/
def mvS (R : Nat → UInt64) : List UInt64 := [R 7, R 6, R 2, R 1, R 0]

theorem mv_open {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d di s si n : Nat} (hv : ∀ v ∈ [d, di, s, si, n], okReg v) :
    Hoare (pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) m0.mem 12 (mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n), mvS m0.reg)) := by
  have h1 : Hoare (pushT [0, 1, 2, 6, 7]) (SAt (m0.reg 4) m0.mem 12 (m0.reg, [])) (SAt (m0.reg 4) m0.mem 12 (m0.reg, mvS m0.reg)) :=
    sl_hoare (is := [.push 0, .push 1, .push 2, .push 6, .push 7]) (show Dec (pushT [0, 1, 2, 6, 7]) _ by dec) hc (by simp [slRun, slStep, mvS])
  refine (h1.seq (stage_h (st := mvS m0.reg) hc hs hv (by simp [mvS]) (by simp))).seq (l2 := popT [1, 0, 6, 2, 7]) (R := SAt (m0.reg 4) m0.mem 12 (mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n), mvS m0.reg)) ?_
  intro code rest base a hb hd m hm ⟨b, h⟩
  refine (sl_hoare (is := [.pop 1, .pop 0, .pop 6, .pop 2, .pop 7]) (show Dec (popT [1, 0, 6, 2, 7]) _ by dec) hc
    (show slRun _ 12 _ (upd m0.reg 0 b, vget m0 n :: vget m0 si :: vget m0 s :: vget m0 di :: vget m0 d :: mvS m0.reg) =
      some (upd (upd (upd (upd (upd (upd m0.reg 0 b) 1 (vget m0 n)) 0 (vget m0 si)) 6 (vget m0 s)) 2 (vget m0 di)) 7 (vget m0 d), mvS m0.reg) by
      simp [slRun, slStep]) code rest base a hb hd m hm h).mono fun m2 ⟨r2, s2⟩ => ⟨r2, s2.regEq fun p _ => ?_⟩
  simp only [mvR, upd]
  repeat' split
  all_goals rfl

theorem mv_close {R R2 : Nat → UInt64} (hc : 8 * 12 ≤ sp.toNat) (hk : ∀ p, p ≠ 4 → p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 7 → R2 p = R p) :
    Hoare (popT [7, 6, 2, 1, 0]) (SAt sp M 12 (R2, mvS R)) (SAt sp M 12 (R, [])) := by
  refine (sl_hoare (is := [.pop 7, .pop 6, .pop 2, .pop 1, .pop 0]) (show Dec (popT [7, 6, 2, 1, 0]) _ by dec) hc
    (show slRun _ 12 _ (R2, mvS R) = some (upd (upd (upd (upd (upd R2 7 (R 7)) 6 (R 6)) 2 (R 2)) 1 (R 1)) 0 (R 0), []) by simp [slRun, slStep, mvS])).conseq
    (fun _ h => h) fun m2 s2 => s2.regEq fun p p4 => ?_
  simp only [upd]
  repeat' split
  all_goals first | (rename_i h; rw [h]; done) | exact (hk p p4 ‹_› ‹_› ‹_› ‹_› ‹_›).symm

/-- A move's loop and the registers back. -/
theorem mv_loop {R R1 : Nat → UInt64} {T : List UInt8} (hc : 8 * 12 ≤ sp.toNat)
    (hk : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 7 → R1 p = R p)
    (hT : ∀ Q, (∀ p, p ≠ 4 → Q p = R1 p) → Hoare T (fun m => m.reg = Q ∧ Stk sp M 12 (mvS R) m)
      (fun m' => Stk sp M' 12 (mvS R) m' ∧ ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 7 → m'.reg p = Q p)) :
    Hoare (T ++ popT [7, 6, 2, 1, 0]) (SAt sp M 12 (R1, mvS R)) (SAt sp M' 12 (R, [])) := by
  have h2 := core_of (K := fun p => p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 6 ∧ p ≠ 7) fun Q hQ => (hT Q hQ).conseq (fun _ h => h) fun m' ⟨a, b⟩ => ⟨a, fun p ⟨a, b', c, d⟩ => b p a b' c d⟩
  refine h2.seq ?_
  intro code rest base a hb hd m hm ⟨R2, s2, k2⟩
  exact mv_close hc (fun p p4 p0 p1 p2 p6 p7 => (k2 p p4 ⟨p0, p1, p6, p7⟩).trans (hk p p0 p1 p2 p6 p7)) code rest base a hb hd m hm s2

/-- A move's tail: the addresses, the loop, the registers back. -/
theorem mv_tail {R R1 : Nat → UInt64} {A T : List UInt8} {d di s si n : UInt64} (hc : 8 * 12 ≤ sp.toNat)
    (hA : Hoare A (SAt sp M 12 (mvR R d di s si n, mvS R)) (SAt sp M 12 (R1, mvS R)))
    (hk : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 7 → R1 p = R p)
    (hT : ∀ Q, (∀ p, p ≠ 4 → Q p = R1 p) → Hoare T (fun m => m.reg = Q ∧ Stk sp M 12 (mvS R) m)
      (fun m' => Stk sp M' 12 (mvS R) m' ∧ ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 6 → p ≠ 7 → m'.reg p = Q p)) :
    Hoare (A ++ (T ++ popT [7, 6, 2, 1, 0])) (SAt sp M 12 (mvR R d di s si n, mvS R)) (SAt sp M' 12 (R, [])) := hA.seq (mv_loop hc hk hT)

/-! ## `bulk-move` without the card marks -/

theorem mvR_kept {R : Nat → UInt64} {d di s si n : UInt64} {p : Nat} (p0 : p ≠ 0) (p1 : p ≠ 1) (p2 : p ≠ 2) (p6 : p ≠ 6) (p7 : p ≠ 7) :
    mvR R d di s si n p = R p := by simp [mvR, upd, p0, p1, p2, p6, p7]

/-- The spans are off the stack the code uses. -/
def BOp.Clear (o : BOp) (m : X) : Prop := Span (m.reg 4) 12 (o.wr (vget m)).1 (o.wr (vget m)).2 ∧ Span (m.reg 4) 12 (o.rd (vget m)).1 (o.rd (vget m)).2

theorem move1_h {gc : Bool} {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d di s si n : Nat}
    (hv : ∀ v ∈ [d, di, s, si, n], okReg v) (hcl : (BOp.move d di s si n 1).Clear m0) :
    Hoare (emitB gc g r (.move d di s si n 1)) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.move d di s si n 1).mem (vget m0) m0.mem) 12 (m0.reg, [])) := by
  have e : emitB gc g r (.move d di s si n 1) = (pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) ++
      ([0x48, 0xD1, 0xF8, 0x48, 0x8D, 0x74, 0x06, 0x07, 0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x7C, 0x17, 0x07, 0x48, 0xD1, 0xF9] ++
        (memmoveT ++ popT [7, 6, 2, 1, 0])) := by
    cases gc <;> simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc]
  rw [e]
  refine (mv_open hc hs hv).seq ?_
  refine mv_tail (R1 := upd (upd (upd (upd (upd ((mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n))) 0 (sarW (vget m0 si) 1)) 6 (elB (vget m0 s) (vget m0 si))) 2 (sarW (vget m0 di) 1)) 7 (elB (vget m0 d) (vget m0 di))) 1 (sarW (vget m0 n) 1)) hc
    (sl_hoare (is := [.shImm .sar 0 1, .leaX 6 6 0 0 7, .shImm .sar 2 1, .leaX 7 7 2 0 7, .shImm .sar 1 1]) (by dec) hc ?_) ?_ ?_
  · simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte, shl0, reduceCtorEq]
    simp [mvR, upd, elB]
    try rfl
  · intro p p0 p1 p2 p6 p7
    rw [upd_ne p1, upd_ne p7, upd_ne p2, upd_ne p6, upd_ne p0, mvR_kept p0 p1 p2 p6 p7]
  · intro Q hQ
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = ((BOp.move d di s si n 1).rd (vget m0)).1 := (hQ 6 (by decide)).trans (by simp [upd, BOp.rd])
    have q7 : Q 7 = ((BOp.move d di s si n 1).wr (vget m0)).1 := (hQ 7 (by decide)).trans (by simp [upd, BOp.wr])
    have := memmove_h (M := m0.mem) (st := mvS m0.reg) (R := Q) hc (by rw [q7, q1]; exact hcl.1) (by rw [q6, q1]; exact hcl.2)
    rw [q1, q6, q7] at this
    exact this

theorem move2_h {gc : Bool} {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d di s si n : Nat}
    (hv : ∀ v ∈ [d, di, s, si, n], okReg v) (hcl : (BOp.move d di s si n 2).Clear m0) :
    Hoare (emitB gc g r (.move d di s si n 2)) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.move d di s si n 2).mem (vget m0) m0.mem) 12 (m0.reg, [])) := by
  have e : emitB gc g r (.move d di s si n 2) = (pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) ++
      ([0x48, 0xD1, 0xFF, 0x48, 0xD1, 0xFA, 0x48, 0x01, 0xD7, 0x48, 0x8D, 0x74, 0x46, 0x07, 0x48, 0xD1, 0xF9] ++
        (lanesT ++ popT [7, 6, 2, 1, 0])) := by
    cases gc <;> simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc]
  rw [e]
  refine (mv_open hc hs hv).seq ?_
  refine mv_tail (R1 := upd (upd (upd (upd (upd ((mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n))) 7 (sarW (vget m0 d) 1)) 2 (sarW (vget m0 di) 1)) 7 (sarW (vget m0 d) 1 + sarW (vget m0 di) 1)) 6 (elL (vget m0 s) (vget m0 si))) 1 (sarW (vget m0 n) 1)) hc
    (sl_hoare (is := [.shImm .sar 7 1, .shImm .sar 2 1, .alu .add 7 2, .leaX 6 6 0 1 7, .shImm .sar 1 1]) (by dec) hc ?_) ?_ ?_
  · simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte, shl0, reduceCtorEq]
    simp [mvR, upd, elL]
    try rfl
  · intro p p0 p1 p2 p6 p7
    rw [upd_ne p1, upd_ne p6, upd_ne p7, upd_ne p2, upd_ne p7, mvR_kept p0 p1 p2 p6 p7]
  · intro Q hQ
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = ((BOp.move d di s si n 2).rd (vget m0)).1 := (hQ 6 (by decide)).trans (by simp [upd, BOp.rd])
    have q7 : Q 7 = ((BOp.move d di s si n 2).wr (vget m0)).1 := (hQ 7 (by decide)).trans (by simp [upd, BOp.wr])
    have := lanes_h (M := m0.mem) (st := mvS m0.reg) (R := Q) hc (by rw [q7, q1]; exact hcl.1) (by rw [q6, q1]; exact hcl.2)
    rw [q1, q6, q7] at this
    exact this

theorem move3_h {gc : Bool} {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d di s si n : Nat}
    (hv : ∀ v ∈ [d, di, s, si, n], okReg v) (hcl : (BOp.move d di s si n 3).Clear m0)
    (hj : ((BOp.move d di s si n 3).wr (vget m0)).1.toNat ≤ ((BOp.move d di s si n 3).rd (vget m0)).1.toNat ∨
      ((BOp.move d di s si n 3).rd (vget m0)).1.toNat + (sarW (vget m0 n) 1).toNat ≤ ((BOp.move d di s si n 3).wr (vget m0)).1.toNat) :
    Hoare (emitB gc g r (.move d di s si n 3)) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.move d di s si n 3).mem (vget m0) m0.mem) 12 (m0.reg, [])) := by
  have e : emitB gc g r (.move d di s si n 3) = (pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) ++
      ([0x48, 0xD1, 0xFF, 0x48, 0xD1, 0xFA, 0x48, 0x01, 0xD7, 0x48, 0xD1, 0xF8, 0x48, 0x8D, 0x74, 0x06, 0x07, 0x48, 0xD1, 0xF9] ++
        ([0xF3, 0xA4] ++ popT [7, 6, 2, 1, 0])) := by
    cases gc <;> simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc]
  rw [e]
  refine (mv_open hc hs hv).seq ?_
  refine mv_tail (R1 := upd (upd (upd (upd (upd (upd ((mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n))) 7 (sarW (vget m0 d) 1)) 2 (sarW (vget m0 di) 1)) 7 (sarW (vget m0 d) 1 + sarW (vget m0 di) 1)) 0 (sarW (vget m0 si) 1)) 6 (elB (vget m0 s) (vget m0 si))) 1 (sarW (vget m0 n) 1)) hc
    (sl_hoare (is := [.shImm .sar 7 1, .shImm .sar 2 1, .alu .add 7 2, .shImm .sar 0 1, .leaX 6 6 0 0 7, .shImm .sar 1 1]) (by dec) hc ?_) ?_ ?_
  · simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte, shl0, reduceCtorEq]
    simp [mvR, upd, elB]
    try rfl
  · intro p p0 p1 p2 p6 p7
    rw [upd_ne p1, upd_ne p6, upd_ne p0, upd_ne p7, upd_ne p2, upd_ne p7, mvR_kept p0 p1 p2 p6 p7]
  · intro Q hQ
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = ((BOp.move d di s si n 3).rd (vget m0)).1 := (hQ 6 (by decide)).trans (by simp [upd, BOp.rd])
    have q7 : Q 7 = ((BOp.move d di s si n 3).wr (vget m0)).1 := (hQ 7 (by decide)).trans (by simp [upd, BOp.wr])
    have := movs_h (M := m0.mem) (st := mvS m0.reg) (R := Q) hc (by rw [q7, q1]; exact hcl.1) (by rw [q6, q1]; exact hcl.2) (by rw [q7, q6, q1]; exact hj)
    rw [q1, q6, q7] at this
    exact this

theorem move4_h {gc : Bool} {g r : Int} {m0 : X} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) {d di s si n : Nat}
    (hv : ∀ v ∈ [d, di, s, si, n], okReg v) (hcl : (BOp.move d di s si n 4).Clear m0) :
    Hoare (emitB gc g r (.move d di s si n 4)) (SAt (m0.reg 4) m0.mem 12 (m0.reg, []))
      (SAt (m0.reg 4) ((BOp.move d di s si n 4).mem (vget m0) m0.mem) 12 (m0.reg, [])) := by
  have e : emitB gc g r (.move d di s si n 4) = (pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7]) ++
      ([0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x7C, 0x17, 0x07, 0x48, 0x8D, 0x74, 0x46, 0x07, 0x48, 0xD1, 0xF9] ++
        (pixT ++ popT [7, 6, 2, 1, 0])) := by
    cases gc <;> simp [emitB, BOp.pre, BOp.post, BOp.barrier, List.append_assoc]
  rw [e]
  refine (mv_open hc hs hv).seq ?_
  refine mv_tail (R1 := upd (upd (upd (upd ((mvR m0.reg (vget m0 d) (vget m0 di) (vget m0 s) (vget m0 si) (vget m0 n))) 2 (sarW (vget m0 di) 1)) 7 (elB (vget m0 d) (vget m0 di))) 6 (elL (vget m0 s) (vget m0 si))) 1 (sarW (vget m0 n) 1)) hc
    (sl_hoare (is := [.shImm .sar 2 1, .leaX 7 7 2 0 7, .leaX 6 6 0 1 7, .shImm .sar 1 1]) (by dec) hc ?_) ?_ ?_
  · simp only [slRun, slStep, Option.bind_some, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, ↓reduceIte, shl0, reduceCtorEq]
    simp [mvR, upd, elB, elL]
    try rfl
  · intro p p0 p1 p2 p6 p7
    rw [upd_ne p1, upd_ne p6, upd_ne p7, upd_ne p2, mvR_kept p0 p1 p2 p6 p7]
  · intro Q hQ
    have q1 : Q 1 = sarW (vget m0 n) 1 := (hQ 1 (by decide)).trans (by simp [upd])
    have q6 : Q 6 = ((BOp.move d di s si n 4).rd (vget m0)).1 := (hQ 6 (by decide)).trans (by simp [upd, BOp.rd])
    have q7 : Q 7 = ((BOp.move d di s si n 4).wr (vget m0)).1 := (hQ 7 (by decide)).trans (by simp [upd, BOp.wr])
    have := pix_h (M := m0.mem) (st := mvS m0.reg) (R := Q) hc (by rw [q7, q1]; exact hcl.1) (by rw [q6, q1]; exact hcl.2)
    rw [q1, q6, q7] at this
    exact this

end
end Mvmproof
