import A64proof.Frame
import A64proof.Proofs.GcCheck
import Mvmproof.Proofs.Lift

/-!
# Slice 6: the instructions of a frame

Decoding and effect of the instructions that work on SP, and the words of the prologue and the
epilogue as whole blocks: `PrR` (the save area is written) and `TdR` (it is read back).
-/

namespace A64proof
open Mvmproof

variable [Loc]
variable {m : A}

/-! ## Decoding -/

theorem sext7 {k : Nat} (hk : k < 64) : sext k 7 * 8 = ((8 * k : Nat) : Int) := by
  unfold sext; rw [if_pos (by omega)]; omega

theorem dec_ldpO {t t2 n k : Nat} (ht : t < 32) (ht2 : t2 < 32) (hn : n < 32) (hk : k < 64) :
    decode (eLdpO t t2 n k).toNat = some (.ldp t t2 n ((8 * k : Nat) : Int)) := by
  unfold eLdpO; dec1
  simp only [fld_def, Option.some.injEq, I.ldp.injEq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [show (0xA9400000 + k * 32768 + t2 * 1024 + n * 32 + t) / 2 ^ 15 % 2 ^ 7 = k by omega]; exact sext7 hk

theorem dec_stpO {t t2 n k : Nat} (ht : t < 32) (ht2 : t2 < 32) (hn : n < 32) (hk : k < 64) :
    decode (eStpO t t2 n k).toNat = some (.stp t t2 n ((8 * k : Nat) : Int)) := by
  unfold eStpO; dec1
  simp only [fld_def, Option.some.injEq, I.stp.injEq]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [show (0xA9000000 + k * 32768 + t2 * 1024 + n * 32 + t) / 2 ^ 15 % 2 ^ 7 = k by omega]; exact sext7 hk

theorem dec_stpPre : decode (eStpPre 29 30).toNat = some (.stpPre 29 30 31 (-112)) := by decide
theorem dec_ldpPost : decode (eLdpPost 29 30).toNat = some (.ldpPost 29 30 31 112) := by decide

theorem dec_blr {n : Nat} (hn : n < 32) : decode (eBlr n).toNat = some (.blr n) := by
  unfold eBlr; dec1
  simp only [fld_def, Option.some.injEq, I.blr.injEq]; omega

/-! ## Effect -/

/-- SP moved. -/
def A.mvsp (m : A) (w : UInt64) : A := { m with pc := m.pc + 4, sp := w }
/-- Memory changed. -/
def A.st (m : A) (g : Nat → UInt8) : A := { m with pc := m.pc + 4, mem := g }

theorem ex_addSp {n : Nat} {w : UInt64} (hn : n < 31) : exec (.addsub false false 31 n (.imm w)) m = m.mvsp (m.reg n + w) := by
  simp only [exec, Op2.val, awc_add, rs_of hn]; rfl
theorem ex_addSpSp {w : UInt64} : exec (.addsub false false 31 31 (.imm w)) m = m.mvsp (m.sp + w) := by
  simp only [exec, Op2.val, awc_add]; rfl
theorem ex_subSpSp {w : UInt64} : exec (.addsub true false 31 31 (.imm w)) m = m.mvsp (m.sp - w) := by
  simp only [exec, Op2.val, awc_sub]; rfl
theorem ex_fromSp {d : Nat} {w : UInt64} (hd : d < 31) : exec (.addsub false false d 31 (.imm w)) m = m.put d (m.sp + w) := by
  simp only [exec, Op2.val, awc_add, A.ws]; rw [if_neg (by omega)]; rfl
theorem ex_ldrSp {t off : Nat} (ht : t < 31) : exec (.ldr t 31 off) m = m.put t (read64 m.mem (m.sp + UInt64.ofNat off)) := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl
theorem ex_strSp {t off : Nat} (ht : t < 31) : exec (.str t 31 off) m = m.st (write64 m.mem (m.sp + UInt64.ofNat off) (m.reg t)) := by
  simp only [exec, rz_of ht]; rfl
theorem ex_str' {t n off : Nat} (ht : t < 31) (hn : n < 31) :
    exec (.str t n off) m = m.st (write64 m.mem (m.reg n + UInt64.ofNat off) (m.reg t)) := ex_str ht hn

theorem add_ofNat (a : UInt64) (o : Nat) : a + UInt64.ofNat o + 8 = a + UInt64.ofNat (o + 8) := by
  rw [UInt64.add_assoc, UInt64.ofNat_add]; rfl

theorem ex_stpO {t t2 n k : Nat} : exec (.stp t t2 n ((8 * k : Nat) : Int)) m =
    m.st (write64 (write64 m.mem (m.rs n + UInt64.ofNat (8 * k)) (m.rz t)) (m.rs n + UInt64.ofNat (8 * k + 8)) (m.rz t2)) := by
  simp only [exec, ofInt_nat, add_ofNat]; rfl
/-- Two registers loaded. -/
def A.put2 (m : A) (d : Nat) (w : UInt64) (d2 : Nat) (w2 : UInt64) : A :=
  { m with pc := m.pc + 4, reg := upd (upd m.reg d w) d2 w2 }

theorem ex_ldpSp {t t2 k : Nat} (ht : t < 31) (ht2 : t2 < 31) : exec (.ldp t t2 31 ((8 * k : Nat) : Int)) m =
    m.put2 t (read64 m.mem (m.sp + UInt64.ofNat (8 * k))) t2 (read64 m.mem (m.sp + UInt64.ofNat (8 * k + 8))) := by
  simp only [exec, A.wz, ofInt_nat, add_ofNat, A.rs, if_true, if_neg (show ¬ t = 31 by omega), if_neg (show ¬ t2 = 31 by omega)]; rfl
theorem ex_stpPre : exec (.stpPre 29 30 31 (-112)) m =
    { m with pc := m.pc + 4, sp := m.sp - 112, mem := write64 (write64 m.mem (m.sp - 112) (m.reg 29)) (m.sp - 112 + UInt64.ofNat 8) (m.reg 30) } := by
  have e : m.sp + UInt64.ofInt (-112) = m.sp - 112 := by
    rw [show UInt64.ofInt (-112) = -112 by decide, UInt64.sub_eq_add_neg]
  simp only [exec, A.rs, A.rz, A.ws, if_true, if_neg (show ¬ 29 = 31 by decide), if_neg (show ¬ 30 = 31 by decide), e]; rfl
theorem ex_ldpPost : exec (.ldpPost 29 30 31 112) m =
    { m.put2 29 (read64 m.mem m.sp) 30 (read64 m.mem (m.sp + UInt64.ofNat 8)) with sp := m.sp + UInt64.ofNat 112 } := by
  simp only [exec, A.rs, A.wz, A.ws, if_true, if_neg (show ¬ 29 = 31 by decide), if_neg (show ¬ 30 = 31 by decide)]; rfl

/-! ## The save area -/

/-- Words written at offsets from `b`, the last one first in the list. -/
def wAll (g : Nat → UInt8) (b : UInt64) : List (Nat × UInt64) → Nat → UInt8
  | [] => g
  | p :: ws => write64 (wAll g b ws) (b + UInt64.ofNat p.1) p.2

theorem off_nat {b : UInt64} {o : Nat} (h : b.toNat + o < 2 ^ 64) : (b + UInt64.ofNat o).toNat = b.toNat + o := by
  rw [toNat_add, UInt64.toNat_ofNat']; omega

theorem wAll_byte {g : Nat → UInt8} {b : UInt64} {x : Nat} : ∀ ws : List (Nat × UInt64),
    (∀ p ∈ ws, b.toNat + p.1 + 8 ≤ 2 ^ 64 ∧ (x < b.toNat + p.1 ∨ b.toNat + p.1 + 8 ≤ x)) → wAll g b ws x = g x
  | [], _ => rfl
  | p :: ws, h => by
    have h0 := h p (.head _)
    have e := off_nat (b := b) (o := p.1) (by omega)
    show write64 _ _ _ x = _
    rw [wr_byte _ _ (by omega) (by omega)]; exact wAll_byte ws fun q hq => h q (.tail _ hq)

theorem wAll_read {g : Nat → UInt8} {b : UInt64} : ∀ ws : List (Nat × UInt64),
    (∀ p ∈ ws, b.toNat + p.1 + 8 ≤ 2 ^ 64) → ws.Pairwise (fun p q => p.1 + 8 ≤ q.1 ∨ q.1 + 8 ≤ p.1) →
    ∀ p ∈ ws, read64 (wAll g b ws) (b + UInt64.ofNat p.1) = p.2
  | [], _, _ => fun _ h => (by cases h)
  | q :: ws, h, hp => fun p hm => by
    have hq := h q (.head _)
    have e := off_nat (b := b) (o := q.1) (by omega)
    show read64 (write64 _ _ _) _ = _
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact read64_write64 _ _ _
    · have e' := off_nat (b := b) (o := p.1) (by have := h p hm; omega)
      have := h p hm
      have := (List.pairwise_cons.mp hp).1 p hm'
      rw [rd_other _ _ (by omega) (by omega) (by omega)]
      exact wAll_read ws (fun q hq => h q (.tail _ hq)) (List.pairwise_cons.mp hp).2 p hm'

/-- The registers a function saves, with their offsets from the save area's start. -/
def saves : List (Nat × Nat) :=
  [(96, 8), (88, 5), (80, 4), (72, 7), (64, 6), (56, 27), (48, 23), (40, 22), (32, 21), (24, 20), (16, 19), (8, 30), (0, 29)]

/-- The words the prologue writes there. -/
def saveW (r : Nat → UInt64) : List (Nat × UInt64) := (104, 0) :: saves.map fun p => (p.1, r p.2)

theorem saves_le : ∀ p ∈ saves, p.1 ≤ 96 := by decide

theorem saveW_le {r : Nat → UInt64} : ∀ p ∈ saveW r, p.1 ≤ 104 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Nat.le_refl _
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := saves_le q hq; show q.1 ≤ 104; omega

theorem saveW_read {g : Nat → UInt8} {b : UInt64} {r : Nat → UInt64} (hb : b.toNat + 112 ≤ 2 ^ 64) :
    ∀ p ∈ saves, read64 (wAll g b (saveW r)) (b + UInt64.ofNat p.1) = r p.2 := fun p hp =>
  wAll_read (saveW r) (fun q hq => by have := saveW_le q hq; omega)
    (by simp [saveW, saves]) (p.1, r p.2) (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))

theorem wAll_append (g : Nat → UInt8) (b : UInt64) (ws : List (Nat × UInt64)) :
    ∀ vs, wAll (wAll g b ws) b vs = wAll g b (vs ++ ws)
  | [] => rfl
  | p :: vs => by show write64 _ _ _ = write64 _ _ _; rw [wAll_append g b ws vs]; rfl

/-- Stores at SP of the words `f` makes of the registers. -/
def StR (f : (Nat → UInt64) → List (Nat × UInt64)) (m m' : A) : Prop :=
  m'.sp = m.sp ∧ m'.reg = m.reg ∧ m'.fl = m.fl ∧ m'.mem = wAll m.mem m.sp (f m.reg)

theorem StR.seq {c d : List UInt32} {f g : (Nat → UInt64) → List (Nat × UInt64)} (h1 : Seg c (StR f)) (h2 : Seg d (StR g)) :
    Seg (c ++ d) (StR fun r => g r ++ f r) := (h1.seq h2).mono fun m m' ⟨m1, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ =>
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, by rw [b4, a4, a1, a2, wAll_append]⟩

/-- A register field's value, 31 being zero. -/
def zr (r : Nat → UInt64) (t : Nat) : UInt64 := if t = 31 then 0 else r t

theorem seg_stp {t t2 k : Nat} (ht : t < 32) (ht2 : t2 < 32) (hk : k < 64) :
    Seg [eStpO t t2 31 k] (StR fun r => [(8 * k + 8, zr r t2), (8 * k, zr r t)]) :=
  (seg_w (dec_stpO ht ht2 (by decide) hk)).mono fun m m' h => by
    rw [ex_stpO] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Loads at SP, of (offset, register) pairs, the last one first. -/
def ldAll (g : Nat → UInt8) (b : UInt64) (r : Nat → UInt64) : List (Nat × Nat) → Nat → UInt64
  | [] => r
  | p :: ps => upd (ldAll g b r ps) p.2 (read64 g (b + UInt64.ofNat p.1))

theorem ldAll_append (g : Nat → UInt8) (b : UInt64) (r : Nat → UInt64) (ps : List (Nat × Nat)) :
    ∀ qs, ldAll g b (ldAll g b r ps) qs = ldAll g b r (qs ++ ps)
  | [] => rfl
  | p :: qs => by show upd _ _ _ = upd _ _ _; rw [ldAll_append g b r ps qs]; rfl

def LdR (ps : List (Nat × Nat)) (m m' : A) : Prop :=
  m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.reg = ldAll m.mem m.sp m.reg ps

theorem LdR.seq {c d : List UInt32} {ps qs : List (Nat × Nat)} (h1 : Seg c (LdR ps)) (h2 : Seg d (LdR qs)) :
    Seg (c ++ d) (LdR (qs ++ ps)) := (h1.seq h2).mono fun m m' ⟨m1, ⟨a1, a2, a3⟩, b1, b2, b3⟩ =>
  ⟨b1.trans a1, b2.trans a2, by rw [b3, a3, a1, a2, ldAll_append]⟩

theorem seg_ldp {t t2 k : Nat} (ht : t < 31) (ht2 : t2 < 31) (hk : k < 64) :
    Seg [eLdpO t t2 31 k] (LdR [(8 * k + 8, t2), (8 * k, t)]) :=
  (seg_w (dec_ldpO (by omega) (by omega) (by decide) hk)).mono fun m m' h => by
    rw [ex_ldpSp ht ht2] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem seg_ld8 : Seg [eLdr 8 31 96] (LdR [(96, 8)]) :=
  (seg_w (dec_ldr (t := 8) (n := 31) (off := 96) (by decide) (by decide) (by decide) (by decide))).mono fun m m' h => by
    rw [ex_ldrSp (by decide)] at h; subst h; exact ⟨rfl, rfl, rfl⟩

/-- The prologue: the registers saved, the frame made. -/
def PrR (m m' : A) : Prop :=
  m'.sp = m.sp - 112 - UInt64.ofNat Loc.L ∧ m'.reg 29 = m'.sp ∧ (∀ r, r ≠ 16 → r ≠ 29 → m'.reg r = m.reg r) ∧ m'.fl = m.fl ∧
  m'.mem = write64 (write64 (wAll m.mem (m.sp - 112) (saveW m.reg)) m'.sp (m.reg 29)) (m'.sp + UInt64.ofNat 8) (m.reg 30)

theorem seg_pro1 : Seg [eMovReg 16 29, eStpPre 29 30] (fun m m' => m'.sp = m.sp - 112 ∧ m'.reg = upd m.reg 16 (m.reg 29) ∧
    m'.fl = m.fl ∧ m'.mem = wAll m.mem (m.sp - 112) [(8, m.reg 30), (0, m.reg 29)]) := by
  refine (seg_cons (dec_orrReg (d := 16) (n := 31) (m := 29) (by decide) (by decide) (by decide)) (seg_w dec_stpPre)).mono ?_
  intro m m' h
  rw [ex_mov (by decide) (by decide), ex_stpPre] at h
  subst h
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [wAll, A.put, upd]

theorem seg_pro3 : Seg [eSubImm 31 31 Loc.L, eAddImm 29 31 0, eStpO 16 30 29 0] (fun m m' =>
    m'.sp = m.sp - UInt64.ofNat Loc.L ∧ m'.reg = upd m.reg 29 m'.sp ∧ m'.fl = m.fl ∧
    m'.mem = write64 (write64 m.mem m'.sp (m.reg 16)) (m'.sp + UInt64.ofNat 8) (m.reg 30)) := by
  have hL := Loc.hi
  refine (seg_cons (dec_subImm (d := 31) (n := 31) (i := Loc.L) (by decide) (by decide) (by omega)) <|
    seg_cons (dec_addImm (d := 29) (n := 31) (i := 0) (by decide) (by decide) (by decide)) <|
    seg_w (dec_stpO (t := 16) (t2 := 30) (n := 29) (k := 0) (by decide) (by decide) (by decide) (by decide))).mono ?_
  intro m m' h
  rw [ex_subSpSp, ex_fromSp (by decide), ex_stpO] at h
  subst h
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [A.st, A.put, A.mvsp]
  · simp [A.st, A.put, A.mvsp, A.rs, A.rz, upd]

theorem seg_prologue : Seg prologueT PrR := by
  have h2 := StR.seq (StR.seq (StR.seq (StR.seq (StR.seq (seg_stp (t := 19) (t2 := 20) (k := 2) (by decide) (by decide) (by decide))
    (seg_stp (t := 21) (t2 := 22) (k := 4) (by decide) (by decide) (by decide)))
    (seg_stp (t := 23) (t2 := 27) (k := 6) (by decide) (by decide) (by decide)))
    (seg_stp (t := 6) (t2 := 7) (k := 8) (by decide) (by decide) (by decide)))
    (seg_stp (t := 4) (t2 := 5) (k := 10) (by decide) (by decide) (by decide)))
    (seg_stp (t := 8) (t2 := 31) (k := 12) (by decide) (by decide) (by decide))
  refine ((seg_pro1.seq h2).seq seg_pro3).mono ?_
  rintro m m' ⟨m2, ⟨m1, ⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, c1, c2, c3, c4⟩
  refine ⟨by rw [c1, b1, a1], by rw [c2]; simp [upd], fun r h1 h2 => by rw [c2, b2, a2]; simp [upd, h1, h2],
    by rw [c3, b3, a3], ?_⟩
  rw [c4, b4, a4, a1, b2, a2, wAll_append]
  simp only [upd, zr, saveW, saves, List.map, if_true, Nat.reduceEqDiff, if_false, List.cons_append, List.nil_append,
    Nat.reduceMul, Nat.reduceAdd]

/-- The epilogue, before its `ret`: `b` is the save area. -/
def TdR (m m' : A) : Prop :=
  let b := m.reg 29 + UInt64.ofNat Loc.L
  m'.sp = b + UInt64.ofNat 112 ∧ m'.mem = m.mem ∧ (∀ p ∈ saves, m'.reg p.2 = read64 m.mem (b + UInt64.ofNat p.1)) ∧
  (∀ r, (∀ p ∈ saves, r ≠ p.2) → m'.reg r = m.reg r)

theorem seg_teardown : Seg teardownT TdR := by
  have hL := Loc.hi
  have h1 : Seg [eAddImm 31 29 Loc.L] (fun m m' => m' = m.mvsp (m.reg 29 + UInt64.ofNat Loc.L)) :=
    (seg_w (dec_addImm (d := 31) (n := 29) (i := Loc.L) (by decide) (by decide) (by omega))).mono fun m m' h => by
      rw [ex_addSp (by decide)] at h; exact h
  have h2 := LdR.seq (LdR.seq (LdR.seq (LdR.seq (LdR.seq (seg_ldp (t := 6) (t2 := 7) (k := 8) (by decide) (by decide) (by decide))
    (seg_ldp (t := 4) (t2 := 5) (k := 10) (by decide) (by decide) (by decide))) seg_ld8)
    (seg_ldp (t := 23) (t2 := 27) (k := 6) (by decide) (by decide) (by decide)))
    (seg_ldp (t := 21) (t2 := 22) (k := 4) (by decide) (by decide) (by decide)))
    (seg_ldp (t := 19) (t2 := 20) (k := 2) (by decide) (by decide) (by decide))
  refine ((h1.seq h2).seq (seg_w dec_ldpPost)).mono ?_
  rintro m m' ⟨m2, ⟨m1, rfl, b1, b2, b3⟩, h⟩
  rw [ex_ldpPost] at h
  have e1 : m'.reg = ldAll m.mem (m.reg 29 + UInt64.ofNat Loc.L) m.reg
      [(8, 30), (0, 29), (24, 20), (16, 19), (40, 22), (32, 21), (56, 27), (48, 23), (96, 8), (88, 5), (80, 4), (72, 7), (64, 6)] := by
    subst h
    show upd (upd m2.reg _ _) _ _ = _
    rw [b3, b2, b1]
    show upd (upd _ _ (read64 _ (m.reg 29 + UInt64.ofNat Loc.L))) _ _ = upd (upd _ _ (read64 _ (m.reg 29 + UInt64.ofNat Loc.L + 0))) _ _
    rw [UInt64.add_zero]; rfl
  refine ⟨by subst h; show m2.sp + _ = _; rw [b1]; rfl, by subst h; exact b2, fun p hp => ?_, fun r hr => ?_⟩
  · rw [e1]
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ldAll, upd, Nat.reduceEqDiff, if_true, if_false]
  · rw [e1]
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
    simp only [ldAll, upd, hr, if_false]

end A64proof
