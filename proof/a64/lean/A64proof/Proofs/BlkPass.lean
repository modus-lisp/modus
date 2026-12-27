import A64proof.Proofs.BlkLoops
import A64proof.Proofs.Guard
import A64proof.Proofs.SpCode

/-!
# The guard before a block move, with more than one thread

`pass_run`: the loop of `passT` asks the guard of each word at the source.  It pushes four registers first, so the 32 bytes below SP change (`pushP`).
-/

namespace A64proof
open Mvmproof

variable [Loc]
variable {code : List UInt32} {base i j : Nat} {m m' : A}

/-- Memory `M` is `m`'s but for the 32 bytes below SP. -/
def Near (m : A) (M : Nat → UInt8) : Prop := ∀ x : Nat, ¬ (m.sp.toNat ≤ x + 32 ∧ x < m.sp.toNat) → M x = m.mem x

theorem Near.refl (m : A) : Near m m.mem := fun _ _ => rfl

/-- x9, x10, x11 and x17 pushed. -/
def pushP (m : A) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 m.mem (m.sp - 32) (m.reg 9)) (m.sp - 32 + UInt64.ofNat 8) (m.reg 10)) (m.sp - 32 + UInt64.ofNat 16) (m.reg 11)) (m.sp - 32 + UInt64.ofNat 24) (m.reg 17)

theorem push_at (h : 32 ≤ m.sp.toNat) {o : Nat} (ho : o ≤ 24) : (m.sp - 32 + UInt64.ofNat o).toNat + 32 = m.sp.toNat + o := by
  have := m.sp.toNat_lt
  rw [toNat_add, toNat_sub, UInt64.toNat_ofNat', show (32 : UInt64).toNat = 32 from rfl]; omega
theorem push_at0 (h : 32 ≤ m.sp.toNat) : (m.sp - 32).toNat + 32 = m.sp.toNat := by
  have := m.sp.toNat_lt
  rw [toNat_sub, show (32 : UInt64).toNat = 32 from rfl]; omega

theorem push_near (h : 32 ≤ m.sp.toNat) : Near m (pushP m) := fun x hx => by
  have := m.sp.toNat_lt
  have e0 := push_at0 h; have e8 := push_at h (o := 8) (by decide); have e16 := push_at h (o := 16) (by decide); have e24 := push_at h (o := 24) (by decide)
  unfold pushP
  rw [wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega), wr_byte _ _ (by omega) (by omega)]

theorem push_read (h : 32 ≤ m.sp.toNat) : read64 (pushP m) (m.sp - 32) = m.reg 9 ∧ read64 (pushP m) (m.sp - 32 + UInt64.ofNat 8) = m.reg 10 ∧
    read64 (pushP m) (m.sp - 32 + UInt64.ofNat 16) = m.reg 11 ∧ read64 (pushP m) (m.sp - 32 + UInt64.ofNat 24) = m.reg 17 := by
  have := m.sp.toNat_lt
  have e0 := push_at0 h; have e8 := push_at h (o := 8) (by decide); have e16 := push_at h (o := 16) (by decide); have e24 := push_at h (o := 24) (by decide)
  unfold pushP
  refine ⟨?_, ?_, ?_, read64_write64 _ _ _⟩
  · rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [rd_other _ _ (by omega) (by omega) (by omega), read64_write64]

/-! ## The words -/

theorem seg_ps : Seg [0xA9BE2BE9, 0xA90147EB, 0xAA0A03F0, 0x8B0B0151] (fun m m' => (∀ r, r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.sp = m.sp - 32 ∧ m'.mem = pushP m ∧
    m'.reg 16 = m.reg 10 ∧ m'.reg 17 = m.reg 10 + m.reg 11) := by
  refine (seg_cons (i := .stpPre 9 10 31 (-32)) (by decide) <| seg_cons (i := .stp 11 17 31 ((8 * 2 : Nat) : Int)) (by decide) <|
    seg_cons (i := .logic .orr 16 31 (.reg 10)) (by decide) <| seg_w (i := .addsub false false 17 10 (.reg 11)) (by decide)).mono fun m m' h => ?_
  have e : m.sp + UInt64.ofInt (-32) = m.sp - 32 := by rw [show UInt64.ofInt (-32) = -32 by decide, UInt64.sub_eq_add_neg]
  have h1 : exec (.stpPre 9 10 31 (-32)) m = { m with pc := m.pc + 4, sp := m.sp - 32, mem := write64 (write64 m.mem (m.sp - 32) (m.reg 9)) (m.sp - 32 + UInt64.ofNat 8) (m.reg 10) } := by
    simp only [exec, A.rs, A.rz, A.ws, if_true, if_neg (show ¬ 9 = 31 by decide), if_neg (show ¬ 10 = 31 by decide), e]; rfl
  rw [h1, ex_stpO, ex_mov (by decide) (by decide), ex_addR (by decide)] at h
  subst h
  refine ⟨fun r h1 h2 => by simp [A.put, A.st, upd, h1, h2], rfl, ?_, by simp [A.put, A.st, upd], by simp [A.put, A.st, upd, A.rz]⟩
  simp [A.put, A.st, pushP, A.rs, A.rz]

theorem seg_pc : Seg [0xEB11021F] (fun m m' => (∀ r, m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.fl = subF (m.reg 16) (m.reg 17)) := by
  refine (seg_w (i := .addsub true true 31 16 (.reg 17)) (by decide)).mono fun m m' h => ?_
  rw [ex_cmpR] at h
  subst h; exact ⟨fun _ => rfl, rfl, rfl, rfl⟩

theorem seg_pl : Seg [0xF940020D, 0xF9400FEE] (fun m m' => (∀ r, r ≠ 13 → r ≠ 14 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧
    m'.reg 13 = read64 m.mem (m.reg 16) ∧ m'.reg 14 = read64 m.mem (m.sp + UInt64.ofNat 24)) := by
  refine (seg_cons (i := .ldr 13 16 0) (by decide) <| seg_w (i := .ldr 14 31 24) (by decide)).mono fun m m' h => ?_
  rw [ex_ldrSp (by decide), ex_ldr (by decide) (by decide)] at h
  subst h
  refine ⟨fun r h1 h2 => by simp [A.put, upd, h1, h2], rfl, rfl, ?_, by simp [A.put, upd]⟩
  simp only [A.put, upd, if_true, if_neg (show ¬ (13 : Nat) = 14 by decide)]
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]

theorem seg_pn : Seg [0x91002210] (fun m m' => (∀ r, r ≠ 16 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.reg 16 = m.reg 16 + 8) := by
  refine (seg_w (i := .addsub false false 16 16 (.imm 8)) (by decide)).mono fun m m' h => ?_
  rw [ex_addI (by decide) (by decide)] at h
  subst h; exact ⟨fun r h1 => by simp [A.put, upd, h1], rfl, rfl, by simp [A.put, upd]⟩

theorem seg_pp : Seg [0xA94147EB, 0xA8C22BE9] (fun m m' => (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 17 → m'.reg r = m.reg r) ∧ m'.sp = m.sp + UInt64.ofNat 32 ∧ m'.mem = m.mem ∧
    m'.reg 9 = read64 m.mem m.sp ∧ m'.reg 10 = read64 m.mem (m.sp + UInt64.ofNat 8) ∧ m'.reg 11 = read64 m.mem (m.sp + UInt64.ofNat 16) ∧ m'.reg 17 = read64 m.mem (m.sp + UInt64.ofNat 24)) := by
  refine (seg_cons (i := .ldp 11 17 31 ((8 * 2 : Nat) : Int)) (by decide) <| seg_w (i := .ldpPost 9 10 31 32) (by decide)).mono fun m m' h => ?_
  have h1 : ∀ m : A, exec (.ldpPost 9 10 31 32) m = { m.put2 9 (read64 m.mem m.sp) 10 (read64 m.mem (m.sp + UInt64.ofNat 8)) with sp := m.sp + UInt64.ofNat 32 } := fun m => by
    simp only [exec, A.rs, A.wz, A.ws, if_true, if_neg (show ¬ 9 = 31 by decide), if_neg (show ¬ 10 = 31 by decide)]; rfl
  rw [h1, ex_ldpSp (by decide) (by decide)] at h
  subst h
  exact ⟨fun r h1 h2 h3 h4 => by simp [A.put2, upd, h1, h2, h3, h4], rfl, rfl, by simp [A.put2, upd], by simp [A.put2, upd], by simp [A.put2, upd], by simp [A.put2, upd]⟩

/-! ## The loop -/

/-- At its head, `j` words asked about. -/
def PassHd (m : A) (j : Nat) (m' : A) : Prop := (∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.sp = m.sp - 32 ∧ m'.mem = pushP m ∧ m'.tp = m.tp ∧
  m'.reg 16 = m.reg 10 + UInt64.ofNat (8 * j) ∧ m'.reg 17 = m.reg 10 + m.reg 11

/-- At the word 0 of a refusal in it. -/
def StuckP (code : List UInt32) (base j : Nat) (m m' : A) : Prop := fetch code base m'.pc.toNat = some 0 ∧
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → r ≠ 30 → m'.reg r = m.reg r) ∧ ∃ M, Near m M ∧ m'.mem = refMem M m.tp (UInt64.ofNat (base + 4 * j))

/-- Out of it. -/
def PassD (m m' : A) : Prop := (∀ r, ¬ (12 ≤ r ∧ r ≤ 16) → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ Near m m'.mem

theorem p_at {g : Int} {k n : Nat} (hc : passT g <+: code.drop i) (l : List UInt32) (hk : i + n = k) (h : l <+: (passT g).drop n) : l <+: code.drop k := by
  subst hk; exact prefix_drop h hc

theorem pass_step {g : Int} {N : Nat} (hc : passT g <+: code.drop i) (hb : base + 4 * (i + 21) < 2 ^ 64) (hl : CallTo code base (i + 16) g guardSub)
    (h18 : m.reg 18 = 0x10000000) (hs : 32 ≤ m.sp.toNat) (hN : (m.reg 11).toNat = 8 * N) (hr : (m.reg 10).toNat + 8 * N < 2 ^ 64) (hj : j < N)
    (hp : m'.pc.toNat = base + 4 * (i + 7)) (h : PassHd m j m') :
    (Pass (pushP m) m.tp (read64 (pushP m) (m.reg 10 + UInt64.ofNat (8 * j))) (m.reg 17) → Reach code base (i + 7) m' (PassHd m (j + 1))) ∧
    (¬ Pass (pushP m) m.tp (read64 (pushP m) (m.reg 10 + UInt64.ofNat (8 * j))) (m.reg 17) → ∃ k, Reach code base k m' (StuckP code base (i + 17) m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have G : Reach code base (i + 11) m' (fun m2 => (∀ r, r ≠ 13 → r ≠ 14 → m2.reg r = m'.reg r) ∧ m2.sp = m'.sp ∧ m2.mem = m'.mem ∧ m2.tp = m'.tp ∧
      m2.reg 13 = read64 (pushP m) (m.reg 10 + UInt64.ofNat (8 * j)) ∧ m2.reg 14 = m.reg 17) := by
    refine (reach_seg (i := i + 7) (k := i + 8) seg_pc.tp rfl hp (by omega) (p_at (n := 7) hc _ rfl (List.prefix_append _ _))).trans fun m1 hp1 ⟨⟨a1, a2, a3, af⟩, at'⟩ => ?_
    have lt : ¬ (m'.reg 17).toNat ≤ (m'.reg 16).toNat := by
      rw [h5, h6, toNat_add, toNat_add, UInt64.toNat_ofNat', hN]; omega
    have c2 : m1.cond 2 = false := by
      rw [show m1.cond 2 = !m1.cond 3 by simp [A.cond], lt_cond af, decide_eq_true (by omega)]; rfl
    refine (reach_bcond (j := i + 9) (cc := 2) (off := 11) (w := 0x54000162) (by decide) hp1 (p_at (n := 8) hc _ rfl (List.prefix_append [_] _)) (by rw [c2]; simp <;> omega) (by omega)).trans fun m2 hp2 e2 => ?_
    obtain ⟨⟨_, s2, s3, s4⟩, r2, _⟩ := scr_pc e2
    refine (reach_seg (i := i + 9) (k := i + 11) seg_pl.tp rfl hp2 (by omega) (p_at (n := 9) hc _ rfl (List.prefix_append [_, _] _))).mono fun m3 ⟨⟨b1, b2, b3, b4, b5⟩, bt⟩ => ?_
    refine ⟨fun r x y => by rw [b1 r x y, r2, a1], by rw [b2, s2, a2], by rw [b3, s3, a3], by rw [bt, s4, at'], ?_, ?_⟩
    · rw [b4, r2, a1, s3, a3, h3, h5]
    · rw [b5, s2, a2, s3, a3, h3, h2]; exact (push_read hs).2.2.2
  have cg : guardT 13 14 g <+: code.drop (i + 11) := p_at (n := 11) hc _ rfl (List.prefix_append (guardT 13 14 g) _)
  have R := fun (m2 : A) (hp2 : m2.pc.toNat = base + 4 * (i + 11)) (e18 : m2.reg 18 = 0x10000000) =>
    guardT_run (m := m2) (pv := 13) (pt := 14) (by decide) (by decide) (by decide) hp2 (by omega) cg e18 hl
  refine ⟨fun hP => G.trans fun m2 hp2 ⟨a1, a2, a3, a4, a5, a6⟩ => ?_, fun hP => ?_⟩
  · refine ((R m2 hp2 (by rw [a1 18 (by decide) (by decide), h1 18 (by decide) (by decide), h18])).1 (by rw [a3, a4, a5, a6, h3, h4]; exact hP)).trans fun m3 hp3 ⟨b1, b2, b3, b4, _⟩ => ?_
    refine (reach_seg (i := i + 11 + 6) (k := i + 18) seg_pn.tp rfl hp3 (by omega) (p_at (n := 17) hc _ rfl (List.prefix_append [_] _))).trans fun m4 hp4 ⟨⟨d1, d2, d3, d4⟩, d5⟩ => ?_
    refine (reach_1 (j := i + 7) (ins := .b (-11)) (by decide) hp4 (p_at (n := 18) hc _ rfl (List.prefix_append [_] _)) (pc_off hp4 (by omega) (by omega))).mono fun m5 e5 => ?_
    simp only [exec] at e5
    rw [e5]
    refine ⟨fun r x y => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show m4.reg r = _; rw [d1 r (by omega), b1 r (by omega) y, a1 r (by omega) (by omega), h1 r x y]
    · show m4.sp = _; rw [d2, b2, a2, h2]
    · show m4.mem = _; rw [d3, b3, a3, h3]
    · show m4.tp = _; rw [d5, b4, a4, h4]
    · show m4.reg 16 = _
      rw [d4, b1 16 (by decide) (by decide), a1 16 (by decide) (by decide), h5, UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp; rw [toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', show (8 : UInt64).toNat = 8 from rfl]; omega
    · show m4.reg 17 = _; rw [d1 17 (by decide), b1 17 (by decide) (by decide), a1 17 (by decide) (by decide), h6]
  · obtain ⟨n1, m2, r1, hp2, a1, a2, a3, a4, a5, a6⟩ := G
    obtain ⟨k, n2, m3, r2, hp3, b1, b2, b3⟩ := (R m2 hp2 (by rw [a1 18 (by decide) (by decide), h1 18 (by decide) (by decide), h18])).2 (by rw [a3, a4, a5, a6, h3, h4]; exact hP)
    refine ⟨k, n1 + n2, m3, by rw [run_add, r1]; exact r2, hp3, b1, fun r x y => by rw [b2 r x y, a1 r (by omega) (by omega), h1 r x y], pushP m, push_near hs, by rw [b3, a3, a4, h3, h4]⟩

theorem pass_loop {g : Int} {N : Nat} (hc : passT g <+: code.drop i) (hb : base + 4 * (i + 21) < 2 ^ 64) (hl : CallTo code base (i + 16) g guardSub)
    (h18 : m.reg 18 = 0x10000000) (hs : 32 ≤ m.sp.toNat) (hN : (m.reg 11).toNat = 8 * N) (hr : (m.reg 10).toNat + 8 * N < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * i) (ht : readZ m.mem thr 4 ≠ 0) : ∀ J, J ≤ N →
    (∀ j, j < J → Pass (pushP m) m.tp (read64 (pushP m) (m.reg 10 + UInt64.ofNat (8 * j))) (m.reg 17)) → Reach code base (i + 7) m (PassHd m J)
  | 0, _, _ => by
    refine (reach_seg (i := i) (k := i + 2) seg_gateW.tp rfl hp (by omega) ((List.prefix_append _ _).trans hc)).trans fun m1 hp1 ⟨h, at'⟩ => ?_
    obtain ⟨a1, a2, a3, -, a5⟩ := h h18
    refine (reach_cbz (j := i + 3) (by decide) (by decide) rfl hp1 (prefix_right (t := [eAddImm 12 18 0xDB8, eLdrw0 12 12]) hc) (by rw [a5, if_neg ht]) (by omega)).trans fun m2 hp2 e => ?_
    obtain ⟨⟨_, s2, s3, s4⟩, r2, _⟩ := scr_pc e
    refine (reach_seg (i := i + 3) (k := i + 7) seg_ps.tp rfl hp2 (by omega) (p_at (n := 3) hc _ rfl (List.prefix_append [_, _, _, _] _))).mono fun m3 ⟨⟨b1, b2, b3, b4, b5⟩, bt⟩ => ?_
    have q : ∀ r, r ≠ 12 → m2.reg r = m.reg r := fun r hr => by rw [r2, a1 r hr]
    refine ⟨fun r x y => by rw [b1 r (by omega) (by omega), q r (by omega)], by rw [b2, s2, a2], ?_, by rw [bt, s4, at'], ?_, by rw [b5, q 10 (by decide), q 11 (by decide)]⟩
    · rw [b3]; unfold pushP; rw [q 9 (by decide), q 10 (by decide), q 11 (by decide), q 17 (by decide), s2, a2, s3, a3]
    · rw [b4, q 10 (by decide)]; exact (UInt64.add_zero _).symm
  | J + 1, hJ, hP => (pass_loop hc hb hl h18 hs hN hr hp ht J (by omega) fun j hj => hP j (by omega)).trans fun m1 hp1 h =>
      (pass_step hc hb hl h18 hs hN hr hJ hp1 h).1 (hP J (by omega))

/-- **The loop**: out at its end when each word is let through; and when the first `J` are and the next is not, to the word 0. -/
theorem pass_run {g : Int} {N : Nat} (hc : passT g <+: code.drop i) (hb : base + 4 * (i + 21) < 2 ^ 64) (hl : CallTo code base (i + 16) g guardSub)
    (h18 : m.reg 18 = 0x10000000) (hs : 32 ≤ m.sp.toNat) (hN : (m.reg 11).toNat = 8 * N) (hr : (m.reg 10).toNat + 8 * N < 2 ^ 64)
    (hp : m.pc.toNat = base + 4 * i) (ht : readZ m.mem thr 4 ≠ 0) :
    ((∀ j, j < N → Pass (pushP m) m.tp (read64 (pushP m) (m.reg 10 + UInt64.ofNat (8 * j))) (m.reg 17)) → Reach code base (i + 21) m (PassD m)) ∧
    ∀ J, J < N → (∀ j, j < J → Pass (pushP m) m.tp (read64 (pushP m) (m.reg 10 + UInt64.ofNat (8 * j))) (m.reg 17)) →
      ¬ Pass (pushP m) m.tp (read64 (pushP m) (m.reg 10 + UInt64.ofNat (8 * J))) (m.reg 17) → ∃ k, Reach code base k m (StuckP code base (i + 17) m) := by
  refine ⟨fun hP => (pass_loop hc hb hl h18 hs hN hr hp ht N (Nat.le_refl _) hP).trans fun m1 hp1 ⟨h1, h2, h3, h4, h5, h6⟩ => ?_, fun J hJ hP hn => ?_⟩
  · refine (reach_seg (i := i + 7) (k := i + 8) seg_pc rfl hp1 (by omega) (p_at (n := 7) hc _ rfl (List.prefix_append _ _))).trans fun m2 hp2 ⟨a1, a2, a3, af⟩ => ?_
    have e : m1.reg 16 = m1.reg 17 := by
      rw [h5, h6]; congr 1; apply UInt64.toNat_inj.mp; rw [UInt64.toNat_ofNat', hN]; omega
    have c2 : m2.cond 2 = true := by
      rw [show m2.cond 2 = !m2.cond 3 by simp [A.cond], lt_cond af, decide_eq_false (by rw [e]; omega)]; rfl
    refine (reach_bcond (j := i + 19) (cc := 2) (off := 11) (w := 0x54000162) (by decide) hp2 (p_at (n := 8) hc _ rfl (List.prefix_append [_] _)) (by rw [c2]; simp <;> omega) (by omega)).trans fun m3 hp3 e3 => ?_
    obtain ⟨⟨_, s2, s3, _⟩, r3, _⟩ := scr_pc e3
    refine (reach_seg (i := i + 19) (k := i + 21) seg_pp rfl hp3 (by omega) (p_at (n := 19) hc _ rfl (List.prefix_refl _))).mono fun m4 ⟨b1, b2, b3, b4, b5, b6, b7⟩ => ?_
    obtain ⟨w1, w2, w3, w4⟩ := push_read hs
    rw [s2, s3, a2, a3, h2, h3] at b4 b5 b6 b7
    refine ⟨fun r x y => ?_, ?_, ?_⟩
    · by_cases q9 : r = 9
      · subst q9; rw [b4, w1]
      by_cases q10 : r = 10
      · subst q10; rw [b5, w2]
      by_cases q11 : r = 11
      · subst q11; rw [b6, w3]
      by_cases q17 : r = 17
      · subst q17; rw [b7, w4]
      rw [b1 r q9 q10 q11 q17, r3, a1, h1 r (by omega) y]
    · rw [b2, s2, a2, h2]; exact UInt64.sub_add_cancel _ _
    · rw [b3, s3, a3, h3]; exact push_near hs
  · obtain ⟨n1, m1, r1, hp1, h⟩ := pass_loop hc hb hl h18 hs hN hr hp ht J (by omega) hP
    obtain ⟨k, n2, m2, r2, hp2, h2⟩ := (pass_step hc hb hl h18 hs hN hr hJ hp1 h).2 hn
    exact ⟨k, n1 + n2, m2, by rw [run_add, r1]; exact r2, hp2, h2⟩

end A64proof
