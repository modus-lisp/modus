import A64proof.Proofs.Barrier

/-!
# The shared-store guard

`guard_run`: the routine from its first word to its `ret` when `Pass` holds, and to the word 0 when it does not.  `guardT_pass`,
`guardT_stuck`: the same for a site, the gate first.
-/

namespace A64proof
open Mvmproof

variable [Loc]
variable {code : List UInt32} {base i j : Nat} {m : A} {Q Q' : A → Prop}

/-! ## The routine -/

/-- Scratch registers and flags. -/
def Scr (m m' : A) : Prop := (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.tp = m.tp

theorem Scr.trans {a b d : A} (h1 : Scr a b) (h2 : Scr b d) : Scr a d :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem ex_mrs {d : Nat} (hd : d < 31) : exec (.mrsTp d) m = m.put d m.tp := by
  simp only [exec, A.wz]; rw [if_neg (by omega)]; rfl

/-- `movz`, `movk`: the window's address without the thread. -/
theorem movk_win : UInt64.ofNat ((UInt64.ofNat (0x5040 * 2 ^ (16 * 0))).toNat - (UInt64.ofNat (0x5040 * 2 ^ (16 * 0))).toNat / 2 ^ (16 * 1) % 65536 * 2 ^ (16 * 1) + 0x1000 * 2 ^ (16 * 1)) = 0x10005040 := by decide

theorem seg_g1 : Seg [0xAA1E03E9, 0x9136E24C, 0xB940018C] (fun m m' => m.reg 18 = 0x10000000 →
    Scr m m' ∧ m'.reg 9 = m.reg 30 ∧ m'.reg 10 = m.reg 10 ∧ m'.reg 11 = m.reg 11 ∧ m'.reg 12 = readZ m.mem thr 4) := by
  refine ((seg_cons (i := .logic .orr 9 31 (.reg 30)) (by decide) seg_gateW).tp).mono fun m m' ⟨h, ht⟩ h18 => ?_
  rw [ex_mov (by decide) (by decide)] at h
  obtain ⟨a1, a2, a3, _, a5⟩ := h (by simpa [A.put, upd] using h18)
  refine ⟨⟨fun r hr => ?_, a2, a3, ht⟩, ?_, ?_, ?_, a5⟩
  · rw [a1 r (by omega)]; simp [A.put, upd, show r ≠ 9 by omega]
  all_goals rw [a1 _ (by decide)]; simp [A.put, upd]

theorem seg_g2 : Seg [0xD28000AC, 0x8A0C014C, 0xF100059F] (fun m m' => Scr m m' ∧ m'.reg 9 = m.reg 9 ∧ m'.reg 10 = m.reg 10 ∧ m'.reg 11 = m.reg 11 ∧
    m'.fl = subF (m.reg 10 &&& 5) 1) := by
  refine ((seg_cons (i := .movz 12 5 0) (by decide) <| seg_cons (i := .logic .and 12 10 (.reg 12)) (by decide) <|
    seg_w (i := .addsub true true 31 12 (.imm 1)) (by decide)).tp).mono fun m m' ⟨h, ht⟩ => ?_
  rw [ex_movz (by decide), ex_andR (by decide), ex_cmpI (by decide)] at h
  subst h
  refine ⟨⟨fun r hr => ?_, rfl, rfl, ht⟩, ?_, ?_, ?_, ?_⟩
  · simp [A.put, A.next, A.setNZCV, upd, show r ≠ 12 by omega]
  · simp [A.put, A.next, A.setNZCV, upd]
  · simp [A.put, A.next, A.setNZCV, upd]
  · simp [A.put, A.next, A.setNZCV, upd]
  · simp [A.put, A.next, A.setNZCV, upd, A.fl, A.rz]

theorem seg_g3 : Seg [0xD53BD04C] (fun m m' => Scr m m' ∧ m'.reg 9 = m.reg 9 ∧ m'.reg 10 = m.reg 10 ∧ m'.reg 11 = m.reg 11 ∧ m'.reg 12 = m.tp) := by
  refine (seg_w (i := .mrsTp 12) (by decide)).mono fun m m' h => ?_
  rw [ex_mrs (by decide)] at h; subst h
  exact ⟨⟨fun r hr => by simp [A.put, upd, show r ≠ 12 by omega], rfl, rfl, rfl⟩, by simp [A.put, upd], by simp [A.put, upd], by simp [A.put, upd], by simp [A.put, upd]⟩

/-- x12 := the window's address. -/
theorem seg_gw : Seg [0xD53BD04D, 0xD28A080C, 0xF2A2000C, 0x8B0D018C] (fun m m' => Scr m m' ∧ m'.reg 9 = m.reg 9 ∧ m'.reg 10 = m.reg 10 ∧ m'.reg 11 = m.reg 11 ∧
    m'.reg 12 = gwin m.tp) := by
  refine (seg_cons (i := .mrsTp 13) (by decide) <| seg_cons (i := .movz 12 0x5040 0) (by decide) <| seg_cons (i := .movk 12 0x1000 1) (by decide) <|
    seg_w (i := .addsub false false 12 12 (.reg 13)) (by decide)).mono fun m m' h => ?_
  rw [ex_mrs (by decide), ex_movz (by decide), ex_movk (by decide), ex_addR (by decide)] at h
  subst h
  refine ⟨⟨fun r hr => by simp [A.put, upd, show r ≠ 12 by omega, show r ≠ 13 by omega], rfl, rfl, rfl⟩, by simp [A.put, upd], by simp [A.put, upd], by simp [A.put, upd], ?_⟩
  simp only [A.put, upd, A.rz, if_true, if_neg (show ¬ (12 : Nat) = 31 by decide), if_neg (show ¬ (13 : Nat) = 31 by decide), if_neg (show ¬ (13 : Nat) = 12 by decide)]
  rw [movk_win]; rfl

theorem seg_g4 : Seg [0xA940398D, 0xF940098F] (fun m m' => Scr m m' ∧ m'.reg 9 = m.reg 9 ∧ m'.reg 10 = m.reg 10 ∧ m'.reg 11 = m.reg 11 ∧
    m'.reg 13 = read64 m.mem (m.reg 12) ∧ m'.reg 14 = read64 m.mem (m.reg 12 + 8) ∧ m'.reg 15 = read64 m.mem (m.reg 12 + 16)) := by
  refine (seg_cons (i := .ldp 13 14 12 0) (by decide) <| seg_w (i := .ldr 15 12 16) (by decide)).mono fun m m' h => ?_
  rw [ex_ldr (by decide) (by decide)] at h
  have e0 : ∀ a : UInt64, a + UInt64.ofInt 0 = a := fun a => by rw [show UInt64.ofInt 0 = 0 by decide, UInt64.add_zero]
  have e1 : UInt64.ofNat 16 = 16 := by decide
  subst h
  refine ⟨⟨fun r hr => ?_, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [exec, A.put, A.wz, A.rs, upd, e0, e1, *]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- `x12 := xq - xb; cmp x12, x15`, `xq` 10 or 11 and `xb` 13 or 14. -/
theorem seg_sc {q b : Nat} {w : UInt32} (hw : decode w.toNat = some (.addsub true false 12 q (.reg b))) (hq : q < 31) (hb : b < 31) :
    Seg [w, 0xEB0F019F] (fun m m' => (∀ r, r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.tp = m.tp ∧ m'.fl = subF (m.reg q - m.reg b) (m.reg 15)) := by
  refine (seg_cons hw <| seg_w (i := .addsub true true 31 12 (.reg 15)) (by decide)).mono fun m m' h => ?_
  rw [ex_subR (by decide), ex_cmpR, rz_of hq, rz_of hb] at h
  subst h
  exact ⟨fun r hr => by simp [A.put, A.next, A.setNZCV, upd, hr], rfl, rfl, rfl, by simp [A.put, A.next, A.setNZCV, upd, A.fl, A.rz]⟩

theorem seg_un {q : Nat} {w1 w2 : UInt32} (h1 : decode w1.toNat = some (.lsr q q 4)) (h2 : decode w2.toNat = some (.lsl q q 4)) (hq : q < 31) :
    Seg [w1, w2] (fun m m' => m' = { m with pc := m'.pc, reg := upd m.reg q (unt (m.reg q)) }) := by
  refine (seg_cons h1 <| seg_w h2).mono fun m m' h => ?_
  rw [ex_lsr hq, ex_lsl hq, rz_of hq, rz_of hq] at h
  subst h
  simp only [A.put, A.mk.injEq, true_and, and_true]
  funext r; unfold upd unt
  by_cases hr : r = q <;> simp [hr]

theorem seg_sc13 : Seg [0xCB0D014C, 0xEB0F019F] (fun m m' => (∀ r, r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.tp = m.tp ∧ m'.fl = subF (m.reg 10 - m.reg 13) (m.reg 15)) := seg_sc (q := 10) (b := 13) (w := 0xCB0D014C) (by decide) (by decide) (by decide)
theorem seg_sc14 : Seg [0xCB0E014C, 0xEB0F019F] (fun m m' => (∀ r, r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.tp = m.tp ∧ m'.fl = subF (m.reg 10 - m.reg 14) (m.reg 15)) := seg_sc (q := 10) (b := 14) (w := 0xCB0E014C) (by decide) (by decide) (by decide)
theorem seg_tc13 : Seg [0xCB0D016C, 0xEB0F019F] (fun m m' => (∀ r, r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.tp = m.tp ∧ m'.fl = subF (m.reg 11 - m.reg 13) (m.reg 15)) := seg_sc (q := 11) (b := 13) (w := 0xCB0D016C) (by decide) (by decide) (by decide)
theorem seg_tc14 : Seg [0xCB0E016C, 0xEB0F019F] (fun m m' => (∀ r, r ≠ 12 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.tp = m.tp ∧ m'.fl = subF (m.reg 11 - m.reg 14) (m.reg 15)) := seg_sc (q := 11) (b := 14) (w := 0xCB0E016C) (by decide) (by decide) (by decide)
theorem seg_u10 : Seg [0xD344FD4A, 0xD37CED4A] (fun m m' => m' = { m with pc := m'.pc, reg := upd m.reg 10 (unt (m.reg 10)) }) := seg_un (q := 10) (w1 := 0xD344FD4A) (w2 := 0xD37CED4A) (by decide) (by decide) (by decide)
theorem seg_u11 : Seg [0xD344FD6B, 0xD37CED6B] (fun m m' => m' = { m with pc := m'.pc, reg := upd m.reg 11 (unt (m.reg 11)) }) := seg_un (q := 11) (w1 := 0xD344FD6B) (w2 := 0xD37CED6B) (by decide) (by decide) (by decide)

/-- The refusal's stores. -/
theorem seg_gs : Seg [0xF9001189, 0xD280002D, 0xF9000D8D] (fun m m' => (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.tp = m.tp ∧
    m'.mem = write64 (write64 m.mem (m.reg 12 + 32) (m.reg 9)) (m.reg 12 + 24) 1) := by
  refine (seg_cons (i := .str 9 12 32) (by decide) <| seg_cons (i := .movz 13 1 0) (by decide) <| seg_w (i := .str 13 12 24) (by decide)).mono fun m m' h => ?_
  rw [ex_str (by decide) (by decide), ex_movz (by decide), ex_str (by decide) (by decide)] at h
  subst h
  refine ⟨fun r hr => by simp [A.put, A.next, upd, show r ≠ 13 by omega], rfl, rfl, ?_⟩
  simp only [A.put, A.next, upd, if_true, if_neg (show ¬ (12 : Nat) = 13 by decide)]
  rfl

theorem g_at {s k n : Nat} (hc : guardSub <+: code.drop s) (l : List UInt32) (hk : s + n = k) (h : l <+: guardSub.drop n := by decide) : l <+: code.drop k := by
  subst hk; exact prefix_drop h hc

theorem reach_seg {t : List UInt32} {R : A → A → Prop} {i k : Nat} {m : A} (h : Seg t R) (hk : i + t.length = k) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * k < 2 ^ 64) (hc : t <+: code.drop i) : Reach code base k m (R m) := by
  subst hk; exact h.reach hp hb hc

/-- A branch over a condition on the flags, or on x12: nothing changes. -/
theorem scr_pc {m m' : A} (h : m' = { m with pc := m'.pc }) : Scr m m' ∧ (∀ r, m'.reg r = m.reg r) ∧ m'.fl = m.fl := by
  rw [h]; exact ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl⟩

theorem lt_cond {m : A} {x y : UInt64} (h : m.fl = subF x y) : m.cond 3 = decide (x.toNat < y.toNat) := by
  rw [cond_3 h, ← decide_not]; apply decide_eq_decide.mpr; omega

/-- From word 24, the value being this thread's own: is the object? -/
theorem guard_mid {s : Nat} {m12 : A} (hc : guardSub <+: code.drop s) (hb : base + 4 * (s + 41) < 2 ^ 64) (hp12 : m12.pc.toNat = base + 4 * (s + 24)) (S12 : Scr m m12)
    (v9 : m12.reg 9 = m.reg 30) (v11 : m12.reg 11 = m.reg 11) (g13 : m12.reg 13 = read64 m.mem (gwin m.tp)) (g14 : m12.reg 14 = read64 m.mem (gwin m.tp + 8))
    (g15 : m12.reg 15 = read64 m.mem (gwin m.tp + 16)) (c1 : ¬ readZ m.mem thr 4 = 0) (c2 : m.reg 10 &&& 5 = 1) (c3 : ¬ m.tp = 0) (hV : Mine m.mem m.tp (m.reg 10)) :
    Reach code base (if Pass m.mem m.tp (m.reg 10) (m.reg 11) then s + 40 else s + 39) m12 (fun m' => (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.tp = m.tp ∧
        m'.mem = if Pass m.mem m.tp (m.reg 10) (m.reg 11) then m.mem else refMem m.mem m.tp (m.reg 30)) := by
  have out : ∀ {m' : A} {k : Nat}, Pass m.mem m.tp (m.reg 10) (m.reg 11) → Scr m m' → k = s + 40 → m'.pc.toNat = base + 4 * k →
      Reach code base (if Pass m.mem m.tp (m.reg 10) (m.reg 11) then s + 40 else s + 39) m' (fun m' => (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.tp = m.tp ∧
        m'.mem = if Pass m.mem m.tp (m.reg 10) (m.reg 11) then m.mem else refMem m.mem m.tp (m.reg 30)) := fun h hs hk hp' => by
    simp only [if_pos h]; subst hk; exact .here hp' ⟨hs.1, hs.2.1, hs.2.2.2, hs.2.2.1⟩
  refine (reach_seg (i := s + 24) (k := s + 26) seg_u11 rfl hp12 (by omega) (g_at (n := 24) hc _ rfl)).trans fun m13 hp13 e13 => ?_
  have q13 : ∀ r, r ≠ 11 → m13.reg r = m12.reg r := fun r h1 => by rw [e13]; simp [upd, h1]
  have u11 : m13.reg 11 = unt (m.reg 11) := by rw [e13]; simp [upd, v11]
  have S13 : Scr m m13 := S12.trans ⟨fun r hr => by rw [e13]; simp [upd, show r ≠ 11 by omega], by rw [e13], by rw [e13], by rw [e13]⟩
  refine (reach_seg (i := s + 26) (k := s + 28) seg_tc13 rfl hp13 (by omega) (g_at (n := 26) hc _ rfl)).trans fun m14 hp14 ⟨l1, l2, l3, l4, lf⟩ => ?_
  have S14 : Scr m m14 := S13.trans ⟨fun r hr => l1 r (by omega), l2, l3, l4⟩
  rw [u11, q13 13 (by decide), q13 15 (by decide), g13, g15] at lf
  by_cases c5 : (unt (m.reg 11) - read64 m.mem (gwin m.tp)).toNat < (read64 m.mem (gwin m.tp + 16)).toNat
  · refine (reach_bcond (j := s + 40) (cc := 3) (off := 12) (w := 0x54000183) (c := []) (by decide) hp14 (g_at (n := 28) hc _ rfl) (by rw [lt_cond lf, decide_eq_true c5]; simp <;> omega) (by omega)).trans fun m15 hp15 e => ?_
    exact out (.inr (.inr (.inr (.inr (.inl c5))))) (S14.trans (scr_pc e).1) rfl hp15
  refine (reach_bcond (j := s + 29) (cc := 3) (off := 12) (w := 0x54000183) (c := []) (by decide) hp14 (g_at (n := 28) hc _ rfl) (by rw [lt_cond lf, decide_eq_false c5]; simp <;> omega) (by omega)).trans fun m15 hp15 e15 => ?_
  obtain ⟨s15, r15, _⟩ := scr_pc e15
  refine (reach_seg (i := s + 29) (k := s + 31) seg_tc14 rfl hp15 (by omega) (g_at (n := 29) hc _ rfl)).trans fun m16 hp16 ⟨n1, n2, n3, n4, nf⟩ => ?_
  have S16 : Scr m m16 := (S14.trans s15).trans ⟨fun r hr => n1 r (by omega), n2, n3, n4⟩
  rw [r15, r15, r15, l1 11 (by decide), l1 14 (by decide), l1 15 (by decide), u11, q13 14 (by decide), q13 15 (by decide), g14, g15] at nf
  by_cases c6 : (unt (m.reg 11) - read64 m.mem (gwin m.tp + 8)).toNat < (read64 m.mem (gwin m.tp + 16)).toNat
  · refine (reach_bcond (j := s + 40) (cc := 3) (off := 9) (w := 0x54000123) (c := []) (by decide) hp16 (g_at (n := 31) hc _ rfl) (by rw [lt_cond nf, decide_eq_true c6]; simp <;> omega) (by omega)).trans fun m17 hp17 e => ?_
    exact out (.inr (.inr (.inr (.inr (.inr c6))))) (S16.trans (scr_pc e).1) rfl hp17
  refine (reach_bcond (j := s + 32) (cc := 3) (off := 9) (w := 0x54000123) (c := []) (by decide) hp16 (g_at (n := 31) hc _ rfl) (by rw [lt_cond nf, decide_eq_false c6]; simp <;> omega) (by omega)).trans fun m17 hp17 e17 => ?_
  obtain ⟨s17, r17, _⟩ := scr_pc e17
  have S17 := S16.trans s17
  refine (reach_seg (i := s + 32) (k := s + 36) seg_gw rfl hp17 (by omega) (g_at (n := 32) hc _ rfl)).trans fun m18 hp18 ⟨s18, x9, _, _, x12⟩ => ?_
  have S18 := S17.trans s18
  have w9 : m18.reg 9 = m.reg 30 := by
    rw [x9, r17, n1 9 (by decide), r15, l1 9 (by decide), q13 9 (by decide), v9]
  have nP : ¬ Pass m.mem m.tp (m.reg 10) (m.reg 11) := by
    rintro (h | h | h | h | h | h)
    · exact c1 h
    · exact h c2
    · exact c3 h
    · exact h hV
    · exact c5 h
    · exact c6 h
  simp only [if_neg nP]
  refine (reach_seg (i := s + 36) (k := s + 39) seg_gs rfl hp18 (by omega) (g_at (n := 36) hc _ rfl)).mono fun m19 ⟨y1, y2, y3, y4⟩ => ?_
  refine ⟨fun r hr => (y1 r hr).trans (S18.1 r hr), y2.trans S18.2.1, y3.trans S18.2.2.2, ?_⟩
  rw [y4, w9, x12, S17.2.2.2, S18.2.2.1]; rfl

set_option maxHeartbeats 800000 in
/-- **The routine**, from its first word, x10 the value and x11 the object: to its `ret` with scratch registers changed, or to the word 0
with the site (x30) and the mark written. -/
theorem guard_run {s : Nat} (hc : guardSub <+: code.drop s) (hb : base + 4 * (s + 41) < 2 ^ 64) (hp : m.pc.toNat = base + 4 * s) (h18 : m.reg 18 = 0x10000000) :
    (Pass m.mem m.tp (m.reg 10) (m.reg 11) → Reach code base (s + 40) m (Scr m)) ∧
    (¬ Pass m.mem m.tp (m.reg 10) (m.reg 11) → Reach code base (s + 39) m (fun m' => (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.tp = m.tp ∧
      m'.mem = refMem m.mem m.tp (m.reg 30))) := by
  -- both at once: the place and what holds there are a function of `Pass`
  suffices H : Reach code base (if Pass m.mem m.tp (m.reg 10) (m.reg 11) then s + 40 else s + 39) m (fun m' => (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.tp = m.tp ∧
      m'.mem = if Pass m.mem m.tp (m.reg 10) (m.reg 11) then m.mem else refMem m.mem m.tp (m.reg 30)) by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [if_pos h] at H; exact H.mono fun _ ⟨a, b, c, d⟩ => ⟨a, b, d, c⟩
    · simp only [if_neg h] at H; exact H
  have out : ∀ {m' : A} {k : Nat}, Pass m.mem m.tp (m.reg 10) (m.reg 11) → Scr m m' → k = s + 40 → m'.pc.toNat = base + 4 * k →
      Reach code base (if Pass m.mem m.tp (m.reg 10) (m.reg 11) then s + 40 else s + 39) m' (fun m' => (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.tp = m.tp ∧
        m'.mem = if Pass m.mem m.tp (m.reg 10) (m.reg 11) then m.mem else refMem m.mem m.tp (m.reg 30)) := fun h hs hk hp' => by
    simp only [if_pos h]; subst hk; exact .here hp' ⟨hs.1, hs.2.1, hs.2.2.2, hs.2.2.1⟩
  refine (reach_seg (i := s) (k := s + 3) seg_g1 rfl hp (by omega) (g_at (n := 0) hc _ rfl)).trans fun m1 hp1 h => ?_
  obtain ⟨S1, a9, a10, a11, a12⟩ := h h18
  by_cases c1 : readZ m.mem thr 4 = 0
  · refine (reach_cbz (j := s + 40) (t := 12) (k := 37) (w := 0xB40004AC) (c := []) (by decide) (by decide) (by decide) hp1 (g_at (n := 3) hc _ rfl) (by rw [a12, if_pos c1]) (by omega)).trans fun m2 hp2 e => ?_
    exact out (.inl c1) (S1.trans (scr_pc e).1) rfl hp2
  refine (reach_cbz (j := s + 4) (t := 12) (k := 37) (w := 0xB40004AC) (c := []) (by decide) (by decide) (by decide) hp1 (g_at (n := 3) hc _ rfl) (by rw [a12, if_neg c1]) (by omega)).trans fun m2 hp2 e2 => ?_
  obtain ⟨s2, r2, _⟩ := scr_pc e2
  refine (reach_seg (i := s + 4) (k := s + 7) seg_g2 rfl hp2 (by omega) (g_at (n := 4) hc _ rfl)).trans fun m3 hp3 ⟨s3, b9, b10, b11, bf⟩ => ?_
  have S3 := (S1.trans s2).trans s3
  rw [r2, a10] at bf
  by_cases c2 : m.reg 10 &&& 5 ≠ 1
  · refine (reach_bcond (j := s + 40) (cc := 1) (off := 33) (w := 0x54000421) (c := []) (by decide) hp3 (g_at (n := 7) hc _ rfl) (by
      rw [show m3.cond 1 = !m3.cond 0 by simp [A.cond], cond_0 bf, beq_eq_false_iff_ne.mpr c2]; simp <;> omega) (by omega)).trans fun m4 hp4 e => ?_
    exact out (.inr (.inl c2)) (S3.trans (scr_pc e).1) rfl hp4
  replace c2 := Decidable.not_not.mp c2
  refine (reach_bcond (j := s + 8) (cc := 1) (off := 33) (w := 0x54000421) (c := []) (by decide) hp3 (g_at (n := 7) hc _ rfl) (by
      rw [show m3.cond 1 = !m3.cond 0 by simp [A.cond], cond_0 bf, c2]; simp <;> omega) (by omega)).trans fun m4 hp4 e4 => ?_
  obtain ⟨s4, r4, _⟩ := scr_pc e4
  refine (reach_seg (i := s + 8) (k := s + 9) seg_g3 rfl hp4 (by omega) (g_at (n := 8) hc _ rfl)).trans fun m5 hp5 ⟨s5, d9, d10, d11, d12⟩ => ?_
  have S5 := (S3.trans s4).trans s5
  have t4 : m4.tp = m.tp := (S3.trans s4).2.2.2
  rw [t4] at d12
  by_cases c3 : m.tp = 0
  · refine (reach_cbz (j := s + 40) (t := 12) (k := 31) (w := 0xB40003EC) (c := []) (by decide) (by decide) (by decide) hp5 (g_at (n := 9) hc _ rfl) (by rw [d12, if_pos c3]) (by omega)).trans fun m6 hp6 e => ?_
    exact out (.inr (.inr (.inl c3))) (S5.trans (scr_pc e).1) rfl hp6
  refine (reach_cbz (j := s + 10) (t := 12) (k := 31) (w := 0xB40003EC) (c := []) (by decide) (by decide) (by decide) hp5 (g_at (n := 9) hc _ rfl) (by rw [d12, if_neg c3]) (by omega)).trans fun m6 hp6 e6 => ?_
  obtain ⟨s6, r6, _⟩ := scr_pc e6
  refine (reach_seg (i := s + 10) (k := s + 14) seg_gw rfl hp6 (by omega) (g_at (n := 10) hc _ rfl)).trans fun m7 hp7 ⟨s7, f9, f10, f11, f12⟩ => ?_
  refine (reach_seg (i := s + 14) (k := s + 16) seg_g4 rfl hp7 (by omega) (g_at (n := 14) hc _ rfl)).trans fun m8 hp8 ⟨s8, g9, g10, g11, g13, g14, g15⟩ => ?_
  have S7 := (S5.trans s6).trans s7
  have S8 := S7.trans s8
  rw [f12, (S5.trans s6).2.2.2, S7.2.2.1] at g13 g14 g15
  have v9 : m8.reg 9 = m.reg 30 := by rw [g9, f9, r6, d9, r4, b9, r2, a9]
  have v10 : m8.reg 10 = m.reg 10 := by rw [g10, f10, r6, d10, r4, b10, r2, a10]
  have v11 : m8.reg 11 = m.reg 11 := by rw [g11, f11, r6, d11, r4, b11, r2, a11]
  refine (reach_seg (i := s + 16) (k := s + 18) seg_u10 rfl hp8 (by omega) (g_at (n := 16) hc _ rfl)).trans fun m9 hp9 e9 => ?_
  have q9 : ∀ r, r ≠ 10 → m9.reg r = m8.reg r := fun r hr => by rw [e9]; simp [upd, hr]
  have u10 : m9.reg 10 = unt (m.reg 10) := by rw [e9]; simp [upd, v10]
  have S9 : Scr m m9 := S8.trans ⟨fun r hr => q9 r (by omega), by rw [e9], by rw [e9], by rw [e9]⟩
  refine (reach_seg (i := s + 18) (k := s + 20) seg_sc13 rfl hp9 (by omega) (g_at (n := 18) hc _ rfl)).trans fun m10 hp10 ⟨k1, k2, k3, k4, kf⟩ => ?_
  have S10 : Scr m m10 := S9.trans ⟨fun r hr => k1 r (by omega), k2, k3, k4⟩
  rw [u10, q9 13 (by decide), q9 15 (by decide), g13, g15] at kf
  have mid := fun (m12 : A) (hp12 : m12.pc.toNat = base + 4 * (s + 24)) (S12 : Scr m m12) (q12 : ∀ r, r ≠ 12 → m12.reg r = m9.reg r) (hV : Mine m.mem m.tp (m.reg 10)) =>
    guard_mid hc hb hp12 S12 (by rw [q12 9 (by decide), q9 9 (by decide), v9]) (by rw [q12 11 (by decide), q9 11 (by decide), v11]) (by rw [q12 13 (by decide), q9 13 (by decide), g13])
      (by rw [q12 14 (by decide), q9 14 (by decide), g14]) (by rw [q12 15 (by decide), q9 15 (by decide), g15]) c1 c2 c3 hV
  by_cases c4 : (unt (m.reg 10) - read64 m.mem (gwin m.tp)).toNat < (read64 m.mem (gwin m.tp + 16)).toNat
  · refine (reach_bcond (j := s + 24) (cc := 3) (off := 4) (w := 0x54000083) (c := []) (by decide) hp10 (g_at (n := 20) hc _ rfl) (by rw [lt_cond kf, decide_eq_true c4]; simp <;> omega) (by omega)).trans fun m11 hp11 e => ?_
    obtain ⟨s11, r11, _⟩ := scr_pc e
    exact mid m11 hp11 (S10.trans s11) (fun r hr => by rw [r11, k1 r hr]) (.inl c4)
  refine (reach_bcond (j := s + 21) (cc := 3) (off := 4) (w := 0x54000083) (c := []) (by decide) hp10 (g_at (n := 20) hc _ rfl) (by rw [lt_cond kf, decide_eq_false c4]; simp <;> omega) (by omega)).trans fun m11 hp11 e11 => ?_
  obtain ⟨s11, r11, _⟩ := scr_pc e11
  refine (reach_seg (i := s + 21) (k := s + 23) seg_sc14 rfl hp11 (by omega) (g_at (n := 21) hc _ rfl)).trans fun m12 hp12 ⟨n1, n2, n3, n4, nf⟩ => ?_
  have S12 : Scr m m12 := (S10.trans s11).trans ⟨fun r hr => n1 r (by omega), n2, n3, n4⟩
  rw [r11, r11, r11, k1 10 (by decide), k1 14 (by decide), k1 15 (by decide), u10, q9 14 (by decide), q9 15 (by decide), g14, g15] at nf
  have c2' : m12.cond 2 = !m12.cond 3 := by simp [A.cond]
  by_cases c5 : (unt (m.reg 10) - read64 m.mem (gwin m.tp + 8)).toNat < (read64 m.mem (gwin m.tp + 16)).toNat
  · refine (reach_bcond (j := s + 24) (cc := 2) (off := 17) (w := 0x54000222) (c := []) (by decide) hp12 (g_at (n := 23) hc _ rfl) (by rw [c2', lt_cond nf, decide_eq_true c5]; simp <;> omega) (by omega)).trans fun m13 hp13 e => ?_
    obtain ⟨s13, r13, _⟩ := scr_pc e
    exact mid m13 hp13 (S12.trans s13) (fun r hr => by rw [r13, n1 r hr, r11, k1 r hr]) (.inr c5)
  · refine (reach_bcond (j := s + 40) (cc := 2) (off := 17) (w := 0x54000222) (c := []) (by decide) hp12 (g_at (n := 23) hc _ rfl) (by rw [c2', lt_cond nf, decide_eq_false c5]; simp <;> omega) (by omega)).trans fun m13 hp13 e => ?_
    exact out (.inr (.inr (.inr (.inl fun h => h.elim c4 c5)))) (S12.trans (scr_pc e).1) rfl hp13

theorem reach_pc {code : List UInt32} {base j : Nat} {m : A} {Q : A → Prop} (h : Reach code base j m Q) : Reach code base j m (fun m' => Q m' ∧ m'.pc.toNat = base + 4 * j) := by
  obtain ⟨n, m', h1, h2, h3⟩ := h; exact ⟨n, m', h1, h2, h3, h2⟩

/-! ## At a site -/

/-- After a site: scratch registers, x30, and when the routine was called the flags. -/
def PassR (m m' : A) : Prop := (∀ r, ¬ (9 ≤ r ∧ r ≤ 15) → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ m'.tp = m.tp ∧
  (readZ m.mem thr 4 = 0 → m'.fl = m.fl)

/-- At the word 0 of a refusal, `j` being the word behind the call. -/
def StuckR (code : List UInt32) (base j : Nat) (m m' : A) : Prop := fetch code base m'.pc.toNat = some 0 ∧
  (∀ r, ¬ (9 ≤ r ∧ r ≤ 17) → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.mem = refMem m.mem m.tp (UInt64.ofNat (base + 4 * j))

theorem guardT_run {pv pt : Nat} {g : Int} (hv : pv < 31) (ht : pt < 31) (h10 : pt ≠ 10) (hp : m.pc.toNat = base + 4 * i) (hb : base + 4 * (i + 6) < 2 ^ 64)
    (hc : guardT pv pt g <+: code.drop i) (h18 : m.reg 18 = 0x10000000) (hl : CallTo code base (i + 5) g guardSub) :
    (Pass m.mem m.tp (m.reg pv) (m.reg pt) → Reach code base (i + 6) m (PassR m)) ∧
    (¬ Pass m.mem m.tp (m.reg pv) (m.reg pt) → ∃ k, Reach code base k m (StuckR code base (i + 6) m)) := by
  -- the operands, and the gate
  have G : Reach code base (i + 4) m (fun m' => (∀ r, r ≠ 10 → r ≠ 11 → r ≠ 12 → m'.reg r = m.reg r) ∧ m'.reg 10 = m.reg pv ∧ m'.reg 11 = m.reg pt ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧
      m'.fl = m.fl ∧ m'.reg 12 = readZ m.mem thr 4 ∧ m'.tp = m.tp) := by
    refine (reach_mov (by decide) hv rfl hp (by omega) hc).trans fun m1 hp1 e1 => ?_
    have c1 := prefix_right (t := [eMovReg 10 pv]) hc
    refine (reach_mov (by decide) ht rfl hp1 (by omega) c1).trans fun m2 hp2 e2 => ?_
    have c2 : (([eAddImm 12 18 0xDB8, eLdrw0 12 12]) ++ [eCbzTo 12 2, eBl g]) <+: code.drop (i + 1 + 1) := prefix_right (t := [eMovReg 11 pt]) c1
    have r2 : ∀ q, q ≠ 10 → q ≠ 11 → m2.reg q = m.reg q := fun q h1 h2 => by rw [e2, e1]; simp [A.put, upd, h1, h2]
    refine (reach_seg (i := i + 1 + 1) (k := i + 4) seg_gateW.tp rfl hp2 (by omega) ((List.prefix_append _ _).trans c2)).mono fun m3 ⟨h, t⟩ => ?_
    obtain ⟨b1, b2, b3, b4, b5⟩ := h (by rw [r2 18 (by decide) (by decide), h18])
    refine ⟨fun r h1 h2 h3 => by rw [b1 r h3, r2 r h1 h2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b1 10 (by decide), e2, e1]; simp [A.put, upd]
    · rw [b1 11 (by decide), e2, e1]; simp [A.put, upd, h10]
    · rw [b2, e2, e1]; rfl
    · rw [b3, e2, e1]; rfl
    · rw [b4, e2, e1]; rfl
    · rw [b5, e2, e1]; rfl
    · rw [t, e2, e1]; rfl
  have c4 : [eCbzTo 12 2, eBl g] <+: code.drop (i + 4) := prefix_right (t := [eMovReg 10 pv, eMovReg 11 pt, eAddImm 12 18 0xDB8, eLdrw0 12 12]) hc
  by_cases h1 : readZ m.mem thr 4 = 0
  · refine ⟨fun _ => G.trans fun m3 hp3 ⟨a1, _, _, a4, a5, a6, a7, a8⟩ => ?_, fun h => absurd (.inl h1) h⟩
    refine (reach_cbz (j := i + 6) (by decide) (by decide) rfl hp3 c4 (by rw [a7, if_pos h1]) hb).mono fun m4 e => ?_
    obtain ⟨⟨s1, s2, s3, s4⟩, s5, s6⟩ := scr_pc e
    exact ⟨fun r h _ => by rw [s5, a1 r (by omega) (by omega) (by omega)], s2.trans a4, s3.trans a5, s4.trans a8, fun _ => s6.trans a6⟩
  -- with threads: into the routine
  obtain ⟨⟨k1, k2⟩, s, hs, hS, hsb⟩ := hl
  have hsb : base + 4 * (s + 41) < 2 ^ 64 := hsb
  have C : Reach code base s m (fun m' => (∀ r, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 30 → m'.reg r = m.reg r) ∧ m'.reg 10 = m.reg pv ∧ m'.reg 11 = m.reg pt ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧
      m'.tp = m.tp ∧ (m'.reg 30).toNat = base + 4 * (i + 6)) := by
    refine G.trans fun m3 hp3 ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ?_
    refine (reach_cbz (j := i + 5) (by decide) (by decide) rfl hp3 c4 (by rw [a7, if_neg h1]) (by omega)).trans fun m4 hp4 e4 => ?_
    refine (reach_1 (j := s) (dec_bl k1 k2) hp4 (prefix_right (t := [eCbzTo 12 2]) c4) (pc_off hp4 (by omega) (by omega))).mono fun m5 e5 => ?_
    have r5 : ∀ r, r ≠ 30 → m5.reg r = m3.reg r := fun r hr => by rw [e5, e4]; simp [exec, upd, hr]
    refine ⟨fun r h1 h2 h3 h4 => by rw [r5 r h4, a1 r h1 h2 h3], by rw [r5 10 (by decide), a2], by rw [r5 11 (by decide), a3], ?_, ?_, ?_, ?_⟩
    · rw [e5, e4]; exact a4
    · rw [e5, e4]; exact a5
    · rw [e5, e4]; exact a8
    · rw [e5]; show (upd m4.reg 30 (m4.pc + 4) 30).toNat = _
      simp only [upd, if_true]; exact pc_next hp4 hb
  refine ⟨fun hP => C.trans fun m5 hp5 ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ?_, fun hP => ⟨s + 39, C.trans fun m5 hp5 ⟨a1, a2, a3, a4, a5, a6, a7⟩ => ?_⟩⟩
  · refine ((guard_run hS hsb hp5 (by rw [a1 18 (by decide) (by decide) (by decide) (by decide), h18])).1 (by rw [a2, a3, a5, a6]; exact hP)).trans fun m6 hp6 ⟨b1, b2, b3, b4⟩ => ?_
    refine (reach_ret (j := i + 6) hp6 (g_at (n := 40) hS [eRet] rfl) (by rw [b1 30 (by decide)]; exact a7)).mono fun m7 e7 => ?_
    rw [e7]
    exact ⟨fun r h h30 => (b1 r h).trans (a1 r (by omega) (by omega) (by omega) h30), b2.trans a4, b3.trans a5, b4.trans a6, fun h => absurd h h1⟩
  · refine (reach_pc ((guard_run hS hsb hp5 (by rw [a1 18 (by decide) (by decide) (by decide) (by decide), h18])).2 (by rw [a2, a3, a5, a6]; exact hP))).mono fun m6 ⟨⟨b1, b2, b3, b4⟩, hp6⟩ => ?_
    refine ⟨fetch_at hp6 (g_at (n := 39) hS [0] rfl), fun r h h30 => (b1 r (by omega)).trans (a1 r (by omega) (by omega) (by omega) h30), ?_⟩
    rw [b4, a5, a6]; congr 1; exact UInt64.toNat_inj.mp (by rw [a7, UInt64.toNat_ofNat']; omega)

/-- What the guard leaves: the operands in their registers, and of what the program has only the flags changed, when the routine was called. -/
def GuardR (r t : Nat) (m m' : A) : Prop :=
  (∀ q, ¬ (9 ≤ q ∧ q ≤ 17) → q ≠ 30 → m'.reg q = m.reg q) ∧ m'.sp = m.sp ∧ m'.mem = m.mem ∧ (readZ m.mem thr 4 = 0 → m'.fl = m.fl) ∧
  m'.reg (ensureSrc r 17).2 = vget m r ∧ m'.reg (ensureSrc t 16).2 = vget m t

theorem ens_30 (v : Nat) {sc : Nat} (h : sc = 16 ∨ sc = 17) : (ensureSrc v sc).2 ≠ 30 := by
  rcases ensure_reg v sc with e | e
  · omega
  · have := phys_cases e; omega

theorem guardV_len (r t : Nat) (g : Int) : (guardV r t g).length = ((ensureSrc r 17).1 ++ (ensureSrc t 16).1).length + 6 := by
  simp [guardV, guardT, gateT]; omega

/-- The guard at a store of Vr into the object Vt. -/
theorem guardV_run {r t : Nat} {g : Int} (hr : okReg r) (ht : okReg t) (hp : m.pc.toNat = base + 4 * i)
    (hb : base + 4 * (i + (guardV r t g).length) < 2 ^ 64) (hc : guardV r t g <+: code.drop i)
    (h18 : m.reg 18 = 0x10000000) (hl : CallTo code base (i + (guardV r t g).length - 1) g guardSub) :
    (Pass m.mem m.tp (vget m r) (vget m t) → Reach code base (i + (guardV r t g).length) m (GuardR r t m)) ∧
    (¬ Pass m.mem m.tp (vget m r) (vget m t) → ∃ k, Reach code base k m (StuckR code base (i + (guardV r t g).length) m)) := by
  have hlen := guardV_len r t g
  rw [hlen] at hb hl ⊢
  have p0 := ens_lt r (Or.inr rfl); have p1 := ens_lt t (Or.inl rfl)
  have q0 := ens_out r (Or.inr rfl); have q1 := ens_out t (Or.inl rfl)
  have z0 := ens_30 r (Or.inr rfl); have z1 := ens_30 t (Or.inl rfl)
  have hc' : ((ensureSrc r 17).1 ++ (ensureSrc t 16).1) ++ guardT (ensureSrc r 17).2 (ensureSrc t 16).2 g <+: code.drop i := hc
  have H := (((seg_two hr ht (Or.inr ⟨rfl, rfl⟩)).tp).reach hp (by omega) ((List.prefix_append _ _).trans hc'))
  have cg := prefix_right hc'
  generalize ((ensureSrc r 17).1 ++ (ensureSrc t 16).1).length = L at *
  rw [show i + (L + 6) = i + L + 6 by omega] at *
  rw [show i + L + 6 - 1 = i + L + 5 by omega] at hl
  have R : ∀ m1 : A, m1.pc.toNat = base + 4 * (i + L) → (∀ q, q ≠ 16 → q ≠ 17 → m1.reg q = m.reg q) → _ := fun m1 hp1 a3 =>
    guardT_run (m := m1) p0 p1 (by omega) hp1 hb cg (by rw [a3 18 (by decide) (by decide), h18]) hl
  refine ⟨fun hP => H.trans fun m1 hp1 ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7⟩ => ?_, fun hP => ?_⟩
  · refine ((R m1 hp1 a3).1 (by rw [a1, a2, a4, a7]; exact hP)).mono fun m2 ⟨b1, b2, b3, _, b5⟩ => ?_
    exact ⟨fun q h h30 => by rw [b1 q (by omega) h30, a3 q (by omega) (by omega)], b2.trans a5, b3.trans a4, fun h => (b5 (by rw [a4]; exact h)).trans a6,
      by rw [b1 _ q0 z0, a1], by rw [b1 _ q1 z1, a2]⟩
  · obtain ⟨n1, m1, h1, hp1, ⟨a1, a2, a3, a4, a5, a6⟩, a7⟩ := H
    obtain ⟨k, n2, m2, h2, hp2, b1, b2, b3⟩ := (R m1 hp1 a3).2 (by rw [a1, a2, a4, a7]; exact hP)
    exact ⟨k, n1 + n2, m2, by rw [run_add, h1]; exact h2, hp2, b1, fun q h h30 => by rw [b2 q h h30, a3 q (by omega) (by omega)], by rw [b3, a4, a7]⟩

end A64proof
