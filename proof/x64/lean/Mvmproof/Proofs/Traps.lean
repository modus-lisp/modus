import Mvmproof.Proofs.Syscall
import Mvmproof.Proofs.Tls

/-!
# The small traps, run

Straight lines (`sl_run`) with a few instructions between them that a line cannot have: the
loads and compares of the runtime's words, the jumps over the paths not taken, the arena's
`lock xadd`, and `rdtscp`.
-/
namespace Mvmproof
variable [Gca]

variable {code : List UInt8} {base a b : Nat} {m : X}

/-- One instruction of known bytes. -/
theorem step1 {c rest : List UInt8} {i : Instr} {P : X → Prop} (hm : m.rip = a) (hb : base ≤ a)
    (hd : code.drop (a - base) = c ++ rest) (hf : ∀ h r, fetch h (c ++ r) = some (i, c.length))
    (hex : ∃ m', Exec (a + c.length) i m m') (h : ∀ m', Exec (a + c.length) i m m' → Reaches code base P m') :
    Reaches code base P m := Reaches.atF hm hb (by rw [hd]; exact hf _ _) hex h

/-- A word clear of the `8 * cap` bytes below `sp`. -/
def WOut (sp : UInt64) (cap : Nat) (w : UInt64) : Prop :=
  ∀ i : Nat, i < 8 → (w + i.toUInt64).toNat + 8 * cap < sp.toNat ∨ sp.toNat ≤ (w + i.toUInt64).toNat

theorem SAt.rd {sp : UInt64} {M0 : Nat → UInt8} {cap : Nat} {x : SL} (h : SAt sp M0 cap x m) {w : UInt64} (hw : WOut sp cap w) :
    read64 m.mem w = read64 M0 w := read64_agree fun i hi => h.oth _ (hw i hi)

/-- A byte that a word's store leaves alone. -/
theorem wr64_ne (M : Nat → UInt8) {w v : UInt64} {x : Nat} (h : ∀ i : Nat, i < 8 → (w + i.toUInt64).toNat ≠ x) :
    write64 M w v x = M x := by
  unfold write64
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  refine h _ h1 ?_
  have e : ((UInt64.ofNat x - w).toNat).toUInt64 = UInt64.ofNat x - w := UInt64.ofNat_toNat
  rw [e, UInt64.add_comm, UInt64.sub_add_cancel, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h2

/-- A word outside the line's stack stored, and a register. -/
theorem SAt.wr {sp : UInt64} {M0 : Nat → UInt8} {cap : Nat} {R : Nat → UInt64} {st : List UInt64} {m' : X}
    (h : SAt sp M0 cap (R, st) m) (hc : 8 * cap ≤ sp.toNat) {d : Nat} {v w q : UInt64} (hd : d ≠ 4) (hw : WOut sp cap w)
    (hr : m'.reg = upd m.reg d v) (hm : m'.mem = write64 m.mem w q) : SAt sp (write64 M0 w q) cap (upd R d v, st) m' := by
  have h1 := h.reg (m' := { m' with mem := m.mem }) hd hr rfl
  have hl := h.len
  dsimp only at hl
  refine ⟨h1.regs, h1.rsp, ?_, h1.len, fun x hx => ?_⟩
  · refine Words.congr (by dsimp only; omega) (fun x h2 h3 => ?_) h1.words
    dsimp only at h2
    show m'.mem x = m.mem x
    rw [hm]; exact wr64_ne _ fun i hi e => by have := hw i hi; omega
  · rw [hm, write64_eq_writeN, write64_eq_writeN]
    by_cases hx2 : x < 2 ^ 64
    · have := h.oth x hx
      have e : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hx2
      have := writeN_congr (m1 := m.mem) (m2 := M0) w q 8 (UInt64.ofNat x) (by rw [e]; exact this)
      rwa [e] at this
    · unfold writeN; rw [ite_eq_right fun h => hx2 h.2, ite_eq_right fun h => hx2 h.2]; exact h.oth x hx

theorem cmp0_e {m : X} {x : UInt64} (n : Nat) (h : x = 0) :
    Cc.holds .e ({ m with rip := n }.setFlags (Alu.flags .cmp x 0)) = true := by
  subst h; rfl
theorem cmp0_ne {m : X} {x : UInt64} (n : Nat) (h : x ≠ 0) :
    Cc.holds .e ({ m with rip := n }.setFlags (Alu.flags .cmp x 0)) = false := by
  simp only [Cc.holds, X.setFlags, Alu.flags, UInt64.sub_zero]; exact beq_eq_false_iff_ne.mpr h

/-! ## `#x0311` -/

set_option maxRecDepth 8000 in
theorem hz_run (hh : HasAt code base a hzT b) (hm : m.rip = a) (h0 : read64 m.mem hzA ≠ 0) :
    Reaches code base (fun m' => m'.rip = b ∧ m'.reg = upd m.reg 0 (read64 m.mem hzA) ∧ m'.mem = m.mem) m := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold hzT at hd
  simp only [List.append_assoc] at hd
  refine step1 (i := .loadAbs 0 hzA) hm hb hd (fun _ _ => rfl) ⟨_, .loadAbs⟩ fun m1 h1 => ?_
  cases h1
  have hd1 := drop_at hb hd
  refine step1 (a := a + hzPre.length) (i := .test 0 0) rfl (by omega) hd1 (fun _ _ => rfl) ⟨_, .test⟩ fun m2 h2 => ?_
  cases h2
  have hd2 := drop_at (a := a + hzPre.length) (by omega) hd1
  refine (reach_jcc (a := a + hzPre.length + hzTest.length) .ne (by decide) (by decide) (by omega) hd2 rfl).mono fun m3 h3 => ?_
  subst h3
  refine ⟨?_, rfl, rfl⟩
  have hz : ∀ (m : X) (n : Nat) (x : UInt64), x ≠ 0 →
      Cc.holds .ne ({ m with rip := n }.setFlags (Alu.flags .and x x)) = true := fun m n x hx => by
    simp only [Cc.holds, X.setFlags, Alu.flags, Alu.val, UInt64.and_self]
    rw [beq_eq_false_iff_ne.mpr hx]; rfl
  show jccTo _ _ _ _ = b
  unfold jccTo
  rw [if_pos (hz _ _ _ (by simpa [upd] using h0)), he,
    show hzT.length = 196 from rfl, show hzPre.length = 8 from rfl, show hzTest.length = 3 from rfl]
  omega

/-! ## `#x0531` -/

def pagePreI : List Instr := [.push 7, .push 2, .push 8, .push 9, .push 10, .push 11, .movImm 0 bumpA]
theorem pagePre_dec : Dec pagePre pagePreI := by dec; exact .cons 10 (by decide) (fun _ _ => rfl) .nil
def pageSizeI : List Instr := [.movRR 2 6, .shImm .sar 2 1, .aluImm .add 2 15, .aluImm .and 2 0xFFFFFFFFFFFFFFF0]
theorem pageSize_dec : Dec pageSizeT pageSizeI := by dec
def pagePopsI : List Instr := [.pop 11, .pop 10, .pop 9, .pop 8, .pop 2, .pop 7]
theorem pagePops_dec : Dec pagePops pagePopsI := by dec

theorem pageLea_dec : Dec pageLea [.leaX 6 2 2 0 0] := by dec

theorem page_run (hh : HasAt code base a pageT b) (hm : m.rip = a) (hsp : 48 ≤ (m.reg 4).toNat)
    (hw : WOut (m.reg 4) 6 bumpA) (h0 : read64 m.mem bumpA ≠ 0) :
    Reaches code base (fun m' => m'.rip = b ∧ m'.reg 6 = read64 m.mem bumpA + read64 m.mem bumpA ∧
      (∀ p, p ≠ 0 → p ≠ 6 → m'.reg p = m.reg p) ∧
      ∀ x, Below m 48 x → m'.mem x = write64 m.mem bumpA (read64 m.mem bumpA + pgSize (m.reg 6)) x) m := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold pageT at hd
  simp only [List.append_assoc] at hd
  have hsp' : 8 * 6 ≤ (m.reg 4).toNat := hsp
  refine (sl_run (cap := 6) hsp' pagePre_dec (x := (m.reg, [])) rfl hb hd hm (.start m 6)).trans fun m1 ⟨r1, s1⟩ => ?_
  have hd1 := drop_at hb hd
  refine step1 (i := .load 0 0 0) r1 (by omega) hd1 (fun _ _ => rfl) ⟨_, .load⟩ fun m2 h2 => ?_
  have rd2 : read64 m1.mem (m1.reg 0 + 0) = read64 m.mem bumpA := by
    rw [UInt64.add_zero, s1.regs 0 (by decide)]; exact s1.rd hw
  have s2 := s1.reg (m' := m2) (d := 0) (v := read64 m.mem bumpA) (by decide) (by cases h2; rw [← rd2]) (by cases h2; rfl)
  have r2 : m2.rip = a + pagePre.length + pageLoad.length := by cases h2; rfl
  clear h2
  have hd2 := drop_at (by omega) hd1
  refine step1 (i := .aluImm .cmp 0 0) r2 (by omega) hd2 (fun _ _ => rfl) ⟨_, .cmpImm⟩ fun m3 h3 => ?_
  have x0 : m2.reg 0 = read64 m.mem bumpA := s2.regs 0 (by decide)
  have ne := cmp0_ne (m := m2) (a + pagePre.length + pageLoad.length + pageCmp.length) (x := m2.reg 0) (by rw [x0]; exact h0)
  have e3 : m3 = { m2 with rip := a + pagePre.length + pageLoad.length + pageCmp.length }.setFlags (Alu.flags .cmp (m2.reg 0) 0) := by
    cases h3 with
    | cmpImm => rfl
    | aluImm h => exact absurd rfl h
  clear h3
  have hd3 := drop_at (by omega) hd2
  refine (reach_jcc .e (by decide) (by decide) (by omega) hd3 (by rw [e3]; rfl)).trans fun m4 h4 => ?_
  have r4 : m4.rip = a + pagePre.length + pageLoad.length + pageCmp.length + 6 := by
    rw [h4]; show jccTo _ _ _ _ = _; unfold jccTo; rw [e3, if_neg (by rw [ne]; decide)]
  have s4 := s2.same (m' := m4) (by rw [h4, e3]; rfl) (by rw [h4, e3]; rfl)
  clear h4 e3 ne
  have hd4 : code.drop (a + pagePre.length + pageLoad.length + pageCmp.length + 6 - base) = _ := drop_at (by omega) hd3
  refine (sl_run hsp' pageSize_dec rfl (by omega) hd4 r4 s4).trans fun m5 ⟨r5, s5⟩ => ?_
  have hd5 := drop_at (by omega) hd4
  refine step1 (i := .xaddAbs bumpA 2) r5 (by omega) hd5 (fun _ _ => rfl) ⟨_, .xaddAbs⟩ fun m6 h6 => ?_
  have rd5 : read64 m5.mem bumpA = read64 m.mem bumpA := s5.rd hw
  have x2 : m5.reg 2 = pgSize (m.reg 6) := s5.regs 2 (by decide)
  have s6 := s5.wr (m' := m6) hsp' (d := 2) (v := read64 m.mem bumpA) (w := bumpA) (q := read64 m.mem bumpA + pgSize (m.reg 6))
    (by decide) hw (by cases h6; rw [← rd5]; rfl) (by cases h6; rw [← rd5, ← x2]; rfl)
  have r6 : m6.rip = a + pagePre.length + pageLoad.length + pageCmp.length + 6 + pageSizeT.length + pageXadd.length := by cases h6; rfl
  clear h6
  have hd6 := drop_at (by omega) hd5
  refine (sl_run hsp' pageLea_dec rfl (by omega) hd6 r6 s6).trans fun m7 ⟨r7, s7⟩ => ?_
  have hd7 := drop_at (by omega) hd6
  refine (reach_jmp (by decide) (by decide) (by omega) hd7 r7).trans fun m8 h8 => ?_
  have s8 := s7.same (m' := m8) (by rw [h8]) (by rw [h8])
  have r8 : m8.rip = a + pagePre.length + pageLoad.length + pageCmp.length + 6 + pageSizeT.length + pageXadd.length + pageLea.length + 5 + pageMap.length := by
    rw [h8, show pageMap.length = 46 from rfl]; dsimp only; omega
  clear h8
  have hd8 := drop_at (by omega) (drop_at (by omega) hd7)
  refine (sl_run hsp' pagePops_dec rfl (by simp only [show (eJmpTo 46).length = 5 from rfl]; omega) hd8 r8 s8).mono fun m9 ⟨r9, s9⟩ => ⟨?_, ?_, fun p p0 p6 => ?_, fun x hx => s9.oth x hx⟩
  · rw [r9, he]; rfl
  · rw [s9.regs 6 (by decide)]
    show read64 m.mem bumpA + (read64 m.mem bumpA <<< 0) + 0 = _
    rw [UInt64.shiftLeft_zero, UInt64.add_zero]
  · by_cases h4 : p = 4
    · subst h4; rw [s9.rsp]; exact UInt64.sub_zero _
    · rw [s9.regs p h4]; regs_back p p0 p6

/-! ## `#x0542`, `#x0543` -/

def safePreI : List Instr := [.push 0, .push 3, .push 1, .push 2, .push 6, .push 7, .push 8, .push 9, .push 10, .push 11]
theorem safePre_dec : Dec safePre safePreI := by dec
def safePostI : List Instr := [.pop 11, .pop 10, .pop 9, .pop 8, .pop 7, .pop 6, .pop 2, .pop 1, .pop 3, .pop 0, .movRR 6 15]
theorem safePost_dec : Dec safePost safePostI := by dec

theorem safeAdd_dec : Dec safeAdd [.aluImm .add 0 0x13000] := by dec

set_option maxRecDepth 8000 in
theorem safeRest_len (lv : Bool) : (safeRest lv).length < 1000 := by
  cases lv
  · rw [show (safeRest false).length = 208 from rfl]; decide
  · rw [show (safeRest true).length = 554 from rfl]; decide

theorem safe_run {lv : Bool} (hh : HasAt code base a (safeT lv) b) (hm : m.rip = a) (hsp : 80 ≤ (m.reg 4).toNat)
    (hw : WOut (m.reg 4) 10 tblA)
    (h0 : read64 m.mem tblA = 0 ∨ WOut (m.reg 4) 10 (read64 m.mem tblA + liveOff) ∧ read64 m.mem (read64 m.mem tblA + liveOff) = 0) :
    Reaches code base (fun m' => m'.rip = b ∧ m'.reg 6 = m.reg 15 ∧ (∀ p, p ≠ 6 → m'.reg p = m.reg p) ∧
      ∀ x, Below m 80 x → m'.mem x = m.mem x) m := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  have hn := safeRest_len lv
  unfold safeT at hd he
  simp only [List.append_assoc] at hd
  simp only [List.length_append, show ∀ o, (eJccTo 4 o).length = 6 from fun _ => rfl] at he
  generalize hN : safeRest lv = R at *
  have hsp' : 8 * 10 ≤ (m.reg 4).toNat := hsp
  -- the end: from there with RAX anything
  have fin : ∀ (w : UInt64) (m1 : X), m1.rip = b - safePost.length → SAt (m.reg 4) m.mem 10 (upd m.reg 0 w,
      [m.reg 11, m.reg 10, m.reg 9, m.reg 8, m.reg 7, m.reg 6, m.reg 2, m.reg 1, m.reg 3, m.reg 0]) m1 →
      code.drop (b - safePost.length - base) = safePost ++ rest →
      Reaches code base (fun m' => m'.rip = b ∧ m'.reg 6 = m.reg 15 ∧ (∀ p, p ≠ 6 → m'.reg p = m.reg p) ∧
        ∀ x, Below m 80 x → m'.mem x = m.mem x) m1 := fun w m1 r s hd => by
    refine (sl_run hsp' safePost_dec rfl (by omega) hd r s).mono fun m9 ⟨r9, s9⟩ => ⟨?_, s9.regs 6 (by decide), fun p p6 => ?_, fun x hx => s9.oth x hx⟩
    · rw [r9]; omega
    · by_cases h4 : p = 4
      · subst h4; rw [s9.rsp]; exact UInt64.sub_zero _
      · rw [s9.regs p h4]
        by_cases p0 : p = 0
        · subst p0; rfl
        by_cases p3 : p = 3
        · subst p3; rfl
        simp only [upd, p6, p0, p3, ↓reduceIte]
        by_cases h1 : p = 1
        · subst h1; rfl
        by_cases h2 : p = 2
        · subst h2; rfl
        by_cases h7 : p = 7
        · subst h7; rfl
        by_cases h8 : p = 8
        · subst h8; rfl
        by_cases h9 : p = 9
        · subst h9; rfl
        by_cases h10 : p = 10
        · subst h10; rfl
        by_cases h11 : p = 11
        · subst h11; rfl
        simp only [h1, h2, h7, h8, h9, h10, h11, ↓reduceIte]
  refine (sl_run (cap := 10) hsp' safePre_dec (x := (m.reg, [])) rfl hb hd hm (.start m 10)).trans fun m1 ⟨r1, s1⟩ => ?_
  have hd1 := drop_at hb hd
  refine step1 (i := .loadAbs 0 tblA) r1 (by omega) hd1 (fun _ _ => rfl) ⟨_, .loadAbs⟩ fun m2 h2 => ?_
  have s2 := s1.reg (m' := m2) (d := 0) (v := read64 m.mem tblA) (by decide) (by cases h2; rw [← s1.rd hw]) (by cases h2; rfl)
  have r2 : m2.rip = a + safePre.length + safeLoad.length := by cases h2; rfl
  clear h2
  have hd2 := drop_at (by omega) hd1
  refine step1 (i := .aluImm .cmp 0 0) r2 (by omega) hd2 (fun _ _ => rfl) ⟨_, .cmpImm⟩ fun m3 h3 => ?_
  have x0 : m2.reg 0 = read64 m.mem tblA := s2.regs 0 (by decide)
  have e3 : m3 = { m2 with rip := a + safePre.length + safeLoad.length + safeCmp.length }.setFlags (Alu.flags .cmp (m2.reg 0) 0) := by
    cases h3 with
    | cmpImm => rfl
    | aluImm h => exact absurd rfl h
  clear h3
  have hd3 := drop_at (by omega) hd2
  have hd4 : code.drop (a + safePre.length + safeLoad.length + safeCmp.length + 6 - base) = _ := drop_at (by omega) hd3
  have hd5 := drop_at (by omega) hd4
  have hd6 := drop_at (by omega) hd5
  have hd7 : code.drop (a + safePre.length + safeLoad.length + safeCmp.length + 6 + safeAdd.length + safeLive.length + 6 - base) = _ :=
    drop_at (by omega) hd6
  have hd8 := drop_at (by omega) hd7
  have le : safeAdd.length = 6 := rfl
  have ll : safeLive.length = 5 := rfl
  have eb : a + safePre.length + safeLoad.length + safeCmp.length + 6 + safeAdd.length + safeLive.length + 6 + R.length = b - safePost.length := by omega
  rw [eb] at hd8
  refine (reach_jcc .e (by omega) (by omega) (by omega) hd3 (by rw [e3]; rfl)).trans fun m4 h4 => ?_
  have s4 := s2.same (m' := m4) (by rw [h4, e3]; rfl) (by rw [h4, e3]; rfl)
  by_cases ht : read64 m.mem tblA = 0
  · refine fin _ m4 ?_ s4 hd8
    rw [h4]; show jccTo _ _ _ _ = _; unfold jccTo
    rw [e3, if_pos (cmp0_e _ (x0.trans ht))]; omega
  have r4 : m4.rip = a + safePre.length + safeLoad.length + safeCmp.length + 6 := by
    rw [h4]; show jccTo _ _ _ _ = _; unfold jccTo
    rw [e3, if_neg (by rw [cmp0_ne _ (by rw [x0]; exact ht)]; decide)]
  clear h4 e3
  obtain ⟨hw2, h0⟩ := h0.resolve_left ht
  refine (sl_run hsp' safeAdd_dec rfl (by omega) hd4 r4 s4).trans fun m5 ⟨r5, s5⟩ => ?_
  have s5 : SAt (m.reg 4) m.mem 10 (upd m.reg 0 (read64 m.mem tblA + 0x13000),
      [m.reg 11, m.reg 10, m.reg 9, m.reg 8, m.reg 7, m.reg 6, m.reg 2, m.reg 1, m.reg 3, m.reg 0]) m5 := by
    have := s5; dsimp only at this; rw [upd_upd] at this; exact this
  refine step1 (i := .cmpMI 0 0x50 0) r5 (by omega) hd5 (fun _ _ => rfl) ⟨_, .cmpMI⟩ fun m6 h6 => ?_
  have x5 : read64 m5.mem (m5.reg 0 + 0x50) = 0 := by
    rw [s5.regs 0 (by decide)]
    show read64 m5.mem (read64 m.mem tblA + 0x13000 + 0x50) = 0
    rw [UInt64.add_assoc]
    exact (s5.rd hw2).trans h0
  have e6 : m6 = { m5 with rip := a + safePre.length + safeLoad.length + safeCmp.length + 6 + safeAdd.length + safeLive.length }.setFlags
      (Alu.flags .cmp (read64 m5.mem (m5.reg 0 + 0x50)) 0) := by cases h6; rfl
  clear h6
  refine (reach_jcc .e (by omega) (by omega) (by omega) hd6 (by rw [e6]; rfl)).trans fun m7 h7 => ?_
  refine fin _ m7 ?_ (s5.same (m' := m7) (by rw [h7, e6]; rfl) (by rw [h7, e6]; rfl)) hd8
  rw [h7]; show jccTo _ _ _ _ = _; unfold jccTo
  rw [e6, if_pos (cmp0_e _ x5)]; omega

/-! ## `#x0310` -/

theorem halves (w : UInt64) : (w &&& (0xFFFFFFFF : UInt64)) ||| (w >>> 32) <<< 32 = w := by
  apply UInt64.toNat_inj.mp
  have hw := toNat_lt64 w
  have e : (w >>> 32 <<< 32).toNat = (w.toNat / 2 ^ 32) <<< 32 := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega
  rw [UInt64.toNat_or, UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega

theorem clock_run {κ : Nat → Ans} {l : List KEv} (hh : HasAt code base a clockT b) (hm : m.rip = a) (hsp : 40 ≤ (m.reg 4).toNat) :
    ReachesK κ code base (fun m' l' => m'.rip = b ∧ m'.sb = m.sb ∧ l' = .cpu .tsc :: l ∧ m'.reg 0 = (κ l.length).ret <<< 1 ∧
      (∀ p, p ≠ 0 → m'.reg p = m.reg p) ∧ ∀ x, Below m 40 x → m'.mem x = m.mem x) m l := by
  obtain ⟨hb, he, rest, hd⟩ := hh
  unfold clockT at he hd
  simp only [List.append_assoc] at hd
  refine (sl_run (is := [.push 1, .push 2]) (cap := 5) hsp (by unfold clockPre; dec) (x := (m.reg, [])) rfl hb hd hm (.start m 5)).keepX.transK fun m1 ⟨⟨r1, s1⟩, f1⟩ => ?_
  have hd1 := drop_at hb hd
  refine ReachesK.cpu (q := .tsc) ⟨by omega, by rw [r1, hd1]; rfl, trivial⟩ fun aux => ?_
  have s2 := ((s1.reg (m' := { m1 with reg := upd m1.reg 1 aux }) (by decide) rfl rfl).reg
    (m' := { m1 with reg := upd (upd m1.reg 1 aux) 2 ((κ l.length).ret >>> 32) }) (by decide) rfl rfl).reg
    (m' := m1.told (κ l.length) aux .tsc) (by decide) rfl rfl
  have hd2 : code.drop (a + clockPre.length + 3 - base) = clockPost ++ rest := drop_at (by omega) hd1
  refine (sl_run (is := [.shImm .shl 2 32, .alu .or 0 2, .shImm .shl 0 1, .pop 2, .pop 1]) hsp (by unfold clockPost; dec) rfl (by omega) hd2
    (by show m1.rip + 3 = _; rw [r1]) s2).keepX.monoK fun m' ⟨⟨r', s'⟩, f'⟩ => ⟨?_, f'.sb.trans f1.sb, rfl, ?_, fun p p0 => ?_, fun x hx => s'.oth x hx⟩
  · rw [r', he]; rfl
  · rw [s'.regs 0 (by decide)]
    show (((κ l.length).ret &&& (0xFFFFFFFF : UInt64)) ||| ((κ l.length).ret >>> 32) <<< 32) <<< 1 = _
    rw [halves]
  · by_cases h4 : p = 4
    · subst h4; rw [s'.rsp]; exact UInt64.sub_zero _
    · rw [s'.regs p h4]
      by_cases h1 : p = 1
      · subst h1; rfl
      by_cases h2 : p = 2
      · subst h2; rfl
      simp only [upd, p0, h1, h2, ↓reduceIte]

/-! ## The activation -/

section
variable {c : Ctx} {K : Nat → Bool} {A : Act}

/-- One word stored, as a kernel's answer. -/
def oneWr (w v : UInt64) : Ans where
  ret := 0
  wr := fun x => if (UInt64.ofNat x - w).toNat < 8 ∧ x < 2 ^ 64 then some (v >>> (8 * (UInt64.ofNat x - w))).toUInt8 else none

theorem oneWr_put (w v : UInt64) (M : Nat → UInt8) : (oneWr w v).put M = write64 M w v := by
  funext x; unfold Ans.put oneWr write64; dsimp only; split <;> rfl

theorem ARep.wout (h : ARep c K A m) {n : Nat} (hz : c.room m (8 * n)) {w : UInt64} (hO : ∀ i : Nat, i < 8 → c.O (w + i.toUInt64)) :
    WOut (m.reg 4) n w := fun i hi => h.sOut hz (hO i hi).1

theorem ARep.rdO (h : ARep c K A m) {w : UInt64} (hO : ∀ i : Nat, i < 8 → c.O (w + i.toUInt64)) :
    read64 m.mem w = read64 A.s.mem w := read64_agree fun i hi => h.heap _ (hO i hi).1 (hO i hi).2

theorem trap_run {o : TrOp} (hh : HasAt code base a (emitTr o) b) (hm : m.rip = a) (hA : ARep c K A m) (hz : c.room m (40 + 8 * o.extra))
    (hu : ∀ v ∈ o.uses, K v = false) (hf : o.fine A.s.mem) (hO : ∀ w ∈ o.words A.s.mem, ∀ i : Nat, i < 8 → c.O (w + i.toUInt64)) :
    Reaches code base (fun m' => m'.rip = b ∧ ARep c (kTr o K) { A with s := stepTr A.s o } m') m := by
  cases o with
  | hz =>
    have hO := hO hzA (List.mem_singleton.mpr rfl)
    have e := hA.rdO hO
    refine (hz_run hh hm (by rw [e]; exact hf)).mono fun m' ⟨r, h1, h2⟩ => ⟨r, ?_⟩
    rw [e] at h1
    exact hA.setRegF (d := 16) rfl h1 h2
  | page =>
    have hO := hO bumpA (List.mem_singleton.mpr rfl)
    have e := hA.rdO hO
    have hz' : c.room m (8 * 6) := hz
    have x6 : m.reg 6 = A.s.reg 0 := by
      rw [← hA.regs 0 (by decide) (hu 0 (List.mem_singleton.mpr rfl))]; exact (vget_phys (show phys 0 = some 6 from rfl)).symm
    refine (page_run hh hm (by unfold Env.room at hz'; omega) (hA.wout hz' hO) (by rw [e]; exact hf)).mono fun m' ⟨r, h1, h2, h3⟩ => ⟨r, ?_⟩
    rw [e] at h1 h3
    rw [x6] at h3
    have := hA.io (m' := m') hz' (an := oneWr bumpA (read64 A.s.mem bumpA + pgSize (A.s.reg 0))) (w := A.w) (fp := A.fp) (sb := A.sb)
      (K' := kTr .page K) (r' := (A.s.set 0 (read64 A.s.mem bumpA + read64 A.s.mem bumpA)).reg) (fun x hx => ?_) h2
      (fun x hx => by rw [oneWr_put]; exact h3 x hx) (fun _ => h1) (fun hk => by simp [kTr] at hk)
      (fun v v0 v16 hk => ⟨by simpa [kTr, v0, v16] using hk, by simp [S.set, upd, v0]⟩)
    · rw [oneWr_put] at this; exact this
    · unfold oneWr at hx; dsimp only at hx
      split at hx
      · rename_i hc
        refine ⟨bumpA + (UInt64.ofNat x - bumpA).toNat.toUInt64, hO _ hc.1, ?_⟩
        have e : ((UInt64.ofNat x - bumpA).toNat).toUInt64 = UInt64.ofNat x - bumpA := UInt64.ofNat_toNat
        rw [e, UInt64.add_comm, UInt64.sub_add_cancel, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt hc.2
      · exact absurd rfl hx
  | safe lv =>
    have hz' : c.room m (8 * 10) := hz
    have h1 := hO tblA (by unfold TrOp.words; dsimp only; split <;> simp)
    have e := hA.rdO h1
    have x15 : m.reg 15 = A.s.reg 19 := by
      rw [← hA.regs 19 (by decide) (hu 19 (List.mem_singleton.mpr rfl))]; exact (vget_phys (show phys 19 = some 15 from rfl)).symm
    refine (safe_run hh hm (by unfold Env.room at hz'; omega) (hA.wout hz' h1) ?_).mono fun m' ⟨r, h2, h3, h4⟩ => ⟨r, ?_⟩
    · rw [e]
      by_cases h0 : read64 A.s.mem tblA = 0
      · exact .inl h0
      · have h5 := hO (read64 A.s.mem tblA + liveOff) (by unfold TrOp.words; rw [if_neg h0]; simp)
        exact .inr ⟨hA.wout hz' h5, (hA.rdO h5).trans (hf.resolve_left h0)⟩
    · exact hA.io (m' := m') hz' (an := { ret := 0 }) (w := A.w) (fp := A.fp) (sb := A.sb) (K' := kTr (.safe lv) K)
        (r' := (A.s.set 0 (A.s.reg 19)).reg) (fun _ h => absurd rfl h) (fun p _ h6 => h3 p h6) h4 (fun _ => by rw [h2, x15]; rfl)
        (fun hk => by
          rw [h3 0 (by decide), ← vget_phys (m := m) (show phys 16 = some 0 from rfl)]
          exact hA.regs 16 (by decide) (by simpa [kTr] using hk))
        (fun v v0 _ hk => ⟨by simpa [kTr, v0] using hk, by simp [S.set, upd, v0]⟩)

theorem ARep.clock (h : ARep c K A m) (hz : c.room m 40) {m' : X} {t : UInt64} {w : List Ev} {fp : Nat → Option FV}
    (H : m'.reg 0 = t ∧ (∀ p, p ≠ 0 → m'.reg p = m.reg p) ∧ ∀ x, Below m 40 x → m'.mem x = m.mem x) :
    ARep c (fun v => K v && v != 16) { A with s := (A.s.set 16 t).clobber, w := w, fp := fp } m' :=
  h.io hz (an := { ret := 0 }) (r' := (A.s.set 16 t).reg) (fun _ h => absurd rfl h) (fun p h0 _ => H.2.1 p h0) H.2.2
    (fun hk => by
      rw [H.2.1 6 (by decide), ← vget_phys (m := m) (show phys 0 = some 6 from rfl)]
      exact h.regs 0 (by decide) (by simpa using hk))
    (fun _ => H.1) fun v _ h16 hk => ⟨by simpa [h16] using hk, by simp [S.set, upd, h16]⟩

end

end Mvmproof
