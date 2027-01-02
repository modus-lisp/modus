import Mvmproof.Proofs.HandlerRun

/-!
# The handler traps of the bare build, run

As `HandlerRun.lean`, for the templates with no FS before the window's words and the frames at `#x0FD00000`.
FS is 0 there, so the memory each leaves is said with the same `pushM`, `popM`, `armM` and `saveM`.
Two more words change: the deepest depth seen and the in-transition mark.
-/
namespace Mvmproof
variable [Gca]

theorem z_add (a : UInt64) : 0 + a = a := UInt64.zero_add a

/-- A word of the bare build's own written: the deepest depth, the mark, or 0 to the count of pops to leave out. -/
theorem Win.xt {fs : UInt64} {M : Nat → UInt8} {L : List Hfr} {b : Nat} {v : UInt64} (hB : bareM = true) (hL : L.length ≤ 513) (hW : Win fs L M)
    (hb : b = 0x10000D08 ∨ b = 0x10000D28 ∨ b = 0x10000D20 ∧ v = 0) : Win fs L (write64 M (fs + UInt64.ofNat b) v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hor := hFr_bare hB
  refine ⟨?_, fun i hi => ?_, fun f hf => ?_, fun h => ?_⟩
  · rw [hDepth_eq, rdw _ _ _ (by omega) (by omega) (by omega), ← hDepth_eq]; exact h1
  · rw [frames_eq, frameAt_w _ _ _ (by omega) (by omega) (by omega), ← frames_eq]; exact h2 i hi
  · rw [hArmed_eq, frameAt_w _ _ _ (by omega) (by omega) (by omega), ← hArmed_eq]; exact h3 f hf
  · by_cases e : b = 0x10000D20
    · subst e; rw [read64_write64]; rcases hb with h | h | h
      · omega
      · omega
      · exact h.2
    · rw [rdw _ _ _ (by omega) (by omega) (by omega)]; exact h4 h

theorem xt_chg {fs : UInt64} (lo hi : Nat) (M : Nat → UInt8) {b : Nat} (v : UInt64) (hB : bareM = true)
    (hb : 0x10000D08 ≤ b ∧ b ≤ 0x10000D28) : Chg fs lo hi M (write64 M (fs + UInt64.ofNat b) v) := by
  have hor := hFr_bare hB
  exact Chg.h _ _ _ _ _ (fun i hi => by unfold hByte; omega) (by omega)

/-! ## The push -/

section fetches
variable (h : Nat) (r : List UInt8)
theorem gP0 : fetch h (hPushB.drop 0 ++ r) = some (.loadAbs 10 hDepth, 8) := rfl
theorem gP8 : fetch h (hPushB.drop 8 ++ r) = some (.aluImm .cmp 10 1024, 7) := rfl
theorem gP15 : fetch h (hPushB.drop 15 ++ r) = some (.jcc .ge (h + 6 + 98), 6) := rfl
theorem gP21 : fetch h (hPushB.drop 21 ++ r) = some (.imulImm 11 10 32, 4) := rfl
theorem gP25 : fetch h (hPushB.drop 25 ++ r) = some (.aluImm .add 11 0x0FD00000, 7) := rfl
theorem gP32 : fetch h (hPushB.drop 32 ++ r) = some (.loadAbs 0 hArmed, 8) := rfl
theorem gP40 : fetch h (hPushB.drop 40 ++ r) = some (.store 11 0 0, 3) := rfl
theorem gP43 : fetch h (hPushB.drop 43 ++ r) = some (.loadAbs 0 (hArmed + 8), 8) := rfl
theorem gP51 : fetch h (hPushB.drop 51 ++ r) = some (.store 11 8 0, 4) := rfl
theorem gP55 : fetch h (hPushB.drop 55 ++ r) = some (.loadAbs 0 (hArmed + 16), 8) := rfl
theorem gP63 : fetch h (hPushB.drop 63 ++ r) = some (.store 11 16 0, 4) := rfl
theorem gP67 : fetch h (hPushB.drop 67 ++ r) = some (.loadAbs 0 (hArmed + 24), 8) := rfl
theorem gP75 : fetch h (hPushB.drop 75 ++ r) = some (.store 11 24 0, 4) := rfl
theorem gP79 : fetch h (hPushB.drop 79 ++ r) = some (.inc 10, 3) := rfl
theorem gP82 : fetch h (hPushB.drop 82 ++ r) = some (.storeAbs hDepth 10, 8) := rfl
theorem gP90 : fetch h (hPushB.drop 90 ++ r) = some (.loadAbs 11 hDeep, 8) := rfl
theorem gP98 : fetch h (hPushB.drop 98 ++ r) = some (.alu .cmp 11 10, 3) := rfl
theorem gP101 : fetch h (hPushB.drop 101 ++ r) = some (.jcc .ge (h + 6 + 8), 6) := rfl
theorem gP107 : fetch h (hPushB.drop 107 ++ r) = some (.storeAbs hDeep 10, 8) := rfl
theorem gP115 : fetch h (hPushB.drop 115 ++ r) = some (.alu .xor 11 11, 3) := rfl
theorem gP118 : fetch h (hPushB.drop 118 ++ r) = some (.ret, 1) := rfl
end fetches

theorem lPushB : hPushB.length = 119 := rfl

/-- `cmp a, b`, then `jge`, both small. -/
theorem ge_small {m : X} {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    Cc.holds .ge (m.setFlags (Alu.flags .cmp a b)) = decide (b.toNat ≤ a.toNat) := by
  have h := (cmp_flags a b).2
  show ((Alu.flags .cmp a b).2.1 == (Alu.flags .cmp a b).2.2.2) = _
  rw [show ((Alu.flags .cmp a b).2.1 == (Alu.flags .cmp a b).2.2.2) = !((Alu.flags .cmp a b).2.1 != (Alu.flags .cmp a b).2.2.2) by
    cases (Alu.flags .cmp a b).2.1 <;> cases (Alu.flags .cmp a b).2.2.2 <;> rfl, h, slt_toNat]
  simp only [ha, hb, if_true]
  by_cases e : b.toNat ≤ a.toNat
  · rw [decide_eq_true e, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false e, decide_eq_true (by omega)]; rfl

theorem exec_cmpRR {next d s : Nat} {m m' : X} (h : Exec next (.alu .cmp d s) m m') :
    m' = { m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) (m.reg s)) := by
  cases h with
  | alu h => exact absurd rfl h
  | cmp => rfl

theorem hFramesB (hB : bareM = true) : hFrames = 0x0FD00000 := by unfold hFrames; rw [(hFr_bare hB).1]; rfl

theorem frameB (d : Nat) (o : UInt64) : UInt64.ofNat d * 32 + hFrames + o = UInt64.ofNat (hFr + 32 * d) + o := by
  rw [UInt64.ofNat_add, show (UInt64.ofNat (32 * d)) = UInt64.ofNat d * 32 by
    rw [UInt64.ofNat_mul, UInt64.mul_comm]; rfl, UInt64.add_comm (UInt64.ofNat hFr)]; rfl
theorem frameB0 (d : Nat) : UInt64.ofNat d * 32 + hFrames = UInt64.ofNat (hFr + 32 * d) := by
  have := frameB d 0; simp only [UInt64.add_zero] at this; exact this

/-- The push's last two. -/
theorem push_tailB {code rest : List UInt8} {base e : Nat} (hd : code.drop (e - base) = hPushB ++ rest)
    (hb : base ≤ e) {m : X} (hm : m.rip = e + 115) :
    Reaches code base (fun m' => m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
      (∀ p, p ≠ 4 → p ≠ 11 → m'.reg p = m.reg p) ∧ m'.mem = m.mem ∧ m'.fs = m.fs) m := by
  refine stepH hd hb (by rw [lPushB]; omega) (gP115 _ _) hm ⟨_, .alu (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP118 _ _) rfl ⟨_, .ret⟩ fun m1 hx => ?_
  cases hx
  refine .done ⟨?_, ?_, fun p p4 p11 => ?_, rfl, rfl⟩
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags]
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags]
  · simp only [upd, p4, p11, ↓reduceIte, X.setFlags]

set_option maxHeartbeats 1000000 in
/-- `__handler_push` at depth `d` under 512: back at the return address, RAX, R10, R11 and the
flags changed, the memory `pushM`, and the deepest depth perhaps. -/
theorem push_runB (hB : bareM = true) {code rest : List UInt8} {base e : Nat} (hd : code.drop (e - base) = hPushB ++ rest)
    (hb : base ≤ e) {m : X} (hm : m.rip = e) {d : Nat} (hdp : read64 m.mem hDepth = UInt64.ofNat d)
    (h5 : d < 512) (hr : NoH 0 (m.reg 4)) :
    Reaches code base (fun m' => m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
      (∀ p, p ≠ 0 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m'.reg p = m.reg p) ∧
      (m'.mem = pushM 0 m.mem d ∨ m'.mem = write64 (pushM 0 m.mem d) (0 + UInt64.ofNat 0x10000D08) (UInt64.ofNat (d + 1))) ∧
      m'.fs = m.fs) m := by
  have hor := hFr_bare hB
  have ds : (UInt64.ofNat d).toNat = d := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  refine stepH hd hb (by rw [lPushB]; omega) (gP0 _ _) hm ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP8 _ _) rfl ⟨_, .cmpImm⟩ fun m1 hx => ?_
  obtain rfl := exec_cmpImm hx
  clear hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP15 _ _) rfl ⟨_, .jcc⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP21 _ _) (by
    refine if_neg ?_
    dsimp only
    rw [upd_eq, hdp, ge_small (by rw [ds]; omega) (by decide), ds]
    simp only [decide_eq_true_eq]; show ¬ 1024 ≤ d; omega) ⟨_, .imulImm (zf := false) (sf := false)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP25 _ _) rfl ⟨_, .aluImm (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP32 _ _) rfl ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP40 _ _) rfl ⟨_, .store⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP43 _ _) rfl ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP51 _ _) rfl ⟨_, .store⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP55 _ _) rfl ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP63 _ _) rfl ⟨_, .store⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP67 _ _) rfl ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP75 _ _) rfl ⟨_, .store⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP79 _ _) rfl ⟨_, .inc⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP82 _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  have hM : m1.mem = pushM 0 m.mem d := by
    cases hx
    show write64 _ _ _ = _
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, Alu.val, hdp, ← hFramesB hB]
    simp only [frameB, frameB0, UInt64.add_zero, addL8, addL16, addL24, hArmed8, hArmed16, hArmed24,
      hArmed_eq, hDepth_eq, pushM, ofNat_succ', z_add]
  have h10 : m1.reg 10 = UInt64.ofNat (d + 1) := by
    cases hx; simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, hdp, ofNat_succ']
  have h4 : m1.reg 4 = m.reg 4 := by cases hx; simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags]
  have hk : ∀ p, p ≠ 0 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m1.reg p = m.reg p := fun p p0 p4 p10 p11 => by
    cases hx; simp only [upd, p0, p10, p11, ↓reduceIte, X.setFlags]
  have hf : m1.fs = m.fs := by cases hx; rfl
  have hp : m1.rip = e + 90 := by cases hx; rfl
  clear hx
  have cP := pushM_chg 0 0 0 m.mem h5
  have cW : Chg 0 0 0 m.mem (write64 (pushM 0 m.mem d) (0 + UInt64.ofNat 0x10000D08) (UInt64.ofNat (d + 1))) :=
    cP.trans (xt_chg _ _ _ _ hB (by omega))
  refine stepH hd hb (by rw [lPushB]; omega) (gP90 _ _) hp ⟨_, .loadAbs⟩ fun m2 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP98 _ _) rfl ⟨_, .cmp⟩ fun m2 hx => ?_
  obtain rfl := exec_cmpRR hx
  clear hx
  refine stepH hd hb (by rw [lPushB]; omega) (gP101 _ _) rfl ⟨_, .jcc⟩ fun m2 hx => ?_
  cases hx
  generalize hc : Cc.holds _ _ = t
  cases t with
  | true =>
    refine (push_tailB hd hb (by simp only [↓reduceIte]; omega)).mono fun m' ⟨a1, a2, a3, a4, a5⟩ => ?_
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, h4, hM] at a1 a2 a4
    refine ⟨?_, a2, fun p p0 p4 p10 p11 => ?_, .inl a4, a5.trans hf⟩
    · rw [a1, NoH.read hr cP (fun _ _ => .inr (Nat.zero_le _))]
    · rw [a3 p p4 p11]; simp only [upd, p11, ↓reduceIte, X.setFlags]; exact hk p p0 p4 p10 p11
  | false =>
    refine stepH hd hb (by rw [lPushB]; omega) (gP107 _ _) (by simp only [Bool.false_eq_true, ↓reduceIte]) ⟨_, .storeAbs⟩ fun m2 hx => ?_
    cases hx
    refine (push_tailB hd hb rfl).mono fun m' ⟨a1, a2, a3, a4, a5⟩ => ?_
    have e8 : hDeep = 0 + UInt64.ofNat 0x10000D08 := rfl
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, h4, hM, h10, e8] at a1 a2 a4
    refine ⟨?_, a2, fun p p0 p4 p10 p11 => ?_, .inr a4, a5.trans hf⟩
    · rw [a1, NoH.read hr cW (fun _ _ => .inr (Nat.zero_le _))]
    · rw [a3 p p4 p11]; simp only [upd, p11, ↓reduceIte, X.setFlags]; exact hk p p0 p4 p10 p11

/-! ## The pop -/

section fetches
variable (h : Nat) (r : List UInt8)
set_option maxRecDepth 4000
theorem gQ0 : fetch h (hPopB.drop 0 ++ r) = some (.push 0, 1) := rfl
theorem gQ1 : fetch h (hPopB.drop 1 ++ r) = some (.push 10, 2) := rfl
theorem gQ3 : fetch h (hPopB.drop 3 ++ r) = some (.push 11, 2) := rfl
theorem gQ5 : fetch h (hPopB.drop 5 ++ r) = some (.loadAbs 10 hSkip, 8) := rfl
theorem gQ13 : fetch h (hPopB.drop 13 ++ r) = some (.test 10 10, 3) := rfl
theorem gQ16 : fetch h (hPopB.drop 16 ++ r) = some (.jcc .e (h + 6 + 16), 6) := rfl
theorem gQ38 : fetch h (hPopB.drop 38 ++ r) = some (.loadAbs 10 hDepth, 8) := rfl
theorem gQ46 : fetch h (hPopB.drop 46 ++ r) = some (.test 10 10, 3) := rfl
theorem gQ49 : fetch h (hPopB.drop 49 ++ r) = some (.jcc .e (h + 6 + 74), 6) := rfl
theorem gQ55 : fetch h (hPopB.drop 55 ++ r) = some (.dec 10, 3) := rfl
theorem gQ58 : fetch h (hPopB.drop 58 ++ r) = some (.storeAbs hDepth 10, 8) := rfl
theorem gQ66 : fetch h (hPopB.drop 66 ++ r) = some (.imulImm 11 10 32, 4) := rfl
theorem gQ70 : fetch h (hPopB.drop 70 ++ r) = some (.aluImm .add 11 0x0FD00000, 7) := rfl
theorem gQ77 : fetch h (hPopB.drop 77 ++ r) = some (.load 10 11 0, 3) := rfl
theorem gQ80 : fetch h (hPopB.drop 80 ++ r) = some (.storeAbs hArmed 10, 8) := rfl
theorem gQ88 : fetch h (hPopB.drop 88 ++ r) = some (.load 10 11 8, 4) := rfl
theorem gQ92 : fetch h (hPopB.drop 92 ++ r) = some (.storeAbs (hArmed + 8) 10, 8) := rfl
theorem gQ100 : fetch h (hPopB.drop 100 ++ r) = some (.load 10 11 16, 4) := rfl
theorem gQ104 : fetch h (hPopB.drop 104 ++ r) = some (.storeAbs (hArmed + 16) 10, 8) := rfl
theorem gQ112 : fetch h (hPopB.drop 112 ++ r) = some (.load 10 11 24, 4) := rfl
theorem gQ116 : fetch h (hPopB.drop 116 ++ r) = some (.storeAbs (hArmed + 24) 10, 8) := rfl
theorem gQ124 : fetch h (hPopB.drop 124 ++ r) = some (.jmp (h + 5 + 20), 5) := rfl
theorem gQ149 : fetch h (hPopB.drop 149 ++ r) = some (.pop 11, 2) := rfl
theorem gQ151 : fetch h (hPopB.drop 151 ++ r) = some (.pop 10, 2) := rfl
theorem gQ153 : fetch h (hPopB.drop 153 ++ r) = some (.pop 0, 1) := rfl
theorem gQ154 : fetch h (hPopB.drop 154 ++ r) = some (.ret, 1) := rfl
end fetches

set_option maxRecDepth 4000 in
theorem lPopB : hPopB.length = 155 := rfl

/-- The pop's last four: the three words back, the return. -/
theorem pop_tailB {code rest : List UInt8} {base e : Nat} (hd : code.drop (e - base) = hPopB ++ rest)
    (hb : base ≤ e) {m1 : X} {rsp : UInt64} {Mf : Nat → UInt8} {r0 r10 r11 : UInt64}
    (hm : m1.rip = e + 149) (r4 : m1.reg 4 = rsp - 24) (hM : m1.mem = Mf)
    (h0 : read64 Mf (rsp - 8) = r0) (h10 : read64 Mf (rsp - 16) = r10) (h11 : read64 Mf (rsp - 24) = r11) :
    Reaches code base (fun m' => m'.rip = (read64 Mf rsp).toNat ∧ m'.reg 4 = rsp + 8 ∧ m'.reg 0 = r0 ∧
      m'.reg 10 = r10 ∧ m'.reg 11 = r11 ∧ (∀ p, p ≠ 0 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m'.reg p = m1.reg p) ∧
      m'.mem = Mf ∧ m'.fs = m1.fs) m1 := by
  refine stepH hd hb (by rw [lPopB]; omega) (gQ149 _ _) hm ⟨_, .pop (by decide)⟩ fun m2 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ151 _ _) rfl ⟨_, .pop (by decide)⟩ fun m2 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ153 _ _) rfl ⟨_, .pop (by decide)⟩ fun m2 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ154 _ _) rfl ⟨_, .ret⟩ fun m2 hx => ?_
  cases hx
  refine .done ⟨?_, ?_, ?_, ?_, ?_, fun p p0 p4 p10 p11 => ?_, hM, rfl⟩
  all_goals first
    | simp only [upd, ↓reduceIte, Nat.reduceEqDiff, r4, u_a24, u_a16, u_a8, hM, h0, h10, h11]; done
    | simp only [upd, ↓reduceIte, p0, p4, p10, p11]

set_option maxHeartbeats 1000000 in
/-- `__handler_pop` at depth `j + 1`, `j` under 512, no pop to be left out: back at the return address, every register
kept, the memory `popM` after the pushes of RAX, R10 and R11. -/
theorem pop_runB (hB : bareM = true) {code rest : List UInt8} {base e : Nat} (hd : code.drop (e - base) = hPopB ++ rest)
    (hb : base ≤ e) {m : X} (hm : m.rip = e) {j : Nat} (hsk : read64 m.mem (0 + UInt64.ofNat 0x10000D20) = 0)
    (hdp : read64 m.mem (0 + hDepth) = UInt64.ofNat (j + 1))
    (h5 : j < 512) (h24 : 24 ≤ (m.reg 4).toNat) (htop : (m.reg 4).toNat + 8 ≤ 2 ^ 64) (hr : NoH 0 (m.reg 4)) (hr8 : NoH 0 (m.reg 4 - 8))
    (hr16 : NoH 0 (m.reg 4 - 16)) (hr24 : NoH 0 (m.reg 4 - 24)) :
    Reaches code base (fun m' => m'.rip = (read64 m.mem (m.reg 4)).toNat ∧ m'.reg 4 = m.reg 4 + 8 ∧
      (∀ p, p ≠ 4 → m'.reg p = m.reg p) ∧
      m'.mem = popM 0 (write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 10))
        (m.reg 4 - 24) (m.reg 11)) j ∧ m'.fs = m.fs) m := by
  have hor := hFr_bare hB
  have rdB : ∀ b, (∀ i, i < 8 → hByte (b + i)) → b < 2 ^ 40 → ∀ v1 v2 v3, read64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) v1) (m.reg 4 - 16) v2)
      (m.reg 4 - 24) v3) (UInt64.ofNat b) = read64 m.mem (0 + UInt64.ofNat b) := by
    intro b hh hb v1 v2 v3
    rw [z_add, ← z_add (UInt64.ofNat b), read64_write64_dj _ _ (hr24.dj hh hb), read64_write64_dj _ _ (hr16.dj hh hb),
      read64_write64_dj _ _ (hr8.dj hh hb)]
  have hdp' : ∀ v1 v2 v3, read64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) v1) (m.reg 4 - 16) v2)
      (m.reg 4 - 24) v3) hDepth = UInt64.ofNat (j + 1) := fun v1 v2 v3 => by
    rw [hDepth_eq, rdB _ (fun i hi => by unfold hByte; omega) (by omega), ← hDepth_eq, hdp]
  have hsk' : ∀ v1 v2 v3, read64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) v1) (m.reg 4 - 16) v2)
      (m.reg 4 - 24) v3) hSkip = 0 := fun v1 v2 v3 => by
    rw [show hSkip = UInt64.ofNat 0x10000D20 from rfl, rdB _ (fun i hi => by unfold hByte; omega) (by omega), hsk]
  refine stepH hd hb (by rw [lPopB]; omega) (gQ0 _ _) hm ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ1 _ _) rfl ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ3 _ _) rfl ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ5 _ _) rfl ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ13 _ _) rfl ⟨_, .test⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ16 _ _) rfl ⟨_, .jcc⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ38 _ _) (by
    refine (if_pos ?_).trans ?_
    · simp only [Cc.holds, X.setFlags, Alu.flags, Alu.val, upd, ↓reduceIte, Nat.reduceEqDiff, UInt64.and_self, u_s8, u_s16, hsk']
      rfl
    · first | rfl | omega) ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ46 _ _) rfl ⟨_, .test⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ49 _ _) rfl ⟨_, .jcc⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ55 _ _) (by
    dsimp only
    rw [if_neg]
    simp only [Cc.holds, X.setFlags, Alu.flags, Alu.val, upd, ↓reduceIte, Nat.reduceEqDiff, UInt64.and_self, u_s8, u_s16, hdp']
    simp [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j + 1 < 18446744073709551616 by omega)]) ⟨_, .dec⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ58 _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ66 _ _) rfl ⟨_, .imulImm (zf := false) (sf := false)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ70 _ _) rfl ⟨_, .aluImm (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ77 _ _) rfl ⟨_, .load⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ80 _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ88 _ _) rfl ⟨_, .load⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ92 _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ100 _ _) rfl ⟨_, .load⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ104 _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ112 _ _) rfl ⟨_, .load⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ116 _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lPopB]; omega) (gQ124 _ _) rfl ⟨_, .jmp⟩ fun m1 hx => ?_
  cases hx
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have e16 : (m.reg 4 - 16).toNat = (m.reg 4).toNat - 16 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have e24 : (m.reg 4 - 24).toNat = (m.reg 4).toNat - 24 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  refine (pop_tailB hd hb (rsp := m.reg 4) (r0 := m.reg 0) (r10 := m.reg 10) (r11 := m.reg 11)
    (Mf := popM 0 (write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 0)) (m.reg 4 - 16) (m.reg 10))
        (m.reg 4 - 24) (m.reg 11)) j) rfl ?_ ?_ ?_ ?_ ?_).trans fun m' h' => ?_
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, u_s8, u_s16]
  · show write64 _ _ _ = _
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, X.setFlags, Alu.val, u_s8, u_s16, hdp', ofNat_pred']
    simp only [← hFramesB hB, frameB, frameB0, UInt64.add_zero, addL8, addL16, addL24, hArmed8, hArmed16,
      hArmed24, hArmed_eq, hDepth_eq, popM, z_add]
  · rw [NoH.read hr8 (popM_chg _ 0 0 _ _) (fun _ _ => .inr (Nat.zero_le _)),
      rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [NoH.read hr16 (popM_chg _ 0 0 _ _) (fun _ _ => .inr (Nat.zero_le _)),
      rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  · rw [NoH.read hr24 (popM_chg _ 0 0 _ _) (fun _ _ => .inr (Nat.zero_le _)), read64_write64]
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h'
    refine .done ⟨?_, a2, fun p p4 => ?_, a7, a8⟩
    · rw [a1, NoH.read hr (popM_chg _ 0 0 _ _) (fun _ _ => .inr (Nat.zero_le _)),
        rd_other _ _ (by omega) (by omega) (by omega), rd_other _ _ (by omega) (by omega) (by omega),
        rd_other _ _ (by omega) (by omega) (by omega)]
    · by_cases p0 : p = 0
      · subst p0; exact a3
      by_cases p10 : p = 10
      · subst p10; exact a4
      by_cases p11 : p = 11
      · subst p11; exact a5
      rw [a6 p p0 p4 p10 p11]
      simp only [upd, p0, p4, p10, p11, ↓reduceIte, X.setFlags]

section fetches
variable (h : Nat) (r : List UInt8) (k : Int)
theorem gS0 : fetch h ((setjmpB k).drop 0 ++ r) = some (.push 1, 1) := rfl
theorem gS1 : fetch h ((setjmpB k).drop 1 ++ r) = some (.push 10, 2) := rfl
theorem gS3 : fetch h ((setjmpB k).drop 3 ++ r) = some (.push 11, 2) := rfl
theorem gS5 : fetch h ((setjmpB k).drop 5 ++ r) = some (.storeAbsI hTrans 1, 12) := rfl
theorem gS17 (hk : rel32 k) : fetch h ((setjmpB k).drop 17 ++ r) = some (.call (((h + 5 : Nat) : Int) + k), 5) := by
  rw [show (setjmpB k).drop 17 ++ r = eCallTo k ++ ((setjmpB k).drop 22 ++ r) from rfl]; exact fetch_call _ _ hk.1 hk.2
theorem gS22 : fetch h ((setjmpB k).drop 22 ++ r) = some (.movImm 1 hArmed, 10) := rfl
theorem gS32 : fetch h ((setjmpB k).drop 32 ++ r) = some (.store 1 0 4, 3) := rfl
theorem gS35 : fetch h ((setjmpB k).drop 35 ++ r) = some (.store 1 8 5, 4) := rfl
theorem gS39 : fetch h ((setjmpB k).drop 39 ++ r) = some (.store 1 24 3, 4) := rfl
theorem gS43 : fetch h ((setjmpB k).drop 43 ++ r) = some (.leaRip 0 (h + 7 + 26), 7) := rfl
theorem gS50 : fetch h ((setjmpB k).drop 50 ++ r) = some (.store 1 16 0, 4) := rfl
theorem gS54 : fetch h ((setjmpB k).drop 54 ++ r) = some (.storeAbsI hTrans 0, 12) := rfl
theorem gS66 : fetch h ((setjmpB k).drop 66 ++ r) = some (.movImm 0 nilWord, 10) := rfl
theorem gS76 : fetch h ((setjmpB k).drop 76 ++ r) = some (.pop 11, 2) := rfl
theorem gS78 : fetch h ((setjmpB k).drop 78 ++ r) = some (.pop 10, 2) := rfl
theorem gS80 : fetch h ((setjmpB k).drop 80 ++ r) = some (.pop 1, 1) := rfl
theorem gC0 : fetch h ((clearB k).drop 0 ++ r) = some (.storeAbsI hTrans 1, 12) := rfl
theorem gC12 (hk : rel32 k) : fetch h ((clearB k).drop 12 ++ r) = some (.call (((h + 5 : Nat) : Int) + k), 5) := by
  rw [show (clearB k).drop 12 ++ r = eCallTo k ++ ((clearB k).drop 17 ++ r) from rfl]; exact fetch_call _ _ hk.1 hk.2
theorem gC17 : fetch h ((clearB k).drop 17 ++ r) = some (.storeAbsI hTrans 0, 12) := rfl
end fetches
theorem lSjB (k : Int) : (setjmpB k).length = 81 := rfl
theorem lClB (k : Int) : (clearB k).length = 29 := rfl

/-! ## The traps -/

theorem hTrans0 : hTrans = 0 + UInt64.ofNat 0x10000D28 := rfl
theorem hSkip0 : hSkip = 0 + UInt64.ofNat 0x10000D20 := rfl

/-- The marks written keep the words the pop and push read. -/
theorem xt_rd {M : Nat → UInt8} {b b' : Nat} {v : UInt64} (hb : b < 2 ^ 40) (hb' : b' < 2 ^ 40) (h : b + 8 ≤ b' ∨ b' + 8 ≤ b) :
    read64 (write64 M (0 + UInt64.ofNat b) v) (0 + UInt64.ofNat b') = read64 M (0 + UInt64.ofNat b') := rdw _ _ _ hb hb' h

set_option maxHeartbeats 1000000 in
/-- `clear-handler` at depth `j + 1`. -/
theorem clear_runB (hB : bareM = true) {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = clearB k ++ rest) (hb : base ≤ a) (ha : a + 29 < 2 ^ 64)
    (he : code.drop (e - base) = hPopB ++ rest') (hbe : base ≤ e) (hek : (((a + 17 : Nat) : Int) + k).toNat = e)
    {m : X} (hm : m.rip = a) (hz : m.fs = 0) {j : Nat} {L : List Hfr} (hL : L.length = j + 2) (h5 : j < 512) (hW : Win 0 L m.mem)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH 0 (m.reg 4 - 8)) (hr16 : NoH 0 (m.reg 4 - 16))
    (hr24 : NoH 0 (m.reg 4 - 24)) (hr32 : NoH 0 (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = a + 29 ∧ m'.reg = m.reg ∧ m'.fs = 0 ∧
      Chg 0 ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧ Win 0 L.dropLast m'.mem) m := by
  have hor := hFr_bare hB
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have lt := toNat_lt64 (m.reg 4)
  refine stepH hd hb (by rw [lClB]; omega) (gC0 _ _ _) hm ⟨_, .storeAbsI⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lClB]; omega) (gC12 _ _ _ hk) rfl ⟨_, .call (hek ▸ hne)⟩ fun m1 hx => ?_
  obtain ⟨c1, c2, c3, c4⟩ := exec_call' hx
  clear hx
  have W1 : Win 0 L (write64 m.mem (0 + UInt64.ofNat 0x10000D28) 1) := Win.xt hB (by omega) hW (.inr (.inl rfl))
  have C1 := xt_chg (fs := 0) ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem 1 hB (b := 0x10000D28) (by omega)
  rw [hTrans0] at c3
  dsimp only at c1 c2 c3 c4
  generalize write64 m.mem (0 + UInt64.ofNat 0x10000D28) 1 = M1 at c3 W1 C1
  have r4 : m1.reg 4 = m.reg 4 - 8 := by rw [c2, upd_eq]
  have u1 : m.reg 4 - 8 - 16 = m.reg 4 - 24 := by rw [sub_sub']; rfl
  have u2 : m.reg 4 - 8 - 24 = m.reg 4 - 32 := by rw [sub_sub']; rfl
  have g : ∀ p, p ≠ 4 → m1.reg p = m.reg p := fun p hp => by rw [c2, upd_ne hp]
  have W2 := Win.noh hr8 (UInt64.ofNat (a + 12 + 5)) (by omega) W1
  rw [← c3] at W2
  refine (pop_runB hB (m := m1) he hbe (by rw [c1, ← hek]) (W2.2.2.2 hB) (by rw [W2.1, hL]; rfl) h5
    (by rw [r4]; omega) (by rw [r4]; omega) (by rw [r4]; exact hr8)
    (by rw [r4, u_s8]; exact hr16) (by rw [r4, u1]; exact hr24)
    (by rw [r4, u2]; exact hr32)).trans fun m2 ⟨a1, a2, a3, a4, a5⟩ => ?_
  rw [r4, u_a8] at a2
  rw [c3, r4, read64_write64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at a1
  rw [c3, r4, u_s8, u1, u2, g 0 (by decide), g 10 (by decide), g 11 (by decide)] at a4
  refine stepH hd hb (by rw [lClB]; omega) (gC17 _ _ _) a1 ⟨_, .storeAbsI⟩ fun m3 hx => ?_
  cases hx
  refine .done ⟨rfl, funext fun p => ?_, a5.trans (c4.trans hz), ?_, ?_⟩
  · by_cases p4 : p = 4
    · subst p4; exact a2
    · show m2.reg p = _; rw [a3 p p4, g p p4]
  · show Chg _ _ _ _ (write64 m2.mem hTrans 0)
    rw [a4, hTrans0]
    exact C1.trans ((Chg.w4 _ _ h32 _ _ _ _).trans ((popM_chg _ _ _ _ _).trans (xt_chg _ _ _ _ hB (by omega))))
  · show Win _ _ (write64 m2.mem hTrans 0)
    rw [a4, hTrans0]
    refine Win.xt hB (by rw [List.length_dropLast]; omega) (popM_win h5 hL ?_) (.inr (.inl rfl))
    exact Win.noh hr32 _ (by omega) (Win.noh hr24 _ (by omega) (Win.noh hr16 _ (by omega) (Win.noh hr8 _ (by omega) W1)))

section fetches
variable (h : Nat) (r : List UInt8) (k : Int)
set_option maxHeartbeats 1000000
theorem gL0 : fetch h ((longjmpB k).drop 0 ++ r) = some (.storeAbsI hTrans 1, 12) := rfl
theorem gL12 : fetch h ((longjmpB k).drop 12 ++ r) = some (.storeAbsI hSkip 0, 12) := rfl
theorem gL24 : fetch h ((longjmpB k).drop 24 ++ r) = some (.movImm 1 hArmed, 10) := rfl
theorem gL34 : fetch h ((longjmpB k).drop 34 ++ r) = some (.load 2 1 0, 3) := rfl
theorem gL37 : fetch h ((longjmpB k).drop 37 ++ r) = some (.storeAbs hScratch 2, 8) := rfl
theorem gL45 : fetch h ((longjmpB k).drop 45 ++ r) = some (.load 2 1 8, 4) := rfl
theorem gL49 : fetch h ((longjmpB k).drop 49 ++ r) = some (.storeAbs (hScratch + 8) 2, 8) := rfl
theorem gL57 : fetch h ((longjmpB k).drop 57 ++ r) = some (.load 2 1 16, 4) := rfl
theorem gL61 : fetch h ((longjmpB k).drop 61 ++ r) = some (.storeAbs (hScratch + 16) 2, 8) := rfl
theorem gL69 : fetch h ((longjmpB k).drop 69 ++ r) = some (.load 2 1 24, 4) := rfl
theorem gL73 : fetch h ((longjmpB k).drop 73 ++ r) = some (.storeAbs (hScratch + 24) 2, 8) := rfl
theorem gL81 (hk : rel32 k) : fetch h ((longjmpB k).drop 81 ++ r) = some (.call (((h + 5 : Nat) : Int) + k), 5) := by
  rw [show (longjmpB k).drop 81 ++ r = eCallTo k ++ ((longjmpB k).drop 86 ++ r) from rfl]; exact fetch_call _ _ hk.1 hk.2
theorem gL86 : fetch h ((longjmpB k).drop 86 ++ r) = some (.loadAbs 2 (hScratch + 16), 8) := rfl
theorem gL94 : fetch h ((longjmpB k).drop 94 ++ r) = some (.loadAbs 5 (hScratch + 8), 8) := rfl
theorem gL102 : fetch h ((longjmpB k).drop 102 ++ r) = some (.loadAbs 3 (hScratch + 24), 8) := rfl
theorem gL110 : fetch h ((longjmpB k).drop 110 ++ r) = some (.loadAbs 4 hScratch, 8) := rfl
theorem gL118 : fetch h ((longjmpB k).drop 118 ++ r) = some (.storeAbsI hTrans 0, 12) := rfl
theorem gL130 : fetch h ((longjmpB k).drop 130 ++ r) = some (.movImmZ 0 0xDEAD1009, 5) := rfl
theorem gL135 : fetch h ((longjmpB k).drop 135 ++ r) = some (.jmpReg 2, 2) := rfl
end fetches
theorem lLjB (k : Int) : (longjmpB k).length = 137 := by
  unfold longjmpB; simp only [List.length_append]; rfl

set_option maxHeartbeats 2000000 in
/-- `longjmp` with `L` (`j + 2` frames) in the handler stack: as `longjmp_run`. -/
theorem longjmp_runB (hB : bareM = true) {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = longjmpB k ++ rest) (hb : base ≤ a) (ha : a + 86 < 2 ^ 64)
    (he : code.drop (e - base) = hPopB ++ rest') (hbe : base ≤ e) (hek : (((a + 86 : Nat) : Int) + k).toNat = e)
    {m : X} (hm : m.rip = a) (hz : m.fs = 0) {j : Nat} {L : List Hfr} {f : Hfr} (hL : L.length = j + 2) (h5 : j < 512)
    (hW : Win 0 L m.mem) (hf : L.getLast? = some f)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH 0 (m.reg 4 - 8)) (hr16 : NoH 0 (m.reg 4 - 16))
    (hr24 : NoH 0 (m.reg 4 - 24)) (hr32 : NoH 0 (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = f.ip.toNat ∧ m'.reg 4 = f.rsp ∧ m'.reg 5 = f.rbp ∧
      m'.reg 0 = tWord ∧ (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 3 → p ≠ 4 → p ≠ 5 → m'.reg p = m.reg p) ∧ m'.fs = 0 ∧
      Chg 0 ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧ Win 0 L.dropLast m'.mem) m := by
  have hor := hFr_bare hB
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have lt := toNat_lt64 (m.reg 4)
  refine stepH hd hb (by rw [lLjB]; omega) (gL0 _ _ _) hm ⟨_, .storeAbsI⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL12 _ _ _) rfl ⟨_, .storeAbsI⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL24 _ _ _) rfl ⟨_, .movImm⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL34 _ _ _) rfl ⟨_, .load⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL37 _ _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL45 _ _ _) rfl ⟨_, .load⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL49 _ _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL57 _ _ _) rfl ⟨_, .load⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL61 _ _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL69 _ _ _) rfl ⟨_, .load⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL73 _ _ _) rfl ⟨_, .storeAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL81 _ _ _ hk) rfl ⟨_, .call (hek ▸ hne)⟩ fun m1 hx => ?_
  obtain ⟨c1, c2, c3, c4⟩ := exec_call' hx
  clear hx
  have W0 : Win 0 L (write64 (write64 m.mem (0 + UInt64.ofNat 0x10000D28) 1) (0 + UInt64.ofNat 0x10000D20) 0) :=
    Win.xt hB (by omega) (Win.xt hB (by omega) hW (.inr (.inl rfl))) (.inr (.inr ⟨rfl, rfl⟩))
  have C0 : Chg 0 ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem (write64 (write64 m.mem (0 + UInt64.ofNat 0x10000D28) 1) (0 + UInt64.ofNat 0x10000D20) 0) :=
    (xt_chg _ _ _ _ hB (by omega)).trans (xt_chg _ _ _ _ hB (by omega))
  have hS : m1.mem = write64 (saveM 0 (write64 (write64 m.mem (0 + UInt64.ofNat 0x10000D28) 1) (0 + UInt64.ofNat 0x10000D20) 0)) (m.reg 4 - 8) (UInt64.ofNat (a + 86)) := by
    rw [c3]
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, UInt64.add_zero, hArmed_eq, hArmed8, hArmed16, hArmed24, hTrans0, hSkip0,
      hScratch_eq, hScratch8, hScratch16, hScratch24, saveM, addL8, addL16, addL24, Nat.add_assoc, Nat.reduceAdd, z_add]
  generalize write64 (write64 m.mem (0 + UInt64.ofNat 0x10000D28) 1) (0 + UInt64.ofNat 0x10000D20) 0 = M0 at W0 C0 hS
  have r4 : m1.reg 4 = m.reg 4 - 8 := by rw [c2]; simp only [upd, ↓reduceIte, Nat.reduceEqDiff]
  have g : ∀ p, p ≠ 1 → p ≠ 2 → p ≠ 4 → m1.reg p = m.reg p := by
    intro p h1 h2 h4; rw [c2]; simp only [upd, h1, h2, h4, ↓reduceIte]
  have f1 : m1.fs = m.fs := c4
  have u1 : m.reg 4 - 8 - 16 = m.reg 4 - 24 := by rw [sub_sub']; rfl
  have u2 : m.reg 4 - 8 - 24 = m.reg 4 - 32 := by rw [sub_sub']; rfl
  have W1 := Win.save (by omega) W0
  have W2 := Win.noh hr8 (UInt64.ofNat (a + 86)) (by omega) W1
  rw [← hS] at W2
  refine (pop_runB hB (m := m1) he hbe (by rw [c1, ← hek]) (W2.2.2.2 hB) (by rw [W2.1, hL]; rfl) h5
    (by rw [r4]; omega) (by rw [r4]; omega) (by rw [r4]; exact hr8)
    (by rw [r4, u_s8]; exact hr16) (by rw [r4, u1]; exact hr24)
    (by rw [r4, u2]; exact hr32)).trans fun m2 ⟨a1, a2, a3, a4, a5⟩ => ?_
  rw [r4, u_a8] at a2
  rw [hS, r4, read64_write64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha] at a1
  rw [hS, r4, u_s8, u1, u2] at a4
  have hScr : frameAt m2.mem (0 + UInt64.ofNat 0x10000C10) = f := by
    rw [a4, popM_frame, frameAt_noh hr32 _ _ (fun i hi => by unfold hByte; omega) (by omega),
      frameAt_noh hr24 _ _ (fun i hi => by unfold hByte; omega) (by omega),
      frameAt_noh hr16 _ _ (fun i hi => by unfold hByte; omega) (by omega),
      frameAt_noh hr8 _ _ (fun i hi => by unfold hByte; omega) (by omega), saveM_frame, ← hArmed_eq]
    exact W0.2.2.1 f hf
  have i16 : read64 m2.mem (hScratch + 16) = f.ip := congrArg Hfr.ip hScr
  have i8 : read64 m2.mem (hScratch + 8) = f.rbp := congrArg Hfr.rbp hScr
  have i0 : read64 m2.mem hScratch = f.rsp := congrArg Hfr.rsp hScr
  refine stepH hd hb (by rw [lLjB]; omega) (gL86 _ _ _) a1 ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL94 _ _ _) rfl ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL102 _ _ _) rfl ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL110 _ _ _) rfl ⟨_, .loadAbs⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL118 _ _ _) rfl ⟨_, .storeAbsI⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL130 _ _ _) rfl ⟨_, .movImmZ⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lLjB]; omega) (gL135 _ _ _) rfl ⟨_, .jmpReg (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine .done ⟨?_, ?_, ?_, rfl, fun p p0 p1 p2 p3 p4 p5 => ?_, a5.trans (f1.trans hz), ?_, ?_⟩
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, i16]
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, i0]
  · simp only [upd, ↓reduceIte, Nat.reduceEqDiff, i8]
  · simp only [upd, p0, p2, p3, p4, p5, ↓reduceIte]; rw [a3 p p4, g p p1 p2 p4]
  · show Chg _ _ _ _ (write64 m2.mem hTrans 0)
    rw [a4, hTrans0]
    exact C0.trans ((saveM_chg _ _ _ _).trans ((Chg.w4 _ _ h32 _ _ _ _).trans ((popM_chg _ _ _ _ _).trans (xt_chg _ _ _ _ hB (by omega)))))
  · show Win _ _ (write64 m2.mem hTrans 0)
    rw [a4, hTrans0]
    exact Win.xt hB (by rw [List.length_dropLast]; omega) (popM_win h5 hL (Win.noh hr32 _ (by omega) (Win.noh hr24 _ (by omega)
      (Win.noh hr16 _ (by omega) (Win.noh hr8 _ (by omega) W1))))) (.inr (.inl rfl))

/-- The resume point: R11, R10, RCX popped. -/
theorem sj_tailB {code rest : List UInt8} {base a : Nat} {k : Int} (hd : code.drop (a - base) = setjmpB k ++ rest)
    (hb : base ≤ a) {m3 : X} (hm : m3.rip = a + 76) :
    Reaches code base (fun m' => m'.rip = a + 81 ∧ m'.reg 4 = m3.reg 4 + 8 + 8 + 8 ∧
      m'.reg 11 = read64 m'.mem (m3.reg 4) ∧ m'.reg 10 = read64 m'.mem (m3.reg 4 + 8) ∧
      m'.reg 1 = read64 m'.mem (m3.reg 4 + 8 + 8) ∧
      (∀ p, p ≠ 1 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m'.reg p = m3.reg p) ∧ m'.mem = m3.mem ∧ m'.fs = m3.fs) m3 := by
  refine stepH hd hb (by rw [lSjB]; omega) (gS76 _ _ _) hm ⟨_, .pop (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS78 _ _ _) rfl ⟨_, .pop (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS80 _ _ _) rfl ⟨_, .pop (by decide)⟩ fun m1 hx => ?_
  cases hx
  refine .done ⟨rfl, ?_, ?_, ?_, ?_, fun p p1 p4 p10 p11 => ?_, rfl, rfl⟩
  all_goals first
    | simp only [upd, ↓reduceIte, Nat.reduceEqDiff]; done
    | simp only [upd, ↓reduceIte, p1, p4, p10, p11]

set_option maxHeartbeats 4000000 in
/-- `setjmp` with `L` (`d + 1` frames, `d` under 512) in the handler stack, on the way in: as `setjmp_run`. -/
theorem setjmp_runB (hB : bareM = true) {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = setjmpB k ++ rest) (hb : base ≤ a) (ha : a + 81 < 2 ^ 64)
    (he : code.drop (e - base) = hPushB ++ rest') (hbe : base ≤ e) (hek : (((a + 22 : Nat) : Int) + k).toNat = e)
    {m : X} (hm : m.rip = a) (hz : m.fs = 0) {d : Nat} {L : List Hfr} (hL : L.length = d + 1) (h5 : d < 512)
    (hW : Win 0 L m.mem)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH 0 (m.reg 4 - 8)) (hr16 : NoH 0 (m.reg 4 - 16))
    (hr24 : NoH 0 (m.reg 4 - 24)) (hr32 : NoH 0 (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = a + 81 ∧ m'.reg = upd m.reg 0 nilWord ∧ m'.fs = 0 ∧
      Chg 0 ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧
      Win 0 (L ++ [⟨m.reg 4 - 24, m.reg 5, UInt64.ofNat (a + 76)⟩]) m'.mem) m := by
  have hor := hFr_bare hB
  have lt := toNat_lt64 (m.reg 4)
  have e8 := sub8_toNat (r := m.reg 4) (by omega)
  have e16 : (m.reg 4 - 16).toNat = (m.reg 4).toNat - 16 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have e24 : (m.reg 4 - 24).toNat = (m.reg 4).toNat - 24 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have e32 : (m.reg 4 - 32).toNat = (m.reg 4).toNat - 32 := by simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  refine stepH hd hb (by rw [lSjB]; omega) (gS0 _ _ _) hm ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS1 _ _ _) rfl ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS3 _ _ _) rfl ⟨_, .push⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS5 _ _ _) rfl ⟨_, .storeAbsI⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS17 _ _ _ hk) rfl ⟨_, .call (hek ▸ hne)⟩ fun m1 hx => ?_
  obtain ⟨c1, c2, c3, c4⟩ := exec_call' hx
  clear hx
  -- the three words, then the mark, then the return address
  have hS : m1.mem = write64 (write64 (write64 (write64 (write64 m.mem (m.reg 4 - 8) (m.reg 1)) (m.reg 4 - 16) (m.reg 10))
      (m.reg 4 - 24) (m.reg 11)) (0 + UInt64.ofNat 0x10000D28) 1) (m.reg 4 - 32) (UInt64.ofNat (a + 22)) := by
    rw [c3]; simp only [upd, ↓reduceIte, Nat.reduceEqDiff, u_s8, u_s16, u_s24, Nat.add_assoc, Nat.reduceAdd, hTrans0]
  have r4 : m1.reg 4 = m.reg 4 - 32 := by rw [c2]; simp only [upd, ↓reduceIte, u_s8, u_s16, u_s24]
  have g : ∀ p, p ≠ 4 → m1.reg p = m.reg p := by intro p h4; rw [c2]; simp only [upd, h4, ↓reduceIte]
  have f1 : m1.fs = m.fs := c4
  have W1 : Win 0 L m1.mem := by
    rw [hS]
    exact Win.noh hr32 _ (by omega) (Win.xt hB (by omega) (Win.noh hr24 _ (by omega)
      (Win.noh hr16 _ (by omega) (Win.noh hr8 _ (by omega) hW))) (.inr (.inl rfl)))
  have C1 : Chg 0 ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m1.mem := by
    rw [hS]
    exact (((((Chg.w _ _ _ (by omega) (by omega) (by omega)).trans (Chg.w _ _ _ (by omega) (by omega) (by omega))).trans
      (Chg.w _ _ _ (by omega) (by omega) (by omega))).trans (xt_chg _ _ _ _ hB (by omega))).trans (Chg.w _ _ _ (by omega) (by omega) (by omega)))
  have hM : ∀ b, (∀ i, i < 8 → hByte (b + i)) → b < 2 ^ 40 → ∀ {M : Nat → UInt8} {v x : UInt64}, NoH 0 x →
      read64 (write64 M (0 + UInt64.ofNat b) v) x = read64 M x := fun b hh hb M v x hx =>
    hx.read (Chg.h 0 0 0 M v hh hb) (fun _ _ => .inr (Nat.zero_le _))
  have hT : ∀ i, i < 8 → hByte (0x10000D28 + i) := fun i hi => by unfold hByte; omega
  have s24 : read64 m1.mem (m.reg 4 - 24) = m.reg 11 := by
    rw [hS, rd_other _ _ (by omega) (by omega) (by omega), hM _ hT (by omega) hr24, read64_write64]
  have s16 : read64 m1.mem (m.reg 4 - 16) = m.reg 10 := by
    rw [hS, rd_other _ _ (by omega) (by omega) (by omega), hM _ hT (by omega) hr16, rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  have s8 : read64 m1.mem (m.reg 4 - 8) = m.reg 1 := by
    rw [hS, rd_other _ _ (by omega) (by omega) (by omega), hM _ hT (by omega) hr8, rd_other _ _ (by omega) (by omega) (by omega),
      rd_other _ _ (by omega) (by omega) (by omega), read64_write64]
  have s32 : read64 m1.mem (m.reg 4 - 32) = UInt64.ofNat (a + 22) := by rw [hS, read64_write64]
  clear hS c3
  refine (push_runB hB (m := m1) he hbe (by rw [c1, ← hek]) (by have := W1.1; rw [z_add, hL] at this; exact this) h5
    (by rw [r4]; exact hr32)).trans fun m2 ⟨a1, a2, a3, a4, a5⟩ => ?_
  rw [r4, s32, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at a1
  rw [r4, u_a32] at a2
  obtain ⟨f, hf⟩ := getLast_of_len hL
  have W2 : Win 0 (L ++ [f]) m2.mem := by
    have w := pushM_win h5 hL W1 hf
    rcases a4 with h | h
    · rw [h]; exact w
    · rw [h]; exact Win.xt hB (by rw [List.length_append]; simp only [List.length_singleton]; omega) w (.inl rfl)
  have C2 : ∀ lo hi, Chg 0 lo hi m1.mem m2.mem := fun lo hi => by
    rcases a4 with h | h
    · rw [h]; exact pushM_chg _ _ _ _ h5
    · rw [h]; exact (pushM_chg _ _ _ _ h5).trans (xt_chg _ _ _ _ hB (by omega))
  clear a4
  have g2 : ∀ p, p ≠ 0 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m2.reg p = m.reg p := fun p p0 p4 p10 p11 => by
    rw [a3 p p0 p4 p10 p11, g p p4]
  refine stepH hd hb (by rw [lSjB]; omega) (gS22 _ _ _) a1 ⟨_, .movImm⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS32 _ _ _) rfl ⟨_, .store⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS35 _ _ _) rfl ⟨_, .store⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS39 _ _ _) rfl ⟨_, .store⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS43 _ _ _) rfl ⟨_, .leaRip⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS50 _ _ _) rfl ⟨_, .store⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS54 _ _ _) rfl ⟨_, .storeAbsI⟩ fun m1 hx => ?_
  cases hx
  refine stepH hd hb (by rw [lSjB]; omega) (gS66 _ _ _) rfl ⟨_, .movImm⟩ fun m1 hx => ?_
  cases hx
  have hl : ((((a + 43 : Nat) : Int) + 7 + 26)).toNat = a + 76 := by omega
  refine (sj_tailB hd hb ?_).trans fun m' h' => ?_
  · rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  have hMf : m'.mem = write64 (armM 0 m2.mem (m.reg 4 - 24) (m.reg 5) (m.reg 3) (UInt64.ofNat (a + 76))) (0 + UInt64.ofNat 0x10000D28) 0 := by
    rw [b7]; show write64 _ _ _ = _
    simp only [upd, ↓reduceIte, Nat.reduceEqDiff, UInt64.add_zero, a2, hl, hTrans0,
      g2 5 (by decide) (by decide) (by decide) (by decide), g2 3 (by decide) (by decide) (by decide) (by decide)]
    simp only [hArmed8, hArmed16, hArmed24, hArmed_eq, armM, z_add]
    rfl
  simp only [upd, ↓reduceIte, Nat.reduceEqDiff, a2, u_a24, u_a16, u_a8] at b2 b3 b4 b5
  have Cm : ∀ lo hi, Chg 0 lo hi m1.mem m'.mem := fun lo hi => by
    rw [hMf]; exact (C2 _ _).trans ((armM_chg _ _ _ _ _ _ _ _).trans (xt_chg _ _ _ _ hB (by omega)))
  refine .done ⟨b1, funext fun p => ?_, b8.trans (a5.trans (f1.trans hz)), C1.trans (Cm _ _), ?_⟩
  · by_cases p0 : p = 0
    · subst p0; rw [b6 0 (by decide) (by decide) (by decide) (by decide)]; simp [upd]
    by_cases p1 : p = 1
    · subst p1; rw [b5, NoH.read hr8 (Cm 0 0) (fun _ _ => .inr (Nat.zero_le _)), s8]; simp [upd]
    by_cases p10 : p = 10
    · subst p10; rw [b4, NoH.read hr16 (Cm 0 0) (fun _ _ => .inr (Nat.zero_le _)), s16]; simp [upd]
    by_cases p11 : p = 11
    · subst p11; rw [b3, NoH.read hr24 (Cm 0 0) (fun _ _ => .inr (Nat.zero_le _)), s24]; simp [upd]
    by_cases p4 : p = 4
    · subst p4; rw [b2]; simp [upd]
    rw [b6 p p1 p4 p10 p11]
    simp only [upd, p0, p1, ↓reduceIte]
    rw [g2 p p0 p4 p10 p11]
  · rw [hMf]
    exact Win.xt hB (by rw [List.length_append]; simp only [List.length_singleton]; omega) (Win.arm (by omega) W2 _ _ _ _) (.inr (.inl rfl))

/-! ## Either build's -/

theorem lSjM (k : Int) : (setjmpM k).length = sjR + 5 := by unfold setjmpM sjR; cases bareM <;> rfl

theorem setjmp_runM {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = setjmpM k ++ rest) (hb : base ≤ a) (ha : a + (sjR + 5) < 2 ^ 64)
    (he : code.drop (e - base) = hPushM ++ rest') (hbe : base ≤ e) (hek : ((a : Int) + sjC + k).toNat = e)
    {m : X} (hm : m.rip = a) (hz : bareM = true → m.fs = 0) {d : Nat} {L : List Hfr} (hL : L.length = d + 1) (h5 : d < 512)
    (hW : Win m.fs L m.mem)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH m.fs (m.reg 4 - 8)) (hr16 : NoH m.fs (m.reg 4 - 16))
    (hr24 : NoH m.fs (m.reg 4 - 24)) (hr32 : NoH m.fs (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = a + (sjR + 5) ∧ m'.reg = upd m.reg 0 nilWord ∧ m'.fs = m.fs ∧
      Chg m.fs ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧
      Win m.fs (L ++ [⟨m.reg 4 - 24, m.reg 5, UInt64.ofNat (a + sjR)⟩]) m'.mem) m := by
  cases hB : bareM with
  | false =>
    simp only [sjR, sjC, setjmpM, hPushM, hB, Bool.false_eq_true, if_false] at hd ha he hek ⊢
    exact setjmp_run hB hk hne hd hb (by omega) he hbe (by omega) hm hL h5 hW h32 hr8 hr16 hr24 hr32
  | true =>
    have hz := hz hB
    simp only [sjR, sjC, setjmpM, hPushM, hB, if_true] at hd ha he hek ⊢
    rw [hz] at hW hr8 hr16 hr24 hr32 ⊢
    exact setjmp_runB hB hk hne hd hb (by omega) he hbe (by omega) hm hz hL h5 hW h32 hr8 hr16 hr24 hr32

theorem sj_tailM {code rest : List UInt8} {base a : Nat} {k : Int} (hd : code.drop (a - base) = setjmpM k ++ rest)
    (hb : base ≤ a) {m3 : X} (hm : m3.rip = a + sjR) :
    Reaches code base (fun m' => m'.rip = a + (sjR + 5) ∧ m'.reg 4 = m3.reg 4 + 8 + 8 + 8 ∧
      m'.reg 11 = read64 m'.mem (m3.reg 4) ∧ m'.reg 10 = read64 m'.mem (m3.reg 4 + 8) ∧
      m'.reg 1 = read64 m'.mem (m3.reg 4 + 8 + 8) ∧
      (∀ p, p ≠ 1 → p ≠ 4 → p ≠ 10 → p ≠ 11 → m'.reg p = m3.reg p) ∧ m'.mem = m3.mem ∧ m'.fs = m3.fs) m3 := by
  cases hB : bareM with
  | false => simp only [sjR, setjmpM, hB, Bool.false_eq_true, if_false] at hd hm ⊢; exact sj_tail hd hb hm
  | true => simp only [sjR, setjmpM, hB, if_true] at hd hm ⊢; exact sj_tailB hd hb hm

theorem clear_runM {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = clearM k ++ rest) (hb : base ≤ a) (ha : a + (clearM k).length < 2 ^ 64)
    (he : code.drop (e - base) = hPopM ++ rest') (hbe : base ≤ e) (hek : ((a : Int) + clC + k).toNat = e)
    {m : X} (hm : m.rip = a) (hz : bareM = true → m.fs = 0) {j : Nat} {L : List Hfr} (hL : L.length = j + 2) (h5 : j < 512)
    (hW : Win m.fs L m.mem)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH m.fs (m.reg 4 - 8)) (hr16 : NoH m.fs (m.reg 4 - 16))
    (hr24 : NoH m.fs (m.reg 4 - 24)) (hr32 : NoH m.fs (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = a + (clearM k).length ∧ m'.reg = m.reg ∧ m'.fs = m.fs ∧
      Chg m.fs ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧ Win m.fs L.dropLast m'.mem) m := by
  cases hB : bareM with
  | false =>
    simp only [clC, clearM, hPopM, hB, Bool.false_eq_true, if_false] at hd ha he hek ⊢
    exact (clear_run hB hk hne hd hb ha he hbe (by omega) hm (by rw [hW.1, hL]; rfl) h5 h32 hr8 hr16 hr24 hr32).mono
      fun m' ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, a4, a5 L hL hW⟩
  | true =>
    have hz := hz hB
    simp only [clC, clearM, hPopM, hB, if_true] at hd ha he hek ⊢
    rw [hz] at hW hr8 hr16 hr24 hr32 ⊢
    exact clear_runB hB hk hne hd hb ha he hbe (by omega) hm hz hL h5 hW h32 hr8 hr16 hr24 hr32

theorem longjmp_runM {code rest rest' : List UInt8} {base a e : Nat} {k : Int} (hk : rel32 k) (hne : e ≠ gcA)
    (hd : code.drop (a - base) = longjmpM k ++ rest) (hb : base ≤ a) (ha : a + (longjmpM k).length < 2 ^ 64)
    (he : code.drop (e - base) = hPopM ++ rest') (hbe : base ≤ e) (hek : ((a : Int) + ljC + k).toNat = e)
    {m : X} (hm : m.rip = a) (hz : bareM = true → m.fs = 0) {j : Nat} {L : List Hfr} {f : Hfr} (hL : L.length = j + 2) (h5 : j < 512)
    (hW : Win m.fs L m.mem) (hf : L.getLast? = some f)
    (h32 : 32 ≤ (m.reg 4).toNat) (hr8 : NoH m.fs (m.reg 4 - 8)) (hr16 : NoH m.fs (m.reg 4 - 16))
    (hr24 : NoH m.fs (m.reg 4 - 24)) (hr32 : NoH m.fs (m.reg 4 - 32)) :
    Reaches code base (fun m' => m'.rip = f.ip.toNat ∧ m'.reg 4 = f.rsp ∧ m'.reg 5 = f.rbp ∧
      m'.reg 0 = tWord ∧ (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 3 → p ≠ 4 → p ≠ 5 → m'.reg p = m.reg p) ∧ m'.fs = m.fs ∧
      Chg m.fs ((m.reg 4).toNat - 32) (m.reg 4).toNat m.mem m'.mem ∧ Win m.fs L.dropLast m'.mem) m := by
  cases hB : bareM with
  | false =>
    simp only [ljC, longjmpM, hPopM, hB, Bool.false_eq_true, if_false] at hd ha he hek ⊢
    have := lLj k
    exact longjmp_run hB hk hne hd hb (by omega) he hbe (by omega) hm hL h5 hW hf h32 hr8 hr16 hr24 hr32
  | true =>
    have hz := hz hB
    simp only [ljC, longjmpM, hPopM, hB, if_true] at hd ha he hek ⊢
    have := lLjB k
    rw [hz] at hW hr8 hr16 hr24 hr32 ⊢
    exact longjmp_runB hB hk hne hd hb (by omega) he hbe (by omega) hm hz hL h5 hW hf h32 hr8 hr16 hr24 hr32

end Mvmproof
