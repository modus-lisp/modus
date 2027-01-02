import Mvmproof.Proofs.AskRun

/-!
# What is asked of the outside, run

The kernels around `cpuid`, the instructions a run ends at, `clone` as the parent has it, and the
signals' set-up.
-/
namespace Mvmproof
variable [Gca]

variable {κ : Nat → Ans} {code : List UInt8} {base a b : Nat} {m : X} {l : List KEv}

/-! ## `cpuid` -/

theorem fetch_cpuid (a : Nat) (r : List UInt8) : fetch a (0x0F :: 0xA2 :: r) = some (.cpuid, 2) := by
  have h1 : decode a (0x0F :: 0xA2 :: r) = none := by first | rfl | (cases r <;> rfl)
  have h2 : decodeX a (0x0F :: 0xA2 :: r) = none := by first | rfl | (cases r <;> rfl)
  have h3 : decodeSse (0x0F :: 0xA2 :: r) = none := by
    cases r with
    | nil => rfl
    | cons m t =>
      have e : decodeSseR 0 false 0 0 0 (0x0F :: 0xA2 :: m :: t) = none := by
        by_cases h : m.toNat / 64 = 3 <;> simp [decodeSseR, h]
        intros; cases t <;> rfl
      exact congrArg (Option.map fun (i, n) => (Instr.sse i, n)) e
  have h4 : decodeBlk (0x0F :: 0xA2 :: r) = none := by first | rfl | (cases r <;> rfl)
  unfold fetch; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; dsimp only; rw [h4]; rfl

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {R : Nat → UInt64}

/-- The CPU answered. -/
theorem cpuid_hk {b0 : Bases} {L0 : List KEv} {lf : UInt64} (h0 : R 0 &&& 0xFFFFFFFF = lf) (h1 : R 1 = 0) :
    HK κ a cpuidT (Kp b0 L0 (SAt sp M cap (R, st))) (Kp b0 (.cpu (.id lf 0) :: L0) (SAt sp M cap
      (upd (upd (upd (upd R 3 ((κ L0.length).reg 3 &&& 0xFFFFFFFF)) 2 ((κ L0.length).reg 2 &&& 0xFFFFFFFF)) 1 ((κ L0.length).reg 1 &&& 0xFFFFFFFF))
        0 ((κ L0.length).reg 0 &&& 0xFFFFFFFF), st))) := by
  intro code rest base hb hd m L hm ⟨hs, h2, hL⟩
  subst hL
  refine ReachesK.cpu (q := .id lf 0) ⟨by omega, by rw [hm, hd]; exact fetch_cpuid _ _, ?_, ?_⟩ fun aux => .done ⟨by show m.rip + 2 = _; rw [hm]; rfl, ?_, h2, rfl⟩
  · rw [hs.regs 0 (by decide)]; exact h0.symm
  · rw [show m.reg 1 = 0 from (hs.regs 1 (by decide)).trans h1]; rfl
  · exact (((hs.reg (m' := { m with reg := upd m.reg 3 ((κ L.length).reg 3 &&& 0xFFFFFFFF) }) (by decide) rfl rfl).reg
      (m' := { m with reg := upd (upd m.reg 3 ((κ L.length).reg 3 &&& 0xFFFFFFFF)) 2 ((κ L.length).reg 2 &&& 0xFFFFFFFF) }) (by decide) rfl rfl).reg
      (m' := { m with reg := upd (upd (upd m.reg 3 ((κ L.length).reg 3 &&& 0xFFFFFFFF)) 2 ((κ L.length).reg 2 &&& 0xFFFFFFFF)) 1 ((κ L.length).reg 1 &&& 0xFFFFFFFF) }) (by decide) rfl rfl).reg
      (m' := m.told (κ L.length) aux (.id lf 0)) (by decide) rfl rfl

theorem low32 (x : UInt64) : x.toUInt32.toUInt64 = x &&& 0xFFFFFFFF := by
  apply u64_eq
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- A short `je`. -/
theorem je8 {rest : List UInt8} {n : UInt8} {k : Nat} (hf : ∀ h r, fetch h (0x74 :: n :: r) = some (.jcc .e ((h + 2 : Nat) + (k : Int)), 2)) (hb : base ≤ a)
    (hd : code.drop (a - base) = [0x74, n] ++ rest) (hm : m.rip = a) :
    Reaches code base (fun m' => m' = { m with rip := if m.zf then a + 2 + k else a + 2 }) m :=
  Reaches.atF hm hb (by rw [hd]; exact hf _ _) ⟨_, .jcc⟩ fun m' h => by
    cases h
    refine .done ?_
    show { m with rip := if m.zf then (((a + 2 : Nat) : Int) + k).toNat else a + 2 } = _
    rw [show (((a + 2 : Nat) : Int) + (k : Int)).toNat = a + 2 + k by omega]

theorem Hoare.and32 {c : List UInt8} {d : Nat} {w : UInt32} (hf : ∀ h r, fetch h (c ++ r) = some (.and32 d w, c.length)) (hd : d ≠ 4) :
    Hoare c (SAt sp M cap (R, st)) (SAt sp M cap (upd R d ((R d).toUInt32 &&& w).toUInt64, st)) :=
  Hoare.one hf fun m next h => ⟨⟨_, .and32⟩, fun m' h' => by
    cases h'
    exact ⟨rfl, h.reg hd (by rw [← show m.reg d = R d from h.regs d hd]; rfl) rfl⟩⟩

/-- Bit 16 to bit 31. -/
theorem bit_h (hc : 8 * cap ≤ sp.toNat) :
    Hoare id2Bit (SAt sp M cap (R, st)) (fun m' => ∃ w, w &&& 0xFFFFFFFF = (let w := (R 0).toUInt32
      if w &&& 0x10000 = 0 then w else w &&& 0xFFFF ||| 0x80000000).toUInt64 ∧ SAt sp M cap (upd R 0 w, st) m') := by
  intro code rest base a hb hd m hm hp
  have hd : code.drop (a - base) = [0xA9, 0x00, 0x00, 0x01, 0x00] ++ ([0x74, 0x0A] ++ ([0x25, 0xFF, 0xFF, 0x00, 0x00] ++ ([0x0D, 0x00, 0x00, 0x00, 0x80] ++ rest))) := hd
  refine step1 (i := .test32I 0x10000) hm hb hd (fun _ _ => rfl) ⟨_, .test32I⟩ fun m1 h => ?_
  have hz : m1.zf = ((R 0).toUInt32 &&& 0x10000 == 0) := by
    cases h; show ((m.reg 0).toUInt32 &&& 0x10000 == 0) = _; rw [hp.regs 0 (by decide)]
  have s1 := hp.same (m' := m1) (by cases h; rfl) (by cases h; rfl)
  have r1 : m1.rip = a + 5 := by cases h; rfl
  clear h
  have hd1 : code.drop (a + 5 - base) = _ := drop_at hb hd
  refine (je8 (k := 10) (fun _ _ => rfl) (by omega) hd1 r1).trans fun m2 h => ?_
  have s2 := s1.same (m' := m2) (by rw [h]) (by rw [h])
  have r2 : m2.rip = if m1.zf then a + 5 + 2 + 10 else a + 5 + 2 := by rw [h]
  clear h
  rw [hz] at r2
  by_cases h0 : (R 0).toUInt32 &&& 0x10000 = 0
  · refine .done ⟨by rw [r2, h0]; rfl, R 0, ?_, s2.regEq fun p _ => congrFun (upd_self R 0) p⟩
    dsimp only; rw [ite_eq_left h0, low32]
  · rw [show ((R 0).toUInt32 &&& 0x10000 == 0) = false from beq_eq_false_iff_ne.mpr h0] at r2
    have hd2 : code.drop (a + 5 + 2 - base) = _ := drop_at (by omega) hd1
    refine (Hoare.and32 (c := [0x25, 0xFF, 0xFF, 0x00, 0x00]) (d := 0) (w := 0xFFFF) (fun _ _ => rfl) (by decide) code _ base _ (by omega) hd2 m2 r2 s2).trans fun m3 ⟨r3, s3⟩ => ?_
    have hd3 := drop_at (by omega) hd2
    refine (Hoare.or32 (c := [0x0D, 0x00, 0x00, 0x00, 0x80]) (d := 0) (w := 0x80000000) (fun _ _ => rfl) (by decide) code rest base _ (by omega) hd3 m3 r3 s3).mono
      fun m4 ⟨r4, s4⟩ => ⟨by rw [r4]; rfl, _, ?_, s4.regEq fun p _ => (congrFun (upd_upd _ _ _ _) p).symm⟩
    dsimp only
    rw [ite_eq_right h0, upd_eq, ← low32, UInt32.toUInt32_toUInt64, UInt32.toUInt32_toUInt64]
end

/-- The registers `cpuid` leaves. -/
def tellR (R : Nat → UInt64) (an : Ans) : Nat → UInt64 :=
  upd (upd (upd (upd R 3 (an.reg 3 &&& 0xFFFFFFFF)) 2 (an.reg 2 &&& 0xFFFFFFFF)) 1 (an.reg 1 &&& 0xFFFFFFFF)) 0 (an.reg 0 &&& 0xFFFFFFFF)

theorem mask2 (x : UInt64) : x &&& 0xFFFFFFFF &&& 0xFFFFFFFF = x &&& 0xFFFFFFFF := by rw [UInt64.and_assoc]; rfl

/-- The registers after the choice: R9 is EAX, or EBX, ECX, EDX for R8 = 1, 2, 3; then RAX that. -/
def selR (R : Nat → UInt64) : Nat → UInt64 :=
  let R1 := upd R 9 (R 0 &&& 0xFFFFFFFF)
  let R2 := upd R1 9 ((if R1 8 = 1 then R1 3 else R1 9) &&& 0xFFFFFFFF)
  let R3 := upd R2 9 ((if R2 8 = 2 then R2 1 else R2 9) &&& 0xFFFFFFFF)
  let R4 := upd R3 9 ((if R3 8 = 3 then R3 2 else R3 9) &&& 0xFFFFFFFF)
  upd R4 0 (R4 9 &&& 0xFFFFFFFF)

theorem selR_kept {R : Nat → UInt64} {p : Nat} (p0 : p ≠ 0) (p9 : p ≠ 9) : selR R p = R p := by
  simp only [selR, upd, p0, p9, ↓reduceIte]

theorem sel_val {R : Nat → UInt64} {an : Ans} {v : UInt64} (h8 : R 8 = sarW v 1) :
    selR (tellR R an) 0 = an.reg (idReg false v) &&& 0xFFFFFFFF := by
  simp only [selR, tellR, upd, idReg, Nat.reduceEqDiff, ↓reduceIte, h8, Bool.false_eq_true]
  by_cases h3 : sarW v 1 = 3
  · rw [h3]; simp [mask2]
  by_cases h2 : sarW v 1 = 2
  · rw [h2]; simp [mask2]
  by_cases h1 : sarW v 1 = 1
  · rw [h1]; simp [mask2]
  simp [h1, h2, h3, mask2]

/-- As `dec`, for an instruction of 2 or 3 bytes that a longer form begins like. -/
macro "dec2 " n:term : tactic => `(tactic| refine .cons $n (by decide) (fun _ r => by rcases r with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> rfl) ?_)

theorem sel_h {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {R : Nat → UInt64} (hc : 8 * cap ≤ sp.toNat) :
    Hoare id2Sel (SAt sp M cap (R, st)) (SAt sp M cap (selR R, st)) := by
  have e : id2Sel = [0x41, 0x89, 0xC1] ++ (([0x49, 0x83, 0xF8, 0x01] ++ [0x44, 0x0F, 0x44, 0xCB]) ++ (([0x49, 0x83, 0xF8, 0x02] ++ [0x44, 0x0F, 0x44, 0xC9]) ++
    (([0x49, 0x83, 0xF8, 0x03] ++ [0x44, 0x0F, 0x44, 0xCA]) ++ [0x44, 0x89, 0xC8]))) := rfl
  rw [e]
  exact (sl_hoare (is := [.mov32 9 0]) (by dec2 3; exact .nil) hc rfl).seq
    ((Hoare.sel (k := 1) (s := 3) (fun _ _ => rfl) (fun _ _ => rfl) (by decide)).seq
    ((Hoare.sel (k := 2) (s := 1) (fun _ _ => rfl) (fun _ _ => rfl) (by decide)).seq
    ((Hoare.sel (k := 3) (s := 2) (fun _ _ => rfl) (fun _ _ => rfl) (by decide)).seq
    (sl_hoare (is := [.mov32 0 9]) (by dec2 3; exact .nil) hc rfl))))

theorem id2Pre_ev (sp : UInt64) (R : Nat → UInt64) {st : List UInt64} (h : st.length = 8) : slRun sp 12 [.push 3, .shImm .sar 0 1, .shImm .sar 2 1] (R, st) =
    some (upd (upd R 0 (sarW (R 0) 1)) 2 (sarW (R 2) 1), R 3 :: st) := by
  simp [slRun, slStep, h, sarW, Sh.val, upd]

theorem id_hk1 {d s i v n : Nat} {m0 : X} {L0 : List KEv} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) (hv : ∀ u ∈ [s, i, v, n], okReg u) :
    ∃ l, emitCpu (.id true d s i v n) = l ++ storeV d 0 ∧ HK κ a l (Kp m0.sb L0 (SAt (m0.reg 4) m0.mem 12 (m0.reg, [])))
      (Kp m0.sb (.cpu (.id (idLeaf true (vget m0 i)) 0) :: L0) (SAt (m0.reg 4) m0.mem 12
        (upd m0.reg 0 (((κ L0.length).reg (idReg true (vget m0 v)) &&& 0xFFFFFFFF) <<< 1), []))) := by
  refine ⟨_, rfl, ((kn_open hc hs hv).hk).seq ?_⟩
  generalize hR : knR m0.reg (vget m0 s) (vget m0 i) (vget m0 v) (vget m0 n) = R
  have k3 : R 3 = m0.reg 3 := by rw [← hR]; exact knR_kept (by decide) (by decide) (by decide) (by decide)
  have x0 : R 0 = vget m0 i := by rw [← hR]; simp [knR, upd]
  have x2 : R 2 = vget m0 v := by rw [← hR]; simp [knR, upd]
  have kp : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → R p = m0.reg p := fun p p0 p1 p2 p6 => by rw [← hR]; exact knR_kept p0 p1 p2 p6
  have ls : (knS m0.reg).length = 8 := rfl
  refine HK.seq (HK.seq (Hoare.hk (sl_hoare (is := [.push 3, .movImmZ 0 1, .xor32 1 1]) (x' := (upd (upd R 0 1) 1 0, R 3 :: knS m0.reg))
    (show Dec id1Pre _ by unfold id1Pre; dec) hc (by simp [slRun, slStep, ls, upd, xor0])))
    (HK.seq (cpuid_hk (R := upd (upd R 0 1) 1 0) (lf := 1) (by simp [upd]) (by simp [upd])) (Hoare.hk (Q := SAt (m0.reg 4) m0.mem 12 (upd (upd (tellR (upd (upd R 0 1) 1 0) (κ L0.length)) 0 ((κ L0.length).reg 1 &&& 0xFFFFFFFF)) 3 (R 3), knS m0.reg))
      (sl_hoare (is := [.mov32 0 1, .pop 3]) (show Dec id1Post _ by unfold id1Post; dec2 2; dec) hc ?_)))) (Hoare.hk (kn_close hc ?_ ?_))
  · simp [slRun, slStep, tellR, upd, mask2]
  · rfl
  · intro p p4 p0 p1 p2 p6 p7 p8 p9 p10 p11
    simp only [tellR, upd, p0, p1, p2, ↓reduceIte]
    split
    · rename_i h; rw [h]; exact k3
    · exact kp p p0 p1 p2 p6

theorem id_hk2 {d s i v n : Nat} {m0 : X} {L0 : List KEv} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) (hv : ∀ u ∈ [s, i, v, n], okReg u) :
    ∃ l, emitCpu (.id false d s i v n) = l ++ storeV d 0 ∧ HK κ a l (Kp m0.sb L0 (SAt (m0.reg 4) m0.mem 12 (m0.reg, [])))
      (Kp m0.sb (.cpu (.id (idLeaf false (vget m0 i)) 0) :: L0) (SAt (m0.reg 4) m0.mem 12
        (upd m0.reg 0 (((κ L0.length).reg (idReg false (vget m0 v)) &&& 0xFFFFFFFF) <<< 1), []))) := by
  refine ⟨_, rfl, ((kn_open hc hs hv).hk).seq ?_⟩
  generalize hR : knR m0.reg (vget m0 s) (vget m0 i) (vget m0 v) (vget m0 n) = R
  have k3 : R 3 = m0.reg 3 := by rw [← hR]; exact knR_kept (by decide) (by decide) (by decide) (by decide)
  have x0 : R 0 = vget m0 i := by rw [← hR]; simp [knR, upd]
  have x2 : R 2 = vget m0 v := by rw [← hR]; simp [knR, upd]
  have kp : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → R p = m0.reg p := fun p p0 p1 p2 p6 => by rw [← hR]; exact knR_kept p0 p1 p2 p6
  have ls : (knS m0.reg).length = 8 := rfl
  generalize hS : upd (upd R 0 (sarW (R 0) 1)) 2 (sarW (R 2) 1) = S
  have s0 : S 0 = sarW (vget m0 i) 1 := by rw [← hS, ← x0]; simp [upd]
  have s2 : S 2 = sarW (vget m0 v) 1 := by rw [← hS, ← x2]; simp [upd]
  have s3 : S 3 = R 3 := by rw [← hS]; simp [upd]
  have sp : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → S p = m0.reg p := fun p p0 p1 p2 p6 => by
    rw [← hS, upd_ne p2, upd_ne p0]; exact kp p p0 p1 p2 p6
  have h1 : Hoare id2Pre (SAt (m0.reg 4) m0.mem 12 (R, knS m0.reg)) (SAt (m0.reg 4) m0.mem 12 (S, R 3 :: knS m0.reg)) :=
    sl_hoare (is := [.push 3, .shImm .sar 0 1, .shImm .sar 2 1]) (show Dec id2Pre _ by unfold id2Pre; dec) hc (hS ▸ id2Pre_ev _ _ rfl)
  let S2 : UInt64 → Nat → UInt64 := fun w => upd (upd (upd S 0 w) 8 (S 2)) 1 0
  have h2 : Hoare (id2Bit ++ id2Go) (SAt (m0.reg 4) m0.mem 12 (S, R 3 :: knS m0.reg)) (fun m => ∃ w, w &&& 0xFFFFFFFF = idLeaf false (vget m0 i) ∧
      SAt (m0.reg 4) m0.mem 12 (S2 w, R 3 :: knS m0.reg) m) := by
    refine (bit_h hc).seq ?_
    intro code rest base a hb hd m hm ⟨w, e, h⟩
    refine (sl_hoare (l := id2Go) (is := [.movRR 8 2, .xor32 1 1]) (x' := (S2 w, R 3 :: knS m0.reg)) (by unfold id2Go; dec) hc ?_ code rest base a hb hd m hm h).mono fun m' ⟨r, h⟩ => ⟨r, w, ?_, h⟩
    · simp [slRun, slStep, xor0, upd_ne, S2]
    · rw [e, s0]; simp only [idLeaf, Bool.false_eq_true, ↓reduceIte]
  refine HK.seq (HK.seq ((h1.seq h2).hk.conseq (fun _ _ h => h) fun m L ⟨⟨w, e, h⟩, h1, h2⟩ => (⟨w, e, h, h1, h2⟩ : ∃ w, w &&& 0xFFFFFFFF = idLeaf false (vget m0 i) ∧
      Kp m0.sb L0 (SAt (m0.reg 4) m0.mem 12 (S2 w, R 3 :: knS m0.reg)) m L))
    (HK.ex (Q := fun m L => ∃ w, Kp m0.sb (.cpu (.id (idLeaf false (vget m0 i)) 0) :: L0) (SAt (m0.reg 4) m0.mem 12
      (upd (selR (tellR (S2 w) (κ L0.length))) 3 (R 3), knS m0.reg)) m L) fun w => ?_)) (HK.ex fun w => Hoare.hk (kn_close hc ?_ ?_))
  · intro code rest base hb hd m L hm ⟨e, h⟩
    refine ((HK.seq (cpuid_hk (R := S2 w) (by rw [← e]; simp [S2, upd]) (by simp [S2, upd])) (Hoare.hk ((sel_h hc).seq
      (sl_hoare (l := id2Post) (is := [.pop 3]) (by unfold id2Post; dec) hc rfl)))) code rest base hb hd m L hm h).mono fun m' L' ⟨r, h⟩ => ⟨r, w, h⟩
  · rw [upd_ne (by decide)]
    exact sel_val (by simp [S2, upd, s2])
  · intro p p4 p0 p1 p2 p6 p7 p8 p9 p10 p11
    by_cases p3 : p = 3
    · subst p3; rw [upd_eq]; exact k3
    rw [upd_ne p3, selR_kept p0 p9]
    simp only [tellR, S2, upd, p0, p1, p2, p3, p8, ↓reduceIte]
    exact sp p p0 p1 p2 p6

/-- `cpuid`'s kernels but for the store of the result. -/
theorem id_hk {one : Bool} {d s i v n : Nat} {m0 : X} {L0 : List KEv} (hc : 8 * 12 ≤ (m0.reg 4).toNat) (hs : SlotsUp m0) (hv : ∀ u ∈ [s, i, v, n], okReg u) :
    ∃ l, emitCpu (.id one d s i v n) = l ++ storeV d 0 ∧ HK κ a l (Kp m0.sb L0 (SAt (m0.reg 4) m0.mem 12 (m0.reg, [])))
      (Kp m0.sb (.cpu (.id (idLeaf one (vget m0 i)) 0) :: L0) (SAt (m0.reg 4) m0.mem 12
        (upd m0.reg 0 (((κ L0.length).reg (idReg one (vget m0 v)) &&& 0xFFFFFFFF) <<< 1), []))) := by
  cases one with
  | true => exact id_hk1 hc hs hv
  | false => exact id_hk2 hc hs hv

/-! ## The kernels and the clock on the program's state -/

section
variable {c : Ctx} {K : Nat → Bool} {A : Act}

theorem noWr (O : UInt64 → Prop) (r : UInt64) : Wr O { ret := r } := fun _ h => absurd rfl h

theorem cpu_ok {o : CpuOp} (hok : o.ok) (hu : ∀ v ∈ o.uses, K v = false) (hA : ARep c K A m) (hz : c.room m (40 + 8 * o.extra))
    (hh : HasAt code base a (emitCpu o) b) (hm : m.rip = a) :
    ReachesK κ code base (fun m' l' => m'.rip = b ∧ m'.sb = m.sb ∧ l' = .cpu (o.q A.s.reg) :: l ∧
      ARep c (kCpu o K) { A with s := (A.s.set o.dst (o.res A.s.reg (κ l.length))).clobber, w := .cpu (o.q A.s.reg) :: A.w, fp := fun _ => none } m') m l := by
  cases o with
  | clock tp =>
    exact (clock_run hh hm (hA.sp40 hz)).mono fun m' l' ⟨r, e, el, h⟩ => ⟨r, e, el, (hA.clock hz h).mono fun v _ hk => by
      simp only [kCpu, CpuOp.dst] at hk
      by_cases h16 : v = 16
      · simp [h16]
      · simpa [h16] using hk⟩
  | id one d s i v n =>
    obtain ⟨hd', h1, h2, h3, h4⟩ := hok
    have hv : ∀ u ∈ [s, i, v, n], okReg u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨h1, h2, h3, h4⟩
    have hrsp : 8 * 12 ≤ (m.reg 4).toNat := by have hz : c.room m 96 := hz; unfold Env.room at hz; omega
    obtain ⟨hb, rfl, rest, hd⟩ := hh
    obtain ⟨T, e, hT⟩ := id_hk (κ := κ) (a := a) (one := one) (d := d) (L0 := l) hrsp hA.slotsUp hv
    rw [e, List.append_assoc] at hd
    refine (hT code _ base hb hd m l hm ⟨.start m 12, rfl, rfl⟩).trans fun m1 l1 ⟨r1, hS, b1, e1⟩ => ?_
    subst e1
    have q1 : idLeaf one (vget m i) = idLeaf one (A.s.reg i) := by
      cases one with
      | true => simp only [idLeaf, ↓reduceIte]
      | false => rw [hA.regs i h2 (hu i (by simp [CpuOp.uses]))]
    have q2 : idReg one (vget m v) = idReg one (A.s.reg v) := by
      cases one with
      | true => simp only [idReg, ↓reduceIte]
      | false => rw [hA.regs v h3 (hu v (by simp [CpuOp.uses]))]
    rw [q1]
    rw [q2] at hS
    generalize hx : ((κ l.length).reg (idReg one (A.s.reg v)) &&& 0xFFFFFFFF) <<< 1 = x at hS
    have r0 : m1.reg 0 = x := (hS.regs 0 (by decide)).trans (upd_eq m.reg 0 x)
    have hB : ARep c (fun u => K u || u == 16) { A with s := ⟨A.s.reg, none, none, A.s.mem⟩, w := .cpu ((CpuOp.id one d s i v n).q A.s.reg) :: A.w, fp := fun _ => none } m1 :=
      hA.io (n := 96) hz (an := { ret := 0 }) (r' := A.s.reg) (sb := A.sb) (noWr _ _) (fun p p0 _ => by
          by_cases p4 : p = 4
          · subst p4; have := hS.rsp; simpa using this
          · exact (hS.regs p p4).trans (upd_ne p0 _)) (fun x hx => hS.oth x (by unfold Below at hx; omega))
        (fun hk => by
          rw [hS.regs 6 (by decide)]
          show upd m.reg 0 x 6 = _
          rw [upd_ne (by decide), ← vget_phys (m := m) (show phys 0 = some 6 from rfl)]
          exact hA.regs 0 (by decide) (by simpa using hk))
        (fun hk => by simp at hk) fun u _ h16 hk => ⟨by simpa [h16] using hk, rfl⟩
    have hd2 := drop_at hb hd
    have done : ∀ {R : X → X → Prop}, Seg (storeV d 0) R → (∀ m', R m1 m' → ARep c (kCpu (.id one d s i v n) K)
          { A with s := (A.s.set d x).clobber, w := .cpu ((CpuOp.id one d s i v n).q A.s.reg) :: A.w, fp := fun _ => none } m') →
        ReachesK κ code base (fun m' l' => m'.rip = a + (emitCpu (.id one d s i v n)).length ∧ m'.sb = m.sb ∧ l' = .cpu ((CpuOp.id one d s i v n).q A.s.reg) :: l ∧
          ARep c (kCpu (.id one d s i v n) K) { A with s := (A.s.set d ((CpuOp.id one d s i v n).res A.s.reg (κ l.length))).clobber, w := .cpu ((CpuOp.id one d s i v n).q A.s.reg) :: A.w, fp := fun _ => none } m') m1
            (.cpu (.id (idLeaf one (A.s.reg i)) 0) :: l) := fun h1 h2 =>
      (h1 code rest base _ (by omega) hd2 m1 r1).keepX.monoK fun m' ⟨⟨q1, q2⟩, f⟩ => ⟨by rw [q1, e, List.length_append]; omega, f.sb.trans b1, rfl, by
        rw [show (CpuOp.id one d s i v n).res A.s.reg (κ l.length) = x from hx]; exact h2 m' q2⟩
    cases hpd : phys d with
    | some p =>
      by_cases p0 : p = 0
      · subst p0
        refine done (R := fun m m' => m' = m) (by rw [show storeV d 0 = [] by simp [storeV, hpd]]; exact Seg.nil) fun m' e => ?_
        subst e
        exact hB.setRegF hpd (by rw [← r0, upd_self]) rfl
      · refine done (by rw [show storeV d 0 = eMovRR p 0 by simp [storeV, hpd, p0]]; exact seg_movRR (phys_lt hpd) (by decide)) fun m' e => ?_
        exact hB.setRegF hpd (by rw [e, ← r0]) (by rw [e])
    | none =>
      refine done (seg_storeScratch_spilled hd' hpd) fun m' e => ?_
      exact hB.setSlot (d := d) (w := x) (phys_none hd' hpd) (by rw [e]) (by rw [e]; show write64 m1.mem (vslot m1 d) (m1.reg 0) = write64 m1.mem (vslot m1 d) x; rw [r0]) (by rw [e]; rfl)

/-! ## Where a run ends -/

/-- The machine is at the instruction `o`. -/
def StopAt (code : List UInt8) (base : Nat) (o : Stop) (m : X) : Prop :=
  base ≤ m.rip ∧ (∃ i len, fetch m.rip (code.drop (m.rip - base)) = some (i, len) ∧ o.ins i) ∧ ∀ w, o = .trap w → m.reg 0 = w

/-- At one the CPU refuses it stays. -/
theorem StopAt.stays {o : Stop} (h : StopAt code base o m) (ho : o ≠ .collect) {l' : List KEv} {m' : X} : ¬ StepK κ code base m l m' l' := by
  obtain ⟨_, ⟨i, len, hf, hi⟩, _⟩ := h
  refine StepK.refused hf ?_
  cases o with
  | hlt => exact .inl hi
  | cli => exact .inr (.inl hi)
  | sti => exact .inr (.inr (.inl hi))
  | trap w => exact .inr (.inr (.inr ⟨_, hi⟩))
  | collect => exact absurd rfl ho

/-- As `dd`: whatever follows. -/
macro "any_rest " r:ident : tactic => `(tactic| (rcases $r:ident with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> rfl))

theorem fetch_hlt (h : Nat) (r : List UInt8) : fetch h (0xF4 :: r) = some (.hlt, 1) := by any_rest r
theorem fetch_cli (h : Nat) (r : List UInt8) : fetch h (0xFA :: r) = some (.cli, 1) := by any_rest r
theorem fetch_sti (h : Nat) (r : List UInt8) : fetch h (0xFB :: r) = some (.sti, 1) := by any_rest r
theorem fetch_int (h : Nat) (r : List UInt8) : fetch h (0xCD :: 0x30 :: r) = some (.int 0x30, 2) := by any_rest r

theorem stop_ok {o : Stop} (hA : ARep c K A m) (hh : ∃ g : List UInt8, (g.length = 4 ∧ (o = .collect → CallsGc a g)) ∧ HasAt code base a (stopT g o) b) (hm : m.rip = a) :
    Reaches code base (fun m' => StopAt code base o m' ∧ (∀ v p, phys v = some p → kStop o K v = false → m'.reg p = A.s.reg v) ∧
      ∀ x, c.O x → m'.mem x.toNat = A.s.mem x.toNat) m := by
  obtain ⟨g, ⟨hg, hgc⟩, hb, _, rest, hd⟩ := hh
  have hr : ∀ v p, phys v = some p → K v = false → m.reg p = A.s.reg v := fun v p hp hk => by
    rw [← vget_phys hp]
    exact hA.regs v (by unfold phys at hp; unfold okReg; split at hp <;> first | omega | cases hp) hk
  have hM : ∀ x, c.O x → m.mem x.toNat = A.s.mem x.toNat := fun x hx => hA.heap x hx.1 hx.2
  have h0 : ∀ {i : Instr} {n : Nat}, fetch a (stopT g o ++ rest) = some (i, n) → o.ins i → (∀ w, o ≠ .trap w) → kStop o K = K →
      Reaches code base (fun m' => StopAt code base o m' ∧ (∀ v p, phys v = some p → kStop o K v = false → m'.reg p = A.s.reg v) ∧
        ∀ x, c.O x → m'.mem x.toNat = A.s.mem x.toNat) m := fun h1 h2 h3 h4 =>
    .done ⟨⟨by omega, ⟨_, _, by rw [hm, hd]; exact h1, h2⟩, fun w e => absurd e (h3 w)⟩, by rw [h4]; exact hr, hM⟩
  cases o with
  | hlt => exact h0 (fetch_hlt _ _) rfl (fun _ e => nomatch e) rfl
  | cli => exact h0 (fetch_cli _ _) rfl (fun _ e => nomatch e) rfl
  | sti => exact h0 (fetch_sti _ _) rfl (fun _ e => nomatch e) rfl
  | collect =>
    obtain ⟨t, ht, hA⟩ := hgc rfl
    exact h0 (i := .call t) (n := 5) (by rw [show stopT g .collect = 0xE8 :: g ++ [0x4C, 0x89, 0xFE] from rfl, List.append_assoc]; exact ht _) ⟨_, rfl, hA⟩ (fun _ e => nomatch e) rfl
  | trap w =>
    have hd : code.drop (a - base) = eMovImm 0 w ++ ([0xCD, 0x30] ++ rest) := by rw [hd]; exact List.append_assoc ..
    refine (seg_movImm (r := 0) (by decide) w code _ base a hb hd m hm).mono fun m1 ⟨r1, e⟩ => ?_
    have hd1 := drop_at hb hd
    refine ⟨⟨by omega, ⟨_, _, by rw [r1, hd1]; exact fetch_int _ _, rfl⟩, fun w' e' => by cases e'; rw [e]; exact upd_eq m.reg 0 w⟩, fun v p hp hk => ?_, fun x hx => by rw [e]; exact hM x hx⟩
    simp only [kStop, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
    rw [e]
    show upd m.reg 0 w p = _
    rw [upd_ne (fun e => hk.2 (phys_zero (by rw [hp, e])))]
    exact hr v p hp hk.1

/-! ## `clone` -/

/-- RCX and R11 anything. -/
theorem ARep.junkS {K' : Nat → Bool} {m' : X} (h : ARep c K A m) (hk : ∀ v, okReg v → K' v = false → K v = false ∧ v ≠ 5 ∧ v ≠ 8)
    (hr : ∀ p, p ≠ 1 → p ≠ 11 → m'.reg p = m.reg p) (hm : m'.mem = m.mem) (hc : A.s.cc = none) (hv : A.s.v = none) : ARep c K' A m' := by
  have r4 := hr 4 (by decide) (by decide)
  have r5 := hr 5 (by decide) (by decide)
  have r13 := hr 13 (by decide) (by decide)
  refine ⟨fun v hv hk' => ?_, ⟨fun _ h => (nomatch hc.symm.trans h), fun _ h => (nomatch hv.symm.trans h)⟩, r5 ▸ h.bp, r4 ▸ h.geo, r4 ▸ h.low, h.top, h.hi,
    by rw [hm]; exact h.heap, by rw [r4, hm]; exact h.stk, by rw [hm]; exact h.slots, by rw [hm]; exact h.rbx,
    by rw [hm]; exact h.up, h.args, fun w hw => by rw [r13]; exact h.cenv w hw, by rw [hm]; exact h.hw⟩
  obtain ⟨hkv, h5, h8⟩ := hk v hv hk'
  rw [← h.regs v hv hkv]
  unfold vget vslot
  cases e : phys v with
  | some p => exact hr p (fun q => h5 (phys_one (q ▸ e))) (fun q => h8 (phys_inj (q ▸ e) (show phys 8 = some 11 from rfl)))
  | none => simp only; rw [hm, r5]

/-- What a line of the program's starts from. -/
def ARep.env (h : ARep c K A m) {n : Nat} (hz : c.room m (8 * n)) : KEnv where
  O := c.O
  Sk := c.Sk
  fs := c.fs
  V := c.V
  M0 := m.mem
  Mp := A.s.mem
  sb := m.sb
  sp := m.reg 4
  cap := n
  hc := by unfold Env.room at hz; omega
  off := fun _ ha => h.sOut hz ha.1
  ag := fun x hx => h.heap x hx.1 hx.2

theorem KSt.of {E : KEnv} {x : SL} {w : List Ev} {L : List KEv} (h : SAt E.sp E.M0 E.cap x m) (hs : m.sb = E.sb) (hl : LogOk E.O E.Sk E.fs E.V w L) : KSt E x (E.Mp, w) m L :=
  ⟨{ ret := 0 }, noWr _ _, rfl, h, hs, hl⟩

/-- `test r8, r8 ; je ; or edi, 0x80000`: the bit for a window, if there is one. -/
theorem or_h {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {R : Nat → UInt64} (h7 : R 7 = cloneFlags) :
    Hoare cloneOr (SAt sp M cap (R, st)) (SAt sp M cap (upd R 7 (cloneFl (R 8)), st)) := by
  intro code rest base a hb hd m hm hp
  have hd : code.drop (a - base) = [0x4D, 0x85, 0xC0] ++ ([0x74, 0x06] ++ ([0x81, 0xCF, 0x00, 0x00, 0x08, 0x00] ++ rest)) := hd
  refine step1 (i := .test 8 8) hm hb hd (fun _ _ => rfl) ⟨_, .test⟩ fun m1 h => ?_
  have s1 := hp.same (m' := m1) (by cases h; rfl) (by cases h; rfl)
  have r1 : m1.rip = a + 3 := by cases h; rfl
  have z1 : m1.zf = (R 8 == 0) := by
    cases h
    show (Alu.flags .and (m.reg 8) (m.reg 8)).1 = _
    simp only [Alu.flags, Alu.val, UInt64.and_self]
    rw [hp.regs 8 (by decide)]
  clear h
  have hd1 : code.drop (a + 3 - base) = _ := drop_at hb hd
  refine (je8 (k := 6) (fun _ _ => rfl) (by omega) hd1 r1).trans fun m2 h => ?_
  have s2 := s1.same (m' := m2) (by rw [h]) (by rw [h])
  have r2 : m2.rip = if m1.zf then a + 3 + 2 + 6 else a + 3 + 2 := by rw [h]
  clear h
  cases hz : m1.zf with
  | true =>
    rw [hz] at r2
    have h8 : R 8 = 0 := by rw [hz] at z1; exact eq_of_beq z1.symm
    refine .done ⟨r2, s2.regEq fun p _ => ?_⟩
    simp only [upd]; split
    · rename_i h; rw [h, h7, h8]; rfl
    · rfl
  | false =>
    rw [hz] at r2
    have hd2 : code.drop (a + 3 + 2 - base) = _ := drop_at (by omega) hd1
    refine (Hoare.or32 (c := [0x81, 0xCF, 0x00, 0x00, 0x08, 0x00]) (d := 7) (w := 0x80000) (fun _ _ => rfl) (by decide) code rest base _ (by omega) hd2 m2 r2 s2).mono
      fun m4 ⟨r4, s4⟩ => ⟨r4, s4.regEq fun p _ => ?_⟩
    have h8 : R 8 ≠ 0 := by rw [hz] at z1; exact beq_eq_false_iff_ne.mp z1.symm
    rw [h7]
    simp only [upd]; split
    · unfold cloneFl; rw [if_neg h8]; decide
    · rfl

def clonePreI : List Instr := [.push 6, .push 7, .push 8, .push 9, .push 2, .push 10, .push 3, .push 5, .movRR 3 6, .shImm .sar 3 1, .movRR 6 7,
  .shImm .sar 6 1, .movRR 2 8, .shImm .sar 2 1, .movRR 10 2, .movImmZ 7 0x350F00]
theorem clonePre_dec : Dec clonePre clonePreI := by unfold clonePre; dec
def clonePostI : List Instr := [.alu .add 0 0, .movRR 6 0, .pop 5, .pop 3, .pop 10, .pop 2, .pop 9, .pop 8, .pop 7, .aluImm .add 4 8]
theorem clonePost_dec : Dec clonePost clonePostI := by unfold clonePost; dec

/-- The registers at the call, and the words pushed. -/
def clR (R : Nat → UInt64) (t : UInt64) : Nat → UInt64 :=
  upd (upd (upd (upd (upd (upd (upd R 3 (sarW (R 6) 1)) 6 (sarW (R 7) 1)) 2 (sarW (R 8) 1)) 10 (sarW (R 8) 1)) 7 (cloneFl t)) 8 t) 0 56
def clS (R : Nat → UInt64) : List UInt64 := [R 5, R 3, R 10, R 2, R 9, R 8, R 7, R 6]

theorem flagsZ : (0x350F00 : UInt32).toUInt64 = cloneFlags := by decide

theorem clonePre_ev' (sp : UInt64) (R : Nat → UInt64) (k : UInt32) : slRun sp 8 [.push 6, .push 7, .push 8, .push 9, .push 2, .push 10, .push 3, .push 5, .movRR 3 6,
    .shImm .sar 3 1, .movRR 6 7, .shImm .sar 6 1, .movRR 2 8, .shImm .sar 2 1, .movRR 10 2, .movImmZ 7 k] (R, []) =
    some (upd (upd (upd (upd (upd (upd (upd (upd R 3 (R 6)) 3 (sarW (R 6) 1)) 6 (R 7)) 6 (sarW (R 7) 1)) 2 (R 8)) 2 (sarW (R 8) 1)) 10 (sarW (R 8) 1)) 7 k.toUInt64, clS R) := rfl

theorem clr_swap (Q : Nat → UInt64) (a b t : UInt64) (p : Nat) : upd (upd (upd (upd Q 7 a) 8 t) 7 b) 0 56 p = upd (upd (upd Q 7 b) 8 t) 0 56 p := by
  simp only [upd]
  by_cases h0 : p = 0
  · simp only [h0, ↓reduceIte]
  by_cases h7 : p = 7
  · simp [h7]
  simp only [h0, h7, ↓reduceIte]

theorem clonePre_ev (sp : UInt64) (R : Nat → UInt64) : ∃ R1, slRun sp 8 clonePreI (R, []) = some (R1, clS R) ∧ R1 7 = cloneFlags ∧
    ∀ t p, upd (upd (upd R1 8 t) 7 (cloneFl t)) 0 56 p = clR R t p := by
  refine ⟨_, clonePre_ev' sp R _, flagsZ, fun t p => ?_⟩
  rw [flagsZ]
  unfold clR
  rw [upd_upd, upd_upd, upd_upd]
  exact clr_swap _ _ _ _ _

theorem clonePost_ev (sp : UInt64) (R : Nat → UInt64) (t cx r11 w : UInt64) : ∃ R1, slRun sp 8 clonePostI (upd (upd (upd (clR R t) 1 cx) 11 r11) 0 w, clS R) = some (R1, []) ∧
    ∀ p, upd (upd (upd (upd R 1 cx) 11 r11) 0 (w + w)) 6 (w + w) p = R1 p := by
  refine ⟨_, rfl, fun p => ?_⟩
  by_cases h : p = 0
  · subst h; rfl
  by_cases h : p = 1
  · subst h; rfl
  by_cases h : p = 2
  · subst h; rfl
  by_cases h : p = 3
  · subst h; rfl
  by_cases h : p = 5
  · subst h; rfl
  by_cases h : p = 6
  · subst h; rfl
  by_cases h : p = 7
  · subst h; rfl
  by_cases h : p = 8
  · subst h; rfl
  by_cases h : p = 9
  · subst h; rfl
  by_cases h : p = 10
  · subst h; rfl
  by_cases h : p = 11
  · subst h; rfl
  simp only [upd, clR, *, ↓reduceIte]

theorem clone_ok (hA : ARep c K A m) (hz : c.room m 64) (hu : ∀ v, v < 3 → K v = false) (hst : sarW (A.s.reg 1) 1 ≠ 0) (hlg : LogOk c.O c.Sk c.fs c.V A.w l)
    (hret : (κ A.w.length).ret ≠ 0) (hOt : ∀ i : Nat, i < 8 → c.O (cloneTls + i.toUInt64)) (hO : Wr c.O (κ A.w.length))
    (hh : HasAt code base a cloneT b) (hm : m.rip = a) :
    ReachesK κ code base (fun m' l' => m'.rip = b ∧ m'.sb = m.sb ∧ LogOk c.O c.Sk c.fs c.V (.callW 56 (cloneArgs A.s.reg (read64 A.s.mem cloneTls)) A.s.mem :: A.w) l' ∧
      ARep c (kClone K) { A with s := ⟨(fun v => if v = 0 ∨ v = 16 then (κ A.w.length).ret + (κ A.w.length).ret else A.s.reg v), none, none, (κ A.w.length).put A.s.mem⟩, w := .callW 56 (cloneArgs A.s.reg (read64 A.s.mem cloneTls)) A.s.mem :: A.w, fp := fun _ => none } m') m l := by
  have hz' : c.room m (8 * 8) := hz
  have hg : ∀ v p, phys v = some p → v < 3 → m.reg p = A.s.reg v := fun v p hp hv => by
    rw [← vget_phys hp]; exact hA.regs v (by unfold okReg; omega) (hu v hv)
  have x7 := hg 1 7 rfl (by decide)
  have x8 := hg 2 8 rfl (by decide)
  have ht := hA.rdO hOt
  have hc : 8 * 8 ≤ (m.reg 4).toNat := by unfold Env.room at hz; omega
  obtain ⟨hb, rfl, rest, hd⟩ := hh
  let S : Nat → UInt64 := clR m.reg (read64 m.mem cloneTls)
  let st : List UInt64 := clS m.reg
  have h1 : Hoare (clonePre ++ (cloneLd ++ (cloneOr ++ cloneNr))) (SAt (m.reg 4) m.mem 8 (m.reg, [])) (SAt (m.reg 4) m.mem 8 (S, st)) := by
    obtain ⟨R1, e1, e7, eR⟩ := clonePre_ev (m.reg 4) m.reg
    exact (sl_hoare clonePre_dec hc e1).seq ((Hoare.loadA (d := 8) (w := cloneTls) (fun _ _ => rfl) (by decide) (hA.wout hz' hOt)).seq ((or_h (by simp [upd, e7])).seq
        ((sl_hoare (is := [.movImmZ 0 56]) (by unfold cloneNr; dec) hc rfl).conseq (fun _ h => h) fun m h => h.regEq fun p _ => (eR _ p).symm)))
  have h2 : HK κ (a + (clonePre ++ (cloneLd ++ (cloneOr ++ cloneNr))).length) syscallT (Kp m.sb l (SAt (m.reg 4) m.mem 8 (S, st))) _ :=
    (KSt.ask (κ := κ) (E := hA.env hz') (R := S) (st := st) (y := (A.s.mem, A.w)) (nr := 56) (args := cloneArgs A.s.reg (read64 A.s.mem cloneTls)) rfl (by decide) (by decide)
      (by
        unfold KCall.comes
        have : sarW (m.reg 7) 1 ≠ 0 := by rw [x7]; exact hst
        simp [kcallR, S, clR, upd, this, hret])
      ⟨fun i v h => by
        rcases i with _ | _ | _ | _ | _ | i <;> simp [cloneArgs] at h <;> subst h <;> simp [KCall.arg, kcallR, S, clR, upd, x7, x8, ht],
       fun i ws h => by rcases i with _ | _ | _ | _ | _ | i <;> simp [cloneArgs] at h⟩ hO).conseq (fun m1 L ⟨h, e, el⟩ => by subst el; exact KSt.of h e hlg) (fun _ _ h => h)
  let y : (Nat → UInt8) × List Ev := askS κ (A.s.mem, A.w) 56 (cloneArgs A.s.reg (read64 A.s.mem cloneTls))
  let w := (κ A.w.length).ret
  have h3 : ∀ (cx r11 : UInt64) (a : Nat), HK κ a ((cloneTest ++ eJccTo 4 25) ++ (clonePost ++ (eJmpTo 15 ++ cloneChild)))
      (KSt (hA.env hz') (upd (upd (upd S 1 cx) 11 r11) 0 w, st) y)
      (KSt (hA.env hz') (upd (upd (upd (upd m.reg 1 cx) 11 r11) 0 (w + w)) 6 (w + w), []) y) := fun cx r11 a => by
    obtain ⟨R1, e1, eR⟩ := clonePost_ev (m.reg 4) m.reg (read64 m.mem cloneTls) cx r11 w
    exact HK.seq (Hoare.kst fun M => Hoare.tst_ne (c := cloneTest) (r := 0) (fun _ _ => rfl) (by decide) (by decide) (by decide) hret)
      (HK.seq (HK.conseq (KSt.line clonePost_dec e1) (fun _ _ h => h) fun _ _ h => h.regEq fun p _ => eR p)
        (Hoare.kst fun M => Hoare.skip (n := 15) (fun _ _ h => h.same rfl rfl) rfl (by decide)))
  have e : cloneT = (clonePre ++ (cloneLd ++ (cloneOr ++ cloneNr))) ++ (syscallT ++ ((cloneTest ++ eJccTo 4 25) ++ (clonePost ++ (eJmpTo 15 ++ cloneChild)))) := rfl
  rw [e] at hd ⊢
  refine ((h1.hk.seq (h2.seq (HK.ex fun cx => HK.ex fun r11 => (h3 cx r11 _).conseq (fun _ _ h => h)
    (Q' := fun m1 L => ∃ cx, ∃ r11, KSt (hA.env hz') (upd (upd (upd (upd m.reg 1 cx) 11 r11) 0 (w + w)) 6 (w + w), []) y m1 L) fun _ _ h => ⟨cx, r11, h⟩))) code rest base hb hd m l hm ⟨.start m 8, rfl, rfl⟩).mono
    fun m' l' ⟨r', cx, r11, an, w1, w2, hS, hs, hl⟩ => ⟨r', hs, hl, ?_⟩
  have r4 : m'.reg 4 = m.reg 4 := by have := hS.rsp; exact this.trans (UInt64.sub_zero _)
  have rg : ∀ p, p ≠ 4 → m'.reg p = upd (upd (upd (upd m.reg 1 cx) 11 r11) 0 (w + w)) 6 (w + w) p := hS.regs
  have w2 : (κ A.w.length).put A.s.mem = an.put A.s.mem := w2
  rw [w2]
  refine (hA.io (n := 64) hz (an := an) (m' := { m' with reg := upd (upd m'.reg 1 (m.reg 1)) 11 (m.reg 11) }) (K' := fun v => K v && v != 0 && v != 16)
    (r' := fun v => if v = 0 ∨ v = 16 then w + w else A.s.reg v) (sb := A.sb) w1 (fun p p0 p6 => ?_) (fun x hx => hS.oth x hx) (fun _ => ?_) (fun _ => ?_)
    fun v v0 v16 hk => ⟨by simpa [v0, v16] using hk, by simp [v0, v16]⟩).junkS (fun v _ hk => ?_) (fun p p1 p11 => ?_) rfl rfl rfl
  · by_cases p11 : p = 11
    · subst p11; rfl
    by_cases p1 : p = 1
    · subst p1; rfl
    show upd (upd m'.reg 1 (m.reg 1)) 11 (m.reg 11) p = _
    rw [upd_ne p11, upd_ne p1]
    by_cases p4 : p = 4
    · subst p4; exact r4
    rw [rg p p4, upd_ne p6, upd_ne p0, upd_ne p11, upd_ne p1]
  · exact rg 6 (by decide)
  · exact rg 0 (by decide)
  · simp only [kClone] at hk
    by_cases v0 : v = 0
    · subst v0; simp
    by_cases v16 : v = 16
    · subst v16; simp
    simpa [v0, v16, and_assoc] using hk
  · show _ = upd (upd m'.reg 1 (m.reg 1)) 11 (m.reg 11) p
    rw [upd_ne p11, upd_ne p1]

/-! ## The signals -/

/-- `lea d, [rip + _]`, at its place. -/
theorem HK.lea {c : List UInt8} {d : Nat} {t : Int} (hf : ∀ r, fetch a (c ++ r) = some (.leaRip d t, c.length)) (hd : d ≠ 4) {b0 : Bases} {L0 : List KEv} {sp : UInt64}
    {M : Nat → UInt8} {cap : Nat} {R : Nat → UInt64} {st : List UInt64} :
    HK κ a c (Kp b0 L0 (SAt sp M cap (R, st))) (Kp b0 L0 (SAt sp M cap (upd R d (UInt64.ofNat t.toNat), st))) :=
  fun code rest base hb hd' m L hm ⟨h, hs, hL⟩ => ReachesK.atF hm hb (by rw [hd']; exact hf _) ⟨_, .leaRip⟩ fun m' h' => by
    cases h'
    exact .done ⟨rfl, h.reg hd rfl rfl, hs, hL⟩

/-- Registers as at the start, but for the arguments'. -/
def Sg (E : KEnv) (R0 : Nat → UInt64) (P : (Nat → UInt64) → Prop) (st : List UInt64) (y : (Nat → UInt8) × List Ev) (m : X) (L : List KEv) : Prop :=
  ∃ R, P R ∧ (∀ p, p ≠ 0 → p ≠ 2 → p ≠ 6 → p ≠ 7 → p ≠ 8 → p ≠ 9 → p ≠ 10 → R p = R0 p) ∧ KSt E (R, st) y m L

/-- One handler. -/
theorem sig_ask {E : KEnv} {R0 : Nat → UInt64} {st : List UInt64} {y : (Nat → UInt8) × List Ev} {h r n' : UInt64} {n : UInt8}
    (hd : Dec (sigAskT n) [.movImm32 7 n', .movRR 6 4, .alu .xor 2 2, .movImm32 10 8, .movImm32 0 13]) (hl : st.length + 6 ≤ E.cap)
    (hw : Wr E.O (κ y.2.length)) :
    HK κ a (sigAskT n ++ callKeepT) (Sg E R0 (fun R => R 9 = R0 9) (h :: 0x4C000004 :: r :: 0 :: st) y)
      (Sg E R0 (fun R => R 9 = R0 9) (h :: 0x4C000004 :: r :: 0 :: st) (askS κ y 13 (sigArgs h r n'))) := by
  intro code rest base hb hd' m L hm ⟨R, h9, hR, hS⟩
  let st4 : List UInt64 := h :: 0x4C000004 :: r :: 0 :: st
  let R1 := upd (upd (upd (upd (upd R 7 n') 6 (E.sp - UInt64.ofNat (8 * st4.length))) 2 0) 10 8) 0 13
  refine ((KSt.line (x' := (R1, st4)) hd ?_).seq (KSt.askKeep (nr := 13) (args := sigArgs h r n') (by simp only [st4, List.length_cons]; omega) rfl (by decide) (by decide)
    (KCall.ok.comes rfl) ⟨fun i v h => ?_, fun i ws h => ?_⟩ hw) code rest base hb hd' m L hm hS).mono fun m' L' ⟨r', h'⟩ => ⟨r', _, ?_, fun p p0 p2 p6 p7 p8 p9 p10 => ?_, h'⟩
  · simp [slRun, slStep, R1, st4, Alu.val]
  · rcases i with _ | _ | _ | _ | i <;> simp [sigArgs] at h <;> subst h <;> simp [KCall.arg, kcallR, R1, upd]
  · rcases i with _ | _ | _ | _ | i <;> simp [sigArgs] at h
    subst h
    exact ⟨[], st, rfl, rfl⟩
  · simp [R1, upd, h9]
  · simp only [R1, upd, p0, p2, p6, p7, p10, ↓reduceIte]; exact hR p p0 p2 p6 p7 p8 p9 p10

def sigStI : List Instr := [.push 7, .push 2, .push 8, .push 10, .push 11]
theorem sigPre_dec : Dec sigPre sigStI := by unfold sigPre; dec
theorem lea1 (a : Nat) (r : List UInt8) : fetch a (sigLea1 ++ r) = some (.leaRip 0 ((a : Int) + 7 + -3120), 7) := rfl
theorem lea2 (a : Nat) (r : List UInt8) : fetch a (sigLea2 ++ r) = some (.leaRip 0 ((a : Int) + 7 + -46), 7) := rfl
theorem sigSt1_dec : Dec sigSt1 [.store 4 0 0, .storeI 4 8 0x4C000004] := by unfold sigSt1; dec; exact .cons 9 (by decide) (fun _ _ => rfl) .nil
theorem sigSt2_dec : Dec sigSt2 [.store 4 16 0, .storeI 4 24 0] := by unfold sigSt2; dec; exact .cons 9 (by decide) (fun _ _ => rfl) .nil
theorem sigMap_dec : Dec sigMap [.store 4 24 9, .xor32 7 7, .movImmZ 6 0x10000, .movImmZ 2 3, .movImmZ 10 0x22, .movImm32 8 0xFFFFFFFFFFFFFFFF, .xor32 9 9, .movImmZ 0 9] := by
  unfold sigMap; dec
theorem sigAlt_dec : Dec sigAlt [.store 4 0 0, .storeI 4 8 0, .storeI 4 16 0x10000, .movRR 7 4, .xor32 6 6, .movImmZ 0 131] := by
  unfold sigAlt; dec; refine .cons 9 (by decide) (fun _ _ => rfl) ?_; refine .cons 9 (by decide) (fun _ _ => rfl) ?_; dec
theorem sigPost_dec : Dec sigPost [.load 9 4 24, .aluImm .add 4 32, .pop 11, .pop 10, .pop 8, .pop 2, .pop 7, .movRR 6 15] := by unfold sigPost; dec

/-- The words pushed. -/
def sigSt (R0 : Nat → UInt64) : List UInt64 := [R0 11, R0 10, R0 8, R0 2, R0 7]

/-- The handler's and the restorer's addresses, on the stack. -/
theorem sig_open {E : KEnv} {R0 : Nat → UInt64} {w : List Ev} {L : List KEv} {h r : UInt64} (hc : E.cap = 11) (hlg : LogOk E.O E.Sk E.fs E.V w L)
    (e1 : h.toNat = a) (e2 : r.toNat = h.toNat + sigRest) :
    HK κ (a + 3101) (sigPre ++ (sigSub ++ (sigLea1 ++ (sigSt1 ++ (sigLea2 ++ sigSt2))))) (Kp E.sb L (SAt E.sp E.M0 E.cap (R0, [])))
      (Sg E R0 (fun R => R 9 = R0 9) (h :: 0x4C000004 :: r :: 0 :: sigSt R0) (E.Mp, w)) := by
  have hc' := E.hc
  have th : UInt64.ofNat ((((a + 3101 + sigPre.length + sigSub.length : Nat) : Int) + 7 + -3120)).toNat = h := by
    apply u64_eq; have := toNat_lt64 h
    rw [show (((a + 3101 + sigPre.length + sigSub.length : Nat) : Int) + 7 + -3120).toNat = h.toNat by simp only [sigPre, sigSub, List.length_cons, List.length_nil]; omega, UInt64.toNat_ofNat']
    omega
  have tr : UInt64.ofNat ((((a + 3101 + sigPre.length + sigSub.length + sigLea1.length + sigSt1.length : Nat) : Int) + 7 + -46)).toNat = r := by
    apply u64_eq; have := toNat_lt64 r
    rw [show (((a + 3101 + sigPre.length + sigSub.length + sigLea1.length + sigSt1.length : Nat) : Int) + 7 + -46).toNat = r.toNat by
      simp only [sigPre, sigSub, sigLea1, sigSt1, sigRest, List.length_cons, List.length_nil] at e2 ⊢; omega, UInt64.toNat_ofNat']
    omega
  have sub : ∀ b, HK κ b sigSub (Kp E.sb L (SAt E.sp E.M0 E.cap (R0, sigSt R0)))
      (fun m' L' => ∃ w0 w1 w2 w3, Kp E.sb L (SAt E.sp E.M0 E.cap (R0, w0 :: w1 :: w2 :: w3 :: sigSt R0)) m' L') := fun b =>
    (Hoare.hk (Hoare.sub32 (st := sigSt R0) (fun _ _ => rfl) E.hc (by rw [hc]; simp [sigSt]))).conseq (fun _ _ h => h)
      fun _ _ ⟨⟨w0, w1, w2, w3, h⟩, h1, h2⟩ => ⟨w0, w1, w2, w3, h, h1, h2⟩
  refine (Hoare.hk (sl_hoare sigPre_dec E.hc (x' := (R0, sigSt R0)) (by rw [hc]; rfl))).seq ((sub _).seq
    (HK.ex fun w0 => HK.ex fun w1 => HK.ex fun w2 => HK.ex fun w3 => (HK.lea (lea1 _) (by decide)).seq ?_))
  rw [th]
  refine (Hoare.hk (sl_hoare sigSt1_dec E.hc (x' := (upd R0 0 h, h :: 0x4C000004 :: w2 :: w3 :: sigSt R0)) rfl)).seq ((HK.lea (lea2 _) (by decide)).seq ?_)
  rw [tr]
  refine (Hoare.hk (sl_hoare sigSt2_dec E.hc (x' := (upd (upd R0 0 h) 0 r, h :: 0x4C000004 :: r :: 0 :: sigSt R0)) rfl)).conseq (fun _ _ h => h) fun m' L' ⟨hS, h1, h2⟩ => ?_
  subst h2
  exact ⟨upd (upd R0 0 h) 0 r, rfl, fun p p0 _ _ _ _ _ _ => by rw [upd_ne p0, upd_ne p0], KSt.of hS h1 hlg⟩

theorem sig_close {E : KEnv} {R0 : Nat → UInt64} {w0 w1 w2 : UInt64} {y : (Nat → UInt8) × List Ev} (hc : E.cap = 11) :
    HK κ a sigPost (Sg E R0 (fun _ => True) (w0 :: w1 :: w2 :: R0 9 :: sigSt R0) y)
      (fun m L => ∃ R, R 6 = R0 15 ∧ (∀ p, p ≠ 0 → p ≠ 6 → R p = R0 p) ∧ KSt E (R, []) y m L) := by
  intro code rest base hb hd' m L hm ⟨R, _, hR, hS⟩
  refine (KSt.line sigPost_dec (x' := (upd (upd (upd (upd (upd (upd (upd R 9 (R0 9)) 11 (R0 11)) 10 (R0 10)) 8 (R0 8)) 2 (R0 2)) 7 (R0 7)) 6 (R 15), [])) rfl
    code rest base hb hd' m L hm hS).mono fun m' L' ⟨r', h'⟩ => ⟨r', _, hR 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fun p p0 p6 => ?_, h'⟩
  simp only [upd, p6, ↓reduceIte]
  repeat' split
  all_goals first | (rename_i h; rw [h]; done) | exact hR p p0 ‹_› p6 ‹_› ‹_› ‹_› ‹_›

/-- The `mmap`. -/
theorem sig_map {E : KEnv} {R0 : Nat → UInt64} {w0 w1 w2 w3 : UInt64} {y : (Nat → UInt8) × List Ev} (hc : E.cap = 11) (hw : Wr E.O (κ y.2.length)) :
    HK κ a (sigMap ++ callKeepT) (Sg E R0 (fun R => R 9 = R0 9) (w0 :: w1 :: w2 :: w3 :: sigSt R0) y)
      (Sg E R0 (fun R => R 0 = (κ y.2.length).ret) (w0 :: w1 :: w2 :: R0 9 :: sigSt R0) (askS κ y 9 altMap)) := by
  intro code rest base hb hd' m L hm ⟨R, h9, hR, hS⟩
  let R1 := upd (upd (upd (upd (upd (upd (upd R 7 0) 6 0x10000) 2 3) 10 0x22) 8 0xFFFFFFFFFFFFFFFF) 9 0) 0 9
  refine ((KSt.line (x' := (R1, w0 :: w1 :: w2 :: R0 9 :: sigSt R0)) sigMap_dec ?_).seq (KSt.askKeep (nr := 9) (args := altMap) (by rw [hc]; simp [sigSt]) rfl (by decide) (by decide)
    (KCall.ok.comes rfl) ⟨fun i v h => ?_, fun i ws h => ?_⟩ hw) code rest base hb hd' m L hm hS).mono fun m' L' ⟨r', h'⟩ => ⟨r', _, upd_eq _ _ _, fun p p0 p2 p6 p7 p8 p9 p10 => ?_, h'⟩
  · simp [slRun, slStep, R1, xor0, h9, sigSt]
  · rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [altMap] at h <;> subst h <;> simp [KCall.arg, kcallR, R1, upd]
  · rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [altMap] at h
  · simp only [R1, upd, p0, p2, p6, p7, p8, p9, p10, ↓reduceIte]; exact hR p p0 p2 p6 p7 p8 p9 p10

/-- The alternate stack. -/
theorem sig_alt {E : KEnv} {R0 : Nat → UInt64} {q w0 w1 w2 w3 : UInt64} {y : (Nat → UInt8) × List Ev} (hc : E.cap = 11) (hw : Wr E.O (κ y.2.length)) :
    HK κ a (sigAlt ++ callKeepT) (Sg E R0 (fun R => R 0 = q) (w0 :: w1 :: w2 :: w3 :: sigSt R0) y)
      (Sg E R0 (fun _ => True) (q :: 0 :: 0x10000 :: w3 :: sigSt R0) (askS κ y 131 (altArgs q))) := by
  intro code rest base hb hd' m L hm ⟨R, h0, hR, hS⟩
  let st4 : List UInt64 := q :: 0 :: 0x10000 :: w3 :: sigSt R0
  let R1 := upd (upd (upd R 7 (E.sp - UInt64.ofNat (8 * st4.length))) 6 0) 0 131
  refine ((KSt.line (x' := (R1, st4)) sigAlt_dec ?_).seq (KSt.askKeep (nr := 131) (args := altArgs q) (by rw [hc]; simp [st4, sigSt]) rfl (by decide) (by decide)
    (KCall.ok.comes rfl) ⟨fun i v h => ?_, fun i ws h => ?_⟩ hw) code rest base hb hd' m L hm hS).mono fun m' L' ⟨r', h'⟩ => ⟨r', _, trivial, fun p p0 p2 p6 p7 p8 p9 p10 => ?_, h'⟩
  · simp [slRun, slStep, R1, xor0, h0, sigSt, st4]
  · rcases i with _ | _ | i <;> simp [altArgs] at h; subst h; simp [KCall.arg, kcallR, R1, upd]
  · rcases i with _ | _ | i <;> simp [altArgs] at h
    subst h
    exact ⟨[], w3 :: sigSt R0, rfl, rfl⟩
  · simp only [R1, upd, p0, p6, p7, ↓reduceIte]; exact hR p p0 p2 p6 p7 p8 p9 p10

theorem fetch_cmpM (h : Nat) (r : List UInt8) : fetch h (sigCmp ++ r) = some (.aluImm .cmp 0 0xFFFFFFFFFFFFF000, 6) := rfl

/-- From the `mmap`'s answer on. -/
theorem sig_tail {E : KEnv} {R0 : Nat → UInt64} {q w0 w1 w2 : UInt64} {y : (Nat → UInt8) × List Ev} (hc : E.cap = 11) (hw : Wr E.O (κ y.2.length)) :
    HK κ a (sigCmp ++ (eJccTo 3 40 ++ ((sigAlt ++ callKeepT) ++ sigPost))) (Sg E R0 (fun R => R 0 = q) (w0 :: w1 :: w2 :: R0 9 :: sigSt R0) y)
      (fun m L => ∃ R, R 6 = R0 15 ∧ (∀ p, p ≠ 0 → p ≠ 6 → R p = R0 p) ∧
        KSt E (R, []) (if q < 0xFFFFFFFFFFFFF000 then askS κ y 131 (altArgs q) else y) m L) := by
  intro code rest base hb hd m L hm ⟨R, h0, hR, an, h1, h2, h3, h4, h5⟩
  simp only [List.append_assoc] at hd
  have r0 : m.reg 0 = q := (h3.regs 0 (by decide)).trans h0
  refine ReachesK.atF hm hb (by rw [hd]; exact fetch_cmpM _ _) ⟨_, .cmpImm⟩ fun m1 h => ?_
  have e : m1 = { m with rip := a + 6 }.setFlags (Alu.flags .cmp (m.reg 0) 0xFFFFFFFFFFFFF000) := by
    cases h with
    | cmpImm => rfl
    | aluImm h => exact absurd rfl h
  clear h
  have s1 := h3.same (m' := m1) (by rw [e]; rfl) (by rw [e]; rfl)
  have b1 : m1.sb = E.sb := by rw [e]; exact h4
  have hcf : m1.cf = decide (q < 0xFFFFFFFFFFFFF000) := by rw [e, ← r0]; rfl
  have r1 : m1.rip = a + 6 := by rw [e]; rfl
  clear e
  have hd1 : code.drop (a + 6 - base) = _ := drop_at hb hd
  refine (reach_jcc .ae (by decide) (by decide) (by omega) hd1 r1).transK fun m2 h => ?_
  have s2 := s1.same (m' := m2) (by rw [h]) (by rw [h])
  have b2 : m2.sb = E.sb := by rw [h]; exact b1
  have r2 : m2.rip = if !m1.cf then a + 6 + 6 + 40 else a + 6 + 6 := by
    rw [h]
    show jccTo _ _ _ _ = _
    unfold jccTo
    rw [show Cc.holds .ae m1 = !m1.cf from rfl, show (((a + 6 + 6 : Nat) : Int) + 40).toNat = a + 6 + 6 + 40 by omega]
  clear h
  rw [hcf] at r2
  have hd2 : code.drop (a + 6 + 6 - base) = _ := drop_at (by omega) hd1
  have hS : Sg E R0 (fun R => R 0 = q) (w0 :: w1 :: w2 :: R0 9 :: sigSt R0) y m2 L := ⟨R, h0, hR, an, h1, h2, s2, b2, h5⟩
  have len : (sigCmp ++ (eJccTo 3 40 ++ ((sigAlt ++ callKeepT) ++ sigPost))).length = 6 + 6 + 40 + sigPost.length := rfl
  by_cases hq : q < 0xFFFFFFFFFFFFF000
  · rw [ite_eq_left hq]
    rw [decide_eq_true hq] at r2
    replace r2 : m2.rip = a + 6 + 6 := r2
    refine (((sig_alt hc hw).seq (sig_close hc)) code rest base (by omega) (by simp only [List.append_assoc]; exact hd2) m2 L r2 hS).mono fun m' L' ⟨r', h⟩ => ⟨?_, h⟩
    rw [r', len, List.length_append (as := sigAlt ++ callKeepT), show (sigAlt ++ callKeepT).length = 40 from rfl]; omega
  · rw [ite_eq_right hq]
    rw [decide_eq_false hq] at r2
    replace r2 : m2.rip = a + 6 + 6 + 40 := r2
    have hd3 : code.drop (a + 6 + 6 + 40 - base) = sigPost ++ rest := drop_at (pre := sigAlt ++ callKeepT) (by omega) (by rw [hd2]; simp only [List.append_assoc])
    refine (sig_close hc code rest base (by omega) hd3 m2 L r2 ⟨R, trivial, hR, an, h1, h2, s2, b2, h5⟩).mono fun m' L' ⟨r', h⟩ => ⟨?_, h⟩
    rw [r', len]; omega

set_option maxRecDepth 20000 in
theorem sigStub_len {g : List UInt8} (hg : g.length = 4) : (sigStub g).length = 3101 := by
  rw [sigStub, List.length_append, List.length_append, hg]; rfl

theorem sig_ok {h r : UInt64} (hA : ARep c K A m) (hz : c.room m (40 + 8 * 6)) (hk : K 19 = false)
    (hO : ∀ i, i < 6 → Wr c.O (κ (A.w.length + i))) (e1 : h.toNat = a + 5) (e2 : r.toNat = a + 5 + sigRest)
    {g : List UInt8} (hg : g.length = 4) (hh : HasAt code base a (sigT g) b) (hm : m.rip = a) (hlg : LogOk c.O c.Sk c.fs c.V A.w l) :
    ReachesK κ code base (fun m' l' => m'.rip = b ∧ m'.sb = m.sb ∧ LogOk c.O c.Sk c.fs c.V (sigS κ h r (A.s.mem, A.w)).2 l' ∧
      ARep c (fun v => (K v || v == 16) && v != 0) { A with s := (S.set { A.s with mem := (sigS κ h r (A.s.mem, A.w)).1 } 0 (A.s.reg 19)).clobber, w := (sigS κ h r (A.s.mem, A.w)).2, fp := fun _ => none } m') m l := by
  have hz' : c.room m (8 * 11) := hz
  obtain ⟨hb, eb, rest, hd⟩ := hh
  let E := hA.env hz'
  have hW : ∀ (n i : Nat), n = A.w.length + i → i < 6 → Wr E.O (κ n) := fun n i e hi => by rw [e]; exact hO i hi
  have e : sigT g = (eJmpTo (3101 : Nat) ++ sigStub g) ++ ((sigPre ++ (sigSub ++ (sigLea1 ++ (sigSt1 ++ (sigLea2 ++ sigSt2))))) ++
      ((sigAskT 11 ++ callKeepT) ++ ((sigAskT 7 ++ callKeepT) ++ ((sigAskT 8 ++ callKeepT) ++ ((sigAskT 4 ++ callKeepT) ++ ((sigMap ++ callKeepT) ++
        (sigCmp ++ (eJccTo 3 40 ++ ((sigAlt ++ callKeepT) ++ sigPost))))))))) := by
    simp only [sigT, List.append_assoc]; rfl
  have hjl : (eJmpTo (3101 : Nat) ++ sigStub g).length = 5 + 3101 := by rw [List.length_append, (sigStub_len hg)]; rfl
  have hcap : (sigSt m.reg).length + 6 ≤ E.cap := show 5 + 6 ≤ 11 by decide
  have run : HK κ a (sigT g) (Kp m.sb l (SAt (m.reg 4) m.mem 11 (m.reg, []))) (fun m' L => ∃ R, R 6 = m.reg 15 ∧ (∀ p, p ≠ 0 → p ≠ 6 → R p = m.reg p) ∧
      KSt E (R, []) (sigS κ h r (A.s.mem, A.w)) m' L) := by
    rw [e]
    refine (Hoare.hk (Hoare.skip (fun _ _ h => h.same rfl rfl) (sigStub_len hg) (by decide))).seq (HK.seq (l1 := sigPre ++ (sigSub ++ (sigLea1 ++ (sigSt1 ++ (sigLea2 ++ sigSt2)))))
      (Q := Sg E m.reg (fun R => R 9 = m.reg 9) (h :: 0x4C000004 :: r :: 0 :: sigSt m.reg) (A.s.mem, A.w)) ?_ ?_)
    · rw [hjl, ← Nat.add_assoc]
      exact sig_open (E := E) rfl hlg e1 (by rw [e1]; exact e2)
    refine (sig_ask (n' := 11) (by unfold sigAskT; dec) hcap (hW _ 0 rfl (by decide))).seq
      ((sig_ask (n' := 7) (by unfold sigAskT; dec) hcap (hW _ 1 rfl (by decide))).seq
      ((sig_ask (n' := 8) (by unfold sigAskT; dec) hcap (hW _ 2 rfl (by decide))).seq
      ((sig_ask (n' := 4) (by unfold sigAskT; dec) hcap (hW _ 3 rfl (by decide))).seq
      ((sig_map rfl (hW _ 4 rfl (by decide))).seq (sig_tail rfl (hW _ 5 rfl (by decide)))))))
  refine (run code rest base hb hd m l hm ⟨.start m 11, rfl, rfl⟩).mono fun m' l' ⟨r', R, h6, hR, an, w1, w2, hS, hs, hl⟩ => ⟨r'.trans eb.symm, hs, hl, ?_⟩
  have r4 : m'.reg 4 = m.reg 4 := hS.rsp.trans (UInt64.sub_zero _)
  rw [w2]
  exact hA.io (n := 88) hz (an := an) (r' := (A.s.set 0 (A.s.reg 19)).reg) (sb := A.sb) w1 (fun p p0 p6 => by
      by_cases p4 : p = 4
      · subst p4; exact r4
      · exact (hS.regs p p4).trans (hR p p0 p6)) (fun x hx => hS.oth x hx)
    (fun _ => by
      rw [show m'.reg 6 = R 6 from hS.regs 6 (by decide), h6, ← vget_phys (m := m) (show phys 19 = some 15 from rfl), hA.regs 19 (by decide) hk]; rfl)
    (fun hk => by simp at hk) fun v v0 v16 hk => ⟨by simpa [v0, v16] using hk, by simp [S.set, upd, v0]⟩
end

end Mvmproof
