import Mvmproof.Proofs.CollEntryRun
import Mvmproof.Proofs.CoPast

/-!
# The collector's entry when nothing is collected: the runs

Two ways through the entry come back to the program at once.  A full slice of the lock arena is given a new chunk of it.  And a limit that was taken away (R14 is 0: a poll asked this thread to stop, and nobody
collects any more) is put back.  Both then go back to the comparison before the call, which this time finds room.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

-- the registers are pushed
goes_def rfP := Cs.goes enT 12 [20] 0 (Cs.at 0) []
-- nobody collects; the block of the region this thread allocates from
goes_def rfA := Cs.goes enT 0 [536] 20 (Cs.at 0) [false, false, true, true, false, true]
goes_def rfA' := Cs.goes enT 0 [536] 20 (Cs.at 0) [false, false, true, true, true, true]
-- it is a slice; the call site: `cmp rax, r14`, `cmp r12, r14`, another
goes_def rfS := Cs.goes enT 0 [690] 536 (Cs.at 0) [false, false, false, false, true]
goes_def rfK := Cs.goes enT 0 [690] 536 (Cs.at 0) [false, false, false, false, false, true]
goes_def rfN := Cs.goes enT 0 [690] 536 (Cs.at 0) [false, false, false, false, false, false]
-- how big the chunk is
goes_def rfC := Cs.goes enT 0 [738] 690 (Cs.at 0) [true]
goes_def rfC' := Cs.goes enT 0 [738] 690 (Cs.at 0) [false]
-- the chunk is taken, the block written
goes_def rfD := Cs.goes enT 0 [353, 950] 738 (Cs.at 0) [true, false]
goes_def rfD' := Cs.goes enT 0 [353, 950] 738 (Cs.at 0) [true, true]
-- back to the comparison: RAX is moved with R12, or not
goes_def rfE := Cs.goes enT 0 [448] 353 (Cs.at 0) [false, false, false, false]
goes_def rfE0 := Cs.goes enT 0 [448] 353 (Cs.at 0) [false, false, false, true]
goes_def rfE' := Cs.goes enT 0 [448] 353 (Cs.at 0) [false, true]
-- the registers are popped
goes_def rfO := Cs.goes enT 12 [] 451 (Cs.at 12) []
goes_def rfO' := Cs.goes enT 12 [] 953 (Cs.at 12) []
-- the limit is put back: region 0's, by its default or by name
goes_def rfZ := Cs.goes enT 0 [353] 20 (Cs.at 0) [false, false, true, false, false, true]
goes_def rfZ0 := Cs.goes enT 0 [353] 20 (Cs.at 0) [false, false, true, false, false, false]
goes_def rfZ' := Cs.goes enT 0 [353] 20 (Cs.at 0) [false, false, true, false, true, true]
goes_def rfZ0' := Cs.goes enT 0 [353] 20 (Cs.at 0) [false, false, true, false, true, false]

set_option maxRecDepth 100000 in
theorem enT448 : (∃ t, Rt.from enT 448 = some (([0x48, 0x89, 0xec], .i (.movRR 4 5)) :: t)) ∧ ∃ t, Rt.from enT 950 = some (([0x48, 0x89, 0xec], .i (.movRR 4 5)) :: t) := ⟨⟨_, rfl⟩, _, rfl⟩
set_option maxRecDepth 100000 in
theorem enT468 : (∃ t, Rt.from enT 468 = some (([0xc3], .ret) :: t)) ∧ ∃ t, Rt.from enT 970 = some (([0xc3], .ret) :: t) := ⟨⟨_, rfl⟩, _, rfl⟩

/-! ## With nothing on the stack -/

omit [Gca] in
/-- Only the questions are left to show. -/
theorem cs0 {ρ : Vl} {sp : UInt64} (qs : List Cn) {cs : List Cn} (hc : cs.all (fun c => (match c with | .off _ _ => true | _ => false) || qs.contains c) = true)
    (hq : ∀ c ∈ qs, c.holds ρ sp 0) : ∀ c ∈ cs, c.holds ρ sp 0 := by
  intro c hc'
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc c hc') with h | h
  · cases c with
    | off a n => intro i _; unfold Off; omega
    | _ => exact absurd h Bool.false_ne_true
  · exact hq c (List.contains_iff_mem.mp h)

omit [Gca] in
theorem q_le {ρ : Vl} {sp : UInt64} {cap : Nat} {a b : Ex} {u v : UInt64} (ha : a.w ρ = u) (hb : b.w ρ = v) (h : u ≤ v) : (Cn.q (.le a b) true).holds ρ sp cap := by
  show decide (a.w ρ ≤ b.w ρ) = true
  rw [ha, hb]; exact decide_eq_true h

/-! ## The frame -/

/-- The registers as they were pushed, from RSP up, then the way back. -/
def frw (m0 : X) : Nat → UInt64
  | 12 => UInt64.ofNat (m0.rip + 5)
  | i => m0.reg (frO.getD i 0)

/-- The words of the frame at `bp` are `V`. -/
def Frm (bp : UInt64) (M : Nat → UInt8) (V : Nat → UInt64) : Prop := ∀ k, k < 13 → read64 M (bp + UInt64.ofNat (8 * k)) = V k

section
variable {code : List UInt8} {base : Nat} {bp : UInt64} {z : Sgt} {M P : Nat → UInt8} {V : Nat → UInt64} {R : Nat → UInt64} {m0 m : X}

omit [Gca] in
theorem fr_at (top : bp.toNat + 104 < 2 ^ 64) {k : Nat} (hk : k < 13) : (bp + UInt64.ofNat (8 * k)).toNat = bp.toNat + 8 * k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 8 * k) (by omega)]; omega

/-- **The registers are pushed.** -/
theorem rf_push (hT : RtAt code base gcA enT) (rsp : m0.reg 4 = bp + 104) (top : bp.toNat + 104 < 2 ^ 64) (sg : Sgs m0 = z) :
    Reaches code base (fun m' => (∀ a, a < bp.toNat ∨ bp.toNat + 104 ≤ a → m'.mem a = m0.mem a) ∧ Frm bp m'.mem (frw m0) ∧
      ∃ R, R 5 = bp ∧ (∀ p, p < 16 → p ≠ 4 → p ≠ 5 → R p = m0.reg p) ∧ Pt gcA bp 0 z 20 m'.mem R [] m') (called m0) := by
  have rs : m0.reg 4 - 8 = bp + 96 := by rw [rsp, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  have b96 : (bp + 96).toNat = bp.toNat + 96 := fr_at top (k := 12) (by decide)
  have l96 : (bp + 96).toNat + 8 ≤ 2 ^ 64 := by omega
  have cm : (called m0).mem = write64 m0.mem (bp + 96) (UInt64.ofNat (m0.rip + 5)) := by show write64 _ (m0.reg 4 - 8) _ = _; rw [rs]
  have r4 : (called m0).reg 4 = bp + 96 := by show upd m0.reg 4 (m0.reg 4 - 8) 4 = _; rw [upd_eq]; exact rs
  have H : Pt gcA (bp + 96) 12 z 0 (called m0).mem (called m0).reg [] (called m0) := by
    have := SAt.start (called m0) 12
    rw [r4] at this
    exact ⟨rfl, this, fun _ _ _ => rfl, (Sgs.upd (m := m0) (m' := called m0) rfl fun p hp => upd_ne (show p ≠ 4 by omega) _).trans sg⟩
  refine (seg rfP hT (by show 8 * 12 ≤ _; omega) rfl H nofun).mono fun m' H1 => ?_
  have cr (p : Nat) (h : p ≠ 4) : (called m0).reg p = m0.reg p := upd_ne h _
  have e5 : (bp + 96) + 18446744073709551520 = bp := by rw [UInt64.add_assoc]; exact UInt64.add_zero _
  have q4 : m'.reg 4 = bp := by
    rw [H1.stk.rsp]; show bp + 96 - UInt64.ofNat (8 * 12) = _; exact UInt64.add_sub_cancel _ _
  refine ⟨fun a ha => ?_, fun k hk => ?_, m'.reg, ?_, fun p h1 h2 h3 => ?_, H1.rip, ⟨fun _ _ => rfl, ?_, trivial, Nat.zero_le _, fun _ _ => rfl⟩, fun _ _ _ => rfl, H1.sg⟩
  · refine (H1.stk.oth a (by rw [b96]; omega)).trans ?_
    show (called m0).mem a = _
    rw [cm]
    by_cases c : a < 2 ^ 64
    · exact wr_out l96 (by unfold Bw; omega)
    · unfold write64; rw [ite_eq_right fun q => c q.2]
  · by_cases c : k = 12
    · subst c
      show read64 m'.mem (bp + 96) = _
      refine (rd_bytes (M' := (called m0).mem) l96 fun y hy => H1.stk.oth y ?_).trans ?_
      · unfold Bw at hy; omega
      · rw [cm]; exact read64_write64 _ _ _
    · have g := H1.stk.words.get (k := k) (w := frw m0 k) (by show 8 * 12 ≤ _; omega) (by
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have e : bp + 96 - UInt64.ofNat (8 * 12) = bp := UInt64.add_sub_cancel _ _
      exact (congrArg (fun a => read64 m'.mem (a + UInt64.ofNat (8 * k))) e).symm.trans g
  · exact (H1.reg 5 (by decide) (by decide)).trans e5
  · refine (H1.reg p h1 h2).trans ?_
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [q4]; exact (UInt64.sub_zero _).symm

/-- **The registers are popped, and it returns**, from either of the two places: the frame may have been written. -/
theorem rf_out (hT : RtAt code base gcA enT) (top : bp.toNat + 104 < 2 ^ 64) (hF : Frm bp M V) (r5 : R 5 = bp) {o : Nat} (ho : o = 448 ∨ o = 950) (H : Pt gcA bp 0 z o M R [] m) :
    Reaches code base (fun m' => (∀ a, a < bp.toNat ∨ bp.toNat + 96 ≤ a → m'.mem a = M a) ∧ m'.rip = (V 12).toNat ∧ m'.reg 4 = bp + 104 ∧ (∀ i, i < 12 → m'.reg (frO.getD i 0) = V i) ∧ m'.reg 12 = R 12 ∧ m'.reg 14 = R 14 ∧ Sgs m' = z) m := by
  have hb := hT.ge
  have hM : m.mem = M := funext fun a => H.stk.oth a (by omega)
  have b96 : (bp + 96).toNat = bp.toNat + 96 := fr_at top (k := 12) (by decide)
  obtain ⟨t, ht⟩ : ∃ t, Rt.from enT o = some (([0x48, 0x89, 0xec], .i (.movRR 4 5)) :: t) := by
    rcases ho with rfl | rfl
    · exact enT448.1
    · exact enT448.2
  have tl := from_tail (Tail.start hT.ok) ht
  rw [Nat.zero_add] at tl
  refine Reaches.atF H.rip (by omega) (tl.fetch hT) ⟨_, .movRR⟩ fun m1 h1 => ?_
  have a1 : m1.reg = upd m.reg 4 (m.reg 5) := by cases h1; rfl
  have a2 : m1.mem = M := by cases h1; exact hM
  have a3 : m1.rip = gcA + (o + 3) := by cases h1; exact Nat.add_assoc gcA o 3
  have a4 : Sg3 m1 = Sg3 m := by cases h1; rfl
  have q (p : Nat) (h : p ≠ 4) : m1.reg p = m.reg p := by rw [a1]; exact upd_ne h _
  have w : ∀ k, k < 12 → read64 m1.mem (bp + 96 - UInt64.ofNat (8 * (12 - k))) = V k := fun k hk => by
    rw [a2, ← hF k (by omega)]
    congr 1
    refine UInt64.toNat_inj.mp ?_
    rw [fr_at top (by omega), down_toNat (by omega), b96]; omega
  have H1 : Pt gcA (bp + 96) 12 z (o + 3) M m1.reg [V 0, V 1, V 2, V 3, V 4, V 5, V 6, V 7, V 8, V 9, V 10, V 11] m1 := by
    refine ⟨a3, ⟨fun _ _ => rfl, ?_, ⟨w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide), w 4 (by decide), w 5 (by decide), w 6 (by decide), w 7 (by decide), w 8 (by decide), w 9 (by decide), w 10 (by decide), w 11 (by decide), trivial⟩,
      Nat.le_refl _, fun a _ => by rw [a2]⟩, fun _ _ _ => rfl, (Sgs.upd a4 fun p hp => q p (by omega)).trans H.sg⟩
    show m1.reg 4 = bp + 96 - UInt64.ofNat (8 * 12)
    rw [a1, upd_eq, H.reg 5 (by decide) (by decide), r5]; exact (UInt64.add_sub_cancel _ _).symm
  -- what the pops leave, and the return
  have fin : ∀ {o' : Nat} {s' : Cs} {m2 : X}, (∃ t, Rt.from enT o' = some (([0xc3], .ret) :: t)) →
      Pt gcA (bp + 96) 12 z o' (s'.m.mm (Vl.at gcA (bp + 96) M m1.reg [V 0, V 1, V 2, V 3, V 4, V 5, V 6, V 7, V 8, V 9, V 10, V 11] m1)) (fun p => (s'.g p).w (Vl.at gcA (bp + 96) M m1.reg [V 0, V 1, V 2, V 3, V 4, V 5, V 6, V 7, V 8, V 9, V 10, V 11] m1))
        (s'.st.map (·.w (Vl.at gcA (bp + 96) M m1.reg [V 0, V 1, V 2, V 3, V 4, V 5, V 6, V 7, V 8, V 9, V 10, V 11] m1))) m2 →
      s'.m = .mem 0 → s'.st = [] → (∀ i, i < 12 → s'.g (frO.getD i 0) = .x (60 + i)) → s'.g 12 = .x 12 → s'.g 14 = .x 14 →
      Reaches code base (fun m' => (∀ a, a < bp.toNat ∨ bp.toNat + 96 ≤ a → m'.mem a = M a) ∧ m'.rip = (V 12).toNat ∧ m'.reg 4 = bp + 104 ∧ (∀ i, i < 12 → m'.reg (frO.getD i 0) = V i) ∧ m'.reg 12 = R 12 ∧ m'.reg 14 = R 14 ∧ Sgs m' = z) m2 := by
    intro o' s' m2 ⟨t, ht⟩ H2 e0 e1 ev e12 e14
    rw [e0, e1] at H2
    have tl := from_tail (Tail.start hT.ok) ht
    rw [Nat.zero_add] at tl
    have r4 : m2.reg 4 = bp + 96 := H2.stk.rsp.trans (UInt64.sub_zero _)
    refine Reaches.atF H2.rip (by omega) (tl.fetch hT) ⟨_, .ret⟩ fun m' h' => .done ?_
    have b1 : m'.reg = upd m2.reg 4 (m2.reg 4 + 8) := by cases h'; rfl
    have b2 : m'.mem = m2.mem := by cases h'; rfl
    have b3 : m'.rip = (read64 m2.mem (m2.reg 4)).toNat := by cases h'; rfl
    have b4 : Sg3 m' = Sg3 m2 := by cases h'; rfl
    have q' (p : Nat) (h : p ≠ 4) : m'.reg p = m2.reg p := by rw [b1]; exact upd_ne h _
    have mm : ∀ a, a < bp.toNat ∨ bp.toNat + 96 ≤ a → m2.mem a = M a := fun a ha => H2.stk.oth a (by rw [b96]; omega)
    refine ⟨fun a ha => by rw [b2]; exact mm a ha, ?_, ?_, fun i hi => ?_, ?_, ?_, (Sgs.upd b4 fun p hp => q' p (by omega)).trans H2.sg⟩
    · rw [b3, r4]
      refine congrArg _ ((rd_bytes (by omega) fun y hy => mm y ?_).trans (hF 12 (by decide)))
      unfold Bw at hy; omega
    · rw [b1, upd_eq, r4, UInt64.add_assoc]; rfl
    · have n : frO.getD i 0 < 16 ∧ frO.getD i 0 ≠ 4 := (by decide : ∀ i, i < 12 → frO.getD i 0 < 16 ∧ frO.getD i 0 ≠ 4) i hi
      refine (q' _ n.2).trans ((H2.reg _ n.1 n.2).trans ?_)
      show (s'.g _).w _ = _; rw [ev i hi]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine (q' 12 (by decide)).trans ((H2.reg 12 (by decide) (by decide)).trans ?_)
      show (s'.g _).w _ = _; rw [e12]; exact (q 12 (by decide)).trans (H.reg 12 (by decide) (by decide))
    · refine (q' 14 (by decide)).trans ((H2.reg 14 (by decide) (by decide)).trans ?_)
      show (s'.g _).w _ = _; rw [e14]; exact (q 14 (by decide)).trans (H.reg 14 (by decide) (by decide))
  have l : 8 * 12 ≤ (bp + 96).toNat := by omega
  have ev : ∀ {s' : Cs}, (List.range 12).all (fun i => s'.g (frO.getD i 0) == .x (60 + i)) = true → ∀ i, i < 12 → s'.g (frO.getD i 0) = .x (60 + i) := fun h i hi => eq_of_beq (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  rcases ho with rfl | rfl
  · exact (seg rfO hT l rfl H1 nofun).trans fun m2 H2 => fin enT468.1 H2 rfl rfl (ev (by decide +kernel)) rfl rfl
  · exact (seg rfO' hT l rfl H1 nofun).trans fun m2 H2 => fin enT468.2 H2 rfl rfl (ev (by decide +kernel)) rfl rfl

/-! ## What it finds -/

/-- Threads are in use but nobody collects.  `rb` is the block of the region this thread allocates from, `rw` the word that says so. -/
structure Idl (M : Nat → UInt8) (gs rw rb : UInt64) : Prop where
  da : read64 M 0x10000DA8 ≠ 0
  arm : read64 M (read64 M 0x10000DA8 + 77904) ≠ 0
  fl : read64 M 0x10000FC8 = 0
  rg : (readZ M 0x10000FF8 4 = 0 ∧ rw = 0x10000F08) ∨ (readZ M 0x10000FF8 4 ≠ 0 ∧ rw = read64 M (gs + 16) <<< 2 + 0x10000F08)
  rb : read64 M rw = rb

theorem l8 {ρ : Vl} {e : Ex} {a : UInt64} (he : e.w ρ = a) (hm : ρ.m 0 = M) : (Ex.ld (.mem 0) e 8).w ρ = read64 M a := by
  show readZ (ρ.m 0) (e.w ρ) 8 = _
  rw [he, hm, readZ_8]

/-- To the block. -/
theorem rf_find {rw_ rb : UInt64} (hT : RtAt code base gcA enT) (I : Idl M z.2.1 rw_ rb) (h0 : rb ≠ 0) (r14 : R 14 ≠ 0) (H : Pt gcA bp 0 z 20 M R [] m) :
    Reaches code base (fun m' => ∃ R', R' 0 = rb ∧ R' 5 = R 5 ∧ R' 12 = R 12 ∧ Pt gcA bp 0 z 536 M R' [] m') m := by
  have gs : (Vl.at gcA bp M R [] m).z.1 = z.2.1 := congrArg (·.2.1) H.sg
  have r1 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .k 0x10000DA8) rfl rfl
  have r2 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := xT 77904) (a := read64 M 0x10000DA8 + 77904) (congrArg (· + (77904 : UInt64)) r1) rfl
  have r3 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .k 0x10000FC8) rfl rfl).trans I.fl
  have fin : ∀ {s' : Cs} {m1 : X}, Pt gcA bp 0 z 536 (s'.m.mm (Vl.at gcA bp M R [] m)) (fun p => (s'.g p).w (Vl.at gcA bp M R [] m)) (s'.st.map (·.w (Vl.at gcA bp M R [] m))) m1 →
      s'.m = .mem 0 → s'.st = [] → (s'.g 0).w (Vl.at gcA bp M R [] m) = rb → s'.g 5 = .x 5 → s'.g 12 = .x 12 → ∃ R', R' 0 = rb ∧ R' 5 = R 5 ∧ R' 12 = R 12 ∧ Pt gcA bp 0 z 536 M R' [] m1 := by
    intro s' m1 h e0 e1 a0 a5 a12
    rw [e0, e1] at h
    exact ⟨_, a0, by show (s'.g _).w _ = _; rw [a5]; rfl, by show (s'.g _).w _ = _; rw [a12]; rfl, h⟩
  rcases I.rg with ⟨g, e⟩ | ⟨g, e⟩
  · have r5 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .k 0x10000F08) (a := rw_) e.symm rfl).trans I.rb
    exact (seg rfA hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FC8) 8) (.k 0)) true,
      .q (.eq (.x 14) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) false] (by decide +kernel)
      (al_mem (q_eq r1 rfl false (f1 I.da)) (al_mem (q_eq r2 rfl false (f1 I.arm)) (al_mem (q_eq r3 rfl true (t1 rfl)) (al_mem (q_eq (a := .x 14) (u := R 14) rfl rfl false (f1 r14))
      (al_mem (q_eq (u := readZ M 0x10000FF8 4) rfl rfl true (t1 g)) (al_mem (q_eq r5 rfl false (f1 h0)) nofun)))))))).mono fun m1 h => fin h rfl rfl r5 rfl rfl
  · have r4 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add .gs (.k 16)) (a := z.2.1 + 16) (congrArg (· + (16 : UInt64)) gs) rfl
    have r5 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := pcE) (a := rw_) ((congrArg (fun w : UInt64 => w <<< 2 + 0x10000F08) r4).trans e.symm) rfl).trans I.rb
    exact (seg rfA' hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FC8) 8) (.k 0)) true,
      .q (.eq (.x 14) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) pcE 8) (.k 0)) false] (by decide +kernel)
      (al_mem (q_eq r1 rfl false (f1 I.da)) (al_mem (q_eq r2 rfl false (f1 I.arm)) (al_mem (q_eq r3 rfl true (t1 rfl)) (al_mem (q_eq (a := .x 14) (u := R 14) rfl rfl false (f1 r14))
      (al_mem (q_eq (u := readZ M 0x10000FF8 4) rfl rfl false (f1 g)) (al_mem (q_eq r5 rfl false (f1 h0)) nofun)))))))).mono fun m1 h => fin h rfl rfl r5 rfl rfl

/-! ## The call site -/

/-- The five bytes before the call's branch offset: `cmp rax, r14` and `cmp r12, r14`, then `jl`. -/
def szR : Nat := 0x8C0FF0394C
def szK : Nat := 0x8C0FF4394D
/-- The way back is `ra`. -/
def sit (M : Nat → UInt8) (ra : UInt64) : Nat := (read64 M (ra + 18446744073709551602)).toNat % 2 ^ 40

omit [Gca] in
theorem five (w : UInt64) (k : UInt64) (hk : k.toNat < 2 ^ 40) : ((w <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63) = k) = (w.toNat % 2 ^ 40 = k.toNat) := by
  have e : ((w <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63)).toNat = w.toNat % 2 ^ 40 := by
    show ((w <<< (24 : UInt64)) >>> (24 : UInt64)).toNat = _
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
    show (w.toNat <<< 24 % 2 ^ 64) >>> 24 = _
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [← e]
  exact propext ⟨congrArg _, fun h => UInt64.toNat_inj.mp h⟩

/-- The bytes wanted, if the comparison names an end. -/
def want (M : Nat → UInt8) (ra e a : UInt64) : UInt64 := if sit M ra = szR then e - a else 0

abbrev siE : Ex := .shr (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.x 5) (.k 96)) 8) (.k 18446744073709551602)) 8) 24) 24
abbrev awE : Ex := .ld (.mem 0) (.k 0x10000D98) 8

/-- It is a slice, and what the call was for. -/
theorem rf_site {rb aw ra e : UInt64} (hT : RtAt code base gcA enT) (r0 : R 0 = rb) (r5 : R 5 = bp) (one : read64 M rb = read64 M (rb + 8)) (ha : read64 M 0x10000D98 = aw) (h0 : aw ≠ 0)
    (lo : read64 M aw ≤ read64 M rb) (hi : read64 M rb < read64 M (aw + 16)) (hr : read64 M (bp + 96) = ra) (he : read64 M (bp + 88) = e) (H : Pt gcA bp 0 z 536 M R [] m) :
    Reaches code base (fun m' => ∃ R', R' 0 = rb ∧ R' 7 = aw ∧ R' 2 = want M ra e (R 12) ∧ (R' 11 = if sit M ra = szR ∨ sit M ra = szK then 1 else 0) ∧ R' 5 = R 5 ∧ R' 12 = R 12 ∧ Pt gcA bp 0 z 690 M R' [] m') m := by
  have p1 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .x 0) (a := rb) r0 rfl
  have p2 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.x 0) (.k 8)) (a := rb + 8) (congrArg (· + (8 : UInt64)) r0) rfl
  have p3 : awE.w (Vl.at gcA bp M R [] m) = aw := (l8 (M := M) (e := .k 0x10000D98) rfl rfl).trans ha
  have p4 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := awE) p3 rfl
  have p5 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add awE (.k 16)) (a := aw + 16) (congrArg (· + (16 : UInt64)) p3) rfl
  have p6 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.x 5) (.k 96)) (a := bp + 96) (congrArg (· + (96 : UInt64)) r5) rfl).trans hr
  have p7 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.ld (.mem 0) (.add (.x 5) (.k 96)) 8) (.k 18446744073709551602)) (a := ra + 18446744073709551602) (congrArg (· + (18446744073709551602 : UInt64)) p6) rfl
  have p8 : siE.w (Vl.at gcA bp M R [] m) = (read64 M (ra + 18446744073709551602) <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63) :=
    congrArg (fun w : UInt64 => (w <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63)) p7
  have p9 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.x 5) (.k 88)) (a := bp + 88) (congrArg (· + (88 : UInt64)) r5) rfl).trans he
  have qR := five (read64 M (ra + 18446744073709551602)) 601562822988 (by decide)
  have qK := five (read64 M (ra + 18446744073709551602)) 601563085133 (by decide)
  have fin : ∀ {s' : Cs} {m1 : X} {w k : UInt64}, Pt gcA bp 0 z 690 (s'.m.mm (Vl.at gcA bp M R [] m)) (fun p => (s'.g p).w (Vl.at gcA bp M R [] m)) (s'.st.map (·.w (Vl.at gcA bp M R [] m))) m1 →
      s'.m = .mem 0 → s'.st = [] → s'.g 0 = .x 0 → s'.g 7 = awE → s'.g 5 = .x 5 → s'.g 12 = .x 12 → (s'.g 2).w (Vl.at gcA bp M R [] m) = w → s'.g 11 = .k k → want M ra e (R 12) = w → (if sit M ra = szR ∨ sit M ra = szK then 1 else 0) = k →
      ∃ R', R' 0 = rb ∧ R' 7 = aw ∧ R' 2 = want M ra e (R 12) ∧ (R' 11 = if sit M ra = szR ∨ sit M ra = szK then 1 else 0) ∧ R' 5 = R 5 ∧ R' 12 = R 12 ∧ Pt gcA bp 0 z 690 M R' [] m1 := by
    intro s' m1 w k h e0 e1 a0 a7 a5 a12 a2 a11 hw hk
    rw [e0, e1] at h
    refine ⟨_, ?_, ?_, a2.trans hw.symm, ?_, ?_, ?_, h⟩
    · show (s'.g _).w _ = _; rw [a0]; exact r0
    · show (s'.g _).w _ = _; rw [a7]; exact p3
    · show (s'.g _).w _ = _; rw [a11, hk]; rfl
    · show (s'.g _).w _ = _; rw [a5]; rfl
    · show (s'.g _).w _ = _; rw [a12]; rfl
  have c1 : (Cn.q (.eq (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) (.add (.x 0) (.k 8)) 8)) true).holds (Vl.at gcA bp M R [] m) bp 0 := q_eq p1 p2 true (t1 one)
  have c2 : (Cn.q (.eq awE (.k 0)) false).holds (Vl.at gcA bp M R [] m) bp 0 := q_eq p3 rfl false (f1 h0)
  have c3 : (Cn.q (.lt (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) awE 8)) false).holds (Vl.at gcA bp M R [] m) bp 0 := q_lt p1 p4 false (f1 (UInt64.not_lt.mpr lo))
  have c4 : (Cn.q (.lt (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) (.add awE (.k 16)) 8)) true).holds (Vl.at gcA bp M R [] m) bp 0 := q_lt p1 p5 true (t1 hi)
  by_cases s1 : sit M ra = szR
  · exact (seg rfS hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) (.add (.x 0) (.k 8)) 8)) true, .q (.eq awE (.k 0)) false, .q (.lt (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) awE 8)) false,
      .q (.lt (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) (.add awE (.k 16)) 8)) true, .q (.eq siE (.k 601562822988)) true] (by decide +kernel)
      (al_mem c1 (al_mem c2 (al_mem c3 (al_mem c4 (al_mem (q_eq p8 rfl true (t1 (qR ▸ s1))) nofun))))))).mono
      fun m1 h => fin h rfl rfl rfl rfl rfl rfl (congrArg (· - R 12) p9) rfl (ite_eq_left s1) (ite_eq_left (.inl s1))
  · by_cases s2 : sit M ra = szK
    · exact (seg rfK hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) (.add (.x 0) (.k 8)) 8)) true, .q (.eq awE (.k 0)) false, .q (.lt (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) awE 8)) false,
        .q (.lt (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) (.add awE (.k 16)) 8)) true, .q (.eq siE (.k 601562822988)) false, .q (.eq siE (.k 601563085133)) true] (by decide +kernel)
        (al_mem c1 (al_mem c2 (al_mem c3 (al_mem c4 (al_mem (q_eq p8 rfl false (f1 fun h => s1 (qR ▸ h))) (al_mem (q_eq p8 rfl true (t1 (qK ▸ s2))) nofun)))))))).mono
        fun m1 h => fin h rfl rfl rfl rfl rfl rfl rfl rfl (ite_eq_right s1) (ite_eq_left (.inr s2))
    · exact (seg rfN hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) (.add (.x 0) (.k 8)) 8)) true, .q (.eq awE (.k 0)) false, .q (.lt (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) awE 8)) false,
        .q (.lt (.ld (.mem 0) (.x 0) 8) (.ld (.mem 0) (.add awE (.k 16)) 8)) true, .q (.eq siE (.k 601562822988)) false, .q (.eq siE (.k 601563085133)) false] (by decide +kernel)
        (al_mem c1 (al_mem c2 (al_mem c3 (al_mem c4 (al_mem (q_eq p8 rfl false (f1 fun h => s1 (qR ▸ h))) (al_mem (q_eq p8 rfl false (f1 fun h => s2 (qK ▸ h))) nofun)))))))).mono
        fun m1 h => fin h rfl rfl rfl rfl rfl rfl rfl rfl (ite_eq_right s1) (ite_eq_right fun h => h.elim s1 s2)

/-! ## The chunk -/

/-- How big a chunk is taken for `w` bytes: 1 MB, or for more than 7/8 of that 9/8 of it and 128 KB, in whole 64 KB. -/
def chunk (w : UInt64) : UInt64 := if w < 0xE0000 then 0x100000 else ((w >>> 3 + w + 0x2FFFF) >>> 16) <<< 16

/-- The limit in a chunk is a 16th before its end. -/
def lim (nw w : UInt64) : UInt64 := nw + chunk w - chunk w >>> 4

omit [Gca] in
theorem chunk_nat {w : UInt64} (h : w.toNat < 2 ^ 60) : (chunk w).toNat = if w.toNat < 0xE0000 then 0x100000 else (w.toNat / 8 + w.toNat + 0x2FFFF) / 65536 * 65536 := by
  unfold chunk
  by_cases c : w < 0xE0000
  · have c' : w.toNat < 0xE0000 := UInt64.lt_iff_toNat_lt.mp c
    rw [ite_eq_left c, ite_eq_left c']; rfl
  · have c' : ¬ w.toNat < 0xE0000 := fun q => c (UInt64.lt_iff_toNat_lt.mpr q)
    rw [ite_eq_right c, ite_eq_right c', UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_shiftRight]
    show ((((w.toNat >>> 3 + w.toNat) % 2 ^ 64 + 0x2FFFF) % 2 ^ 64) >>> 16) <<< 16 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega

omit [Gca] in
/-- **There is room for the bytes wanted under the new limit**, and the limit is above the chunk's start. -/
theorem lim_nat {nw w : UInt64} (h : w.toNat < 2 ^ 60) (r : nw.toNat + (chunk w).toNat < 2 ^ 64) :
    (lim nw w).toNat = nw.toNat + (chunk w).toNat - (chunk w).toNat / 16 ∧ nw.toNat + w.toNat < (lim nw w).toNat := by
  have e : (lim nw w).toNat = nw.toNat + (chunk w).toNat - (chunk w).toNat / 16 := by
    unfold lim
    have s : (chunk w >>> 4).toNat = (chunk w).toNat / 16 := by rw [UInt64.toNat_shiftRight]; show (chunk w).toNat >>> 4 = _; rw [Nat.shiftRight_eq_div_pow]
    rw [UInt64.toNat_sub, UInt64.toNat_add, s]; omega
  refine ⟨e, ?_⟩
  rw [e]
  have := chunk_nat h
  split at this <;> omega

theorem rf_size (hT : RtAt code base gcA enT) (H : Pt gcA bp 0 z 690 M R [] m) :
    Reaches code base (fun m' => ∃ R', R' 1 = chunk (R 2) ∧ R' 0 = R 0 ∧ R' 7 = R 7 ∧ R' 11 = R 11 ∧ R' 5 = R 5 ∧ R' 12 = R 12 ∧ Pt gcA bp 0 z 738 M R' [] m') m := by
  have fin : ∀ {s' : Cs} {m1 : X}, Pt gcA bp 0 z 738 (s'.m.mm (Vl.at gcA bp M R [] m)) (fun p => (s'.g p).w (Vl.at gcA bp M R [] m)) (s'.st.map (·.w (Vl.at gcA bp M R [] m))) m1 →
      s'.m = .mem 0 → s'.st = [] → (s'.g 1).w (Vl.at gcA bp M R [] m) = chunk (R 2) → s'.g 0 = .x 0 → s'.g 7 = .x 7 → s'.g 11 = .x 11 → s'.g 5 = .x 5 → s'.g 12 = .x 12 →
      ∃ R', R' 1 = chunk (R 2) ∧ R' 0 = R 0 ∧ R' 7 = R 7 ∧ R' 11 = R 11 ∧ R' 5 = R 5 ∧ R' 12 = R 12 ∧ Pt gcA bp 0 z 738 M R' [] m1 := by
    intro s' m1 h e0 e1 a1 a0 a7 a11 a5 a12
    rw [e0, e1] at h
    refine ⟨_, a1, ?_, ?_, ?_, ?_, ?_, h⟩
    · show (s'.g _).w _ = _; rw [a0]; rfl
    · show (s'.g _).w _ = _; rw [a7]; rfl
    · show (s'.g _).w _ = _; rw [a11]; rfl
    · show (s'.g _).w _ = _; rw [a5]; rfl
    · show (s'.g _).w _ = _; rw [a12]; rfl
  by_cases c : R 2 < 0xE0000
  · exact (seg rfC hT (Nat.zero_le _) rfl H (cs0 [.q (.lt (.x 2) (.k 0xE0000)) true] (by decide +kernel) (al_mem (q_lt (a := .x 2) (u := R 2) rfl rfl true (t1 c)) nofun))).mono
      fun m1 h => fin h rfl rfl (show chunk (R 2) = 0x100000 from ite_eq_left c).symm rfl rfl rfl rfl rfl
  · exact (seg rfC' hT (Nat.zero_le _) rfl H (cs0 [.q (.lt (.x 2) (.k 0xE0000)) false] (by decide +kernel) (al_mem (q_lt (a := .x 2) (u := R 2) rfl rfl false (f1 c)) nofun))).mono
      fun m1 h => fin h rfl rfl (show chunk (R 2) = ((R 2 >>> 3 + R 2 + 0x2FFFF) >>> 16) <<< 16 from ite_eq_right c).symm rfl rfl rfl rfl rfl

/-- What is written: the arena's frontier; the block's from-space, to-space, frontier, size and limit. -/
def rfm (M : Nat → UInt8) (aw rb nw w : UInt64) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 (write64 (write64 M (aw + 8) (nw + chunk w)) rb nw) (rb + 8) nw) (rb + 48) nw) (rb + 16) (chunk w)) (rb + 56) (lim nw w)

theorem rf_take {rb aw w : UInt64} (hT : RtAt code base gcA enT) (r0 : R 0 = rb) (r7 : R 7 = aw) (r1 : R 1 = chunk w) (room : read64 M (aw + 8) + chunk w ≤ read64 M (aw + 16)) (H : Pt gcA bp 0 z 738 M R [] m) :
    Reaches code base (fun m' => ∃ R', R' 10 = R 12 ∧ R' 12 = read64 M (aw + 8) ∧ R' 14 = lim (read64 M (aw + 8)) w ∧ R' 5 = R 5 ∧
      Pt gcA bp 0 z (if R 11 = 0 then 950 else 353) (rfm M aw rb (read64 M (aw + 8)) w) R' [] m') m := by
  have p1 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.x 7) (.k 8)) (a := aw + 8) (congrArg (· + (8 : UInt64)) r7) rfl
  have p2 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.x 7) (.k 16)) (a := aw + 16) (congrArg (· + (16 : UInt64)) r7) rfl
  have p3 : (Ex.add (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) (.x 1)).w (Vl.at gcA bp M R [] m) = read64 M (aw + 8) + chunk w := by
    show (Ex.ld _ _ _).w _ + R 1 = _; rw [p1, r1]
  have p4 : (Ex.sub (.add (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) (.x 1)) (.shr (.x 1) 4)).w (Vl.at gcA bp M R [] m) = lim (read64 M (aw + 8)) w := by
    show (Ex.add _ _).w _ - R 1 >>> 4 = _; rw [p3, r1]; rfl
  have fin : ∀ {o : Nat} {s' : Cs} {m1 : X}, Pt gcA bp 0 z o (s'.m.mm (Vl.at gcA bp M R [] m)) (fun p => (s'.g p).w (Vl.at gcA bp M R [] m)) (s'.st.map (·.w (Vl.at gcA bp M R [] m))) m1 →
      s'.m = .wr (.wr (.wr (.wr (.wr (.wr (.mem 0) (.add (.x 7) (.k 8)) (.add (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) (.x 1)) 8) (.x 0) (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) 8) (.add (.x 0) (.k 8)) (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) 8)
        (.add (.x 0) (.k 48)) (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) 8) (.add (.x 0) (.k 16)) (.x 1) 8) (.add (.x 0) (.k 56)) (.sub (.add (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) (.x 1)) (.shr (.x 1) 4)) 8 →
      s'.st = [] → s'.g 10 = .x 12 → s'.g 12 = .ld (.mem 0) (.add (.x 7) (.k 8)) 8 → s'.g 14 = .sub (.add (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) (.x 1)) (.shr (.x 1) 4) → s'.g 5 = .x 5 →
      ∃ R', R' 10 = R 12 ∧ R' 12 = read64 M (aw + 8) ∧ R' 14 = lim (read64 M (aw + 8)) w ∧ R' 5 = R 5 ∧ Pt gcA bp 0 z o (rfm M aw rb (read64 M (aw + 8)) w) R' [] m1 := by
    intro o s' m1 h e0 e1 a10 a12 a14 a5
    rw [e0, e1] at h
    refine ⟨_, ?_, ?_, ?_, ?_, h.of ?_⟩
    · show (s'.g _).w _ = _; rw [a10]; rfl
    · show (s'.g _).w _ = _; rw [a12]; exact p1
    · show (s'.g _).w _ = _; rw [a14]; exact p4
    · show (s'.g _).w _ = _; rw [a5]; rfl
    · show write64 (write64 (write64 (write64 (write64 (write64 M (R 7 + 8) ((Ex.add _ _).w _)) (R 0) ((Ex.ld _ _ _).w _)) (R 0 + 8) ((Ex.ld _ _ _).w _)) (R 0 + 48) ((Ex.ld _ _ _).w _)) (R 0 + 16) (R 1)) (R 0 + 56) ((Ex.sub _ _).w _) = _
      rw [p1, p3, p4, r7, r0, r1]; rfl
  have c1 : (Cn.q (.le (.add (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) (.x 1)) (.ld (.mem 0) (.add (.x 7) (.k 16)) 8)) true).holds (Vl.at gcA bp M R [] m) bp 0 := q_le p3 p2 room
  by_cases c : R 11 = 0
  · rw [ite_eq_left c]
    exact (seg rfD' hT (Nat.zero_le _) rfl H (cs0 [.q (.le (.add (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) (.x 1)) (.ld (.mem 0) (.add (.x 7) (.k 16)) 8)) true, .q (.eq (.x 11) (.k 0)) true] (by decide +kernel)
      (al_mem c1 (al_mem (q_eq (a := .x 11) (u := R 11) rfl rfl true (t1 c)) nofun)))).mono fun m1 h => fin h rfl rfl rfl rfl rfl rfl
  · rw [ite_eq_right c]
    exact (seg rfD hT (Nat.zero_le _) rfl H (cs0 [.q (.le (.add (.ld (.mem 0) (.add (.x 7) (.k 8)) 8) (.x 1)) (.ld (.mem 0) (.add (.x 7) (.k 16)) 8)) true, .q (.eq (.x 11) (.k 0)) false] (by decide +kernel)
      (al_mem c1 (al_mem (q_eq (a := .x 11) (u := R 11) rfl rfl false (f1 c)) nofun)))).mono fun m1 h => fin h rfl rfl rfl rfl rfl rfl

/-! ## Back to the comparison -/

/-- The way back is moved to the comparison, and an end in RAX with R12, if that has changed. -/
def bkm (M : Nat → UInt8) (bp ra e old nw : UInt64) : Nat → UInt8 :=
  write64 (if sit M ra = szR ∧ old ≠ 0 then write64 M (bp + 88) (e - old + nw) else M) (bp + 96) (ra + 18446744073709551602)

theorem rf_back {ra e : UInt64} (hT : RtAt code base gcA enT) (r5 : R 5 = bp) (lt : R 12 < R 14) (hr : read64 M (bp + 96) = ra) (he : read64 M (bp + 88) = e) (hs : sit M ra = szR ∨ sit M ra = szK)
    (H : Pt gcA bp 0 z 353 M R [] m) :
    Reaches code base (fun m' => ∃ R', R' 5 = R 5 ∧ R' 12 = R 12 ∧ R' 14 = R 14 ∧ Pt gcA bp 0 z 448 (bkm M bp ra e (R 10) (R 12)) R' [] m') m := by
  have p6 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.x 5) (.k 96)) (a := bp + 96) (congrArg (· + (96 : UInt64)) r5) rfl).trans hr
  have p7 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.ld (.mem 0) (.add (.x 5) (.k 96)) 8) (.k 18446744073709551602)) (a := ra + 18446744073709551602) (congrArg (· + (18446744073709551602 : UInt64)) p6) rfl
  have p8 : siE.w (Vl.at gcA bp M R [] m) = (read64 M (ra + 18446744073709551602) <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63) :=
    congrArg (fun w : UInt64 => (w <<< (UInt64.ofNat 24 &&& 63)) >>> (UInt64.ofNat 24 &&& 63)) p7
  have p9 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add (.x 5) (.k 88)) (a := bp + 88) (congrArg (· + (88 : UInt64)) r5) rfl).trans he
  have qR := five (read64 M (ra + 18446744073709551602)) 601562822988 (by decide)
  have qK := five (read64 M (ra + 18446744073709551602)) 601563085133 (by decide)
  have b88 : (Ex.add (.x 5) (.k 88)).w (Vl.at gcA bp M R [] m) = bp + 88 := congrArg (· + (88 : UInt64)) r5
  have b96 : (Ex.add (.x 5) (.k 96)).w (Vl.at gcA bp M R [] m) = bp + 96 := congrArg (· + (96 : UInt64)) r5
  have b14 : (Ex.add (.ld (.mem 0) (.add (.x 5) (.k 96)) 8) (.k 18446744073709551602)).w (Vl.at gcA bp M R [] m) = ra + 18446744073709551602 := congrArg (· + (18446744073709551602 : UInt64)) p6
  have fin : ∀ {s' : Cs} {m1 : X}, Pt gcA bp 0 z 448 (s'.m.mm (Vl.at gcA bp M R [] m)) (fun p => (s'.g p).w (Vl.at gcA bp M R [] m)) (s'.st.map (·.w (Vl.at gcA bp M R [] m))) m1 →
      s'.m.mm (Vl.at gcA bp M R [] m) = bkm M bp ra e (R 10) (R 12) → s'.st = [] → s'.g 5 = .x 5 → s'.g 12 = .x 12 → s'.g 14 = .x 14 →
      ∃ R', R' 5 = R 5 ∧ R' 12 = R 12 ∧ R' 14 = R 14 ∧ Pt gcA bp 0 z 448 (bkm M bp ra e (R 10) (R 12)) R' [] m1 := by
    intro s' m1 h e0 e1 a5 a12 a14
    rw [e0, e1] at h
    refine ⟨_, ?_, ?_, ?_, h⟩
    · show (s'.g _).w _ = _; rw [a5]; rfl
    · show (s'.g _).w _ = _; rw [a12]; rfl
    · show (s'.g _).w _ = _; rw [a14]; rfl
  have c0 : (Cn.q (.lt (.x 12) (.x 14)) true).holds (Vl.at gcA bp M R [] m) bp 0 := q_lt (a := .x 12) (b := .x 14) (u := R 12) (v := R 14) rfl rfl true (t1 lt)
  by_cases s1 : sit M ra = szR
  · have s2 : ¬ sit M ra = szK := fun h => absurd (s1.symm.trans h) (by decide)
    by_cases c : R 10 = 0
    · refine (seg rfE0 hT (Nat.zero_le _) rfl H (cs0 [.q (.lt (.x 12) (.x 14)) true, .q (.eq siE (.k 601563085133)) false, .q (.eq siE (.k 601562822988)) true, .q (.eq (.x 10) (.k 0)) true] (by decide +kernel)
        (al_mem c0 (al_mem (q_eq p8 rfl false (f1 fun h => s2 (qK ▸ h))) (al_mem (q_eq p8 rfl true (t1 (qR ▸ s1))) (al_mem (q_eq (a := .x 10) (u := R 10) rfl rfl true (t1 c)) nofun)))))).mono fun m1 h => fin h ?_ rfl rfl rfl rfl
      show write64 M ((Ex.add _ _).w _) ((Ex.add _ _).w _) = _
      rw [b96, b14]; unfold bkm; rw [ite_eq_right fun q => q.2 c]
    · refine (seg rfE hT (Nat.zero_le _) rfl H (cs0 [.q (.lt (.x 12) (.x 14)) true, .q (.eq siE (.k 601563085133)) false, .q (.eq siE (.k 601562822988)) true, .q (.eq (.x 10) (.k 0)) false] (by decide +kernel)
        (al_mem c0 (al_mem (q_eq p8 rfl false (f1 fun h => s2 (qK ▸ h))) (al_mem (q_eq p8 rfl true (t1 (qR ▸ s1))) (al_mem (q_eq (a := .x 10) (u := R 10) rfl rfl false (f1 c)) nofun)))))).mono fun m1 h => fin h ?_ rfl rfl rfl rfl
      show write64 (write64 M ((Ex.add _ _).w _) ((Ex.ld _ _ _).w _ - R 10 + R 12)) ((Ex.add _ _).w _) ((Ex.add _ _).w _) = _
      rw [b96, b14, b88, p9]; unfold bkm; rw [ite_eq_left ⟨s1, c⟩]
  · refine (seg rfE' hT (Nat.zero_le _) rfl H (cs0 [.q (.lt (.x 12) (.x 14)) true, .q (.eq siE (.k 601563085133)) true] (by decide +kernel)
      (al_mem c0 (al_mem (q_eq p8 rfl true (t1 (qK ▸ hs.resolve_left s1))) nofun)))).mono fun m1 h => fin h ?_ rfl rfl rfl rfl
    show write64 M ((Ex.add _ _).w _) ((Ex.add _ _).w _) = _
    rw [b96, b14]; unfold bkm; rw [ite_eq_right fun q => s1 q.1]

/-! ## The limit is put back -/

/-- The block of the region this thread allocates from: with none named, region 0's. -/
def blk (rb : UInt64) : UInt64 := if rb = 0 then 0x10000040 else rb

theorem rf_limit {rw_ rb : UInt64} (hT : RtAt code base gcA enT) (I : Idl M z.2.1 rw_ rb) (r14 : R 14 = 0) (H : Pt gcA bp 0 z 20 M R [] m) :
    Reaches code base (fun m' => ∃ R', R' 14 = read64 M (blk rb + 56) ∧ R' 10 = 0 ∧ R' 5 = R 5 ∧ R' 12 = R 12 ∧ Pt gcA bp 0 z 353 M R' [] m') m := by
  have gs : (Vl.at gcA bp M R [] m).z.1 = z.2.1 := congrArg (·.2.1) H.sg
  have r1 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .k 0x10000DA8) rfl rfl
  have r2 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := xT 77904) (a := read64 M 0x10000DA8 + 77904) (congrArg (· + (77904 : UInt64)) r1) rfl
  have r3 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .k 0x10000FC8) rfl rfl).trans I.fl
  have fin : ∀ {s' : Cs} {m1 : X}, Pt gcA bp 0 z 353 (s'.m.mm (Vl.at gcA bp M R [] m)) (fun p => (s'.g p).w (Vl.at gcA bp M R [] m)) (s'.st.map (·.w (Vl.at gcA bp M R [] m))) m1 →
      s'.m = .mem 0 → s'.st = [] → (s'.g 14).w (Vl.at gcA bp M R [] m) = read64 M (blk rb + 56) → s'.g 10 = .k 0 → s'.g 5 = .x 5 → s'.g 12 = .x 12 →
      ∃ R', R' 14 = read64 M (blk rb + 56) ∧ R' 10 = 0 ∧ R' 5 = R 5 ∧ R' 12 = R 12 ∧ Pt gcA bp 0 z 353 M R' [] m1 := by
    intro s' m1 h e0 e1 a14 a10 a5 a12
    rw [e0, e1] at h
    exact ⟨_, a14, by show (s'.g _).w _ = _; rw [a10]; rfl, by show (s'.g _).w _ = _; rw [a5]; rfl, by show (s'.g _).w _ = _; rw [a12]; rfl, h⟩
  have k1 : (Cn.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false).holds (Vl.at gcA bp M R [] m) bp 0 := q_eq r1 rfl false (f1 I.da)
  have k2 : (Cn.q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false).holds (Vl.at gcA bp M R [] m) bp 0 := q_eq r2 rfl false (f1 I.arm)
  have k3 : (Cn.q (.eq (.ld (.mem 0) (.k 0x10000FC8) 8) (.k 0)) true).holds (Vl.at gcA bp M R [] m) bp 0 := q_eq r3 rfl true (t1 rfl)
  have k4 : (Cn.q (.eq (.x 14) (.k 0)) true).holds (Vl.at gcA bp M R [] m) bp 0 := q_eq (a := .x 14) (u := R 14) rfl rfl true (t1 r14)
  have b0 : rb = 0 → (Ex.ld (.mem 0) (.k 268435576) 8).w (Vl.at gcA bp M R [] m) = read64 M (blk rb + 56) := fun h => l8 (by unfold blk; rw [ite_eq_left h]; rfl) rfl
  have b1 {e : Ex} (h0 : rb ≠ 0) (he : e.w (Vl.at gcA bp M R [] m) = rb) : (Ex.ld (.mem 0) (.add e (.k 56)) 8).w (Vl.at gcA bp M R [] m) = read64 M (blk rb + 56) :=
    l8 (by unfold blk; rw [ite_eq_right h0]; exact congrArg (· + (56 : UInt64)) he) rfl
  rcases I.rg with ⟨g, e⟩ | ⟨g, e⟩
  · have r5 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .k 0x10000F08) (a := rw_) e.symm rfl).trans I.rb
    have k5 : (Cn.q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true).holds (Vl.at gcA bp M R [] m) bp 0 := q_eq (u := readZ M 0x10000FF8 4) rfl rfl true (t1 g)
    by_cases h0 : rb = 0
    · exact (seg rfZ0 hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FC8) 8) (.k 0)) true,
        .q (.eq (.x 14) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) true] (by decide +kernel)
        (al_mem k1 (al_mem k2 (al_mem k3 (al_mem k4 (al_mem k5 (al_mem (q_eq r5 rfl true (t1 h0)) nofun)))))))).mono fun m1 h => fin h rfl rfl (b0 h0) rfl rfl rfl
    · exact (seg rfZ hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FC8) 8) (.k 0)) true,
        .q (.eq (.x 14) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000F08) 8) (.k 0)) false] (by decide +kernel)
        (al_mem k1 (al_mem k2 (al_mem k3 (al_mem k4 (al_mem k5 (al_mem (q_eq r5 rfl false (f1 h0)) nofun)))))))).mono fun m1 h => fin h rfl rfl (b1 h0 r5) rfl rfl rfl
  · have r4 := l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := .add .gs (.k 16)) (a := z.2.1 + 16) (congrArg (· + (16 : UInt64)) gs) rfl
    have r5 := (l8 (M := M) (ρ := Vl.at gcA bp M R [] m) (e := pcE) (a := rw_) ((congrArg (fun w : UInt64 => w <<< 2 + 0x10000F08) r4).trans e.symm) rfl).trans I.rb
    have k5 : (Cn.q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false).holds (Vl.at gcA bp M R [] m) bp 0 := q_eq (u := readZ M 0x10000FF8 4) rfl rfl false (f1 g)
    by_cases h0 : rb = 0
    · exact (seg rfZ0' hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FC8) 8) (.k 0)) true,
        .q (.eq (.x 14) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) pcE 8) (.k 0)) true] (by decide +kernel)
        (al_mem k1 (al_mem k2 (al_mem k3 (al_mem k4 (al_mem k5 (al_mem (q_eq r5 rfl true (t1 h0)) nofun)))))))).mono fun m1 h => fin h rfl rfl (b0 h0) rfl rfl rfl
    · exact (seg rfZ' hT (Nat.zero_le _) rfl H (cs0 [.q (.eq (.ld (.mem 0) (.k 0x10000DA8) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (xT 77904) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (.k 0x10000FC8) 8) (.k 0)) true,
        .q (.eq (.x 14) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) pcE 8) (.k 0)) false] (by decide +kernel)
        (al_mem k1 (al_mem k2 (al_mem k3 (al_mem k4 (al_mem k5 (al_mem (q_eq r5 rfl false (f1 h0)) nofun)))))))).mono fun m1 h => fin h rfl rfl (b1 h0 r5) rfl rfl rfl
end
end Mvmproof.Gcp
