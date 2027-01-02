import Mvmproof.Proofs.CollEntryRun
import Mvmproof.Proofs.CollOwn
import Mvmproof.Proofs.CollCalled

/-!
# The kernel's entry: from the call to the first root

The kernel's collector is entered with no other thread to stop and no arena to look at (`colB`, 0 to 288): it says that it is at work (the word 0x10000D28), pushes 12 registers and looks up the space's bounds; the heap is not one of two ages (0x10000D88 is 0).
`EntB`: what must be so at the call, and what `C.M0` is: memory when the first root is looked at.  `calledB_ok`: **from the call to the return**.
-/
namespace Mvmproof.Gcp
open Mvmproof
open Mvmproof.Co (Rts PtrC PtrO boxed Live Slot Moved)
variable [Gca]

/-- The kernel's run from the entry to the first root. -/
theorem eO : Cs.goes colB 12 [288] 0 (Cs.at 0) [false, false, true] = some (288, own_lit% Cs.goes colB 12 [288] 0 (Cs.at 0) [false, false, true]) := by kernel_rfl

/-- At the call of the kernel's collector. -/
structure EntB [Oth] (C : Rcx) (m0 : X) : Prop where
  sp : C.sp = C.bp
  rsp : m0.reg 4 = C.bp + 104
  sg : Sgs m0 = C.z
  rip : m0.rip + 5 < 2 ^ 64
  /-- memory when the first root is looked at is that at the call, but for the frame, one word, and where the collector pushes -/
  fr : ∀ a, Off C.sp 15 a → ¬ Bw 0x10000D28 a → (∀ i, i < 13 → ¬ Bw (C.fp i) a) → C.M0 a = m0.mem a
  v : ∀ i, i < 12 → read64 C.M0 (C.fp i) = m0.reg (frO.getD i 0)
  ra : read64 C.M0 (C.fp 12) = UInt64.ofNat (m0.rip + 5)
  on : C.r 0x10000D28 = 1
  /-- no handler's frame is being taken, and no collection is under way -/
  off : read64 m0.mem 0x10000D28 = 0
  lo : C.r 0x10000040 = UInt64.ofNat C.G.lo
  /-- the frame is not where the word is that says whether the heap is one of two ages -/
  d8 : 0x10000D90 ≤ C.bp.toNat ∨ C.bp.toNat + 104 ≤ 0x10000D88
  /-- no other reads or writes the stack; the words that only the hosted build writes are 0, and stay so -/
  F : Fit (C.bp + 104) 13
  kb : C.z.1 = 0 ∧ ∀ y, Zb y → Oth.R y ∧ C.M0 y = 0

section
variable [Oth] {C : Rcx} {m0 m : X} {s0 : UInt64}

theorem Rcx.fp_nat (hf : C.Fin) (ho : C.Ok) {i : Nat} (hi : i < 13) : (C.fp i).toNat = C.bp.toNat + 8 * i ∧ C.bp.toNat + 104 < 2 ^ 64 := by
  have := (ho.rt _ (hf.fr 12 (by decide))).2.1
  exact ⟨on (by omega), by omega⟩

/-- Two memories with the same word have the same bytes there. -/
theorem byte_eq {M M' : Nat → UInt8} {a x : Nat} (ha : a + 8 ≤ 2 ^ 64) (h1 : a ≤ x) (h2 : x < a + 8) (h : read64 M (UInt64.ofNat a) = read64 M' (UInt64.ofNat a)) : M x = M' x := by
  rw [word_byte (M := M) (M' := M) ha h1 h2, word_byte (M := M') (M' := M) ha h1 h2, h]

/-- What the run's expressions are about. -/
def vB (sp : UInt64) (z : Sgt) (M : Nat → UInt8) (R : Nat → UInt64) : Vl where
  x i := if 4096 ≤ i then UInt64.ofNat (gcA + (i - 4096)) else if i = 4 then sp else if i = 41 then z.1 else R i
  m _ := M
  z := z.2

set_option maxRecDepth 100000 in
/-- **The kernel's entry**: from the call to the first root. -/
theorem entryB_ok (hb : bareM = true) (E : EntB C m0) (hC : C.All s0) (hf : C.Fin) (hT : RtAt C.code C.base gcA colB) (hG : gcA + 2017 = C.A - 8250) (htab : CAt C.code C.base C.A (some oScan) scanT) (hstk : C.G.Stk C.M0 C.sp 15) :
    Rch C.code C.base (fun m' => ∃ R, Cpx C.code C.base C.A C.G C.sp 15 C.M0 R ∧ R 13 = UInt64.ofNat C.G.ts ∧ R 5 = C.bp ∧ Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m') (called m0) := by
  have ho := hC.ok
  have top := (Rcx.fp_nat hf ho (i := 0) (by decide)).2
  have rs : m0.reg 4 - 8 = C.bp + 96 := by rw [E.rsp, UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  have b96 : (C.bp + 96).toNat = C.bp.toNat + 96 := by rw [UInt64.toNat_add]; show (_ + 96) % 2 ^ 64 = _; omega
  have e12 : C.bp + 96 = C.fp 12 := UInt64.toNat_inj.mp (by rw [b96, (Rcx.fp_nat hf ho (by decide)).1])
  have cm : (called m0).mem = write64 m0.mem (C.fp 12) (UInt64.ofNat (m0.rip + 5)) := by show write64 _ (m0.reg 4 - 8) _ = _; rw [rs, e12]
  have b104 : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  have F12 : Fit (C.bp + 96) 12 := ⟨by omega, fun y h => E.F.fr y (by unfold Off at h ⊢; rw [b96] at h; rw [b104]; omega)⟩
  have f12 := (Rcx.fp_nat hf ho (i := 12) (by decide)).1
  -- a word that stays, apart from the one that is written, is at the call what it is in `M0`
  have rd {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) (n : a.toNat + 8 ≤ 0x10000D28 ∨ 0x10000D30 ≤ a.toNat) (k : ∀ y, Bw a y → Off C.sp 15 y ∧ (y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y)) : read64 (called m0).mem a = C.r a :=
    rd_bytes l fun y hy => by
      obtain ⟨k1, k2⟩ := k y hy
      rw [cm, wr_out (by omega) (by unfold Bw; omega), E.fr y k1 (by unfold Bw at hy ⊢; show ¬ ((0x10000D28 : Nat) ≤ y ∧ y < 0x10000D28 + 8); omega)
        fun i hi q => by unfold Bw at q; rw [(Rcx.fp_nat hf ho hi).1] at q; omega]
  have kk {a : UInt64} (h : C.Kw a ∧ a.toNat + 8 ≤ 2 ^ 64) : ∀ y, Bw a y → Off C.sp 15 y ∧ (y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) := fun y hy =>
    have k := Kw.at h.1 h.2 hy; ⟨(ho.kp y k).2.2.2.2, kw_fr hf ho k⟩
  have kd : ∀ y, Bw 0x10000D88 y → Off C.sp 15 y ∧ (y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y) := fun y hy => by
    have hy : (0x10000D88 : Nat) ≤ y ∧ y < 0x10000D88 + 8 := hy
    have := ((ho.rt _ hf.d88.1).2.2 (y - 0x10000D88) (by omega)).2.2.2.2
    rw [show (0x10000D88 : Nat) + (y - 0x10000D88) = y by omega] at this
    exact ⟨this, by have := E.d8; omega⟩
  have w2 : C.wd 2 = 0x10000D28 := Rcx.wd2b hb
  have n4 {i : Nat} (h : i < 4) := nW_4 h
  have r08 : read64 (called m0).mem 0x10000F08 = 0 := (rd (by decide) (by decide) (kk (hf.k0 _ (by simp [Rcx.rd0])))).trans hf.reg
  have r40 : read64 (called m0).mem 0x10000040 = UInt64.ofNat C.G.lo := (rd (a := 0x10000040) (by decide) (by decide) (kk (hf.kw 0 (n4 (by decide))))).trans E.lo
  have k50 := kk (hf.k0 0x10000050 (by simp [Rcx.rd0]))
  have r50 : read64 (called m0).mem 0x10000050 = UInt64.ofNat (C.G.hi - C.G.lo) := (rd (by decide) (by decide) k50).trans hf.n
  have rgn0 : rgn C.M0 = 0x10000040 := by unfold rgn; exact ite_eq_left hf.reg
  have k48 := kk (hf.kw 1 (n4 (by decide)))
  have r48 : read64 (called m0).mem 0x10000048 = UInt64.ofNat C.G.ts := (rd (a := 0x10000048) (by decide) (by decide) k48).trans (by have := hC.at_.ts; rw [rgn0] at this; exact this)
  have k58 := kk (a := 0x10000058) ⟨by have := hC.a.rs.2; rw [rgn0] at this; exact this, by decide⟩
  have rd8 : read64 (called m0).mem 0x10000D88 = 0 := (rd (by decide) (by decide) kd).trans hf.d88.2
  -- what the run asks
  have of' : ∀ y, y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y → Off (C.bp + 96) 12 y := fun y h => by unfold Off; rw [b96]; omega
  have ok {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) (k : ∀ y, Bw a y → Off C.sp 15 y ∧ (y < C.bp.toNat ∨ C.bp.toNat + 104 ≤ y)) (n : ∀ y, Bw a y → ¬ Oth.D y) : ∀ i : Nat, i < 8 → Ofr (C.bp + 96) 12 (a + i.toUInt64).toNat :=
    fun i hi => ⟨of' _ (k _ (Bw.of l hi)).2, n _ (Bw.of l hi)⟩
  have nk {a : UInt64} (h : C.Kw a ∧ a.toNat + 8 ≤ 2 ^ 64) : ∀ y, Bw a y → ¬ Oth.D y := fun y hy => ho.kO y (Kw.at h.1 h.2 hy)
  have nd : ∀ y, Bw 0x10000D88 y → ¬ Oth.D y := fun y hy => by
    have hy : (0x10000D88 : Nat) ≤ y ∧ y < 0x10000D88 + 8 := hy
    have := ho.rO _ hf.d88.1 (y - 0x10000D88) (by omega)
    rwa [show (0x10000D88 : Nat) + (y - 0x10000D88) = y by omega] at this
  let ρ := vB (C.bp + 96) C.z (called m0).mem m0.reg
  have sgc : Sgs (called m0) = C.z := (Sgs.upd (m := m0) (m' := called m0) rfl fun p hp => upd_ne (show p ≠ 4 by omega) _).trans E.sg
  have r4 : (called m0).reg 4 = C.bp + 96 := by show upd m0.reg 4 (m0.reg 4 - 8) 4 = _; rw [upd_eq]; exact rs
  have H0 : CxAt ρ (C.bp + 96) 12 (Cs.at 0) (called m0) := by
    have q := SAt.start (called m0) 12
    rw [r4] at q
    refine ⟨q, fun p h1 h2 => ?_, rfl, .none, sgc⟩
    have g : ∀ p, p < 16 → (Cs.at 0).g p = .x p := fun p hp => init_g hp
    rw [g p h1]
    show upd m0.reg 4 _ p = if 4096 ≤ p then _ else if p = 4 then _ else if p = 41 then _ else m0.reg p
    rw [upd_ne h2, ite_eq_right (by omega), ite_eq_right h2, ite_eq_right (by omega)]
  have wd2 := hf.kw 2 (n4 (by decide))
  have k2 := kk wd2
  have fr2 := hf.wO 2 (n4 (by decide)) (.inl (by decide))
  rw [w2] at wd2 k2 fr2
  have hg := eO
  unfold Cs.goes at hg
  obtain ⟨t0, ht, e⟩ := Option.map_eq_some_iff.mp hg
  have tl := from_tail (Tail.start hT.ok) ht
  rw [Nat.zero_add] at tl
  have run := run_ok (ρ := ρ) hT F12 rfl (fun k => by show (if 4096 ≤ 4096 + k then _ else _) = _; rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]) 4000 0 t0 (Cs.at 0) _ (called m0) tl rfl H0 (by
    rw [e]
    have a08 := kk (hf.k0 0x10000F08 (by simp [Rcx.rd0]))
    have b08 := ok (by decide) a08 (nk (hf.k0 0x10000F08 (by simp [Rcx.rd0])))
    have q08 : (Ex.ld (.mem 0) (.k 268439304) 8).w ρ = 0 := (readZ_8 _ _).trans r08
    have qd8 : (Ex.ld (.mem 0) (.k 268438920) 8).w ρ = 0 := (readZ_8 _ _).trans rd8
    refine al_mem (fun i hi => ⟨of' _ (k2 _ (Bw.of (by decide) hi)).2, fr2 _ (Bw.of (by decide) hi)⟩) (al_mem b08 (al_mem (q_eq q08 rfl true (t1 rfl)) (al_mem ?_ (al_mem ?_ (al_mem ?_ (al_mem ?_ (al_mem b08
      (al_mem (q_eq q08 rfl true (t1 rfl)) (al_mem ?_ (al_mem (q_eq qd8 rfl true (t1 rfl)) nofun))))))))))
    · exact ok (a := 0x10000040) (by decide) (kk (hf.kw 0 (n4 (by decide)))) (nk (hf.kw 0 (n4 (by decide))))
    · exact ok (a := 0x10000048) (by decide) k48 (nk (hf.kw 1 (n4 (by decide))))
    · exact ok (a := 0x10000050) (by decide) k50 (nk (hf.k0 0x10000050 (by simp [Rcx.rd0])))
    · exact ok (a := 0x10000058) (by decide) k58 (nk ⟨by have := hC.a.rs.2; rw [rgn0] at this; exact this, by decide⟩)
    · exact ok (a := 0x10000D88) (by decide) kd nd)
  rw [e] at run
  refine run.mono fun m1 ⟨hr, H1⟩ => ?_
  have g5 := H1.reg 5 (by decide) (by decide)
  have h5 : m1.reg 5 = C.bp := by rw [g5]; show C.bp + 96 + 18446744073709551520 = C.bp; rw [UInt64.add_assoc]; exact UInt64.add_zero _
  refine ⟨m1.reg, ⟨htab, ho.ok, hC.at_, hstk, H1.reg 12 (by decide) (by decide), H1.reg 14 (by decide) (by decide), ?_, ?_⟩, ?_, h5, ?_⟩
  · exact (H1.reg 3 (by decide) (by decide)).trans ((readZ_8 _ _).trans r40)
  · refine (H1.reg 1 (by decide) (by decide)).trans ?_
    show readZ _ 0x10000050 8 + readZ _ 0x10000040 8 = _
    rw [readZ_8, readZ_8]
    refine (congr (congrArg _ r50) r40).trans ?_
    rw [← UInt64.ofNat_add, Nat.sub_add_cancel ho.ok.ne.1]
  · exact (H1.reg 13 (by decide) (by decide)).trans ((readZ_8 _ _).trans r48)
  -- memory
  have W := H1.stk.words
  have ln : ∀ i, i < 12 → read64 m1.mem (C.fp i) = read64 C.M0 (C.fp i) := fun i hi => by
    have w := W.get (k := i) (w := m0.reg (frO.getD i 0)) (by rw [b96]; show 8 * 12 ≤ _; omega) (by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) with r | r | r | r | r | r | r | r | r | r | r | r <;> subst r <;> rfl)
    rw [E.v i hi, ← w]
    have ad : C.fp i = C.bp + 96 - UInt64.ofNat (8 * 12) + UInt64.ofNat (8 * i) := by
      rw [show C.bp + 96 - UInt64.ofNat (8 * 12) = C.bp from UInt64.add_sub_cancel _ _]
      unfold Rcx.fp; rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
    exact congrArg (read64 m1.mem) ad
  refine ⟨?_, ⟨fun _ _ => rfl, ?_, trivial, Nat.zero_le _, fun a ha => ?_⟩, fun _ _ _ => rfl, H1.fs, fun _ => E.kb⟩
  · rw [hr, ← hG, loc_b hb]; rfl
  · rw [H1.stk.rsp, E.sp]; show C.bp + 96 - UInt64.ofNat (8 * 12) = C.bp - 0; rw [UInt64.sub_zero]; exact UInt64.add_sub_cancel _ _
  · by_cases c : ∃ i, i < 13 ∧ Bw (C.fp i) a
    · obtain ⟨i, hi, q⟩ := c
      have n := (Rcx.fp_nat hf ho hi).1
      unfold Bw at q; rw [n] at q
      refine byte_eq (a := C.bp.toNat + 8 * i) (by omega) q.1 q.2 ?_
      by_cases j : i < 12
      · exact ln i j
      · have j : i = 12 := by omega
        subst j
        show read64 _ (C.fp 12) = read64 _ (C.fp 12)
        refine Eq.trans ?_ E.ra.symm
        refine (rd_bytes (M' := (called m0).mem) (by omega) fun y hy => ?_).trans (by rw [cm]; exact read64_write64 _ _ _)
        have o : Off (C.bp + 96) 12 y := by unfold Bw at hy; unfold Off; rw [b96]; omega
        rw [H1.stk.oth y o]
        exact wr_out (a := 0x10000D28) (by decide) fun q => by
          have := (k2 y q).2; unfold Bw at hy; omega
    · have c : ∀ i, i < 13 → ¬ Bw (C.fp i) a := fun i hi q => c ⟨i, hi, q⟩
      have o : Off (C.bp + 96) 12 a := Classical.byContradiction fun q => by
        unfold Off at q; rw [b96] at q
        refine c ((a - C.bp.toNat) / 8) (by omega) ?_
        unfold Bw; rw [(Rcx.fp_nat hf ho (by omega)).1]; omega
      rw [H1.stk.oth a o]
      by_cases d : Bw 0x10000D28 a
      · refine byte_eq (a := 0x10000D28) (by decide) d.1 d.2 ?_
        exact (read64_write64 (called m0).mem 0x10000D28 1).trans E.on.symm
      · rw [E.fr a ha d c]
        refine (wr_out (a := 0x10000D28) (by decide) d).trans ?_
        show (called m0).mem a = _
        rw [cm]; exact wr_out (by omega) (c 12 (by decide))

/-- What the kernel's entry leaves alone. -/
def UnwB (y : Nat) : Prop := ¬ Bw 0x10000D28 y

theorem EntB.went (hb : bareM = true) (E : EntB C m0) (hC : C.All s0) (hf : C.Fin) : EntryDone C m0 UnwB where
  rsp := E.rsp
  sg := E.sg
  rip := E.rip
  reg q hq := by
    obtain ⟨h1, h2⟩ := (by decide : ∀ q ∈ frR, q.2 < 12 ∧ frO.getD q.2 0 = q.1) q hq
    rw [← h2]; exact E.v _ h1
  ret := E.ra
  kept y h1 h2 h3 := E.fr y h1 h3 fun i hi q => by unfold Bw at q; rw [(Rcx.fp_nat hf hC.ok hi).1] at q; omega
  stay y h := by
    have w := hf.kw 2 (nW_4 (by decide))
    rw [Rcx.wd2b hb] at w
    exact Kw.at w.1 w.2 (Classical.byContradiction h)
  fl h := absurd (hb.symm.trans h) (by decide)
  fb _ y f q := by
    have q : (0x10000D28 : Nat) ≤ y ∧ y < 0x10000D28 + 8 := q
    unfold Flag at f; omega
  tr _ y f := zero_byte (a := 0x10000D28) E.off (by decide) f.1 f.2

/-- **From the call to the return, the kernel's collector takes the step that is counted on**: every object that can be reached has been copied, every root points to the copy, and the machine is otherwise what it was; or what can be reached does not fit in a space.
The kernel's collector does not ask whether it does, and nothing is said of it then. -/
theorem calledB_swept {ι : Type} {Y : _root_.Mvmproof.Lay ι} {i : ι} {H Ch : UInt64 → Prop} (hb : bareM = true) (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hT : RtAt C.code C.base gcA colB) (hG : gcA + 2017 = C.A - 8250)
    (htab : CAt C.code C.base C.A (some oScan) scanT) (hstk : C.G.Stk C.M0 C.sp 15) (E : EntB C m0) (T : CalledU UnwB C Y i H Ch m0)
    (hcol : ∀ r M b a, EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc m0) → Moved Y H (C.ob H) Ch r M a C.tn → Aft C Y.O M a → Y.col i (.gc r M b) a) :
    Reaches C.code C.base (fun m' => (∃ a, Y.Coll i m0 a ∧ m' = m0.swept a m') ∨ C.Over) (called m0) :=
  have top := (Rcx.fp_nat hf hC.ok (i := 0) (by decide)).2
  have b104 : (C.bp + 104).toNat = C.bp.toNat + 104 := by rw [UInt64.toNat_add]; show (_ + 104) % 2 ^ 64 = _; omega
  (entryB_ok hb E hC hf hT hG htab hstk).reaches.trans fun _ ⟨_, hx, h13, h5, H⟩ =>
    (coll_swept (fun h => absurd (hb.symm.trans h) (by decide)) (fun y h1 h2 => E.F.fr y (by unfold Off; rw [b104]; omega)) hC hf hc hc' hx h13 h5 H hstk (T.call (E.went hb hC hf) hC hf hstk) hcol).mono fun _ h => h.imp_right (·.1)

/-- What is there fits, if the objects reach up to less than the limit in the space being left: the spaces are of one size. -/
theorem Rcx.fitsB (hw : Wf0 C.G C.M0 C.top) (ht : C.G.lo ≤ C.top) (h : C.top + (C.G.lb - C.G.la) + rsv (C.G.hi - C.G.lo) < C.G.hi) : ¬ C.Over := fun ⟨_, _, c, l⟩ => by
  have := hw.live c; unfold Rcx.lim at l; omega

/-- **So if the objects reach up to less than the limit, the collector always comes back**, and what the program reaches is copied. -/
theorem calledB_fits {ι : Type} {Y : _root_.Mvmproof.Lay ι} {i : ι} {H Ch : UInt64 → Prop} (hb : bareM = true) (hC : C.All s0) (hf : C.Fin) (hc : C.Code) (hc' : C.CodeS) (hT : RtAt C.code C.base gcA colB) (hG : gcA + 2017 = C.A - 8250)
    (htab : CAt C.code C.base C.A (some oScan) scanT) (hstk : C.G.Stk C.M0 C.sp 15) (E : EntB C m0) (T : CalledU UnwB C Y i H Ch m0)
    (hw : Wf0 C.G C.M0 C.top) (ht : C.G.lo ≤ C.top) (h : C.top + (C.G.lb - C.G.la) + rsv (C.G.hi - C.G.lo) < C.G.hi)
    (hcol : ∀ r M b a, EvOk Y.O (Y.stk i) (Y.fs i) (Y.V i) (.gc r M b) (.gc m0) → Moved Y H (C.ob H) Ch r M a C.tn → Aft C Y.O M a → Y.col i (.gc r M b) a) :
    Reaches C.code C.base (fun m' => ∃ a, Y.Coll i m0 a ∧ m' = m0.swept a m') (called m0) :=
  (calledB_swept hb hC hf hc hc' hT hG htab hstk E T hcol).mono fun _ q => q.resolve_right (Rcx.fitsB hw ht h)
end
end Mvmproof.Gcp
