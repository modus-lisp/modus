import Mvmproof.Proofs.CollEntryRun

/-!
# From the collector's entry to the first root

`entry_ok`: called at `m0`, one thread running, the collector comes to the first root with its registers and memory as `coll_ok` asks.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Hosted]

-- a slot: this thread's, another's; there are as many as the block says, or 16
goes_def enM0 := Cs.goes enT 15 [1310, 1520] 1310 (Cs.at 0) [true, false, true]
goes_def enM1 := Cs.goes enT 15 [1310, 1520] 1310 (Cs.at 0) [false, false, true]
goes_def enO0 := Cs.goes enT 15 [1310, 1520] 1310 (Cs.at 0) [true, false, false, true]
goes_def enO1 := Cs.goes enT 15 [1310, 1520] 1310 (Cs.at 0) [false, false, false, true]
goes_def enE0 := Cs.goes enT 15 [1310, 1520] 1310 (Cs.at 0) [true, true]
goes_def enE1 := Cs.goes enT 15 [1310, 1520] 1310 (Cs.at 0) [false, true]
-- the arena, the spaces
goes_def enW := Cs.goes enT 15 [1535] 1520 (Cs.at 0) []
goes_def enC := Cs.goes enT 15 [] 1535 (Cs.at 0) [false, false, false, false, true, false, false, false, false, true]
goes_def enC' := Cs.goes enT 15 [] 1535 (Cs.at 0) [false, false, false, false, true, true, false, true, false, true]
-- nothing in the arena
goes_def enD := Cs.goes enT 15 [] 1535 (Cs.at 0) [false, false, false, true, true, false, false, false, false, true]
goes_def enD' := Cs.goes enT 15 [] 1535 (Cs.at 0) [false, false, false, true, true, true, false, true, false, true]

section
variable {C : Rcx} {M : Nat → UInt8} {V : Nat → UInt64} {ρ : Vl} {m0 m : X} {R : Nat → UInt64}

/-! ## No other thread runs -/

abbrev S19 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
abbrev S20 : List Nat := 20 :: S19
abbrev tE (n : UInt64) : Ex := .add (.ld (.mem 0) (bE 18446744073709551608) 8) (.k n)
abbrev sxE : Ex := .add (.add (.add (.shl (.x 7) 7) (.k 256)) (.ld (.mem 0) (bE 18446744073709551608) 8)) (.k 104)
abbrev iE : Ex := .shl (.add (.x 7) (.k 1)) 1
abbrev nmL : Nms := [(bE 18446744073709551608, 13), (tE 248, 30), (bE 18446744073709551600, 14)]

theorem Ent.slots (E : Ent C m0) (ho : C.Ok) (hk : C.BOk) (hT : CAt C.code C.base gcA none enT) : ∀ (j i : Nat) {R : Nat → UInt64} {m : X}, C.sN.toNat - i ≤ j → i ≤ C.sN.toNat → Em C m0.mem (C.vat m0 S19) m.mem →
    R 5 = C.bp → R 12 = m0.reg 12 → R 7 = UInt64.ofNat i → Pt gcA C.sp 15 C.z 1310 m.mem R [] m →
    Reaches C.code C.base (fun m' => Em C m0.mem (C.vat m0 S19) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ Pt gcA C.sp 15 C.z 1520 m'.mem R [] m') m
  | j, i, R, m, hj, hi, h, h5, h12, h7, H => by
    have hl := E.loc
    have n56 := hk.n56
    have hc : 8 * 15 ≤ C.sp.toNat := by have := ho.fit; omega
    have b (n : UInt64) : (bE n).w (Vl.at gcA C.sp m.mem R [] m) = C.bp + n := congrArg (· + n) h5
    have tb : (Ex.ld (.mem 0) (bE 18446744073709551608) 8).w (Vl.at gcA C.sp m.mem R [] m) = C.tb := h.ldw rfl 13 (by omega) (b _)
    have me : (Ex.ld (.mem 0) (bE 18446744073709551600) 8).w (Vl.at gcA C.sp m.mem R [] m) = C.me + 2 := h.ldw rfl 14 (by omega) (b _)
    have n30 : (tE 248).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 30 := congrArg (· + (248 : UInt64)) tb
    have r30 := h.ld E.toEntR rfl 30 (by omega) (by omega) n30
    have iv : iE.w (Vl.at gcA C.sp m.mem R [] m) = UInt64.ofNat (i + 1) <<< 1 := by
      show (R 7 + 1) <<< 1 = _; rw [h7, succ_w]
    have sv : sxE.w (Vl.at gcA C.sp m.mem R [] m) = C.sl i + 104 := by
      rw [Ex.w_add, Ex.w_add, Ex.w_add, Ex.w_shl, tb]; show (R 7) <<< 7 + 256 + C.tb + 104 = _; rw [h7]; rfl
    have L : ∀ p ∈ nmL, p.2 < 41 ∧ p.1.w (Vl.at gcA C.sp m.mem R [] m) = C.ea p.2 := al1 ⟨by decide, b _⟩ (al1 ⟨by decide, n30⟩ (al1 ⟨by decide, b _⟩ nofun))
    have O : ∀ p ∈ nmL, ∀ y, Bw (C.ea p.2) y → Off C.sp 15 y := fun p hp y hy => hl.off (L p hp).1 hy
    have x7 : (Ex.x 7).w (Vl.at gcA C.sp m.mem R [] m) = UInt64.ofNat i := h7
    have lt : (UInt64.ofNat i < C.sN) = (i < C.sN.toNat) := by rw [UInt64.lt_iff_toNat_lt, on (by omega)]
    -- it goes on
    have go : i < C.sN.toNat → ∀ {R' : Nat → UInt64} {m1 : X}, Pt gcA C.sp 15 C.z 1310 m.mem R' [] m1 → R' 5 = R 5 → R' 12 = R 12 → R' 7 = R 7 + 1 →
        Reaches C.code C.base (fun m' => Em C m0.mem (C.vat m0 S19) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ Pt gcA C.sp 15 C.z 1520 m'.mem R [] m') m1 := fun hi' {R' m1} H1 a5 a12 a7 => by
      cases j with
      | zero => omega
      | succ j => exact Ent.slots E ho hk hT j (i + 1) (by omega) hi' (h.mch hl H1.stk) (a5.trans h5) (a12.trans h12) (by rw [a7, h7, succ_w]) H1.own
    by_cases hi' : i < C.sN.toNat
    · by_cases e : C.r (C.tb + 248) = 0
      · have q1 := q_eq (sp := C.sp) (cap := 15) (b := .k 0) r30 rfl true (t1 e)
        have q2 := q_lt (sp := C.sp) (cap := 15) x7 (b := .k 16) (v := C.sN) (by unfold Rcx.sN; rw [ite_eq_left e]; rfl) true (t1 (lt ▸ hi'))
        by_cases o : UInt64.ofNat (i + 1) <<< 1 = C.me + 2
        · exact (seg enM1 hT (.mk hc) rfl H (cs_ok hl nmL [_, _, .q (.eq iE (.ld (.mem 0) (bE 18446744073709551600) 8)) true] (by decide +kernel) L O
            (al_mem q1 (al_mem q2 (al_mem (q_eq iv me true (t1 o)) nofun))))).reaches.trans fun m1 H1 => go hi' H1 rfl rfl rfl
        · obtain ⟨s1, s2, s3, s4⟩ := (E.sl i hi').resolve_left o
          have sr : (Ex.ld (.mem 0) sxE 8).w (Vl.at gcA C.sp m.mem R [] m) = C.r (C.sl i + 104) := by
            show readZ m.mem (sxE.w _) 8 = _; rw [sv, readZ_8]; exact h.far E.em s2 s3 s4
          exact (seg enO1 hT (.mk hc) rfl H (cs_ok hl nmL [_, _, .q (.eq iE (.ld (.mem 0) (bE 18446744073709551600) 8)) false, .off sxE 8, .q (.eq (.ld (.mem 0) sxE 8) (.k 3)) false] (by decide +kernel) L O
            (al_mem q1 (al_mem q2 (al_mem (q_eq iv me false (f1 o)) (al_mem (fun j hj => by rw [sv]; exact ⟨s3 _ (Bw.of s2 hj), id⟩) (al_mem (q_eq sr rfl false (f1 s1)) nofun))))))).reaches.trans fun m1 H1 => go hi' H1 rfl rfl rfl
      · have q1 := q_eq (sp := C.sp) (cap := 15) (b := .k 0) r30 rfl false (f1 e)
        have q2 := q_lt (sp := C.sp) (cap := 15) x7 (v := C.sN) (r30.trans (by unfold Rcx.sN; rw [ite_eq_right e]; rfl)) true (t1 (lt ▸ hi'))
        by_cases o : UInt64.ofNat (i + 1) <<< 1 = C.me + 2
        · exact (seg enM0 hT (.mk hc) rfl H (cs_ok hl nmL [_, _, .q (.eq iE (.ld (.mem 0) (bE 18446744073709551600) 8)) true] (by decide +kernel) L O
            (al_mem q1 (al_mem q2 (al_mem (q_eq iv me true (t1 o)) nofun))))).reaches.trans fun m1 H1 => go hi' H1 rfl rfl rfl
        · obtain ⟨s1, s2, s3, s4⟩ := (E.sl i hi').resolve_left o
          have sr : (Ex.ld (.mem 0) sxE 8).w (Vl.at gcA C.sp m.mem R [] m) = C.r (C.sl i + 104) := by
            show readZ m.mem (sxE.w _) 8 = _; rw [sv, readZ_8]; exact h.far E.em s2 s3 s4
          exact (seg enO0 hT (.mk hc) rfl H (cs_ok hl nmL [_, _, .q (.eq iE (.ld (.mem 0) (bE 18446744073709551600) 8)) false, .off sxE 8, .q (.eq (.ld (.mem 0) sxE 8) (.k 3)) false] (by decide +kernel) L O
            (al_mem q1 (al_mem q2 (al_mem (q_eq iv me false (f1 o)) (al_mem (fun j hj => by rw [sv]; exact ⟨s3 _ (Bw.of s2 hj), id⟩) (al_mem (q_eq sr rfl false (f1 s1)) nofun))))))).reaches.trans fun m1 H1 => go hi' H1 rfl rfl rfl
    · by_cases e : C.r (C.tb + 248) = 0
      · have q1 := q_eq (sp := C.sp) (cap := 15) (b := .k 0) r30 rfl true (t1 e)
        have q2 := q_lt (sp := C.sp) (cap := 15) x7 (b := .k 16) (v := C.sN) (by unfold Rcx.sN; rw [ite_eq_left e]; rfl) false (f1 (lt ▸ hi'))
        exact (seg enE1 hT (.mk hc) rfl H (cs_ok hl nmL [_, _] (by decide +kernel) L O (al_mem q1 (al_mem q2 nofun)))).reaches.mono fun m1 H1 => by
          refine ⟨h.mch hl H1.stk, _, ?_, ?_, H1.own⟩
          · exact h5
          · exact h12
      · have q1 := q_eq (sp := C.sp) (cap := 15) (b := .k 0) r30 rfl false (f1 e)
        have q2 := q_lt (sp := C.sp) (cap := 15) x7 (v := C.sN) (r30.trans (by unfold Rcx.sN; rw [ite_eq_right e]; rfl)) false (f1 (lt ▸ hi'))
        exact (seg enE0 hT (.mk hc) rfl H (cs_ok hl nmL [_, _] (by decide +kernel) L O (al_mem q1 (al_mem q2 nofun)))).reaches.mono fun m1 H1 => by
          refine ⟨h.mch hl H1.stk, _, ?_, ?_, H1.own⟩
          · exact h5
          · exact h12
/-! ## The arena and the spaces -/

abbrev aE (n : UInt64) : Ex := .add (.ld (.mem 0) (tE 88) 8) (.k n)
abbrev kEx (n : UInt64) : Ex := .ld (.mem 0) (.k n) 8
abbrev nmC : Nms := [(bE 18446744073709551608, 13), (tE 136, 22), (.k 0x10000DC0, 31), (tE 88, 32), (aE 48128, 33), (aE 48136, 34), (tE 128, 21), (.add (.x 41) (.k 268457520), 35), (.k 0x10000FF8, 28), (.k 0x10000F08, 29),
  (.k 0x10000040, 36), (.k 0x10000048, 37), (.k 0x10000050, 38), (.k 0x10000058, 39), (.k 0x10000D38, 23), (.k 0x10000D88, 40)]

/-- What is written, the last first. -/
abbrev wrC : List (Nat × Ex × Ex) := [(23, .k 0x10000D38, .add (kEx 0x10000D38) (.shl (.sub (.x 12) (kEx 0x10000040)) 1)), (22, tE 136, .ld (.mem 0) (aE 48136) 8), (21, tE 128, .ld (.mem 0) (aE 48128) 8), (22, tE 136, .k 0)]
abbrev wrD : List (Nat × Ex × Ex) := [(23, .k 0x10000D38, .add (kEx 0x10000D38) (.shl (.sub (.x 12) (kEx 0x10000040)) 1)), (22, tE 136, .k 0)]

/-- It says that it does not sleep. -/
theorem Ent.awake (E : Ent C m0) (ho : C.Ok) (hT : CAt C.code C.base gcA none enT) (h : Em C m0.mem (C.vat m0 S19) m.mem) (h5 : R 5 = C.bp) (h12 : R 12 = m0.reg 12) (H : Pt gcA C.sp 15 C.z 1520 m.mem R [] m) :
    Reaches C.code C.base (fun m' => Em C m0.mem (C.vat m0 S20) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = m0.reg 12 ∧ Pt gcA C.sp 15 C.z 1535 m'.mem R [] m') m := by
  have hl := E.loc
  have b (n : UInt64) : (bE n).w (Vl.at gcA C.sp m.mem R [] m) = C.bp + n := congrArg (· + n) h5
  have tb : (Ex.ld (.mem 0) (bE 18446744073709551608) 8).w (Vl.at gcA C.sp m.mem R [] m) = C.tb := h.ldw rfl 13 (by omega) (b _)
  have t : (tE 192).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 20 := congrArg (· + (192 : UInt64)) tb
  refine (seg enW hT (.mk (by have := ho.fit; omega)) rfl H (cs_ok hl [(bE 18446744073709551608, 13), (tE 192, 20)] [] (by decide +kernel) (al1 ⟨by decide, b _⟩ (al1 ⟨by decide, t⟩ nofun))
    (al1 (fun y hy => hl.off (i := 13) (by decide) hy) (al1 (fun y hy => hl.off (i := 20) (by decide) hy) nofun)) nofun)).reaches.mono fun m1 H1 => ⟨((h.wr hl (i := 20) (by decide) t 0).mch hl H1.stk).eqv fun i hi => ?_, _, ?_, ?_, H1.own⟩
  · unfold set; split
    · rename_i e; subst e; rfl
    · rename_i e; unfold Rcx.vat; simp only [List.mem_cons, e, false_or]
  · exact h5
  · exact h12

section
variable [Oth]
/-- Which of the words are written then. -/
def wrS (i : Nat) : Bool := decide (20 < i ∧ i < 24)
/-- All threads are at rest: the arena and the spaces. -/
theorem EntR.spaces (E : EntR C m0) (hf : C.Fin0) (hF : Fit C.sp 15) (gs : C.z.2.1 = C.G.gs) (hA : C.G.At C.M0) (hT : CAt C.code C.base gcA none enT) (h : Em C m0.mem (C.vat m0 S20) m.mem)
    (h5 : R 5 = C.bp) (h12 : R 12 = m0.reg 12) (H : Pt gcA C.sp 15 C.z 1535 m.mem R [] m) :
    Rch C.code C.base (fun m' => Em C m0.mem (C.ev m0) m'.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = 0 ∧ R 14 = 0 ∧ R 3 = UInt64.ofNat C.G.lo ∧ R 1 = C.r 0x10000050 + UInt64.ofNat C.G.lo ∧ R 13 = C.r 0x10000048 ∧ Pt gcA C.sp 15 C.z 2017 m'.mem R [] m') m := by
  have hl := E.loc
  have fs : (Vl.at gcA C.sp m.mem R [] m).x 41 = C.z.1 := congrArg Prod.fst H.sg
  have b (n : UInt64) : (bE n).w (Vl.at gcA C.sp m.mem R [] m) = C.bp + n := congrArg (· + n) h5
  have tb : (Ex.ld (.mem 0) (bE 18446744073709551608) 8).w (Vl.at gcA C.sp m.mem R [] m) = C.tb := h.ldw rfl 13 (by omega) (b _)
  have t (n : UInt64) : (tE n).w (Vl.at gcA C.sp m.mem R [] m) = C.tb + n := congrArg (· + n) tb
  have r32 : (Ex.ld (.mem 0) (tE 88) 8).w (Vl.at gcA C.sp m.mem R [] m) = C.cb := h.ld E rfl 32 (by omega) (by omega) (t _)
  have a (n : UInt64) : (aE n).w (Vl.at gcA C.sp m.mem R [] m) = C.cb + n := congrArg (· + n) r32
  have r33 := h.ld E rfl 33 (by omega) (by omega) (a 48128)
  have r34 := h.ld E rfl 34 (by omega) (by omega) (a 48136)
  have r31 := h.ld4 E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 31 (by omega) (by omega) (e := .k 0x10000DC0) rfl
  have r28 := h.ld4 E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 28 (by omega) (by omega) (e := .k 0x10000FF8) rfl
  have r29 := h.ld E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 29 (by omega) (by omega) (e := .k 0x10000F08) rfl
  have r40 := h.ld E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 40 (by omega) (by omega) (e := .k 0x10000D88) rfl
  have r36 := h.ld E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 36 (by omega) (by omega) (e := .k 0x10000040) rfl
  have r37 := h.ld E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 37 (by omega) (by omega) (e := .k 0x10000048) rfl
  have r38 := h.ld E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 38 (by omega) (by omega) (e := .k 0x10000050) rfl
  have r23 := h.ldw (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 23 (by omega) (e := .k 0x10000D38) rfl
  have n35 : (Ex.add (.x 41) (.k 268457520)).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 35 := congrArg (· + (268457520 : UInt64)) fs
  have r35 := h.ld E rfl 35 (by omega) (by omega) n35
  have lo := r36.trans E.lo
  have L : ∀ p ∈ nmC, p.2 < 41 ∧ p.1.w (Vl.at gcA C.sp m.mem R [] m) = C.ea p.2 :=
    al1 ⟨by decide, b _⟩ (al1 ⟨by decide, t _⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, t _⟩ (al1 ⟨by decide, a _⟩ (al1 ⟨by decide, a _⟩ (al1 ⟨by decide, t _⟩ (al1 ⟨by decide, n35⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩
      (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, rfl⟩ nofun)))))))))))))))
  have le : ∀ b, decide (C.r (C.cb + 48136) ≤ C.r (C.cb + 48128)) = b → (Cn.q (.le (.ld (.mem 0) (aE 48136) 8) (.ld (.mem 0) (aE 48128) 8)) b).holds (Vl.at gcA C.sp m.mem R [] m) C.sp 15 := fun b h => by
    show decide ((Ex.ld _ _ _).w _ ≤ (Ex.ld _ _ _).w _) = b
    rw [r33, r34]; exact h
  have fin : ∀ {s' : Cs} {m1 : X} (wr : List (Nat × Ex × Ex)), Pt gcA C.sp 15 C.z 2017 (s'.m.mm (Vl.at gcA C.sp m.mem R [] m)) (fun p => (s'.g p).w (Vl.at gcA C.sp m.mem R [] m)) (s'.st.map (·.w (Vl.at gcA C.sp m.mem R [] m))) m1 → s'.m = nest wr → s'.st = [] →
      s'.g 5 = .x 5 → s'.g 12 = .k 0 → s'.g 14 = .k 0 → s'.g 3 = kEx 0x10000040 → s'.g 1 = .add (kEx 0x10000050) (kEx 0x10000040) → s'.g 13 = kEx 0x10000048 →
      (∀ q ∈ wr, q.1 < 24 ∧ q.2.1.w (Vl.at gcA C.sp m.mem R [] m) = C.ea q.1) → (∀ i, i < 24 → sets (Vl.at gcA C.sp m.mem R [] m) (C.vat m0 S20) wr i = C.ev m0 i) →
      Em C m0.mem (C.ev m0) m1.mem ∧ ∃ R, R 5 = C.bp ∧ R 12 = 0 ∧ R 14 = 0 ∧ R 3 = UInt64.ofNat C.G.lo ∧ R 1 = C.r 0x10000050 + UInt64.ofNat C.G.lo ∧ R 13 = C.r 0x10000048 ∧ Pt gcA C.sp 15 C.z 2017 m1.mem R [] m1 := by
    intro s' m1 wr H1 a0 a1 a5 a12 a14 a3 a1' a13 hw hv
    rw [a0, a1] at H1
    refine ⟨((h.nest (ρ := Vl.at gcA C.sp m.mem R [] m) hl rfl wr hw).mch hl H1.stk).eqv hv, _, ?_, ?_, ?_, ?_, ?_, ?_, H1.own⟩
    · show (s'.g _).w _ = _; rw [a5]; exact h5
    · show (s'.g _).w _ = _; rw [a12]; rfl
    · show (s'.g _).w _ = _; rw [a14]; rfl
    · show (s'.g _).w _ = _; rw [a3]; exact lo
    · show (s'.g _).w _ = _; rw [a1']; exact congr (congrArg HAdd.hAdd r38) lo
    · show (s'.g _).w _ = _; rw [a13]; exact r37
  have v23 : (Ex.add (kEx 0x10000D38) (.shl (.sub (.x 12) (kEx 0x10000040)) 1)).w (Vl.at gcA C.sp m.mem R [] m) = C.ev m0 23 := by
    rw [Ex.w_add, Ex.w_shl, r23]
    show _ + ((R 12 - (kEx 0x10000040).w _) <<< 1) = _
    rw [lo, h12]; rfl
  have w1 : ∀ q ∈ wrC, q.1 < 24 ∧ q.2.1.w (Vl.at gcA C.sp m.mem R [] m) = C.ea q.1 := al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, t _⟩ (al1 ⟨by decide, t _⟩ (al1 ⟨by decide, t _⟩ nofun)))
  have w2 : ∀ q ∈ wrD, q.1 < 24 ∧ q.2.1.w (Vl.at gcA C.sp m.mem R [] m) = C.ea q.1 := al1 ⟨by decide, rfl⟩ (al1 ⟨by decide, t _⟩ nofun)
  have v1 : C.r (C.cb + 48128) < C.r (C.cb + 48136) → ∀ i, i < 24 → sets (Vl.at gcA C.sp m.mem R [] m) (C.vat m0 S20) wrC i = C.ev m0 i := fun c i hi => by
    simp only [sets, set]; split
    · rename_i e; subst e; exact v23
    split
    · rename_i e; subst e; exact r34.trans (ite_eq_left c).symm
    split
    · rename_i e; subst e; exact r33.trans (ite_eq_left c).symm
    · unfold Rcx.vat; rw [ite_eq_left]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have v2 : ¬ C.r (C.cb + 48128) < C.r (C.cb + 48136) → ∀ i, i < 24 → sets (Vl.at gcA C.sp m.mem R [] m) (C.vat m0 S20) wrD i = C.ev m0 i := fun c i hi => by
    simp only [sets, set]; split
    · rename_i e; subst e; exact v23
    split
    · rename_i e; subst e; exact (ite_eq_right c).symm
    · by_cases e : i = 21
      · subst e; exact (ite_eq_right c).symm
      · unfold Rcx.vat; rw [ite_eq_left]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have o : ∀ {i : Nat}, i < 41 → i ≠ 20 → ∀ y, Bw (C.ea i) y → Ofr C.sp 15 y := fun h1 h2 y hy => ⟨hl.off h1 hy, E.rO _ h1 h2 y hy⟩
  have O : ∀ p ∈ nmC, ∀ y, Bw (C.ea p.2) y → Ofr C.sp 15 y := fun p hp => o (L p hp).1 ((by decide : ∀ p ∈ nmC, p.2 ≠ 20) p hp)
  have W : ∀ {l : Nms}, ∀ p ∈ l, wrS p.2 = true → ∀ y, Bw (C.ea p.2) y → Ofw C.sp 15 y := fun p _ hw y hy => by
    have hw := of_decide_eq_true hw
    exact ⟨hl.off (by omega) hy, E.wO _ hw.1 hw.2 y hy⟩
  by_cases c : C.r (C.cb + 48128) < C.r (C.cb + 48136)
  · by_cases g : readZ C.M0 0x10000FF8 4 = 0
    · exact (seg enC hT hF rfl H (cs_okO hl nmC wrS
        [.q (.eq (.ld (.mem 0) (.k 0x10000DC0) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (tE 88) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (aE 48128) 8) (.k 0)) false, .q (.le (.ld (.mem 0) (aE 48136) 8) (.ld (.mem 0) (aE 48128) 8)) false,
          .q (.eq (.ld (.mem 0) (.add (.x 41) (.k 268457520)) 8) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (kEx 0x10000F08) (.k 0)) true, .q (.eq (kEx 0x10000D88) (.k 0)) true]
        (by decide +kernel) L O W
        (al_mem (q_eq r31 rfl true (t1 E.dc)) (al_mem (q_eq r32 rfl false (f1 E.cb)) (al_mem (q_eq r33 rfl false (f1 E.ar.1)) (al_mem (le false (decide_eq_false (UInt64.not_le.mpr c))) (al_mem (q_eq r35 rfl true (t1 E.ft)) (al_mem (q_eq r28 rfl true (t1 g)) (al_mem (q_eq r29 rfl true (t1 hf.reg))
          (al_mem (q_eq r40 rfl true (t1 hf.d88.2)) nofun)))))))))).mono fun m1 H1 => fin wrC H1 rfl rfl rfl rfl rfl rfl rfl rfl w1 (v1 c)
    · have n26 : (Ex.add .gs (.k 16)).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 26 := congrArg (· + (16 : UInt64)) (congrArg (·.2.1) H.sg)
      have r26 := h.ld E rfl 26 (by omega) (by omega) n26
      have g' : pcE.w (Vl.at gcA C.sp m.mem R [] m) = C.ea 29 := pcE_w (r26.trans (by have := hA.gate.resolve_left g; rw [← gs] at this; exact this))
      have r29' := h.ld E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 29 (by omega) (by omega) (e := pcE) g'
      exact (seg enC' hT hF rfl H (cs_okO hl ((pcE, 29) :: (.add .gs (.k 16), 26) :: nmC) wrS
        [.q (.eq (.ld (.mem 0) (.k 0x10000DC0) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (tE 88) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (aE 48128) 8) (.k 0)) false, .q (.le (.ld (.mem 0) (aE 48136) 8) (.ld (.mem 0) (aE 48128) 8)) false,
          .q (.eq (.ld (.mem 0) (.add (.x 41) (.k 268457520)) 8) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) pcE 8) (.k 0)) true, .q (.eq (kEx 0x10000D88) (.k 0)) true]
        (by decide +kernel) (al1 ⟨by decide, g'⟩ (al1 ⟨by decide, n26⟩ L)) (al1 (o (by decide) (by decide)) (al1 (o (by decide) (by decide)) O)) W
        (al_mem (q_eq r31 rfl true (t1 E.dc)) (al_mem (q_eq r32 rfl false (f1 E.cb)) (al_mem (q_eq r33 rfl false (f1 E.ar.1)) (al_mem (le false (decide_eq_false (UInt64.not_le.mpr c))) (al_mem (q_eq r35 rfl true (t1 E.ft)) (al_mem (q_eq r28 rfl false (f1 g)) (al_mem (q_eq r29' rfl true (t1 hf.reg))
          (al_mem (q_eq r40 rfl true (t1 hf.d88.2)) nofun)))))))))).mono fun m1 H1 => fin wrC H1 rfl rfl rfl rfl rfl rfl rfl rfl w1 (v1 c)
  · by_cases g : readZ C.M0 0x10000FF8 4 = 0
    · exact (seg enD hT hF rfl H (cs_okO hl nmC wrS
        [.q (.eq (.ld (.mem 0) (.k 0x10000DC0) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (tE 88) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (aE 48128) 8) (.k 0)) false, .q (.le (.ld (.mem 0) (aE 48136) 8) (.ld (.mem 0) (aE 48128) 8)) true,
          .q (.eq (.ld (.mem 0) (.add (.x 41) (.k 268457520)) 8) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) true, .q (.eq (kEx 0x10000F08) (.k 0)) true, .q (.eq (kEx 0x10000D88) (.k 0)) true]
        (by decide +kernel) L O W
        (al_mem (q_eq r31 rfl true (t1 E.dc)) (al_mem (q_eq r32 rfl false (f1 E.cb)) (al_mem (q_eq r33 rfl false (f1 E.ar.1)) (al_mem (le true (decide_eq_true (UInt64.not_lt.mp c))) (al_mem (q_eq r35 rfl true (t1 E.ft)) (al_mem (q_eq r28 rfl true (t1 g)) (al_mem (q_eq r29 rfl true (t1 hf.reg))
          (al_mem (q_eq r40 rfl true (t1 hf.d88.2)) nofun)))))))))).mono fun m1 H1 => fin wrD H1 rfl rfl rfl rfl rfl rfl rfl rfl w2 (v2 c)
    · have n26 : (Ex.add .gs (.k 16)).w (Vl.at gcA C.sp m.mem R [] m) = C.ea 26 := congrArg (· + (16 : UInt64)) (congrArg (·.2.1) H.sg)
      have r26 := h.ld E rfl 26 (by omega) (by omega) n26
      have g' : pcE.w (Vl.at gcA C.sp m.mem R [] m) = C.ea 29 := pcE_w (r26.trans (by have := hA.gate.resolve_left g; rw [← gs] at this; exact this))
      have r29' := h.ld E (ρ := Vl.at gcA C.sp m.mem R [] m) rfl 29 (by omega) (by omega) (e := pcE) g'
      exact (seg enD' hT hF rfl H (cs_okO hl ((pcE, 29) :: (.add .gs (.k 16), 26) :: nmC) wrS
        [.q (.eq (.ld (.mem 0) (.k 0x10000DC0) 4) (.k 0)) true, .q (.eq (.ld (.mem 0) (tE 88) 8) (.k 0)) false, .q (.eq (.ld (.mem 0) (aE 48128) 8) (.k 0)) false, .q (.le (.ld (.mem 0) (aE 48136) 8) (.ld (.mem 0) (aE 48128) 8)) true,
          .q (.eq (.ld (.mem 0) (.add (.x 41) (.k 268457520)) 8) (.k 0)) true, .q (.eq (.ld (.mem 0) (.k 0x10000FF8) 4) (.k 0)) false, .q (.eq (.ld (.mem 0) pcE 8) (.k 0)) true, .q (.eq (kEx 0x10000D88) (.k 0)) true]
        (by decide +kernel) (al1 ⟨by decide, g'⟩ (al1 ⟨by decide, n26⟩ L)) (al1 (o (by decide) (by decide)) (al1 (o (by decide) (by decide)) O)) W
        (al_mem (q_eq r31 rfl true (t1 E.dc)) (al_mem (q_eq r32 rfl false (f1 E.cb)) (al_mem (q_eq r33 rfl false (f1 E.ar.1)) (al_mem (le true (decide_eq_true (UInt64.not_lt.mp c))) (al_mem (q_eq r35 rfl true (t1 E.ft)) (al_mem (q_eq r28 rfl false (f1 g)) (al_mem (q_eq r29' rfl true (t1 hf.reg))
          (al_mem (q_eq r40 rfl true (t1 hf.d88.2)) nofun)))))))))).mono fun m1 H1 => fin wrD H1 rfl rfl rfl rfl rfl rfl rfl rfl w2 (v2 c)
end

section
variable [Oth]
/-- **From where all threads are at rest to the first root.** -/
theorem EntR.first {s0 : UInt64} (E : EntR C m0) (hC : C.All s0) (hf : C.Fin0) (hT : CAt C.code C.base gcA none enT) (hG : gcA + 2017 = C.A - 8250) (htab : CAt C.code C.base C.A (some oScan) scanT) (hstk : C.G.Stk C.M0 C.sp 15)
    (h : Em C m0.mem (C.vat m0 S20) m.mem) (h5 : R 5 = C.bp) (h12 : R 12 = m0.reg 12) (H : Pt gcA C.sp 15 C.z 1535 m.mem R [] m) :
    Rch C.code C.base (fun m' => ∃ R, Cpx C.code C.base C.A C.G C.sp 15 C.M0 R ∧ R 13 = UInt64.ofNat C.G.ts ∧ R 5 = C.bp ∧ Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m') m := by
  have ho := hC.ok
  refine (E.spaces hf hstk.F ho.gs hC.at_ hT h h5 h12 H).mono fun m4 ⟨h4, R4, d5, d12, d14, d3, d1, d13, H4⟩ => ⟨R4, ?_, ?_, d5, ?_⟩
  · refine ⟨htab, ho.ok, hC.at_, hstk, d12, d14, d3, ?_⟩
    rw [d1, hf.n, ← UInt64.ofNat_add, Nat.sub_add_cancel ho.ok.ne.1]
  · have := hC.at_.ts
    unfold rgn at this
    rw [ite_eq_left hf.reg] at this
    exact d13.trans this
  · exact .mkh Hosted.no (by rw [H4.riph Hosted.no, hG, Nat.add_zero]) ⟨H4.stk.1, H4.stk.rsp, trivial, Nat.zero_le _, fun a ha => h4.same E.em E.loc (fun _ _ => rfl) ha⟩ H4.reg H4.sg
end

/-- **From the call to the first root.** -/
theorem entry_ok {s0 : UInt64} (E : Ent C m0) (hC : C.All s0) (hf : C.Fin) (hT : CAt C.code C.base gcA none enT) (hG : gcA + 2017 = C.A - 8250) (htab : CAt C.code C.base C.A (some oScan) scanT) (hstk : C.G.Stk C.M0 C.sp 15) :
    Reaches C.code C.base (fun m' => ∃ R, Cpx C.code C.base C.A C.G C.sp 15 C.M0 R ∧ R 13 = UInt64.ofNat C.G.ts ∧ R 5 = C.bp ∧ Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m') (called m0) := by
  have ho := hC.ok
  refine (E.pushes hf ho hC.at_ hT).trans fun m1 ⟨h1, R1, a5, a12, H1⟩ => ?_
  refine (E.flag hf ho hC.at_ hT h1 a5 a12 H1).trans fun m2 ⟨h2, R2, b5, b12, b7, H2⟩ => ?_
  refine (E.slots ho (hC.b Hosted.no) hT _ 0 (Nat.le_refl _) (Nat.zero_le _) h2 b5 b12 b7 H2).trans fun m3 ⟨h3, R3, c5, c12, H3⟩ => ?_
  refine (E.awake ho hT h3 c5 c12 H3).trans fun m4 ⟨h3, R3, c5, c12, H3⟩ => ?_
  exact (E.toEntR.first hC hf.toFin0 hT hG htab hstk h3 c5 c12 H3).reaches
end
end Mvmproof.Gcp
