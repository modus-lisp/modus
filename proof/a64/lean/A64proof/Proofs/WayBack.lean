import A64proof.Proofs.WayOut

/-!
# From the entry back to the program, with no collection

Nobody has the flag.  Words 1376 to 1408 of the collector, and 3434 to 3453, by themselves.

* `way_lim`: x25 is 0, as a poll makes it, and becomes the limit in the space's block.
* `way_wish`: the thread has waited, x24 may be another now, and x16 in the frame is reckoned from it.
* `way_back`: x16 is under x25, and it returns, with the registers of the frame.  `way_full`: it is not, and the count is next (`WayIn.lean`).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc
goes_def bN := Cs.goes entIT [2, 35] 0 Cs.init [false]
goes_def bL := Cs.goes bakT [23] 0 Cs.init [false, true]
goes_def bM := Cs.goes bakT [30] 23 Cs.init []
goes_def bA := Cs.goes bakT [30] 26 Cs.init []
goes_def bR := Cs.goes bakT [33, 2058] 30 Cs.init [true]
goes_def bC := Cs.goes bakT [33, 2058] 30 Cs.init [false]
goes_def oD := Cs.goes finFT stF 7 Cs.init []
touch_def bNT := Cs.goesT entIT [2, 35] 0 Cs.init [false]
touch_def bLT := Cs.goesT bakT [23] 0 Cs.init [false, true]
touch_def bMT := Cs.goesT bakT [30] 23 Cs.init []
touch_def bAT := Cs.goesT bakT [30] 26 Cs.init []
touch_def bRT := Cs.goesT bakT [33, 2058] 30 Cs.init [true]
touch_def bCT := Cs.goesT bakT [33, 2058] 30 Cs.init [false]
touch_def oDT := Cs.goesT finFT stF 7 Cs.init []
/-- The machine where the registers are back. -/
def oDl : Cs := (Cs.goes finFT stF 7 Cs.init []).2.1

/-- The words from 1376 on, up to where the count goes up. -/
structure Rcx.BakC (C : Rcx) : Prop where
  w : RtAt C.code C.base (C.A + 4 * 1376) bakW bakT
  f : RtAx C.code C.base (C.A + 4 * 3427) finFW finFT

theorem gsx {s : Cs} {A : Nat} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {l : List Nat} (h : ((List.range 32).all fun i => l.contains i || s.gs i == .x i) = true) {i : Nat} (hi : i < 32) (n : i ∉ l) :
    (s.gs i).w (Vl.at A z M R) = R i := by
  have q := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rcases Bool.or_eq_true_iff.mp q with q | q
  · exact absurd (List.contains_iff_mem.mp q) n
  · rw [beq_iff_eq.mp q]; show (if i < 32 then R i else _) = _; rw [ite_eq_left hi]

section
variable {C : Rcx} {κ : Nat → Ans} {M : Nat → UInt8} {m : A64proof.A} {l l0 : List KEv} {R R0 : Nat → UInt64}

/-- The limit that the space's block has. -/
def Rcx.lm (C : Rcx) (M : Nat → UInt8) : UInt64 := sarW (read64 M (C.rb + 56)) 1
/-- The new frontier wished for, that was reckoned from `a`, reckoned from `b`. -/
def Rcx.wish (C : Rcx) (M : Nat → UInt8) (a b : UInt64) : UInt64 := read64 M (C.ea 16) - a + b

/-- **It has returned**, and nothing has been collected: the registers are what the frame has, memory is as it was. -/
structure Rcx.Q4 (C : Rcx) (M : Nat → UInt8) (R0 : Nat → UInt64) (l0 : List KEv) (m : A64proof.A) (l : List KEv) : Prop where
  log : l = l0
  mem : m.mem = M
  reg : ∀ i, i < 28 → m.reg (frO.getD i 0) = read64 M (C.ea i)
  k : Kp3 R0 m.reg
  sp : m.sp = UInt64.ofNat C.sp + 304
  pc : m.pc = read64 M (C.ea 26)
  fx : (m.tp, m.q) = C.z

/-- What the way back is about: the frame, of which it writes one word; the limit. -/
structure Rcx.I4 [_root_.A64proof.Gcr.Oth] (C : Rcx) : Prop where
  loc : C.Loc
  od : Ow C.ea 28
  un : ∀ j : Nat, j < 8 → ¬ _root_.A64proof.Gcr.Oth.R (C.ea 16 + j.toUInt64).toNat
  ol : ∀ j : Nat, j < 8 → ¬ _root_.A64proof.Gcr.Oth.D ((C.rb + 56) + j.toUInt64).toNat
  ap : ∀ i, i < 11 → Ap (C.i2 i) (C.ea 16)

variable [_root_.A64proof.Gcr.Oth]

/-- x25 is 0. -/
theorem way_l1 (hc : C.EntC) (H : Pt (C.A + 4 * 1374) C.z 0 M R m) (h25 : R 25 = 0) :
    Rch C.code C.base (fun m' => ∃ R', Pt (C.A + 4 * 1376) C.z 0 M R' m' ∧ ∀ i, i < 32 → R' i = R i) m :=
  (segQ bN bNT hc.i rfl rfl rfl init_ok H (al_mem (q_e (v := 0) true rfl rfl (dT h25)) nofun) off_nil).mono fun _ H1 =>
    ⟨_, H1.next (by omega), fun _ hi => gsx (l := []) (by decide) hi nofun⟩
/-- The space's block. -/
theorem way_l2 (h2 : C.I2) (hw : C.BakC) (T : C.Thr M) (H : Pt (C.A + 4 * 1376) C.z 0 M R m) :
    Rch C.code C.base (fun m' => ∃ R', Pt (C.A + 4 * 1376) C.z 23 M R' m' ∧ R' 15 = C.rb ∧ ∀ i, i < 32 → i ∉ [15, 16] → R' i = R i) m := by
  have w0 : (Ex.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.cb := (readZ_8 _ _).trans T.v0
  have w1 : (Ex.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.xa 1 := congrArg (· + (16 : UInt64)) w0
  have v1 : (Ex.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.cpu := by
    show readZ M (Ex.w _ _) 8 = _; rw [w1, readZ_8]; exact T.v1
  have w2 : (Ex.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2)).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.xa 2 := congrArg (fun u : UInt64 => 268439304 + u <<< (2 : Nat).toUInt64) v1
  have w3 : (Ex.ld (.mem 0) (.add (.k 268439304) (.shl (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.k 268500968) (.x 41)) 8) (.k 16)) 8) 2)) 8).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.rb := by
    show readZ M (Ex.w _ _) 8 = _; rw [w2, readZ_8]; exact T.v2
  exact (segQ bL bLT hw.w rfl rfl rfl init_ok H (al_mem (q_e (v := 0) false rfl rfl (dF T.gate)) (al_mem (q_e (v := 0) false w3 rfl (dF T.n0)) nofun))
    (off_w (a := C.i2 5) (n := 4) rfl (fun j hj => h2.od 5 (by decide) j (by omega)) (off_w (a := C.i2 7) rfl (h2.od _ (by decide)) (off_w (a := C.i2 8) w1 (h2.od _ (by decide)) (off_w (a := C.i2 9) w2 (h2.od _ (by decide)) off_nil)))) off_nil).mono fun _ H2 =>
    ⟨_, H2, w3, fun _ hi n => gsx (l := [15, 16]) (by decide) hi n⟩
/-- Its limit. -/
theorem way_l3 (h : C.I4) (hw : C.BakC) (H : Pt (C.A + 4 * 1376) C.z 23 M R m) (h15 : R 15 = C.rb) :
    Rch C.code C.base (fun m' => ∃ R', Pt (C.A + 4 * 1376) C.z 30 M R' m' ∧ R' 25 = C.lm M ∧ ∀ i, i < 32 → i ∉ [25] → R' i = R i) m := by
  have a15 : (Ex.add (.x 15) (.k 56)).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.rb + 56 := congrArg (· + (56 : UInt64)) h15
  refine (segQ bM bMT hw.w rfl rfl rfl init_ok H nofun (off_w a15 h.ol off_nil) off_nil).mono fun m3 H3 => ⟨_, H3, ?_, fun i hi n => gsx (l := [25]) (by decide) hi n⟩
  show sarW (readZ M (Ex.w _ _) 8) 1 = _; rw [a15, readZ_8]; rfl
/-- **No collection asked for**: x25 was 0, for a poll had made it that; the limit comes from the space's block. -/
theorem way_lim (h : C.I4) (h2 : C.I2) (hc : C.EntC) (hw : C.BakC) (T : C.Thr M) (H : Pt (C.A + 4 * 1374) C.z 0 M R m) (h25 : R 25 = 0) :
    Rch C.code C.base (fun m' => ∃ R', Pt (C.A + 4 * 1376) C.z 30 M R' m' ∧ R' 25 = C.lm M ∧ ∀ i, i < 32 → i ∉ [15, 16, 25] → R' i = R i) m :=
  (way_l1 hc H h25).trans fun _ ⟨_, H1, r1⟩ => (way_l2 h2 hw T H1).trans fun _ ⟨_, H2, b, r2⟩ => (way_l3 h hw H2 b).mono fun _ ⟨R3, H3, c, r3⟩ => ⟨R3, H3, c, fun i hi n => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
    refine (r3 i hi ?_).trans ((r2 i hi ?_).trans (r1 i hi)) <;> simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;> omega⟩

/-- **It has waited in `park`**, and x24 may be another now: what it wanted to allocate begins there. -/
theorem way_wish (h : C.I4) (hw : C.BakC) (H : Pt (C.A + 4 * 1376) C.z 26 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) :
    Rch C.code C.base (fun m' => ∃ R', Pt (C.A + 4 * 1376) C.z 30 (write64 M (C.ea 16) (C.wish M (R 13) (R 24))) R' m' ∧ ∀ i, i < 32 → i ∉ [16] → R' i = R i) m := by
  have a16 : (Ex.add (.x 31) (.k 128)).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.ea 16 := by show R 31 + 128 = _; rw [h31, UInt64.add_assoc]; rfl
  refine (segQ bA bAT hw.w rfl rfl rfl init_ok H nofun (off_w a16 (h.od 16 (by decide)) (off_w a16 (h.od 16 (by decide)) off_nil)) (off_w a16 h.un off_nil)).mono fun m1 H1 => ⟨_, H1.of ?_, fun i hi n => gsx (l := [16]) (by decide) hi n⟩
  show write64 M (Ex.w _ _) (readZ M (Ex.w _ _) 8 - R 13 + R 24) = _
  rw [a16, readZ_8]; rfl

/-- x16 is under x25: on to where the registers come back. -/
theorem way_r1 (h : C.I4) (hw : C.BakC) (H : Pt (C.A + 4 * 1376) C.z 30 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (lt : read64 M (C.ea 16) < R 25) :
    Rch C.code C.base (fun m' => ∃ R', Pt (C.A + 4 * 3427) C.z 7 M R' m' ∧ ∀ i, i < 32 → i ∉ [16] → R' i = R i) m := by
  have a16 : (Ex.add (.x 31) (.k 128)).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.ea 16 := by show R 31 + 128 = _; rw [h31, UInt64.add_assoc]; rfl
  have w16 : (Ex.ld (.mem 0) (.add (.x 31) (.k 128)) 8).w (Vl.at (C.A + 4 * 1376) C.z M R) = read64 M (C.ea 16) := by show readZ M (Ex.w _ _) 8 = _; rw [a16, readZ_8]
  exact (segQ bR bRT hw.w rfl rfl rfl init_ok H (al_mem (q_lt (congrArg UInt64.toNat w16) (v := (R 25).toNat) rfl (dT (UInt64.lt_iff_toNat_lt.mp lt))) nofun) (off_w a16 (h.od 16 (by decide)) off_nil) off_nil).mono fun m1 H1 =>
    ⟨_, H1.next (by omega), fun i hi n => gsx (l := [16]) (by decide) hi n⟩

/-- **There is room**: it returns. -/
theorem way_back (h : C.I4) (hw : C.BakC) (H : Pt (C.A + 4 * 1376) C.z 30 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : Kp3 R0 R) (lt : read64 M (C.ea 16) < R 25) :
    RchK κ C.code C.base m l (C.Q4 M R0 l) := by
  suffices hh : Rch C.code C.base (fun m' => ∀ l', l' = l → C.Q4 M R0 l m' l') m from hh.kt.mono fun _ _ ⟨q, e⟩ => q _ e
  refine (way_r1 h hw H h31 lt).trans fun m1 ⟨R1, H1, r1⟩ => ?_
  have h31 := (r1 31 (by decide) (by decide)).trans h31
  have k : Kp3 R0 R1 := ⟨(r1 18 (by decide) (by decide)).trans k.1, (r1 24 (by decide) (by decide)).trans k.2.1, (r1 25 (by decide) (by decide)).trans k.2.2⟩
  have nm := frP_ok (C := C) (ρ := Vl.at (C.A + 4 * 3427) C.z M R1) h31
  obtain ⟨n, m', q, H'⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) oD oDT hw.f.lies stopsF (by decide) H1 nofun (h.od.at_ frP (by decide) nm) off_nil
  refine (Rch.of_quiet q (fun _ => id) (fun _ => id) H').trans fun m1 H1 => (ret_ok hw.f (pc := 26) rfl H1).mono fun m2 H2 l' el => ?_
  have r : ∀ i, i < 31 → m2.reg i = (oDl.gs i).w (Vl.at (C.A + 4 * 3427) C.z M R1) := fun i hi => by
    have := H2.reg i (by omega)
    unfold A64proof.A.rs at this; rw [ite_eq_right (by omega)] at this; exact this
  have rg : ∀ i, i < 28 → m2.reg (frO.getD i 0) = read64 M (C.ea i) := fun i hi => by
    have gd : ∀ i, i < 28 → oDl.gs (frO.getD i 0) = .ld (.mem 0) (frE i) 8 ∧ frO.getD i 0 < 31 := by decide
    rw [r _ (gd i hi).2, (gd i hi).1]
    show readZ M (Ex.w _ _) 8 = _
    rw [(nm (frE i, i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).2, readZ_8]
  refine ⟨el, H2.mem, rg, ⟨(r 18 (by decide)).trans k.1, (r 24 (by decide)).trans k.2.1, (r 25 (by decide)).trans k.2.2⟩, ?_, ?_, H2.fx⟩
  · refine (H2.reg 31 (by decide)).trans ?_
    show R1 31 + 240 = _; rw [h31, UInt64.add_assoc]; rfl
  · exact H2.pc.trans ((r 30 (by decide)).symm.trans (rg 26 (by decide)))

/-- To the count: the end of `way_b1`. -/
theorem way_up (h : C.I2) (hc : C.EntC) (H1 : Pt (C.A + 4 * 1409) C.z 0 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : C.Kp R0 R) :
    Rch C.code C.base (fun m' => ∃ R, Pt (C.A + 4 * 1409) C.z 8 (C.m2 0 M 1) R m' ∧ R 10 = 0x10000EE0 ∧ R 31 = UInt64.ofNat C.sp + 64 ∧ C.Kp R0 R) m := by
  obtain ⟨n, m2, q, H2⟩ := segN (D := _root_.A64proof.Gcr.Oth.D) (K := _root_.A64proof.Gcr.Oth.R) wA wAT hc.b.lies stopsB (by decide) H1 nofun
    (h.off [(.add (.k 268457512) (.x 41), 1)] (by decide) (al1 ⟨by decide, rfl⟩ nofun)) (h.wrt (i := 1) (by decide) rfl)
  exact Rch.of_quiet q (fun _ => id) (fun _ => id) ⟨_, H2, rfl, h31, ks2 (by decide) k⟩

/-- **There is none**: the second piece after all. -/
theorem way_full (h : C.I4) (h2 : C.I2) (hc : C.EntC) (hw : C.BakC) (H : Pt (C.A + 4 * 1376) C.z 30 M R m) (h31 : R 31 = UInt64.ofNat C.sp + 64) (k : C.Kp R0 R) (ge : ¬ read64 M (C.ea 16) < R 25) :
    RchK κ C.code C.base m l (C.X2 M R0 l) := by
  have a16 : (Ex.add (.x 31) (.k 128)).w (Vl.at (C.A + 4 * 1376) C.z M R) = C.ea 16 := by show R 31 + 128 = _; rw [h31, UInt64.add_assoc]; rfl
  have w16 : (Ex.ld (.mem 0) (.add (.x 31) (.k 128)) 8).w (Vl.at (C.A + 4 * 1376) C.z M R) = read64 M (C.ea 16) := by show readZ M (Ex.w _ _) 8 = _; rw [a16, readZ_8]
  refine ((segQ bC bCT hw.w rfl rfl rfl init_ok H (al_mem (q_lt (congrArg UInt64.toNat w16) (v := (R 25).toNat) rfl (dF fun q => ge (UInt64.lt_iff_toNat_lt.mpr q))) nofun) (off_w a16 (h.od 16 (by decide)) off_nil) off_nil).trans fun m1 H1 => ?_).kt.mono fun m' l' ⟨q, e⟩ => ⟨e, q⟩
  exact way_up h2 hc (H1.next (by omega)) h31 (ks2 (by decide) k)
end
end A64proof.Gcr
