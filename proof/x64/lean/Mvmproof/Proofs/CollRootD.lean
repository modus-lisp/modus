import Mvmproof.Proofs.CollRootA

/-!
# The waiting coroutines

The piece `rtD`: a table of 64 entries of 48 bytes, each with a coroutine's stack from where it stopped, the block of its region, and its window, in which are the values its
bindings hide and the frames of its handlers.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {st : List UInt64} {m m' : X}

/-- Where the region at `q` ends that is looked at: at the pointer, if that is in it. -/
def Rcx.re (C : Rcx) (q : UInt64) : UInt64 := if C.r (q + 48) < C.r q then C.r (q + 16) + C.r q else if C.r (q + 48) ≤ C.r (q + 16) + C.r q then C.r (q + 48) else C.r (q + 16) + C.r q
/-- How many bindings the window has a place for, and how many more there are. -/
def Rcx.b1 (C : Rcx) (w : UInt64) : UInt64 := if slt 512 (C.r (w + 0x10000400)) then 512 else C.r (w + 0x10000400)
def Rcx.b2 (C : Rcx) (w : UInt64) : UInt64 := C.r (w + 0x10000400) + 18446744073709551104
/-- What the bindings of the window hide. -/
def Rcx.BN (C : Rcx) (w : UInt64) (c : Nat) : Prop :=
  Evr (w + 0x10001018) 32 (nn (C.b1 w)) c ∨ (C.r (w + 0x10005600) ≠ 0 ∧ Evr (C.r (w + 0x10005600) + 24) 32 (nn (C.b2 w)) c)

/-- The roots of the coroutine whose entry is at `e`. -/
def Rcx.CR (C : Rcx) (e : UInt64) (c : Nat) : Prop := C.r e ≠ 0 ∧
  (Rng (C.r (e + 8)) (C.r (e + 16)) c ∨ (C.r (e + 32) ≠ 0 ∧ Rng (C.r (C.r (e + 32))) (C.re (C.r (e + 32))) c) ∨ C.BN (C.r (e + 24)) c ∨ c = (C.r (e + 24) + 0x10000198).toNat ∨ C.HF (C.r (e + 24)) c)

structure Rcx.EOk (C : Rcx) (e : UInt64) : Prop where
  k : C.Kw e
  s : C.r e ≠ 0 → C.Kw (e + 8) ∧ C.Kw (e + 16) ∧ C.Kw (e + 32) ∧ C.Kw (e + 24)
  r : C.r e ≠ 0 → C.r (e + 32) ≠ 0 → C.Kw (C.r (e + 32)) ∧ C.Kw (C.r (e + 32) + 16) ∧ C.Kw (C.r (e + 32) + 48)
  b : C.r e ≠ 0 → C.Kw (C.r (e + 24) + 0x10000400)
  b' : C.r e ≠ 0 → 0 < nn (C.b2 (C.r (e + 24))) → C.Kw (C.r (e + 24) + 0x10005600)
  h : C.r e ≠ 0 → C.HfOk (C.r (e + 24))

/-- The table's address; 0 if there is none. -/
def Rcx.ct (C : Rcx) : UInt64 := C.r 0x100050D0
structure Rcx.DOk (C : Rcx) : Prop where
  t : C.Kw 0x100050D0
  t64 : C.ct.toNat + 3072 < 2 ^ 64
  e : C.ct ≠ 0 → ∀ i, i < 64 → C.EOk (C.ct + UInt64.ofNat (48 * i))
/-- The roots of all of them. -/
def Rcx.RD (C : Rcx) (c : Nat) : Prop := C.ct ≠ 0 ∧ ∃ i, i < 64 ∧ C.CR (C.ct + UInt64.ofNat (48 * i)) c
end

/-! ## The runs -/

abbrev dS : List Nat := [43, 74, 82, 108, 112, 161, 187, 236, 267, 316, 342, 354, 362, 460, 486, 503, 515]
goes_def dI0 := Cs.goes rtD 14 dS 0 (Cs.at0 0) [true]
goes_def dI1 := Cs.goes rtD 14 dS 0 (Cs.at0 0) [false]
goes_def dT0 := Cs.goes rtD 14 dS 43 (Cs.at0 6) [true]
goes_def dT1 := Cs.goes rtD 14 dS 43 (Cs.at0 6) [false, true]
goes_def dT2 := Cs.goes rtD 14 dS 43 (Cs.at0 6) [false, false]
goes_def dA := Cs.goes rtD 14 dS 74 (Cs.at0 6) []
goes_def dB := Cs.goes rtD 14 dS 108 (Cs.at0 6) []
goes_def dR0 := Cs.goes rtD 14 dS 112 (Cs.at0 6) [true]
goes_def dR1 := Cs.goes rtD 14 dS 112 (Cs.at0 6) [false, true]
goes_def dR2 := Cs.goes rtD 14 dS 112 (Cs.at0 6) [false, false, true]
goes_def dR3 := Cs.goes rtD 14 dS 112 (Cs.at0 6) [false, false, false]
goes_def dW0 := Cs.goes rtD 14 dS 187 (Cs.at0 6) [true]
goes_def dW1 := Cs.goes rtD 14 dS 187 (Cs.at0 6) [false]
goes_def dO0 := Cs.goes rtD 14 dS 267 (Cs.at0 7) [true]
goes_def dO1 := Cs.goes rtD 14 dS 267 (Cs.at0 7) [false, true]
goes_def dO2 := Cs.goes rtD 14 dS 267 (Cs.at0 7) [false, false]
goes_def dV := Cs.goes rtD 14 dS 342 (Cs.at0 7) []
goes_def dH := Cs.goes rtD 14 dS 354 (Cs.at0 6) []
goes_def dN := Cs.goes rtD 14 dS 486 (Cs.at0 6) []
goes_def dE := Cs.goes rtD 14 dS 503 (Cs.at0 6) []
theorem dU1 : UpL rtD dS 6 82 99 108 6163 10 [] := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem dU2 : UpL rtD dS 6 161 178 187 6163 10 [] := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem dC1 : CntT rtD dS 7 236 254 267 6163 32 := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem dC2 : CntL rtD dS 7 316 324 342 6163 32 := ⟨by kernel_rfl, fun | true => by kernel_rfl | false => by kernel_rfl⟩
goes_def dHz := Cs.goes rtD 14 dS 362 (Cs.at0 6) [false, true]
goes_def dHa0 := Cs.goes rtD 14 dS 362 (Cs.at0 6) [true, true]
goes_def dHa1 := Cs.goes rtD 14 dS 362 (Cs.at0 6) [false, false, true]
goes_def dHb0 := Cs.goes rtD 14 dS 362 (Cs.at0 6) [true, false, true]
goes_def dHb1 := Cs.goes rtD 14 dS 362 (Cs.at0 6) [false, false, false, true]
goes_def dHc0 := Cs.goes rtD 14 dS 362 (Cs.at0 6) [true, false, false]
goes_def dHc1 := Cs.goes rtD 14 dS 362 (Cs.at0 6) [false, false, false, false]
theorem dHf : HfL rtD dS 6 362 460 468 486 6163 6 where
  z := .mk dHz (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  a := fun | true => .mk dHa1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk dHa0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  b := fun | true => .mk dHb1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk dHb0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  c := fun | true => .mk dHc1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk dHc0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  l := ⟨by kernel_rfl, fun | true => by kernel_rfl | false => by kernel_rfl⟩

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {st : List UInt64} {m m' : X}

theorem On.stk {st' : List UInt64} (h : On C T B pc M R st m) (e : st = st') : On C T B pc M R st' m := e ▸ h

/-- **One coroutine.** -/
theorem On.entry {e e1 a b c d : UInt64} (h : On C T B 43 M R [e, e1, a, b, c, d] m) (hT : RtAt C.code C.base B rtD) (ho : C.Ok) (hA : B + 6163 = C.A) (hB : B + 515 < 2 ^ 64) (hl : e < e1) (hk : C.EOk e) (hd : ∀ c, C.CR e c → C.D c) :
    Reaches C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ C.CR e c) B 43 M' R' [e + 48, e1, a, b, c, d] m') m := by
  have a0 := h.rd ho (e := .x 60) (a := e) rfl hk.k
  have q0 := q_lt (ρ := Vl.at B C.sp M R [e, e1, a, b, c, d] m) (sp := C.sp) (cap := 14) (a := .x 60) (b := .x 61) (u := e) (v := e1) rfl rfl true (t1 hl)
  have nx : ∀ {T : Nat → Prop} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, On C T B 486 M R [e, e1, a, b, c, d] m → Reaches C.code C.base (fun m' => ∃ M' R', On C T B 43 M' R' [e + 48, e1, a, b, c, d] m') m :=
    fun h => (h.run dN hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) nofun).mono fun _ H => ⟨_, _, H⟩
  by_cases z : C.r e = 0
  · refine (h.run dT1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem q0 (al_mem a0.1 (al_mem (q_eq a0.2 rfl true (t1 z)) nofun)))).trans fun m1 H1 => ?_
    exact (nx H1).mono fun m2 ⟨M2, R2, H2⟩ => ⟨M2, R2, H2.mono fun c hc => hc.elim id fun q => absurd z q.1⟩
  obtain ⟨k8, k16, k32, k24⟩ := hk.s z
  refine (h.run dT2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem q0 (al_mem a0.1 (al_mem (q_eq a0.2 rfl false (f1 z)) nofun)))).trans fun m1 H1 => ?_
  -- its stack
  have b1 := H1.rd ho (e := .add (.x 0) (.k 8)) (a := e + 8) rfl k8
  have b2 := H1.rd ho (e := .add (.x 0) (.k 16)) (a := e + 16) rfl k16
  refine (H1.run dA hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem b1.1 (al_mem b2.1 nofun))).trans fun m2 H2 => ?_
  refine (On.up dU1 (.inl rfl) (.inr (.inl rfl)) hT ho hA (by decide) (by omega) _ H2 rfl b1.2 b2.2 (Nat.le_refl _) fun c hc => hd c ⟨z, .inl hc⟩).trans fun m3 ⟨M3, R3, H3⟩ => ?_
  refine (H3.run dB hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) nofun).trans fun m4 H4 => ?_
  -- its region
  have s5 : Reaches C.code C.base (fun m' => ∃ M' R', On C (fun c => (T c ∨ Rng (C.r (e + 8)) (C.r (e + 16)) c) ∨ (C.r (e + 32) ≠ 0 ∧ Rng (C.r (C.r (e + 32))) (C.re (C.r (e + 32))) c)) B 187 M' R' [e, e1, a, b, c, d] m') m4 := by
    have c0 := H4.rd ho (e := .add (.x 0) (.k 32)) (a := e + 32) rfl k32
    by_cases y : C.r (e + 32) = 0
    · exact (H4.run dR0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem (q_eq c0.2 rfl true (t1 y)) nofun))).mono fun m5 H => ⟨_, _, H.mono fun c hc => hc.elim id fun q => absurd y q.1⟩
    obtain ⟨r0, r1, r2⟩ := hk.r z y
    have c1 := H4.rd ho (e := .ld (.mem 0) (.add (.x 0) (.k 32)) 8) c0.2 r0
    have c2 := H4.rd ho (e := .add (.ld (.mem 0) (.add (.x 0) (.k 32)) 8) (.k 16)) (a := C.r (e + 32) + 16) (congrArg (· + (16 : UInt64)) c0.2) r1
    have c3 := H4.rd ho (e := .add (.ld (.mem 0) (.add (.x 0) (.k 32)) 8) (.k 48)) (a := C.r (e + 32) + 48) (congrArg (· + (48 : UInt64)) c0.2) r2
    have c4 := (Ex.w_add _ _).trans (congr (congrArg HAdd.hAdd c2.2) c1.2)
    have go : Reaches C.code C.base (fun m' => ∃ R', On C (fun c => T c ∨ Rng (C.r (e + 8)) (C.r (e + 16)) c) B 161 M3 R' [e, e1, a, b, c, d] m' ∧ R' 7 = C.r (C.r (e + 32)) ∧ R' 10 = C.re (C.r (e + 32))) m4 := by
      by_cases l1 : C.r (C.r (e + 32) + 48) < C.r (C.r (e + 32))
      · refine (H4.run dR1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem (q_eq c0.2 rfl false (f1 y)) (al_mem c1.1 (al_mem c2.1 (al_mem c3.1 (al_mem (q_lt c3.2 c1.2 true (t1 l1)) nofun))))))).mono fun m5 H => ⟨_, H, c1.2, c4.trans ?_⟩
        unfold Rcx.re; rw [ite_eq_left l1]
      by_cases l2 : C.r (C.r (e + 32) + 48) ≤ C.r (C.r (e + 32) + 16) + C.r (C.r (e + 32))
      · refine (H4.run dR2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem (q_eq c0.2 rfl false (f1 y)) (al_mem c1.1 (al_mem c2.1 (al_mem c3.1 (al_mem (q_lt c3.2 c1.2 false (f1 l1)) (al_mem ?_ nofun)))))))).mono fun m5 H => ⟨_, H, c1.2, c3.2.trans ?_⟩
        · show decide (_ ≤ _) = true; rw [c3.2, c4]; exact decide_eq_true l2
        · unfold Rcx.re; rw [ite_eq_right l1, ite_eq_left l2]
      · refine (H4.run dR3 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem (q_eq c0.2 rfl false (f1 y)) (al_mem c1.1 (al_mem c2.1 (al_mem c3.1 (al_mem (q_lt c3.2 c1.2 false (f1 l1)) (al_mem ?_ nofun)))))))).mono fun m5 H => ⟨_, H, c1.2, c4.trans ?_⟩
        · show decide (_ ≤ _) = false; rw [c3.2, c4]; exact decide_eq_false l2
        · unfold Rcx.re; rw [ite_eq_right l1, ite_eq_right l2]
    refine go.trans fun m5 ⟨R5, H5, e7, e10⟩ => ?_
    exact (On.up dU2 (.inl rfl) (.inr (.inl rfl)) hT ho hA (by decide) (by omega) _ H5 rfl e7 e10 (Nat.le_refl _) fun c hc => hd c ⟨z, .inr (.inl ⟨y, hc⟩)⟩).mono fun m6 ⟨M6, R6, H6⟩ =>
      ⟨M6, R6, H6.mono fun c hc => hc.imp id And.right⟩
  refine s5.trans fun m5 ⟨M5, R5, H5⟩ => ?_
  -- its bindings, those with a place in the window
  have s6 : Reaches C.code C.base (fun m' => ∃ R', On C (fun c => (T c ∨ Rng (C.r (e + 8)) (C.r (e + 16)) c) ∨ (C.r (e + 32) ≠ 0 ∧ Rng (C.r (C.r (e + 32))) (C.re (C.r (e + 32))) c)) B 236 M5 R' [C.r (e + 24), e, e1, a, b, c, d] m' ∧
      R' 7 = C.r (e + 24) + 0x10001018 ∧ R' 10 = C.b1 (C.r (e + 24))) m5 := by
    have c0 := H5.rd ho (e := .add (.x 60) (.k 24)) (a := e + 24) rfl k24
    have c1 := H5.rd ho (e := .add (.ld (.mem 0) (.add (.x 60) (.k 24)) 8) (.k 0x10000400)) (a := C.r (e + 24) + 0x10000400) (congrArg (· + (0x10000400 : UInt64)) c0.2) (hk.b z)
    have ew : ∀ {l : List UInt64}, (Ex.ld (.mem 0) (.add (.x 60) (.k 24)) 8).w (Vl.at B C.sp M5 R5 [e, e1, a, b, c, d] m5) :: l = C.r (e + 24) :: l := fun {l} => congrArg (· :: l) c0.2
    by_cases l1 : slt 512 (C.r (C.r (e + 24) + 0x10000400)) = true
    · refine (H5.run dW1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem c1.1 (al_mem (q_sl (u := 512) rfl c1.2 true l1) nofun)))).mono fun m6 H => ⟨_, H.stk ew, congrArg (· + (0x10001018 : UInt64)) c0.2, ?_⟩
      unfold Rcx.b1; rw [ite_eq_left l1]; rfl
    · refine (H5.run dW0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem c1.1 (al_mem (q_sl (u := 512) rfl c1.2 false (Bool.eq_false_iff.mpr l1)) nofun)))).mono fun m6 H => ⟨_, H.stk ew, congrArg (· + (0x10001018 : UInt64)) c0.2, c1.2.trans ?_⟩
      unfold Rcx.b1; rw [ite_eq_right l1]
  refine s6.trans fun m6 ⟨R6, H6, e7, e10⟩ => ?_
  refine (On.cntT dC1 (by decide) hT ho hA (by decide) (by omega) _ H6 rfl e7 (congrArg nn e10) fun c hc => hd c ⟨z, .inr (.inr (.inl (.inl hc)))⟩).trans fun m7 ⟨M7, R7, H7⟩ => ?_
  -- the others
  have s8 : Reaches C.code C.base (fun m' => ∃ M' R', On C (fun c => ((T c ∨ Rng (C.r (e + 8)) (C.r (e + 16)) c) ∨ (C.r (e + 32) ≠ 0 ∧ Rng (C.r (C.r (e + 32))) (C.re (C.r (e + 32))) c)) ∨ C.BN (C.r (e + 24)) c) B 342 M' R' [C.r (e + 24), e, e1, a, b, c, d] m') m7 := by
    have c0 := H7.rd ho (e := .add (.x 60) (.k 0x10000400)) (a := C.r (e + 24) + 0x10000400) rfl (hk.b z)
    have c1 : (Ex.add (.ld (.mem 0) (.add (.x 60) (.k 0x10000400)) 8) (.k 18446744073709551104)).w (Vl.at B C.sp M7 R7 [C.r (e + 24), e, e1, a, b, c, d] m7) = C.b2 (C.r (e + 24)) := congrArg (· + (18446744073709551104 : UInt64)) c0.2
    by_cases l1 : 0 < nn (C.b2 (C.r (e + 24)))
    · have c2 := H7.rd ho (e := .add (.x 60) (.k 0x10005600)) (a := C.r (e + 24) + 0x10005600) rfl (hk.b' z l1)
      have q1 := q_sl (sp := C.sp) (cap := 14) (a := .k 0) (u := 0) rfl c1 true (by rw [nn_slt]; exact decide_eq_true l1)
      by_cases l2 : C.r (C.r (e + 24) + 0x10005600) = 0
      · refine (H7.run dO1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem q1 (al_mem c2.1 (al_mem (q_eq c2.2 rfl true (t1 l2)) nofun))))).mono fun m8 H => ⟨_, _, H.mono fun c hc => ?_⟩
        rcases hc with hc | hc | hc
        · exact .inl hc
        · exact .inr hc
        · exact absurd l2 hc.1
      · refine (H7.run dO2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem q1 (al_mem c2.1 (al_mem (q_eq c2.2 rfl false (f1 l2)) nofun))))).trans fun m8 H8 => ?_
        refine (On.cnt dC2 (by decide) hT ho hA (by decide) (by omega) _ H8 rfl (congrArg (· + (24 : UInt64)) c2.2) (congrArg nn c1) l1 fun c hc => hd c ⟨z, .inr (.inr (.inl (.inr ⟨l2, hc⟩)))⟩).mono fun m9 ⟨M9, R9, H⟩ => ⟨M9, R9, H.mono fun c hc => ?_⟩
        rcases hc with hc | hc | hc
        · exact .inl (.inl hc)
        · exact .inl (.inr hc)
        · exact .inr hc.2
    · refine (H7.run dO0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 (al_mem (q_sl (a := .k 0) (u := 0) rfl c1 false (by rw [nn_slt]; exact decide_eq_false l1)) nofun))).mono fun m8 H => ⟨_, _, H.mono fun c hc => ?_⟩
      rcases hc with hc | hc | ⟨_, i, h1, _⟩
      · exact .inl hc
      · exact .inr hc
      · exact absurd h1 (by omega)
  refine s8.trans fun m8 ⟨M8, R8, H8⟩ => ?_
  -- the window's own root
  refine (H8.run dV hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) nofun).trans fun m9 H9 => ?_
  have H9' := H9.stk (st' := [UInt64.ofNat (B + 354), e, e1, a, b, c, d]) (congrArg (· :: [e, e1, a, b, c, d]) (rt_w 354))
  refine (H9'.scan ho hA (c := (C.r (e + 24) + 0x10000198).toNat) UInt64.ofNat_toNat.symm (hd _ ⟨z, .inr (.inr (.inr (.inl rfl)))⟩) (Nat.le_succ 6) (by omega) rfl).trans fun m10 ⟨M10, R10, H10, _⟩ => ?_
  -- its handlers' frames
  have c0 := H10.rd ho (e := .add (.x 60) (.k 24)) (a := e + 24) rfl k24
  refine (H10.run dH hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem c0.1 nofun)).trans fun m11 H11 => ?_
  refine (On.hf dHf H11 hT ho hA rfl (by decide) (by omega) c0.2 (hk.h z) fun c hc => hd c ⟨z, .inr (.inr (.inr (.inr hc)))⟩).trans fun m12 ⟨M12, R12, H12⟩ => ?_
  refine (nx H12).mono fun m13 ⟨M13, R13, H13⟩ => ⟨M13, R13, H13.mono fun c hc => ?_⟩
  rcases hc with h | ⟨_, h | h | h | h | h⟩
  · exact .inl (.inl (.inl (.inl (.inl h))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

/-- The table, from entry `i` on. -/
theorem On.table {a b c d : UInt64} (hT : RtAt C.code C.base B rtD) (ho : C.Ok) (hA : B + 6163 = C.A) (hB : B + 515 < 2 ^ 64) (hk : C.DOk) (z : C.ct ≠ 0) (hd : ∀ c, C.RD c → C.D c) : ∀ (j i : Nat) {T : Nat → Prop} {M : Nat → UInt8} {R : Nat → UInt64} {m : X}, 64 - i ≤ j → i ≤ 64 →
    On C T B 43 M R [C.ct + UInt64.ofNat (48 * i), C.ct + 3072, a, b, c, d] m →
    Reaches C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ ∃ k, i ≤ k ∧ k < 64 ∧ C.CR (C.ct + UInt64.ofNat (48 * k)) c) B 503 M' R' [C.ct + UInt64.ofNat (48 * 64), C.ct + 3072, a, b, c, d] m') m
  | j, i, T, M, R, m, hj, hi, h => by
    have t64 := hk.t64
    by_cases hl : i < 64
    · have lt : C.ct + UInt64.ofNat (48 * i) < C.ct + 3072 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add, on (by omega)]
        show (C.ct.toNat + 48 * i) % 2 ^ 64 < (C.ct.toNat + 3072) % 2 ^ 64
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      refine (h.entry hT ho hA hB lt (hk.e z i hl) fun c hc => hd c ⟨z, i, hl, hc⟩).trans fun m1 ⟨M1, R1, H1⟩ => ?_
      have H1 := H1.stk (st' := [C.ct + UInt64.ofNat (48 * (i + 1)), C.ct + 3072, a, b, c, d]) (congrArg (· :: _) (by rw [Nat.mul_succ, UInt64.ofNat_add, ← UInt64.add_assoc]; rfl))
      cases j with
      | zero => omega
      | succ j =>
        refine (On.table hT ho hA hB hk z hd j (i + 1) (by omega) hl H1).mono fun m2 ⟨M2, R2, H2⟩ => ⟨M2, R2, H2.mono fun c hc => ?_⟩
        rcases hc with hc | ⟨k, h1, h2, h3⟩
        · exact .inl (.inl hc)
        · by_cases e : k = i
          · subst e; exact .inl (.inr h3)
          · exact .inr ⟨k, by omega, h2, h3⟩
    · have e : i = 64 := by omega
      subst e
      have q0 := q_lt (ρ := Vl.at B C.sp M R [C.ct + UInt64.ofNat (48 * 64), C.ct + 3072, a, b, c, d] m) (sp := C.sp) (cap := 14) (a := .x 60) (b := .x 61) (u := C.ct + 3072) (v := C.ct + 3072) rfl rfl false
        (f1 (by rw [UInt64.lt_iff_toNat_lt]; exact Nat.lt_irrefl _))
      exact (h.run dT0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem q0 nofun)).mono fun m1 H1 => ⟨_, _, H1.mono fun c hc => hc.elim id fun ⟨k, h1, h2, _⟩ => absurd h1 (by omega)⟩

/-- **The waiting coroutines' roots are looked at.** -/
theorem On.partD (h : On C T B 0 M R [] m) (hT : RtAt C.code C.base B rtD) (ho : C.Ok) (hA : B + 6163 = C.A) (hB : B + 515 < 2 ^ 64) (hk : C.DOk) (hd : ∀ c, C.RD c → C.D c) :
    Reaches C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ C.RD c) B 515 M' R' [] m') m := by
  have a0 := h.rd ho (e := .k 0x100050D0) (a := 0x100050D0) rfl hk.t
  by_cases z : C.ct = 0
  · exact (h.run dI0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem (q_eq a0.2 rfl true (t1 z)) nofun))).mono fun m1 H1 => ⟨_, _, H1.mono fun c hc => hc.elim id fun q => absurd z q.1⟩
  refine (h.run dI1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a0.1 (al_mem (q_eq a0.2 rfl false (f1 z)) nofun))).trans fun m1 H1 => ?_
  have e0 : (Ex.ld (.mem 0) (.k 0x100050D0) 8).w (Vl.at B C.sp M R [] m) = C.ct := a0.2
  have H1 := H1.stk (st' := [C.ct + UInt64.ofNat (48 * 0), C.ct + 3072, 0, 0, R 10, R 9]) (congr (congrArg (fun a b => [a, b, 0, 0, R 10, R 9]) (e0.trans (UInt64.add_zero _).symm)) (congrArg (· + (3072 : UInt64)) e0))
  refine (On.table hT ho hA hB hk z hd _ 0 (Nat.le_refl _) (by decide) H1).trans fun m2 ⟨M2, R2, H2⟩ => ?_
  refine (H2.runV dE hT rfl rfl rfl rfl rfl rfl rfl rfl nofun).mono fun m3 H3 => ⟨_, _, H3.mono fun c hc => hc.imp id fun ⟨_, k, h1, h2⟩ => ⟨k, Nat.zero_le _, h1, h2⟩⟩
end
end Mvmproof.Gcp
