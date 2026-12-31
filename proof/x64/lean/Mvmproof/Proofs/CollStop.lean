import Mvmproof.Proofs.CollRootA

/-!
# The roots of a thread that is stopped

The part of the second piece (`rtB`, 81 to 421) that is gone through for each other thread that has published a stack: the words of that stack, the values beyond the first in the thread's window,
and what its bindings hide.  It is the same for one that is parked, one in a safe region, and one that has just woken up and says that it runs.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

abbrev sS : List Nat := [8, 127, 184, 210, 265, 291, 295, 390, 416]
goes_def sI := Cs.goes rtB 15 sS 81 (Cs.at0 0) [false, false, false]
goes_def sT0 := Cs.goes rtB 15 sS 127 (Cs.at0 0) [true]
goes_def sT1 := Cs.goes rtB 15 sS 127 (Cs.at0 0) [false, true]
goes_def sT2 := Cs.goes rtB 15 sS 127 (Cs.at0 0) [false, false, true]
goes_def sT3 := Cs.goes rtB 15 sS 127 (Cs.at0 0) [false, false, false]
goes_def sM1 := Cs.goes rtB 15 sS 210 (Cs.at0 0) [true]
goes_def sM0 := Cs.goes rtB 15 sS 210 (Cs.at0 0) [false, true]
goes_def sM2 := Cs.goes rtB 15 sS 210 (Cs.at0 0) [false, false]
goes_def sW := Cs.goes rtB 15 sS 291 (Cs.at0 0) []
goes_def sZ := Cs.goes rtB 15 sS 416 (Cs.at0 0) []
theorem sU : UpL rtB sS 0 184 201 210 7729 11 [] := ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
theorem sM : CntL rtB sS 0 265 273 291 7729 8 := ⟨by kernel_rfl, fun | true => by kernel_rfl | false => by kernel_rfl⟩
goes_def sHz := Cs.goes rtB 15 sS 295 (Cs.at0 0) [false, true]
goes_def sHa0 := Cs.goes rtB 15 sS 295 (Cs.at0 0) [true, true]
goes_def sHa1 := Cs.goes rtB 15 sS 295 (Cs.at0 0) [false, false, true]
goes_def sHb0 := Cs.goes rtB 15 sS 295 (Cs.at0 0) [true, false, true]
goes_def sHb1 := Cs.goes rtB 15 sS 295 (Cs.at0 0) [false, false, false, true]
goes_def sHc0 := Cs.goes rtB 15 sS 295 (Cs.at0 0) [true, false, false]
goes_def sHc1 := Cs.goes rtB 15 sS 295 (Cs.at0 0) [false, false, false, false]
theorem sH : HfL rtB sS 0 295 390 398 416 7729 7 where
  z := .mk sHz (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  a := fun | true => .mk sHa1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk sHa0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  b := fun | true => .mk sHb1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk sHb0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  c := fun | true => .mk sHc1 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide) | false => .mk sHc0 (.of rfl rfl rfl rfl rfl rfl rfl) rfl (by decide)
  l := ⟨by kernel_rfl, fun | true => by kernel_rfl | false => by kernel_rfl⟩

section
variable {C : Rcx} {T : Nat → Prop} {B pc : Nat} {st : List UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {m : X} {r : UInt64}

/-- The window of the thread whose record is at `r`. -/
def Rcx.tw (C : Rcx) (r : UInt64) : UInt64 := C.r (r + 56)
/-- Where its stack is looked at up to: the end in the record; or, if it runs a coroutine and its pointer is in that one's stack, the end of that. -/
def Rcx.te (C : Rcx) (r : UInt64) : UInt64 :=
  if C.r (C.tw r + 0x100050C0) ≠ 0 ∧ C.r (r + 112) < C.r (C.tw r + 0x100050C0) ∧ C.r (C.tw r + 0x100050C8) ≤ C.r (r + 112) then C.r (C.tw r + 0x100050C0) else C.r (r + 120)
/-- **Its roots.** -/
def Rcx.TR (C : Rcx) (r : UInt64) (c : Nat) : Prop := Rng (C.r (r + 112)) (C.te r) c ∨ C.MV (C.tw r) c ∨ C.HF (C.tw r) c

/-- The words that are read for it stay. -/
structure Rcx.TOk (C : Rcx) (r : UInt64) : Prop where
  w : C.Kw (r + 56)
  sp : C.Kw (r + 112)
  tp : C.Kw (r + 120)
  c : C.Kw (C.tw r + 0x100050C0)
  c' : C.r (C.tw r + 0x100050C0) ≠ 0 → C.Kw (C.tw r + 0x100050C8)
  mv : C.Kw (C.tw r + 0x10000090)
  hf : C.HfOk (C.tw r)

/-- Where the window's address is put meanwhile. -/
def Rcx.w5 (C : Rcx) : UInt64 := C.bp + 18446744073709551576
theorem On.loc (h : On C T B pc M R st m) (n : UInt64) : (Ex.add (.x 5) (.k n)).w (Vl.at B C.sp M R st m) = C.bp + n := congrArg (· + n) h.bp

/-! ## Words of its own that the collector still needs after a scan -/

/-- What is in `S` now is known from here on. -/
abbrev Rcx.kpt (C : Rcx) (S : Nat → Prop) (N : Nat → UInt8) : Rcx := { C with Xb := S, Xv := N }
theorem Rcx.Ok.kpt {S : Nat → Prop} {N : Nat → UInt8} (h : C.Ok) (hs : ∀ a, S a → C.W a ∧ a < 2 ^ 64) : (C.kpt S N).Ok := ⟨h.ok, h.wf, h.fit, h.kp, h.own, h.gs, h.rt, h.rp, h.xs, hs, h.kO, h.rO, h.rR, h.xO⟩
theorem On.hold (h : On C T B pc M R st m) (S : Nat → Prop) : On (C.kpt S M) T B pc M R st m :=
  ⟨let ⟨L, p, h1, h2⟩ := h.rs; ⟨L, p, ⟨h1.inv, h1.rest, h1.rt, fun _ _ => rfl⟩, h2⟩, h.cx, h.bp, h.pt⟩
theorem On.free {S : Nat → Prop} {N : Nat → UInt8} (h : On (C.kpt S N) T B pc M R st m) (hX : ∀ a, ¬ C.Xb a) : On C T B pc M R st m ∧ ∀ a, S a → M a = N a :=
  let ⟨L, p, h1, h2⟩ := h.rs; ⟨⟨⟨L, p, ⟨h1.inv, h1.rest, h1.rt, fun a q => absurd q (hX a)⟩, h2⟩, h.cx, h.bp, h.pt⟩, h1.xk⟩
/-- Such a word is read. -/
theorem On.rdX (h : On C T B pc M R st m) (ho : C.Ok) {e : Ex} {a : UInt64} (he : e.w (Vl.at B C.sp M R st m) = a) (hk : ∀ i : Nat, i < 8 → C.Xb (a + i.toUInt64).toNat) :
    (Cn.off e 8).holds (Vl.at B C.sp M R st m) C.sp 15 ∧ (Ex.ld (.mem 0) e 8).w (Vl.at B C.sp M R st m) = read64 C.Xv a :=
  let ⟨_, _, h1, _⟩ := h.rs; h.rdW ho he (fun i hi => (ho.xw _ (hk i hi)).1) (read64_agree fun i hi => h1.xk _ (hk i hi)) |>.imp_left rW

/-- **From where the window's address has been put away to the next record.** -/
theorem On.thread (h : On C T B 127 M R [] m) (hT : RtAt C.code C.base B rtB) (ho : C.Ok) (hA : B + 7729 = C.A) (hB : B + 1374 < 2 ^ 64) (e6 : R 6 = r) (hk : C.TOk r)
    (hw : ∀ i : Nat, i < 8 → C.Xb (C.w5 + i.toUInt64).toNat) (hv : read64 C.Xv C.w5 = C.tw r) (hd : ∀ c, C.TR r c → C.D c) :
    Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => T c ∨ C.TR r c) B 8 M' R' [] m') m := by
  -- where its stack ends
  have s1 : Rch C.code C.base (fun m' => ∃ R', On C T B 184 M R' [] m' ∧ R' 7 = C.r (r + 112) ∧ R' 11 = C.te r) m := by
    have a1 := h.rd ho (e := .add (.x 6) (.k 112)) (a := r + 112) (congrArg (· + (112 : UInt64)) e6) hk.sp
    have a2 := h.rd ho (e := .add (.x 6) (.k 120)) (a := r + 120) (congrArg (· + (120 : UInt64)) e6) hk.tp
    have a3 := h.rd ho (e := .add (.x 6) (.k 56)) (a := r + 56) (congrArg (· + (56 : UInt64)) e6) hk.w
    have a4 := h.rd ho (e := .add (.ld (.mem 0) (.add (.x 6) (.k 56)) 8) (.k 0x100050C0)) (a := C.tw r + 0x100050C0) (congrArg (· + (0x100050C0 : UInt64)) a3.2) hk.c
    by_cases c0 : C.r (C.tw r + 0x100050C0) = 0
    · exact (h.run sT0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem a3.1 (al_mem a4.1 (al_mem (q_eq a4.2 rfl true (t1 c0)) nofun)))))).mono fun m1 H =>
        ⟨_, H, a1.2, a2.2.trans (by unfold Rcx.te; rw [ite_eq_right fun q => q.1 c0])⟩
    by_cases c1 : C.r (r + 112) < C.r (C.tw r + 0x100050C0)
    · have a5 := h.rd ho (e := .add (.ld (.mem 0) (.add (.x 6) (.k 56)) 8) (.k 0x100050C8)) (a := C.tw r + 0x100050C8) (congrArg (· + (0x100050C8 : UInt64)) a3.2) (hk.c' c0)
      by_cases c2 : C.r (r + 112) < C.r (C.tw r + 0x100050C8)
      · exact (h.run sT2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem a3.1 (al_mem a4.1 (al_mem (q_eq a4.2 rfl false (f1 c0)) (al_mem (q_lt a1.2 a4.2 true (t1 c1)) (al_mem a5.1 (al_mem (q_lt a1.2 a5.2 true (t1 c2)) nofun))))))))).mono fun m1 H =>
          ⟨_, H, a1.2, a2.2.trans (by unfold Rcx.te; rw [ite_eq_right fun q => UInt64.not_lt.mpr q.2.2 c2])⟩
      · exact (h.run sT3 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem a3.1 (al_mem a4.1 (al_mem (q_eq a4.2 rfl false (f1 c0)) (al_mem (q_lt a1.2 a4.2 true (t1 c1)) (al_mem a5.1 (al_mem (q_lt a1.2 a5.2 false (f1 c2)) nofun))))))))).mono fun m1 H =>
          ⟨_, H, a1.2, a4.2.trans (by unfold Rcx.te; rw [ite_eq_left ⟨c0, c1, UInt64.not_lt.mp c2⟩])⟩
    · exact (h.run sT1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem a3.1 (al_mem a4.1 (al_mem (q_eq a4.2 rfl false (f1 c0)) (al_mem (q_lt a1.2 a4.2 false (f1 c1)) nofun))))))).mono fun m1 H =>
        ⟨_, H, a1.2, a2.2.trans (by unfold Rcx.te; rw [ite_eq_right fun q => c1 q.2.1])⟩
  refine s1.trans fun m1 ⟨R1, H1, e7, e11⟩ => ?_
  refine (On.up sU (.inl rfl) (.inr (.inr rfl)) hT ho hA (by decide) (by omega) _ H1 rfl e7 e11 (Nat.le_refl _) fun c hc => hd c (.inl hc)).trans fun m2 ⟨M2, R2, H2⟩ => ?_
  -- the values
  have s3 : Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => (T c ∨ Rng (C.r (r + 112)) (C.te r) c) ∨ C.MV (C.tw r) c) B 291 M' R' [] m') m2 := by
    have a1 := H2.rdX ho (H2.loc _) hw
    rw [show read64 C.Xv (C.bp + 18446744073709551576) = C.tw r from hv] at a1
    have a2 := H2.rd ho (e := .add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551576)) 8) (.k 0x10000090)) (a := C.tw r + 0x10000090) (congrArg (· + (0x10000090 : UInt64)) a1.2) hk.mv
    have a3 : (Ex.add (.shr (.ld (.mem 0) (.add (.ld (.mem 0) (.add (.x 5) (.k 18446744073709551576)) 8) (.k 0x10000090)) 8) 1) (.k 18446744073709551615)).w (Vl.at B C.sp M2 R2 [] m2) = C.r (C.tw r + 0x10000090) >>> 1 + 18446744073709551615 :=
      congrArg (fun x : UInt64 => x >>> 1 + 18446744073709551615) a2.2
    generalize hv : C.r (C.tw r + 0x10000090) >>> 1 + 18446744073709551615 = v at a3
    have mn : C.mn (C.tw r) = min (nn v) 20 := by unfold Rcx.mn; rw [hv]
    by_cases c0 : 0 < C.mn (C.tw r)
    · have c1 : 0 < nn v := by rw [mn] at c0; omega
      by_cases c2 : 20 < nn v
      · refine (H2.run sM2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem (q_sl (u := 0) rfl a3 true (by rw [nn_slt]; exact decide_eq_true c1)) (al_mem (q_sl (u := 20) rfl a3 true (by rw [nn_slt20]; exact decide_eq_true c2)) nofun))))).trans fun m5 H5 => ?_
        exact On.cnt sM (by decide) hT ho hA (by decide) (by omega) _ H5 rfl (congrArg (· + (0x10000098 : UInt64)) a1.2) (by rw [mn, Nat.min_eq_right (Nat.le_of_lt c2)]; rfl) c0 fun c hc => hd c (.inr (.inl hc))
      · refine (H2.run sM0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem (q_sl (u := 0) rfl a3 true (by rw [nn_slt]; exact decide_eq_true c1)) (al_mem (q_sl (u := 20) rfl a3 false (by rw [nn_slt20]; exact decide_eq_false c2)) nofun))))).trans fun m5 H5 => ?_
        exact On.cnt sM (by decide) hT ho hA (by decide) (by omega) _ H5 rfl (congrArg (· + (0x10000098 : UInt64)) a1.2) (by rw [mn, Nat.min_eq_left (Nat.le_of_not_lt c2)]; exact congrArg nn a3) c0 fun c hc => hd c (.inr (.inl hc))
    · have c1 : ¬ 0 < nn v := by rw [mn] at c0; omega
      exact (H2.run sM1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 (al_mem a2.1 (al_mem (q_sl (u := 0) rfl a3 false (by rw [nn_slt]; exact decide_eq_false c1)) nofun)))).mono fun m5 H5 =>
        ⟨_, _, H5.mono fun c hc => hc.elim id fun ⟨i, h1, _⟩ => absurd h1 (by show ¬ i < C.mn _; omega)⟩
  refine s3.trans fun m3 ⟨M3, R3, H3⟩ => ?_
  -- the bindings
  have a1 := H3.rdX ho (H3.loc _) hw
  refine (H3.run sW hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem a1.1 nofun)).trans fun m4 H4 => ?_
  refine (On.hf sH H4 hT ho hA rfl (by decide) (by omega) (a1.2.trans hv) hk.hf fun c hc => hd c (.inr (.inr hc))).trans fun m5 ⟨M5, R5, H5⟩ => ?_
  refine (H5.run sZ hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) nofun).mono fun m6 H6 => ⟨_, _, H6.mono fun c hc => ?_⟩
  rcases hc with h | h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h
end
end Mvmproof.Gcp
