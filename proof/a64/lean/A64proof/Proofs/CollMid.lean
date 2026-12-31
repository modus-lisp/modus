import A64proof.Proofs.CollStopFin

/-!
# The collection between the waits and the release

`stop_ok` and `coll_stopped` go through the collector's words in one run, that others do not read from.  With the other threads side by side the run is in three parts.  The first, in which the flag is taken and the others are waited for, is `Tk`
(`TakeAll.lean`); the last, that gives the flag back, is one of `Sf`'s (`SafsAll.lean`).  In both each access to a word that others read is a step.  What is between them is here:

* `coll_mid`: from word 1585, where the last wait has ended, to word 3390.  No word that is said to be read by others is written on the way, and there is no LDAXR or STLXR.  So that is one block, which the others can neither see nor disturb.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {C : Rcx} {m0 m : A64proof.A} {t ac : UInt64} {N : Nat → UInt8} {R : Nat → UInt64} {PL : Nat → List Ob} {AL : List Ob}

/-- What the others read is none of what the collector writes, but for the roots, whose own condition is in `Rcx.Ok`, and the spaces. -/
structure Rcx.Um [_root_.A64proof.Gcr.Oth] (C : Rcx) (ac : UInt64) : Prop where
  s : Unr (fun i => i = 6 ∨ i = 7) (C.sa ac)
  e : Unr (· < 40) C.ea
  f : Unr (fun i => 10 ≤ i ∧ i < 44) (C.fa ac)

/-- What is said there of the machine, and of two of the words. -/
theorem Rcx.AtRel.at_ {p : Nat} {M1 : Nat → UInt8} (H : C.AtRel ac p M1 m) (hf : C.Fin) (hr : C.rb = 0x10000040) :
    m.pc = UInt64.ofNat (C.A + 4 * 3390) ∧ (m.tp, m.q) = C.z ∧ m.sp = UInt64.ofNat C.sp ∧ m.reg 18 = C.x18 ∧ (m.reg 24).toNat = p ∧ (m.reg 25).toNat = C.G.te - rsv (C.G.hi - C.G.lo) ∧
      read64 m.mem (UInt64.ofNat C.sp) = C.tb ∧ read64 m.mem 0x10000060 = C.r 0x10000060 + 2 := by
  obtain ⟨M3, V3, R, e3, -, ⟨-, -, -, cnt⟩, E, k, e, H⟩ := H
  have ev : ∀ i, 44 ≤ i → i < 52 → read64 m.mem (C.fa ac i) = read64 M3 (C.fa ac i) := fun i hi h2 => (e.v i h2).trans (by
    unfold evV; split
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rfl)
  have rg : ∀ i, i < 31 → m.reg i = R i := fun i hi => by rw [← H.reg i (by omega)]; unfold A64proof.A.rs; rw [ite_eq_right (by omega)]
  have c0 : C.rb + 32 = 0x10000060 := by rw [hr]; rfl
  refine ⟨H.pc, H.fx, (H.reg 31 (by decide)).trans k.sp, (rg 18 (by decide)).trans k.r18, by rw [rg 24 (by decide)]; exact k.r24, by rw [rg 25 (by decide)]; exact k.r25, (ev 44 (by decide) (by decide)).trans E.tb, ?_⟩
  refine (ev 50 (by decide) (by decide)).trans ?_
  have q := e3.v 34 (by decide)
  rw [show C.ea 34 = 0x10000060 from c0, cnt, c0] at q; exact q

/-- **The block**, from the end of the waits to where the flag is given back. -/
theorem coll_mid [Oth] {κ : Nat → Ans} {l : List KEv} (Q : Stops C m0 t ac N) (HC : C.Als PL AL) (hA : C.G.At C.M0) (hf : C.Fin) (hF : C.Fs0 ac) (h1 : C.EntC) (h2 : C.Code) (h3 : C.FinC)
    (h4 : C.StpC) (h5 : C.StrC) (h6 : C.RelC) (o : C.Oe) (os : ∀ i, i < 31 → i ≠ 5 → ∀ j : Nat, j < 8 → ¬ _root_.A64proof.Gcr.Oth.D (C.sa ac i + j.toUInt64).toNat) (oF : Ow (C.fa ac) 51) (u : C.Um ac)
    (h31 : R 31 = UInt64.ofNat C.sp) (h18 : R 18 = C.x18) (h17 : R 17 = C.rb) (H : Pt (C.A + 4 * 1583) C.z 2 (write64 (C.sK ac N 16) (C.sa ac 5) 0) R m) :
    RchK κ C.code C.base m l (fun m' l' => (∃ N2, l' = ⟨clkCall false, N2⟩ :: l) ∧ ∃ L S p M1, Ended C L S p M1 ∧ C.AtRel ac p M1 m') := by
  refine ((stop_c2 Q h4 h31 h18 h17 H os u.s).trans fun m1 ⟨R1, ⟨a, b, c⟩, H1⟩ =>
    (ent_d Q.toEntB (fun a b => Q.er a b) Q.lk h1 a b c H1 o).trans fun m2 ⟨R2, a, b, c, _, e, H2⟩ => roots_stopped HC h2 h5 a hA b c e H2).kt.bind fun m2 l2 ⟨⟨L, S, p, R2, he, cx, r31, r21, r26, _, r18, H2⟩, e2⟩ => ?_
  subst e2
  exact (fin_rel he HC hA hf hF h3 h6 ⟨cx.rg, of_n r31, r21, r18⟩ r26 H2 o oF u.e u.f).mono fun m3 l3 ⟨e, r⟩ => ⟨e, L, S, p, _, he, r⟩
end
end A64proof.Gcr
