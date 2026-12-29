import A64proof.Proofs.ReadyStopAt

/-!
# What such a call finds, all at once

`als_of`, `at_of`, `fin_of`, `pg_of`, `fs_of`, `so_of`; `readyS_run` (`SettledStop.lean`): then `call_stopped` says what comes of it.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {C : Rcx} {m0 : A64proof.A} {t ac : UInt64} {N : Nat → UInt8}
theorem Stops.nx (Q : Stops C m0 t ac N) {X : Nat → UInt8} {v : UInt64} {i j : Nat} (hi : i < 8) (hj : j < 8) (n : i ≠ j) : read64 (write64 X (C.sa ac j) v) (C.sa ac i) = read64 X (C.sa ac i) :=
  rd_apart (Q.ln j (by omega)) (Q.ln i (by omega)) (Q.ap i (by omega) j hj n)
/-- What the call has in low memory. -/
theorem Stops.low (Q : Stops C m0 t ac N) : C.r 0x10000D88 = read64 m0.mem 0x10000D88 ∧ C.r 0x10000E00 = read64 m0.mem 0x10000E00 ∧ C.r 0x10000E18 = read64 m0.mem 0x10000E18 ∧ C.r 0x10000E40 = read64 m0.mem 0x10000E40 :=
  ⟨Q.er (i := 50) (by decide) (by decide), Q.er (i := 47) (by decide) (by decide), Q.er (i := 48) (by decide) (by decide), Q.er (i := 49) (by decide) (by decide)⟩
theorem Stops.low1 (Q : Stops C m0 t ac N) (d : ∀ j, j < 8 → Ap (C.ea 30) (C.sa ac j)) : C.r 0x10000EE0 = 1 := (Q.kM.rd (Q.loc.tp 30 (by decide)) d).trans (Q.em.v 30 (by decide))
/-- What is in the words that are written to stop the others. -/
theorem Stops.vals (Q : Stops C m0 t ac N) : C.r (C.sa ac 0) = C.da + 0x13000 ∧ C.r (C.sa ac 1) = C.tok ∧ C.r (C.sa ac 2) = C.tok ∧ C.r (C.sa ac 3) = 1 ∧
    (Rcx.arU ac m0.mem → C.r (C.sa ac 7) = read64 m0.mem (ac + 0xBC00) ∧ C.r (C.sa ac 6) = read64 m0.mem (ac + 0xBC08)) ∧ (¬ Rcx.arU ac m0.mem → C.r (C.sa ac 6) = 0) := by
  have c0 : read64 (C.sC ac N) (C.sa ac 0) = C.da + 0x13000 := by
    unfold Rcx.sC Rcx.sK Rcx.sB Rcx.sA
    rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  have c1 : read64 (C.sC ac N) (C.sa ac 1) = C.tok := by
    unfold Rcx.sC Rcx.sK Rcx.sB Rcx.sA
    rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  have c2 : read64 (C.sC ac N) (C.sa ac 2) = C.tok := by
    unfold Rcx.sC Rcx.sK Rcx.sB Rcx.sA
    rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  have c3 : read64 (C.sC ac N) (C.sa ac 3) = 1 := by
    unfold Rcx.sC Rcx.sK Rcx.sB
    rw [Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide), Q.nx (by decide) (by decide) (by decide)]
    exact read64_write64 _ _ _
  unfold Rcx.r; rw [Q.mem]; unfold Rcx.sm
  by_cases c : Rcx.arU ac m0.mem
  · rw [ite_eq_left c]
    have k : ∀ i, i < 6 → read64 (write64 (write64 (C.sC ac N) (C.sa ac 7) (read64 m0.mem (ac + 0xBC00))) (C.sa ac 6) (read64 m0.mem (ac + 0xBC08))) (C.sa ac i) = read64 (C.sC ac N) (C.sa ac i) := fun i hi => by
      rw [Q.nx (by omega) (by decide) (by omega), Q.nx (by omega) (by decide) (by omega)]
    exact ⟨(k 0 (by decide)).trans c0, (k 1 (by decide)).trans c1, (k 2 (by decide)).trans c2, (k 3 (by decide)).trans c3,
      fun _ => ⟨(Q.nx (by decide) (by decide) (by decide)).trans (read64_write64 _ _ _), read64_write64 _ _ _⟩, fun q => absurd c q⟩
  · rw [ite_eq_right c]
    exact ⟨c0, c1, c2, c3, fun q => absurd q c, fun _ => read64_write64 _ _ _⟩
end

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A}
variable (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
local notation "𝐂" => rcx E G m M code base a t
local notation "𝐒" => rcxS E G PL AL m M code base a t
local notation "𝐎" => othAt G M tp

theorem s_Kd {y : Nat} : (𝐒).K y ↔ (∃ w ∈ kws M m.tp, Bw w y) ∨ ∃ w, (othAt G M m.tp).KO PL AL w ∧ Bw w y := Iff.rfl
theorem s_Dd {c : Nat} : (𝐒).D c ↔ (∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi) ∨ Rw M m.tp c ∨ (othAt G M m.tp).Oth PL AL c := Iff.rfl
theorem s_Wd {c : Nat} : (𝐒).W c ↔ ∃ j, j < 4 ∧ c = ((𝐂).sw j).toNat := Iff.rfl

include h r in
theorem saS {i : Nat} (hi : i < 31) : IsAt M tp m.sp ((𝐒).sa (acW M tp) i) (saL i) := by unfold rcxS; rw [wi_sa]; exact saAt h r hi
include h r in
theorem eaS {i : Nat} (hi : i < 52) : IsAt M tp m.sp ((𝐒).ea i) (eaL i) := by unfold rcxS; rw [wi_ea]; exact eaAt h r hi
include h r in
theorem faS {i : Nat} (hi : i < 52) : IsAt M tp m.sp ((𝐒).fa (acW M tp) i) (faL i) := by unfold rcxS; rw [wi_fa]; exact faAt h r hi

include h r
theorem s_kw {x : UInt64} (hx : x ∈ kws M tp) : (𝐒).Kw x := fun i hi => s_Kd.mpr (.inl ⟨x, by rw [h.tp]; exact hx, Bw.of (r.kap x hx).1 hi⟩)
theorem s_ko {x : UInt64} (hx : (𝐎).KO PL AL x) : (𝐒).Kw x := fun i hi => s_Kd.mpr (.inr ⟨x, by rw [h.tp]; exact hx, Bw.of (r.kO x hx).1.1 hi⟩)
theorem s_Ko {y : Nat} (hy : (𝐒).K y) : ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb E y := by
  rcases s_Kd.mp hy with ⟨w, hw, b⟩ | ⟨w, hw, b⟩
  · rw [h.tp] at hw; exact (r.kap w hw).2 y b
  · rw [h.tp] at hw; exact ((r.kO w hw).1.2 y b).2
theorem s_W {c : Nat} (hc : (𝐒).W c) : ∃ j, j < 4 ∧ c + 304 = m.sp.toNat + 24 + 8 * j := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  obtain ⟨j, hj, rfl⟩ := s_Wd.mp hc
  have e : ((𝐂).sw j).toNat = m.sp.toNat - 304 + (24 + 8 * j) := addN (a := m.sp.toNat - 304) (b := 24 + 8 * j) (on (show m.sp.toNat - 304 < 2 ^ 64 by omega)) (on (by omega)) (by omega)
  exact ⟨j, hj, by omega⟩
/-- A root of the program's that is not on the caller's stack. -/
theorem s_R {c : Nat} (hc : Rw M tp c ∨ (𝐎).Oth PL AL c) : RtOk E G (kws M tp) c ∧ ∀ y, c ≤ y → y < c + 8 → (∀ w ∈ xws M tp, ¬ Bw w y) ∧ ∀ w, (𝐎).KO PL AL w → ¬ Bw w y :=
  ⟨hc.elim (r.rt c) (r.rO c), r.rX c hc⟩
theorem s_nW {c : Nat} (hc : Rw M tp c ∨ (𝐎).Oth PL AL c) : ¬ (𝐒).W c := fun q => by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  obtain ⟨j, hj, e⟩ := s_W h r q
  exact ((s_R h r hc).1.2.2 c (Nat.le_refl _) (by omega)).2.2.1 (by unfold Env.Sb; omega)
theorem s_D {c : Nat} (hc : (𝐒).D c) : c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ ∀ y, c ≤ y → y < c + 8 → ¬ G.H y ∧ ¬ G.In y ∧ ¬ (𝐒).K y ∧ ¬ SB (𝐒).sp y := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a := h.al; have l2 := r.s2
  have sbK : ∀ {y}, Env.Sb E y → ¬ (𝐒).K y := fun q k => (s_Ko h r k).2.2 q
  have esp : (𝐒).sp = m.sp.toNat - 304 := rfl
  rcases s_Dd.mp hc with ⟨i, rfl, q⟩ | q
  · refine ⟨by omega, by omega, fun y h1 h2 => ?_⟩
    have s : Env.Sb E y := by unfold Env.Sb; omega
    have n := sb_no h r.toRdy s
    exact ⟨n.1, n.2.1, sbK s, fun q => by unfold SB at q; omega⟩
  · rw [h.tp] at q
    obtain ⟨⟨q1, q2, q3⟩, q4⟩ := s_R h r q
    refine ⟨q1, q2, fun y h1 h2 => ?_⟩
    obtain ⟨a1, a2, a3, a4, -⟩ := q3 y h1 h2
    refine ⟨a1, a2, fun k => ?_, fun q => a3 (by unfold SB at q; unfold Env.Sb; omega)⟩
    rcases s_Kd.mp k with ⟨w, hw, b⟩ | ⟨w, hw, b⟩
    · rw [h.tp] at hw; exact a4 w hw b
    · rw [h.tp] at hw; exact (q4 y h1 h2).2 w hw b
theorem s_frD {i : Nat} (hi : m.sp.toNat - 304 + 8 * i < E.hi) : (𝐒).D (m.sp.toNat - 304 + 8 * i) := s_Dd.mpr (.inl ⟨i, rfl, hi⟩)

/-- The heap and the marks are as at the call. -/
theorem s_heap {y : Nat} (hy : G.H y ∨ G.In y) : (𝐒).M0 y = m.mem y := by
  refine m0_off h r (fun j hj q => ?_) fun i hi q => ?_
  · have := (saAt h r (code := code) (t := t) (show j < 31 by omega)).nh h r q; exact hy.elim this.1 this.2
  · have := (eaAt h r (code := code) (t := t) (show i < 52 by omega)).nh h r q; exact hy.elim this.1 this.2

theorem s_arW : arW (𝐒).M0 = (useW M tp).da + 0x13080 := by
  unfold arW
  rw [show read64 (𝐒).M0 0x10000DA8 = read64 M 0x10000DA8 from vS h r (i := 11) ((r.ixK (by decide)).trans rfl) (by decide) (by decide), use_da r.toRdy]
theorem s_arK (i : Nat) (hi : i < 16) : (𝐒).K (arW (𝐒).M0 + i.toUInt64).toNat := by
  rw [s_arW h r]
  by_cases c : i < 8
  · exact s_kw h r (kwM 23 rfl) i c
  · have := s_kw h r (kwM 24 rfl) (t := t) (code := code) (i - 8) (by omega)
    rw [UInt64.add_assoc] at this ⊢
    rw [show (0x13080 : UInt64) + i.toUInt64 = 0x13088 + (i - 8).toUInt64 from ?_]
    · exact this
    · have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ok_of (F : (𝐒).Fits) : (𝐒).Ok where
  ok := r.ok
  wf := by
    have k : Kept G m.mem va.toNat := r.kept.mach r.ok r.mine h.heap
    have w := (k.congr r.ok (fun y hy => s_heap h r (.inr hy)) fun y hy => s_heap h r (code := code) (t := t) (.inl hy)).wf
    refine F.wf ?_
    show Wf0 G _ (m.reg 24).toNat; rw [h.r24]; exact w
  stk := by
    obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
    have esp : (𝐒).sp = m.sp.toNat - 304 := rfl
    have sb : ∀ {y}, SB (𝐒).sp y → Env.Sb E y := fun q => by unfold SB at q; unfold Env.Sb; omega
    exact ⟨by omega, by omega, fun y hy => sb_no h r.toRdy (sb hy), fun i hi q => (s_Ko h r (s_arK h r i hi)).2.2 (sb q)⟩
  kp y hy := by
    obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
    have esp : (𝐒).sp = m.sp.toNat - 304 := rfl
    obtain ⟨a1, a2, a3⟩ := s_Ko h r hy
    exact ⟨a1, a2, fun q => a3 (by unfold SB at q; unfold Env.Sb; omega)⟩
  rt c hc := by
    obtain ⟨a1, a2, a3⟩ := s_D h r hc
    exact ⟨a1, a2, fun i hi => a3 _ (by omega) (by omega)⟩
  k1 := s_kw h r (kwM 11 rfl)
  k2 := s_kw h r (kwM 22 rfl)
  k3 := s_arK h r
  lv := F.lv
end
end A64proof.Gcr
