import Mvmproof.Proofs.CollRootB
import Mvmproof.Proofs.CollRootD

/-!
# From the first root to the end of the scan loop

`roots_ok`: with one thread and no old space, the collector's code from 0x1fe4531 to 0x1fe5712 looks at every root and at every word of what it copies.  What it leaves
(`Ended`): the copies, each word of theirs and each root as what it becomes, and the rest of memory as it was.
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca] [Oth]

goes_at oRtE eA0 := Cs.goes rtE 15 [67] 0 (Cs.at0 0) [false, true]
goes_at oRtE eA1 := Cs.goes rtE 15 [67] 0 (Cs.at0 0) [false, false]
goes_at oRtE eA2 := Cs.goes rtE 15 [67] 0 (Cs.at0 0) [true, true]
goes_at oRtE eA3 := Cs.goes rtE 15 [67] 0 (Cs.at0 0) [true, false]
goes_at oRtE eB0 := Cs.goes rtE 15 [] 67 (Cs.at0 0) [false, true]
goes_at oRtE eB1 := Cs.goes rtE 15 [] 67 (Cs.at0 0) [true]
goes_at oRtF fA0 := Cs.goes rtF 15 [67] 0 (Cs.at0 0) [false, true]
goes_at oRtF fA1 := Cs.goes rtF 15 [67] 0 (Cs.at0 0) [false, false]
goes_at oRtF fA2 := Cs.goes rtF 15 [67] 0 (Cs.at0 0) [true, true]
goes_at oRtF fA3 := Cs.goes rtF 15 [67] 0 (Cs.at0 0) [true, false]
goes_at oRtF fB := Cs.goes rtF 15 [] 67 (Cs.at0 0) []

section
variable {C : Rcx} {T T' : Nat → Prop} {B pc : Nat} {M M' : Nat → UInt8} {R R' : Nat → UInt64} {st : List UInt64} {m m' : X} {L : List Ob} {S : Nat → Prop} {p : Nat}

/-- What the roots and the loop leave. -/
structure Ended (C : Rcx) (L : List Ob) (S : Nat → Prop) (p : Nat) (M : Nat → UInt8) : Prop where
  inv : Inv C.G C.M0 L S p M
  cur : Cur C.M0 L S p
  rt : ∀ c, C.D c → Sc C.G C.M0 L (read64 C.M0 (UInt64.ofNat c)) (read64 M (UInt64.ofNat c))
  rest : ∀ a, a < 2 ^ 64 → ¬ C.G.H a → ¬ C.G.In a → ¬ C.W a → (∀ c, C.D c → ¬ (c ≤ a ∧ a < c + 8)) → M a = C.M0 a

/-- The low words that these pieces read. -/
theorem Rcx.Ok.lowK (ho : C.Ok) (a : UInt64) (h1 : (a.toNat, 8) ∈ lowOwn) (h2 : a.toNat + 8 ≤ 2 ^ 64) : C.Kw a := fun i hi => ho.own _ (.inl ⟨_, h1, by
  show a.toNat ≤ _ ∧ _ < a.toNat + 8
  have := an (a := a.toNat) (i := i) (by omega); rw [UInt64.ofNat_toNat] at this; omega⟩)
theorem Rcx.Ok.oldK (ho : C.Ok) : C.Kw (rgn C.M0 + 8) := fun i hi => ho.own _ (.inr (.inl ⟨i, hi, rfl⟩))

/-- **No old space.** -/
theorem On.partE (h : On C T B 0 M R [] m) (hT : CAt C.code C.base B (some oRtE) rtE) (ho : C.Ok) (hk : C.Kw 0x10000CC8) (h0 : C.r 0x10000CC8 = 0) :
    Rch C.code C.base (fun m' => ∃ M' R', On C T B 1664 M' R' [] m') m := by
  have s1 : Rch C.code C.base (fun m' => ∃ R', On C T B 67 M R' [] m') m := by
    have hk0 := ho.lowK 0x10000F08 (by decide) (by decide)
    have r1 := h.rd ho (e := .k 0x10000F08) (a := 0x10000F08) rfl hk0
    obtain ⟨g0, g | ⟨g, g1, g'⟩⟩ := h.cx.gat (ρ := Vl.at B C.sp M R [] m) rfl (h.pt.gs ho.gs)
    · by_cases e : C.r 0x10000F08 = 0
      · exact (h.run eA1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem r1.1 (al_mem (q_eq r1.2 rfl true (t1 e)) nofun))))).mono fun m1 H => ⟨_, H⟩
      · exact (h.run eA0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem r1.1 (al_mem (q_eq r1.2 rfl false (f1 e)) nofun))))).mono fun m1 H => ⟨_, H⟩
    · have r2 := h.rd ho (e := pcE) (a := 0x10000F08) g' hk0
      by_cases e : C.r 0x10000F08 = 0
      · exact (h.run eA3 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem g1 (al_mem r2.1 (al_mem (q_eq r2.2 rfl true (t1 e)) nofun)))))).mono fun m1 H => ⟨_, H⟩
      · exact (h.run eA2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem g1 (al_mem r2.1 (al_mem (q_eq r2.2 rfl false (f1 e)) nofun)))))).mono fun m1 H => ⟨_, H⟩
  refine s1.trans fun m1 ⟨R1, H1⟩ => ?_
  have r1 := H1.rd ho (e := .k 0x10000CC8) (a := 0x10000CC8) rfl hk
  by_cases e : R1 0 = 0x10000040
  · refine (H1.run eB0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem (q_eq (a := .x 0) (u := R1 0) (v := 0x10000040) rfl rfl true (t1 e)) (al_mem r1.1 (al_mem (q_eq (u := 0) ?_ rfl true (t1 rfl)) nofun)))).mono fun m2 H => ⟨_, _, H⟩
    show Sh.val .sar ((Ex.ld (.mem 0) (.k 0x10000CC8) 8).w _) _ = _
    rw [r1.2, show read64 C.M0 0x10000CC8 = 0 from h0]; decide
  · exact (H1.run eB1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem (q_eq (a := .x 0) (u := R1 0) rfl rfl false (f1 e)) nofun)).mono fun m2 H => ⟨_, _, H⟩

/-- To the loop. -/
theorem On.partF (h : On C T B 0 M R [] m) (hT : CAt C.code C.base B (some oRtF) rtF) (ho : C.Ok) (hk : C.Kw 0x10000CC8) (hG : C.G.At C.M0) :
    Rch C.code C.base (fun m' => ∃ M' R', On C T B 102 M' R' [0] m' ∧ R' 10 = UInt64.ofNat C.G.ts) m := by
  have s1 : Rch C.code C.base (fun m' => ∃ R', On C T B 67 M R' [] m' ∧ R' 0 = rgn C.M0) m := by
    have hk0 := ho.lowK 0x10000F08 (by decide) (by decide)
    have r1 := h.rd ho (e := .k 0x10000F08) (a := 0x10000F08) rfl hk0
    obtain ⟨g0, g | ⟨g, g1, g'⟩⟩ := h.cx.gat (ρ := Vl.at B C.sp M R [] m) rfl (h.pt.gs ho.gs)
    · by_cases e : C.r 0x10000F08 = 0
      · exact (h.run fA1 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem r1.1 (al_mem (q_eq r1.2 rfl true (t1 e)) nofun))))).mono fun m1 H => ⟨_, H, (ite_eq_left e).symm⟩
      · exact (h.run fA0 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq g rfl true (t1 rfl)) (al_mem r1.1 (al_mem (q_eq r1.2 rfl false (f1 e)) nofun))))).mono fun m1 H => ⟨_, H, r1.2.trans (ite_eq_right e).symm⟩
    · have r2 := h.rd ho (e := pcE) (a := 0x10000F08) g' hk0
      by_cases e : C.r 0x10000F08 = 0
      · exact (h.run fA3 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem g1 (al_mem r2.1 (al_mem (q_eq r2.2 rfl true (t1 e)) nofun)))))).mono fun m1 H => ⟨_, H, (ite_eq_left e).symm⟩
      · exact (h.run fA2 hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem g0 (al_mem (q_eq rfl rfl false (f1 g)) (al_mem g1 (al_mem r2.1 (al_mem (q_eq r2.2 rfl false (f1 e)) nofun)))))).mono fun m1 H => ⟨_, H, r2.2.trans (ite_eq_right e).symm⟩
  refine s1.trans fun m1 ⟨R1, H1, e0⟩ => ?_
  have r1 := H1.rd ho (e := .add (.x 0) (.k 8)) (a := rgn C.M0 + 8) (congrArg (· + (8 : UInt64)) e0) ho.oldK
  have r2 := H1.rd ho (e := .k 0x10000CC8) (a := 0x10000CC8) rfl hk
  exact (H1.run fB hT rfl (.of rfl rfl rfl rfl rfl rfl rfl) (al_mem r1.1 (al_mem r2.1 nofun))).mono fun m2 H => ⟨_, _, H, r1.2.trans hG.ts⟩

/-- **The loop, from the roots on.** -/
theorem On.loop (h : On C T B 0 M R [0] m) (hT : CAt C.code C.base B (some oLoop) loopT) (ho : C.Ok) (hA : B + 4074 = C.A) (e10 : R 10 = UInt64.ofNat C.G.ts) (hall : ∀ c, C.D c → T c) :
    Rch C.code C.base (fun m' => ∃ L S p M' R', Ended C L S p M' ∧ Cpx C.code C.base C.A C.G C.sp 15 M' R' ∧ R' 13 = UInt64.ofNat p ∧ R' 10 = UInt64.ofNat p ∧ R' 5 = C.bp ∧ Pt B C.sp 15 C.z 401 M' R' [0] m') m := by
  obtain ⟨L, p, hR, hp⟩ := h.rs
  have hx := h.cx
  have fit := hx.stk.fit
  have on1 : ∀ a, Off C.sp 15 a → vw C.sp 15 M m.mem a = M a := fun a q => ite_eq_left q
  have aH : ∀ a, C.G.H a ∨ C.G.In a → Off C.sp 15 a := fun a q => q.elim (hx.stk.heap a) (hx.stk.bm a)
  have p1 := Pt.dn (st := []) (st0 := [0]) (cap' := 8) h.pt hx.stk.F (by decide) (by decide)
  have x1 : Cpx C.code C.base C.A C.G (C.sp - UInt64.ofNat (8 * [(0 : UInt64)].length)) 8 (vw C.sp 15 M m.mem) R := hx.dn (by decide) fun a _ q => on1 a (hx.own q)
  have i1 : Inv C.G C.M0 L (fun _ => False) p (vw C.sp 15 M m.mem) := hR.inv.keep ho.wf ho.ok fun a _ q => on1 a (aH a q)
  have t16 : C.G.ts % 16 = 0 := by have := ho.ok.al.2.2.1; omega
  have pt := i1.pte ho.wf ho.ok
  have tl := ho.wf.lt
  refine (lp_ok ho.wf ho.gs _ (Nat.le_refl _) ⟨x1, hT, hA, by omega, e10, hp, Nat.le_refl _, pt, tl⟩ i1 (.init i1) i1.lay.le.1 p1).mono fun m1 ⟨L1, S1, p2, M2, R2, i2, c2, ag, k2, e13, e10', _, H2⟩ => ?_
  have s64 := toNat_lt64 C.sp
  have w0 := (words_dn (st := [])).mp h.pt.stk.words
  have w1 : Words M2 C.sp [0] := by
    refine h.pt.stk.words.congr (by show 8 * 1 ≤ _; omega) fun a h1 h2 => ?_
    have h1 : C.sp.toNat - 8 ≤ a := h1
    have no : ¬ Off C.sp 15 a := fun q => by unfold Off at q; omega
    rw [ag a (by omega) (fun q => no (aH a (.inl q))) (fun q => no (aH a (.inr q)))]
    exact ite_eq_right no
  have H3 := Pt.up (st := []) (N := M) (cap := 15) H2 hx.stk.F (by decide) w1
  have on2 : ∀ a, Off C.sp 15 a → vw C.sp 15 M2 M a = M2 a := fun a q => ite_eq_left q
  have rr : ∀ a, a < 2 ^ 64 → ¬ C.G.H a → ¬ C.G.In a → vw C.sp 15 M2 M a = M a := fun a h1 h2 h3 => by
    by_cases q : Off C.sp 15 a
    · rw [on2 a q, ag a h1 h2 h3, on1 a q]
    · exact ite_eq_right q
  refine ⟨_, _, _, _, _, ⟨i2.keep ho.wf ho.ok fun a _ q => on2 a (aH a q), c2, fun c hd => ?_, fun a h1 h2 h3 h4 h5 => (rr a h1 h2 h3).trans (hR.rest a h1 h2 h3 h4 h5)⟩, (hx.kl k2).keep fun a h1 q => ?_, e13, e10', (k2 5 (by decide)).trans h.bp, H3⟩
  · have r := ho.rt c hd
    rw [show read64 (vw C.sp 15 M2 M) (UInt64.ofNat c) = read64 M (UInt64.ofNat c) from rd_agree (Nat.le_of_lt r.2.1) fun b h1 h2 => by
      have := r.2.2 (b - c) (by omega); rw [show c + (b - c) = b by omega] at this
      exact rr b (by omega) this.1 this.2.1]
    exact ((hR.rt c hd).1 (hall c hd)).mono fun _ => List.mem_append_left _
  · have := ho.kp a (ho.own a ((ho.ownM hR).mp q))
    exact rr a h1 this.2.1 this.2.2.1

/-- What must be so of memory when the first root is looked at.  `s0`: where this thread's stack begins. -/
structure Rcx.All (C : Rcx) (s0 : UInt64) : Prop where
  ok : C.Ok
  at_ : C.G.At C.M0
  a : C.AOk s0
  b : bareM = false → C.BOk
  d : bareM = false → C.DOk
  k : C.Kw 0x10000CC8
  /-- no old space -/
  old : C.r 0x10000CC8 = 0
  /-- the roots are this thread's, those of the threads that are stopped and of the regions they have, and the waiting coroutines'; the kernel has only the first -/
  rt : ∀ c, C.D c ↔ C.RA s0 c ∨ bareM = false ∧ (C.RO c ∨ C.RD c)
  nx : ∀ a, ¬ C.Xb a := by exact fun _ h => h

/-- When no other thread is stopped and nothing is in their regions, the roots are this thread's and the waiting coroutines'. -/
theorem Rcx.noStop {C : Rcx} {s0 : UInt64} (h : ∀ i, i < C.sN.toNat → UInt64.ofNat (i + 1) <<< 1 = C.r (C.bp + 18446744073709551600) ∨ C.r (C.sl i + 104) = 0 ∨ C.r (C.sl i + 112) = 0)
    (h1 : ∀ i, i < (C.r (C.tb + 96)).toNat → C.r (C.sc i) = 0 ∨ C.r (C.sc i + 48) ≤ C.r (C.sc i)) (h2 : C.r (C.tb + 136) ≠ 0 ∨ C.r (C.r (C.tb + 88) + 48136) ≤ C.r (C.r (C.tb + 88) + 48128)) (c : Nat) :
    C.RA s0 c ∨ C.RD c ↔ C.RA s0 c ∨ C.RO c ∨ C.RD c :=
  ⟨fun q => q.imp id .inr, fun q => q.imp id fun q => q.elim (fun q => q.elim (fun ⟨k, _, l, a, b, d, _⟩ => (h k l).elim (absurd · a) (·.elim (absurd · b) (absurd · d)))
    (·.elim (fun ⟨k, _, l, a, _, w⟩ => (h1 k l).elim (absurd · a) fun q => absurd w.inv.1 (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp q)))
      fun ⟨a, _, w⟩ => h2.elim (absurd a) fun q => absurd w.inv.1 (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp q)))) id⟩

/-- Where the pieces are; `A` is where `scan_word` is.  The kernel has no roots of other threads and of coroutines. -/
structure Rcx.Code (C : Rcx) : Prop where
  lo : 8250 ≤ C.A
  a : CAt C.code C.base (C.A - 8250) (some oRtA) rtA
  b : bareM = false → RtAt C.code C.base (C.A - 7729) rtB
  d : bareM = false → RtAt C.code C.base (C.A - 6355) rtD
  e : CAt C.code C.base (C.A - 5840) (some oRtE) rtE
  f : CAt C.code C.base (C.A - 4176) (some oRtF) rtF
  l : CAt C.code C.base (C.A - 4074) (some oLoop) loopT

theorem On.next (h : On C T B pc M R st m) {B' pc' : Nat} (e : B + pc = B' + pc') : On C T B' pc' M R st m := ⟨h.rs, h.cx, h.bp, h.pt.re e rfl⟩

/-- **From the first root to the end of the loop.** -/
theorem roots_ok {s0 : UInt64} (hC : C.All s0) (hc : C.Code) (hx : Cpx C.code C.base C.A C.G C.sp 15 C.M0 R) (h13 : R 13 = UInt64.ofNat C.G.ts) (h5 : R 5 = C.bp) (H : Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m) :
    Rch C.code C.base (fun m' => ∃ L S p M' R', Ended C L S p M' ∧ Cpx C.code C.base C.A C.G C.sp 15 M' R' ∧ R' 13 = UInt64.ofNat p ∧ R' 10 = UInt64.ofNat p ∧ R' 5 = C.bp ∧ Pt (C.A - 4074) C.sp 15 C.z 401 M' R' [0] m') m := by
  have ho := hC.ok
  have lo := hc.lo
  have h0 : On C (fun _ => False) (C.A - 8250) 0 C.M0 R [] m := ⟨⟨[], C.G.ts, ⟨.init ho.ok, fun _ _ _ _ _ _ => rfl, fun _ _ => ⟨False.elim, .inl rfl⟩, fun a h => (hC.nx a h).elim⟩, h13⟩, hx, h5, H⟩
  refine (h0.partA hc.a ho (by omega) hC.a fun c h => (hC.rt c).mpr (.inl h)).trans fun m1 ⟨M1, R1, H1⟩ => ?_
  have s3 : Rch C.code C.base (fun m' => ∃ M' R', On C (fun c => (False ∨ C.RA s0 c) ∨ bareM = false ∧ (C.RO c ∨ C.RD c)) (C.A - 5840) 0 M' R' [] m') m1 := by
    cases hb : bareM with
    | true =>
      exact .done ⟨M1, R1, On.mono (T := fun c => False ∨ C.RA s0 c) ⟨H1.rs, H1.cx, H1.bp, H1.pt.zero (hx.tab.one hb (a := 4427) (b := 2538) (by show _ + 10267 = _; omega) (by show _ + 10267 = _; omega) (by decide +kernel))⟩
        fun c hc => hc.resolve_right fun q => Bool.noConfusion q.1⟩
    | false =>
      refine ((H1.next (B' := C.A - 7729) (pc' := 0) (by omega)).partB ((hc.b hb).c hb) ho (by omega) (hC.b hb) hC.nx fun c h => (hC.rt c).mpr (.inr ⟨hb, .inl h⟩)).trans fun m2 ⟨M2, R2, H2⟩ => ?_
      refine ((H2.next (B' := C.A - 6355) (pc' := 0) (by omega)).partD ((hc.d hb).c hb) ho (by omega) (hC.d hb) fun c h => (hC.rt c).mpr (.inr ⟨hb, .inr h⟩)).mono fun m3 ⟨M3, R3, H3⟩ =>
        ⟨M3, R3, (H3.next (B' := C.A - 5840) (pc' := 0) (by omega)).mono fun c hc => ?_⟩
      rcases hc with h | ⟨_, h | h⟩
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
  refine s3.trans fun m3 ⟨M3, R3, H3⟩ => ?_
  refine (H3.partE hc.e ho hC.k hC.old).trans fun m4 ⟨M4, R4, H4⟩ => ?_
  refine ((H4.next (B' := C.A - 4176) (pc' := 0) (by omega)).partF hc.f ho hC.k hC.at_).trans fun m5 ⟨M5, R5, H5, e10⟩ => ?_
  refine (H5.next (B' := C.A - 4074) (pc' := 0) (by omega)).loop hc.l ho (by omega) e10 fun c hd => ?_
  exact ((hC.rt c).mp hd).imp .inr id
end
end Mvmproof.Gcp
