import Mvmproof.Proofs.SiteOk

/-!
# What the collector's proof asks for, met: the heap, the roots

`Now.all`: `Rcx.All` of the collection at a call.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Gcp

section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {K : Fxd ι} {i : ι} {d : Dm} {m0 : X} {code : List UInt8} {base A : Nat}

namespace Now
theorem wf (h : Now S K d i m0) : Wf (Cl S K d m0 code base A).G (K.M1 d m0) d.hi := by
  obtain ⟨a, b, mk⟩ := h.marks
  have n := h.num
  refine ⟨fun x k q => ?_, fun x k y j q q' ne => ?_, fun x k q e => ?_, fun k z z1 z2 => Bool.eq_false_iff.mpr fun q => ?_, Nat.le_refl _, fun x k q p l t ht y j r => ?_, fun L p q => ?_, by show K.ts d + K.n + K.xt < 2 ^ 64; omega⟩
  · obtain ⟨e, -, o1, o2⟩ := h.ob (h.sta q); rw [e]; exact ⟨o1, o2⟩
  · rw [(h.ob (h.sta q)).1, (h.ob (h.sta q')).1]; exact mk.dj x k y j (h.sta q) (h.sta q') ne
  · have o := h.sta q
    rw [(h.ob o).2.1] at e ⊢
    cases k
    · exact absurd e (mk.hd x o).1
    · have t := fun q => mk.cr x o e (h.s.bmr q)
      exact ⟨fun q => t (h.cH (.inr (.inl q))), fun q => t (h.cH (.inl q))⟩
  · have z1 : K.ts d ≤ z := z1
    have z2 : z < K.ts d + K.n + K.xt := z2
    have q : bitAt (K.M1 d m0) (S.G.bm.base k) S.G.bm.pb z = true := q
    have cv := (h.gok (code := code) (base := base) (A := A)).cov z (.inr (.inl ⟨z1, z2⟩))
    have cv : S.G.bm.pb ≤ z ∧ z < S.G.bm.pe := cv
    have al := h.s.al; have ts := h.ts; have dj := h.s.dj; have cc := h.s.cov
    have pb := h.ok.bm.1.pb
    have e : bitAt (K.M1 d m0) (S.G.bm.base k) S.G.bm.pb z = bitAt m0.mem (S.G.bm.base k) S.G.bm.pb (z / 16 * 16) := by
      have g : Gcp.gr S.G.bm.pb (z / 16 * 16) = Gcp.gr S.G.bm.pb z := by unfold Gcp.gr; omega
      unfold bitAt
      rw [h.mH (.inr (in_at h.ok.bm.1.ok k cv.1 cv.2)), g]
    rw [e] at q
    have nr : ¬ S.G.bm.rg (z / 16 * 16) := (h.gok (code := code) (base := base) (A := A)).nr (z / 16 * 16) (.inr (.inl ⟨by show K.ts d ≤ _; omega, by show _ < K.ts d + K.n + K.xt; omega⟩))
    obtain ⟨j, o⟩ : ∃ j, Gcp.Mo S.G.bm m0.mem (z / 16 * 16) j := by
      cases k
      · exact (mk.obs.start _ (Nat.mul_mod_left _ _) (by omega) (by omega) nr).mp q
      · exact ⟨true, (mk.obs.cons _ (Nat.mul_mod_left _ _) (by omega) (by omega) nr).mp q⟩
    have o := h.ob o
    omega
  · exact .step p ⟨q.al, q.src, q.start, q.kind⟩ l ht ⟨r.tag, r.adr, r.lt, r.src, r.start, r.kind⟩
  · have b : p ≤ K.ts d + ((d.hi - d.lo) + (d.lb - d.la)) :=
      q.le (fun x k s => by obtain ⟨e, -, -, o⟩ := h.ob (h.sta s); rw [e]; exact o) fun x k y j s s' ne => by
        rw [(h.ob (h.sta s)).1, (h.ob (h.sta s')).1]; exact mk.dj x k y j (h.sta s) (h.sta s') ne
    have := h.s.room
    show p ≤ K.ts d + K.n + K.xt
    omega

theorem kfb (h : Now S K d i m0) {a : UInt64} (f : Free S K i a) {y : Nat} (q : Bw a y) : (Cl S K d m0 code base A).K y := by
  have e := byt (a := a) (b := y - a.toNat) f.l (by unfold Bw at q; omega)
  have := h.kf (code := code) (base := base) (A := A) f (y - a.toNat) (by unfold Bw at q; omega)
  rwa [e, show a.toNat + (y - a.toNat) = y by unfold Bw at q; omega] at this
theorem rgn_ (h : Now S K d i m0) : rgn (K.M1 d m0) = 0x10000040 := by unfold rgn; rw [ite_eq_left (h.v (by simp))]
theorem arw_ (h : Now S K d i m0) : arW (K.M1 d m0) = K.tb + 128 := by
  unfold arW; rw [h.v (a := 0x10000DA8) (w := K.pg) (by simp)]; unfold Fxd.tb; rw [UInt64.add_assoc]; rfl

/-- A byte of the words that are read before the roots are, and stay. -/
theorem ow (h : Now S K d i m0) {y : Nat} (q : Own (Cl S K d m0 code base A).G (K.M1 d m0) y) : ∃ n a, n ≠ 59 ∧ (K.wl S.gs (S.Y.fs i))[n]? = some a ∧ Bw a y := by
  unfold Own at q
  rw [h.rgn_, h.arw_] at q
  rcases q with ⟨w, hw, q⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · simp only [lowOwn, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨46, _, by decide, rfl, q⟩
    · exact ⟨60, _, by decide, rfl, q⟩
    · exact ⟨61, _, by decide, rfl, q⟩
    · exact ⟨51, _, by decide, rfl, q⟩
    · exact ⟨62, _, by decide, rfl, q⟩
    · exact ⟨6, _, by decide, rfl, q⟩
    · exact ⟨50, _, by decide, rfl, q.1, Nat.lt_of_lt_of_le q.2 (by decide)⟩
  · exact ⟨1, _, by decide, rfl, Bw.of (a := 0x10000048) (by decide) hb⟩
  · have f1 := h.wlF (n := 45) (a := K.tb + 128) rfl (by decide)
    have f2 := h.wlF (n := 10) (a := K.tb + 136) rfl (by decide)
    by_cases c : b < 8
    · exact ⟨45, _, by decide, rfl, Bw.of f1.l c⟩
    · have e : K.tb + 128 + b.toUInt64 = K.tb + 136 + (b - 8).toUInt64 := by
        rw [show (136 : UInt64) = 128 + 8 from rfl, ← UInt64.add_assoc, UInt64.add_assoc (K.tb + 128)]
        refine congrArg _ (UInt64.toNat_inj.mp ?_)
        rw [UInt64.toNat_add, toU32 (by omega), toU32 (by omega)]; show b = (8 + _) % _; omega
      rw [e]; exact ⟨10, _, by decide, rfl, Bw.of f2.l (by omega)⟩
  · exact ⟨48, _, by decide, rfl, Bw.of (h.wlF (n := 48) (a := S.gs + 16) rfl (by decide)).l hb⟩

theorem at_ (h : Now S K d i m0) : (Cl S K d m0 code base A).G.At (K.M1 d m0) where
  bm := h.at1
  gate := .inr (show Mvmproof.read64 (K.M1 d m0) (S.gs + 16) = 0 from h.v (by simp))
  gsw b hb := by
    have f := (h.wlF (n := 48) (a := S.gs + 16) rfl (by decide))
    have q := f.h _ (Bw.of f.l hb); exact ⟨fun p => q.1 (h.cH p), q.2.1⟩
  ts := by
    have e := h.farW (n := 1) (a := 0x10000048) rfl (by decide)
    rw [h.rgn_]
    refine e.trans ?_
    show _ = UInt64.ofNat (K.ts d)
    have n0 := h.s.dj; have n1 := h.s.big
    rcases h.ts with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h.c.sp with ⟨e3, -, e4⟩ | ⟨e3, -, e4⟩
    · rw [e2, ← e4, readZ_8]
    · exact absurd (e1.symm.trans e3) (by omega)
    · exact absurd (e1.symm.trans e3) (by omega)
    · rw [e2, ← e4, readZ_8]
  rgn b hb := by
    rw [h.rgn_]
    have f := (h.wlF (n := 1) (a := 0x10000048) rfl (by decide))
    have q := f.h _ (Bw.of f.l hb); exact ⟨fun p => q.1 (h.cH p), q.2.1⟩
  ar := by
    have e : K.eaX m0 19 = 0x10000FC8 := by simp only [Fxd.eaX]
    have q := h.rd (j := 19) (by decide)
    have e1 : K.eaX m0 21 = K.tb + 128 := by simp only [Fxd.eaX]
    have q1 := h.rd (j := 21) (by decide)
    have e2 : K.eaX m0 22 = K.tb + 136 := by simp only [Fxd.eaX]
    have q2 := h.rd (j := 22) (by decide)
    rw [e, show K.evX d m0 19 = 2 by simp only [Fxd.evX]] at q
    rw [e1, show K.evX d m0 21 = if d.la < d.lb then UInt64.ofNat d.la else Mvmproof.read64 m0.mem (K.tb + 128) by simp only [Fxd.evX]] at q1
    rw [e2, show K.evX d m0 22 = if d.la < d.lb then UInt64.ofNat d.lb else 0 by simp only [Fxd.evX]] at q2
    rw [q, h.arw_, show K.tb + 128 + 8 = K.tb + 136 by rw [UInt64.add_assoc]; rfl, ite_eq_right (by decide)]
    by_cases c : d.la < d.lb
    · rw [ite_eq_left c] at q1 q2; exact .inl ⟨q1, q2⟩
    · rw [ite_eq_right c] at q2; exact .inr ⟨by show d.la = d.lb; have := h.num; omega, q2⟩
  arw b hb := by
    obtain ⟨n, a, n0, e, q⟩ := h.ow (code := code) (base := base) (A := A) (.inr (.inr (.inl ⟨b, hb, rfl⟩)))
    have q := (h.wlF e n0).h _ q; exact ⟨fun p => q.1 (h.cH p), q.2.1⟩

/-- **What the collection starts from is as it should be.** -/
theorem cok (h : Now S K d i m0) : (Cl S K d m0 code base A).Ok where
  ok := h.gok
  wf := h.wf
  fit := by show 120 ≤ (m0.reg 4 - 104 - 64).toNat; have := h.sp; have := h.rsp; omega
  kp a q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1⟩
  own a q := by obtain ⟨n, w, n0, e, q⟩ := h.ow q; exact h.kfb (h.wlF e n0) q
  gs := h.gs
  rt c q := by
    have r := h.rsp; have hi := h.hi
    rcases h.dw q with q' | ⟨j, hj, h1, h2⟩
    · obtain ⟨a1, a2, a3⟩ := h.s.rw_ i c q'
      refine ⟨a1, a2, fun b hb => ?_⟩
      obtain ⟨b1, b2, b3⟩ := a3 (c + b) (by omega) (by omega)
      have b3 := b3 i
      exact ⟨fun p => b1 (h.cH p), b2, fun p => p.2.2.2.2.2 c q ⟨by omega, by omega⟩, fun p => by have := h.w0 p; omega, h.off (by omega)⟩
    · have t := h.s.top j
      refine ⟨h2, by omega, fun b hb => ?_⟩
      have l1 := h.lo1 j
      have st : S.lz j ≤ c + b ∧ c + b < S.Y.hi j := by rcases hj with ⟨rfl, hj⟩ | ⟨-, hj⟩ <;> omega
      obtain ⟨b1, b2, -⟩ := h.s.stk j (c + b) st.1 st.2
      have ot : j ≠ i → ¬ (S.lz i ≤ c + b ∧ c + b < S.Y.hi i) := fun ne p =>
        h.ast ne (by omega) ⟨by rcases hj with ⟨e, -⟩ | ⟨-, hj⟩; exact absurd e ne; omega, st.2⟩ p
      refine ⟨fun p => b1 (h.cH p), b2, fun p => p.2.2.2.2.2 c q ⟨by omega, by omega⟩, fun p => ?_, h.off ?_⟩
      · have := h.w0 p; rcases hj with ⟨rfl, hj⟩ | ⟨ne, hj⟩
        · omega
        · have := ot ne; omega
      · rcases hj with ⟨rfl, hj⟩ | ⟨ne, hj⟩
        · omega
        · have := ot ne; omega
  rp c q x k r := .root q ⟨r.tag, r.adr, r.lt, r.src, r.start, r.kind⟩
  xs a q := by
    have q := h.w0 q; have r := h.rsp; have := h.hi
    obtain ⟨b1, b2, -⟩ := h.s.stk i a (by omega) (by omega)
    exact ⟨fun p => b1 (h.cH p), b2, h.off (by omega)⟩

/-! ## The roots -/

theorem ko (h : Now S K d i m0) {a : UInt64} (o : Oth S K i a) : (Cl S K d m0 code base A).Kw a := h.kf (h.s.oth i a o).1
theorem kwl (h : Now S K d i m0) (n : Nat) {a : UInt64} (e : (K.wl S.gs (S.Y.fs i))[n]? = some a) (n0 : n ≠ 59) : (Cl S K d m0 code base A).Kw a := h.kf (h.wlF e n0)
theorem hfo (h : Now S K d i m0) (j : ι) : (Cl S K d m0 code base A).HfOk (S.Y.fs j) where
  d _ := h.ko (.low (by simp))
  c q := by rw [h.hbE] at q ⊢; exact h.ko (.bnd j q (.inl rfl))
  s q := by
    rw [h.hbE] at q ⊢
    exact h.ko (.bnd j (fun e => by unfold Rcx.hn at q; rw [ite_eq_left e] at q; omega) (.inr rfl))
theorem f15 (h : Now S K d i m0) : (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).bp + 18446744073709551592) = 1 := by
  have e : K.eaX m0 15 = m0.reg 4 - 104 + 18446744073709551592 := by simp only [Fxd.eaX]
  have q := h.rd (j := 15) (by decide)
  rw [e] at q
  rw [r_, bp_, q]; simp only [Fxd.evX]
theorem f14 (h : Now S K d i m0) : (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).bp + 18446744073709551600) = 2 := by
  have e : K.eaX m0 14 = m0.reg 4 - 104 + 18446744073709551600 := by simp only [Fxd.eaX]
  have q := h.rd (j := 14) (by decide)
  rw [e] at q
  rw [r_, bp_, q]; simp only [Fxd.evX]
theorem k13 (h : Now S K d i m0) : (Cl S K d m0 code base A).Kw ((Cl S K d m0 code base A).bp + 18446744073709551608) := by
  have e : K.eaX m0 13 = m0.reg 4 - 104 + 18446744073709551608 := by simp only [Fxd.eaX]
  have q := h.ks (code := code) (base := base) (A := A) (j := 13) (by decide) (by decide)
  rw [e] at q; rw [bp_]; exact q
theorem k14 (h : Now S K d i m0) : (Cl S K d m0 code base A).Kw ((Cl S K d m0 code base A).bp + 18446744073709551600) := by
  have e : K.eaX m0 14 = m0.reg 4 - 104 + 18446744073709551600 := by simp only [Fxd.eaX]
  have q := h.ks (code := code) (base := base) (A := A) (j := 14) (by decide) (by decide)
  rw [e] at q; rw [bp_]; exact q
theorem k15 (h : Now S K d i m0) : (Cl S K d m0 code base A).Kw ((Cl S K d m0 code base A).bp + 18446744073709551592) := by
  have e : K.eaX m0 15 = m0.reg 4 - 104 + 18446744073709551592 := by simp only [Fxd.eaX]
  have q := h.ks (code := code) (base := base) (A := A) (j := 15) (by decide) (by decide)
  rw [e] at q; rw [bp_]; exact q
theorem k16 (h : Now S K d i m0) : (Cl S K d m0 code base A).Kw ((Cl S K d m0 code base A).bp + 18446744073709551568) := by
  have e : K.eaX m0 16 = m0.reg 4 - 104 + 18446744073709551568 := by simp only [Fxd.eaX]
  have q := h.ks (code := code) (base := base) (A := A) (j := 16) (by decide) (by decide)
  rw [e] at q; rw [bp_]; exact q
theorem aok (h : Now S K d i m0) : (Cl S K d m0 code base A).AOk (Cl S K d m0 code base A).bp where
  f1 _ := h.k15
  f2 _ := h.k16
  on _ := by rw [h.f15]; decide
  se _ := by rw [h.se]; exact h.ko (.low (by simp))
  rs := by
    show Rcx.Kw _ (rgn (K.M1 d m0) + 40) ∧ Rcx.Kw _ (rgn (K.M1 d m0) + 24)
    rw [h.rgn_]; exact ⟨h.ko (a := 0x10000068) (.low (by simp)), h.kwl 58 (a := 0x10000058) rfl (by decide)⟩
  s0 := by
    have e : (Cl S K d m0 code base A).r (rgn (Cl S K d m0 code base A).M0 + 40) = 0 := by
      rw [show (Cl S K d m0 code base A).M0 = K.M1 d m0 from rfl, h.rgn_, r_]; exact h.v (a := 0x10000068) (by simp)
    rw [ite_eq_left e]
  w := by rw [show (Cl S K d m0 code base A).z.1 = m0.fs from rfl, h.fs]; exact h.ko (.low (by simp))
  mv := by rw [h.win]; exact h.ko (.low (by simp))
  hf _ := by rw [h.win]; exact h.hfo i
theorem tbv (h : Now S K d i m0) {a w : UInt64} (hm : (K.tb + a, w) ∈ [((0x10000DA8 : UInt64), K.pg), (S.gs + 16, 0), (0x10000EF0, 0), (0x10000F08, 0), (K.tb + 248, K.sn), (K.tb + 88, K.cb), (K.cb + 48128, UInt64.ofNat K.la), (0x10000050, UInt64.ofNat K.n), (K.pg + 0x130c8, 0), (K.tb + 96, K.nc),
    (0x10000CC8, 0), (0x100050D0, S.ct), (0x10000D60, K.d60), (0x10000068, 0)]) : (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).tb + a) = w := by rw [h.tb, r_]; exact h.v hm
theorem sN_ (h : Now S K d i m0) : (Cl S K d m0 code base A).sN.toNat = K.ns := by
  unfold Rcx.sN Fxd.ns; rw [h.tbv (w := K.sn) (by simp)]
theorem sl_ (h : Now S K d i m0) (k : Nat) : (Cl S K d m0 code base A).sl k = K.slot k := by unfold Rcx.sl Fxd.slot; rw [h.tb]
theorem slv (h : Now S K d i m0) {k : Nat} (k0 : 0 < k) (hk : k < K.ns) : (Cl S K d m0 code base A).r (K.slot k + 104) = 0 := by
  rw [r_, h.farO (.slot k0 hk)]; exact h.cst (h.s.vsl k k0 hk)
theorem sc_ (h : Now S K d i m0) (k : Nat) : (Cl S K d m0 code base A).sc k = K.slice k := by unfold Rcx.sc Fxd.slice; rw [h.tbv (a := 88) (w := K.cb) (by simp)]
theorem f22 (h : Now S K d i m0) : (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).tb + 136) = if d.la < d.lb then UInt64.ofNat d.lb else 0 := by
  have e : K.eaX m0 22 = K.tb + 136 := by simp only [Fxd.eaX]
  have q := h.rd (j := 22) (by decide)
  rw [e] at q
  rw [h.tb, r_, q]; simp only [Fxd.evX]
/-- Where the arena's objects end. -/
theorem lbv (h : Now S K d i m0) : (Cl S K d m0 code base A).r (K.cb + 48136) = UInt64.ofNat d.lb := by
  have e := h.c.en; rw [readZ_8] at e
  rw [r_]; exact (h.farW (n := 11) (a := K.cb + 48136) rfl (by decide)).trans e
theorem lav (h : Now S K d i m0) : (Cl S K d m0 code base A).r (K.cb + 48128) = UInt64.ofNat d.la := by
  rw [r_, h.num.2.1]; exact h.v (by simp)
/-- The arena is emptied, or nothing is in it. -/
theorem arn (h : Now S K d i m0) : (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).tb + 136) ≠ 0 ∨ (Cl S K d m0 code base A).Kw ((Cl S K d m0 code base A).r ((Cl S K d m0 code base A).tb + 88) + 48128) ∧
    (Cl S K d m0 code base A).Kw ((Cl S K d m0 code base A).r ((Cl S K d m0 code base A).tb + 88) + 48136) ∧
    (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).r ((Cl S K d m0 code base A).tb + 88) + 48136) ≤ (Cl S K d m0 code base A).r ((Cl S K d m0 code base A).r ((Cl S K d m0 code base A).tb + 88) + 48128) := by
  have n := h.num
  rw [h.f22, h.tbv (a := 88) (w := K.cb) (by simp)]
  by_cases c : d.la < d.lb
  · rw [ite_eq_left c]; exact .inl fun e => by have := congrArg UInt64.toNat e; rw [on (by omega)] at this; have : d.lb = 0 := this; omega
  · refine .inr ⟨h.kwl 55 rfl (by decide), h.kwl 11 rfl (by decide), ?_⟩
    rw [h.lbv, h.lav, show d.lb = d.la by omega]; exact UInt64.le_refl _
theorem bok (h : Now S K d i m0) : (Cl S K d m0 code base A).BOk where
  tb := h.k13
  me := h.k14
  w b hb := by
    have r := h.rsp
    have := h.fr (o := 18446744073709551584) (n := 32) rfl (by omega)
    exact Bw.of (a := m0.reg 4 - 104 + 18446744073709551584) (by omega) hb
  w64 := by
    have r := h.rsp
    have := h.fr (o := 18446744073709551584) (n := 32) rfl (by omega)
    show (m0.reg 4 - 104 + 18446744073709551584).toNat + 8 < _; omega
  n := by rw [h.tb]; exact h.kwl 52 rfl (by decide)
  n56 := by rw [h.sN_]; have := h.s.n0.2.2.1; unfold Fxd.ns; split <;> first | decide | exact this
  sl k hk := by
    rw [h.sN_] at hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · exact .inl (by rw [h.f14]; decide)
    · rw [h.sl_]; exact .inr ⟨.inl (h.ko (.slot k0 hk)), .inl (h.slv k0 hk)⟩
  c := by rw [h.tb]; exact h.ko (.low (by simp))
  c56 := by rw [h.tbv (w := K.nc) (by simp)]; exact h.s.n0.2.2.2
  cb := by rw [h.tb]; exact h.kwl 54 rfl (by decide)
  sc k hk := by
    rw [h.tbv (w := K.nc) (by simp)] at hk
    rw [h.sc_]
    exact ⟨h.ko (.slice hk), h.kf (h.s.sl2 i k hk).1, h.kf (h.s.sl2 i k hk).2, .inl (by rw [r_, h.farO (.slice hk)]; exact h.cst (h.s.vsc k hk))⟩
  ar := by rw [h.tb]; exact h.kwl 10 rfl (by decide)
  on := h.arn.imp id fun q => ⟨q.1, q.2.1, .inl q.2.2⟩
theorem ent_ (h : Now S K d i m0) {k : Nat} (hk : k < 64) (o : UInt64) (ho : o ∈ [(0 : UInt64), 8, 16, 24, 32]) : (Cl S K d m0 code base A).Kw (S.ct + UInt64.ofNat (48 * k) + o) := h.ko (.ent hk ho)
theorem dok (h : Now S K d i m0) : (Cl S K d m0 code base A).DOk where
  t := h.ko (.low (by simp))
  t64 := by
    rw [h.ct]; have := h.ok.ctl
    unfold Sys.ct; rw [nt_shr1, nt_add (by show _ + 10240 < _; omega)]; show (_ + 10240) / 2 + _ < _; omega
  e _ k hk := by
    rw [h.ct]
    have k0 := h.ent_ (code := code) (base := base) (A := A) hk 0 (by simp)
    rw [UInt64.add_zero] at k0
    refine ⟨k0, fun _ => ⟨h.ent_ hk 8 (by simp), h.ent_ hk 16 (by simp), h.ent_ hk 32 (by simp), h.ent_ hk 24 (by simp)⟩, fun q p => ?_, fun q => ?_, fun q p => ?_, fun q => ?_⟩ <;> obtain ⟨j, w⟩ := h.wt hk q
    · exact absurd w.rg p
    · rw [w.wn]; exact h.ko (.dep w.ne)
    · rw [w.wn, b2 w.dp] at p; omega
    · rw [w.wn]; exact h.hfo j
/-- **All that the scan of the roots and the copying ask.** -/
theorem all (h : Now S K d i m0) : (Cl S K d m0 code base A).All (Cl S K d m0 code base A).bp :=
  ⟨h.cok, h.at_, h.aok, fun _ => h.bok, fun _ => h.dok, h.ko (.low (by simp)), h.v (by simp), fun c => (Rcx.noStop (C := Cl S K d m0 code base A) (fun k hk => by
    rw [h.sN_] at hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · exact .inl (by rw [h.f14]; decide)
    · rw [h.sl_]; exact .inr (.inl (h.slv k0 hk))) (fun k hk => .inl (by
    rw [h.tbv (w := K.nc) (by simp)] at hk
    rw [h.sc_, r_, h.farO (.slice hk)]; exact h.cst (h.s.vsc k hk))) (h.arn.imp id fun q => q.2.2) c).trans ⟨Or.imp_right fun q => ⟨Hosted.no, q⟩, Or.imp_right And.right⟩, fun _ h => h⟩
end Now
end
end Mvmproof.Co
