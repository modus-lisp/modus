import Mvmproof.Proofs.SiteAll

/-!
# The collection meets what is asked of it

`Now.held`: `Held`, made from `Site` and the invariant.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Gcp

section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {K : Fxd ι} {i : ι} {d : Dm} {m0 : X} {code : List UInt8} {base A : Nat}

namespace Now
theorem byt {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) {b : Nat} (hb : b < 8) : (a + b.toUInt64).toNat = a.toNat + b := by
  have := an (a := a.toNat) (i := b) (by omega); rwa [UInt64.ofNat_toNat] at this
theorem w0 (h : Now S K d i m0) {y : Nat} (q : Bw (m0.reg 4 - 104 + 18446744073709551584) y) : (m0.reg 4).toNat - 136 ≤ y ∧ y < (m0.reg 4).toNat - 128 := by
  have r := h.rsp
  have := h.fr (o := 18446744073709551584) (n := 32) rfl (by omega)
  unfold Bw at q; omega
theorem off (h : Now S K d i m0) {y : Nat} (q : y + 288 < (m0.reg 4).toNat ∨ (m0.reg 4).toNat - 168 ≤ y) : Mvmproof.Off (m0.reg 4 - 104 - 64) 15 y := by
  have := h.sp; have r := h.rsp
  unfold Mvmproof.Off; omega

/-- A byte that stays. -/
theorem kb (h : Now S K d i m0) {y : Nat} (l : y < 2 ^ 64) (h1 : ¬ K.Hz y) (h2 : ¬ S.G.bm.In y) (h3 : y < S.lz i ∨ S.Y.hi i ≤ y ∨ ((m0.reg 4).toNat - 168 ≤ y ∧ y < (m0.reg 4).toNat - 104 ∧ ¬ ((m0.reg 4).toNat - 136 ≤ y ∧ y < (m0.reg 4).toNat - 128)))
    (h4 : ∀ c, Dw S K i m0 c → ¬ (c ≤ y ∧ y < c + 8)) : (Cl S K d m0 code base A).K y := by
  have r := h.rsp; have := h.hi
  exact ⟨l, fun q => h1 (h.cH q), h2, fun q => by have := h.w0 q; omega, h.off (by omega), fun c hc => h4 c (h.dw hc)⟩
theorem kf (h : Now S K d i m0) {a : UInt64} (f : Free S K i a) : (Cl S K d m0 code base A).Kw a := fun b hb => by
  have e := byt f.l hb
  have l := f.l
  obtain ⟨h1, h2, h3⟩ := f.h (a + b.toUInt64).toNat (by unfold Bw; omega)
  have s := f.side h
  refine h.kb (by omega) h1 h2 (by omega) fun c hc q => ?_
  rcases hc with hc | ⟨j, hj, h4, -⟩
  · have := f.r c hc; omega
  · have t := h.s.top j; have r := h.rsp; have := h.lo1 j
    refine h3 j ⟨?_, by omega⟩
    rcases hj with ⟨rfl, hj⟩ | ⟨-, hj⟩ <;> omega
theorem ks (h : Now S K d i m0) {j : Nat} (h1 : 13 ≤ j) (h2 : j < 17) : (Cl S K d m0 code base A).Kw (K.eaX m0 j) := fun b hb => by
  have r := h.rsp; have hh := h.hi
  have e := h.eaL h2
  have n : no j = 112 ∨ no j = 120 ∨ no j = 128 ∨ no j = 152 := by
    rcases (by omega : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16) with rfl | rfl | rfl | rfl <;> decide
  have e' := byt (a := K.eaX m0 j) (by omega) hb
  obtain ⟨q1, q2, -⟩ := h.s.stk i (K.eaX m0 j + b.toUInt64).toNat (by omega) (by omega)
  refine h.kb (by omega) q1 q2 (by omega) fun c hc q => ?_
  rcases hc with hc | ⟨k, hj, h4, h5⟩
  · exact ((h.s.rw_ i c hc).2.2 _ q.1 q.2).2.2 i ⟨by omega, by omega⟩
  · rcases hj with ⟨rfl, hj⟩ | ⟨ne, hj⟩
    · omega
    · have t := h.s.top k
      exact h.ast ne (y := (K.eaX m0 j + b.toUInt64).toNat) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
theorem ke (h : Now S K d i m0) {j : Nat} (h1 : 13 ≤ j) (h2 : j < 40) : (Cl S K d m0 code base A).Kw (K.eaX m0 j) := by
  by_cases c : j < 17
  · exact h.ks h1 c
  · exact h.kf (h.eaF (by omega) h2)

/-! ## The heap -/

theorem gok (h : Now S K d i m0) : (Cl S K d m0 code base A).G.Ok where
  bm := h.ok.bm.1.ok
  cov y q := by
    have q := h.cH q; have := h.s.cov; unfold Fxd.Hz at q
    show S.G.bm.pb ≤ y ∧ y < S.G.bm.pe; omega
  heap y q := h.s.hz y (h.cH q)
  nr y q := h.s.nr y (h.cH q)
  low := h.ok.bm.1.low
  ft := by show d.hi ≤ K.ts d ∨ K.ts d + K.n + K.xt ≤ d.lo; have := h.num; have := h.ts; have := h.s.dj; omega
  fl := by show d.hi ≤ d.la ∨ d.lb ≤ d.lo; have := h.num; have := h.ts; have := h.s.dj; omega
  tl := by show K.ts d + K.n + K.xt ≤ d.la ∨ d.lb ≤ K.ts d; have := h.num; have := h.ts; have := h.s.dj; omega
  al := by
    show 16 ∣ d.lo ∧ 16 ∣ d.hi ∧ 16 ∣ K.ts d ∧ 16 ∣ K.ts d + K.n + K.xt ∧ 16 ∣ d.la ∧ 16 ∣ d.lb ∧ 16 ∣ S.G.bm.pb
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := h.num; have := h.ts; have := h.s.al; have := h.s.cov; have := h.ok.bm.1.pb
    rw [a2] at a3 a5
    omega
  ne := by show d.lo ≤ d.hi ∧ K.ts d ≤ K.ts d + K.n + K.xt ∧ d.la ≤ d.lb; have := h.num; omega
  lim := by show d.lo < 2 ^ 64 ∧ d.hi < 2 ^ 64 ∧ d.la < 2 ^ 64 ∧ d.lb < 2 ^ 64; have := h.num; omega
  gsl := h.s.gsl

/-- Memory at the call and when the first root is looked at: the same but for the frame and the entry's words. -/
theorem same (h : Now S K d i m0) {y : Nat} (h1 : y < S.lz i ∨ S.Y.hi i ≤ y) (h2 : ∀ n a, n < 46 → (K.wl S.gs (S.Y.fs i))[n]? = some a → ¬ Bw a y) : K.M1 d m0 y = m0.mem y := by
  refine h.kept fun j hj q => ?_
  have r := h.rsp; have := h.hi
  by_cases c : j < 17
  · have := h.eaL c; have : 8 ≤ no j ∧ no j ≤ 152 := by unfold no; split <;> (try split) <;> omega
    unfold Bw at q; omega
  · exact h2 _ _ ((by decide : ∀ k, k < 7 → ix (k + 17) < 46) (j - 17) (by omega)) (by rw [show j - 17 + 17 = j by omega]; exact h.eaH (by omega) (by omega)) q
theorem nwl (h : Now S K d i m0) {y : Nat} (q : K.Hz y ∨ S.G.bm.In y) : ∀ n a, n < 46 → (K.wl S.gs (S.Y.fs i))[n]? = some a → ¬ Bw a y := fun n a hn e b => by
  have f := (h.wlF e (by omega)).h y b
  exact q.elim f.1 f.2.1
theorem nst (h : Now S K d i m0) {y : Nat} (q : K.Hz y ∨ S.G.bm.In y) (j : ι) : y < S.lz j ∨ S.Y.hi j ≤ y := by
  have := h.s.stk j y
  by_cases c : S.lz j ≤ y ∧ y < S.Y.hi j
  · exact (q.elim (this c.1 c.2).1 (this c.1 c.2).2.1).elim
  · omega
theorem mH (h : Now S K d i m0) {y : Nat} (q : K.Hz y ∨ S.G.bm.In y) : K.M1 d m0 y = m0.mem y := h.same (h.nst q i) (h.nwl q)
theorem rdH (h : Now S K d i m0) {x : Nat} (q : ∀ y, x ≤ y → y < x + 8 → K.Hz y) (l : x + 8 ≤ 2 ^ 64) : Mvmproof.read64 (K.M1 d m0) (UInt64.ofNat x) = Mvmproof.read64 m0.mem (UInt64.ofNat x) :=
  rd_agree l fun b h1 h2 => h.mH (.inl (q b h1 h2))
theorem at1 (h : Now S K d i m0) : S.G.bm.At (K.M1 d m0) := by
  obtain ⟨b, st⟩ := h.s.bm
  have e : ∀ a ∈ cfgWords, Mvmproof.read64 m0.mem a = Mvmproof.read64 K.M a := fun a ha => h.cst ⟨st a ha, rfl⟩
  have b := b.keep e
  exact ⟨(h.farW (n := 60) (a := pageBaseA) rfl (by decide)).trans b.pb, (h.farW (n := 61) (a := bitmapA) rfl (by decide)).trans b.b,
    (congr (congrArg HAdd.hAdd (h.farW (n := 61) (a := bitmapA) rfl (by decide))) (h.farW (n := 62) (a := kindDeltaA) rfl (by decide))).trans b.c⟩
/-- The marks. -/
theorem mo (h : Now S K d i m0) {x : Nat} {k : Bool} : Gcp.Mo S.G.bm (K.M1 d m0) x k ↔ Gcp.Mo S.G.bm m0.mem x k :=
  ⟨fun q => q.same h.ok.bm.1.ok fun y hy => (h.mH (.inr hy)).symm, fun q => q.same h.ok.bm.1.ok fun y hy => h.mH (.inr hy)⟩
theorem ob (h : Now S K d i m0) {x : Nat} {k : Bool} (q : Gcp.Mo S.G.bm m0.mem x k) : szs (K.M1 d m0) x k = szs m0.mem x k ∧ Mvmproof.read64 (K.M1 d m0) (UInt64.ofNat x) = Mvmproof.read64 m0.mem (UInt64.ofNat x) ∧
    0 < szs m0.mem x k ∧ ((d.lo ≤ x ∧ x + szs m0.mem x k ≤ d.hi) ∨ (d.la ≤ x ∧ x + szs m0.mem x k ≤ d.lb)) := by
  obtain ⟨a, b, mk⟩ := h.marks
  obtain ⟨o1, o2⟩ := mk.obj x k q
  have := szs16 m0.mem x k
  have n := h.num
  have e := h.rdH (x := x) (fun y h1 h2 => h.cH (o2.elim (fun q => .inl ⟨by show d.lo ≤ y; omega, by show y < d.hi; omega⟩) fun q => .inr (.inr ⟨by show d.la ≤ y; omega, by show y < d.lb; omega⟩))) (by omega)
  exact ⟨by unfold szs; rw [e], e, o1, o2⟩
theorem sta (h : Now S K d i m0) {x : Nat} {k : Bool} (q : Sta (Cl S K d m0 code base A).G (K.M1 d m0) x k) : Gcp.Mo S.G.bm m0.mem x k :=
  h.mo.mp ⟨⟨q.al, ((h.gok (code := code) (base := base) (A := A)).cov x q.src.h).1, ((h.gok (code := code) (base := base) (A := A)).cov x q.src.h).2, (h.gok (code := code) (base := base) (A := A)).nr x q.src.h⟩, q.start, q.kind⟩
end Now
end
end Mvmproof.Co
