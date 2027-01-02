import Mvmproof.Proofs.SiteMeet

/-!
# What the collector's proof asks for, met: the entry, the end

`Now.held`: `Held`, made from `Site` and the invariant.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Gcp

section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {K : Fxd ι} {i : ι} {d : Dm} {m0 : X} {code : List UInt8} {base A : Nat}

namespace Now
/-- The words that are written at the end are the first of `wl`. -/
theorem wdx {C : Rcx} {gs f : UInt64} (t : C.tb = K.tb) (c : C.cb = K.cb) (z : C.z.1 = f) : ∀ n, n < 44 → (K.wl gs f)[n]? = some (C.wd n)
  | 2, _ => by rw [Rcx.wd2 Hosted.no]; rfl
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => by simp only [Rcx.wd]; rfl
  | 8, _ | 9, _ => by simp only [Rcx.wd]; rw [z]; rfl
  | 10, _ => by simp only [Rcx.wd]; rw [t]; rfl
  | 11, _ => by simp only [Rcx.wd]; rw [c]; rfl
  | n + 12, h => by
    simp only [Rcx.wd]; rw [c]; unfold Fxd.wl
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    show ((List.range 32).map K.sl)[n + 12 - 12]? = _
    rw [Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range (by omega)]; rfl
theorem wd (h : Now S K d i m0) {n : Nat} (hn : n < 44) : (K.wl S.gs (S.Y.fs i))[n]? = some ((Cl S K d m0 code base A).wd n) := wdx h.tb h.cb h.fs n hn
theorem e13 : K.eaX m0 13 = m0.reg 4 - 104 + 18446744073709551608 := by simp only [Fxd.eaX]
theorem e15 : K.eaX m0 15 = m0.reg 4 - 104 + 18446744073709551592 := by simp only [Fxd.eaX]
/-- Those that are only read then. -/
theorem rdx (h : Now S K d i m0) {a : UInt64} (q : a ∈ 0x10000FF8 :: ((Cl S K d m0 code base A).G.gs + 16) :: (Cl S K d m0 code base A).rds) :
    (∃ n, 44 ≤ n ∧ n ≠ 59 ∧ (K.wl S.gs (S.Y.fs i))[n]? = some a) ∨ ∃ j, 13 ≤ j ∧ j < 17 ∧ a = K.eaX m0 j := by
  unfold Rcx.rds at q
  rw [Hosted.no, h.tb, bp_, r_, h.v (a := 0x10000DA8) (w := K.pg) (by simp), show (Cl S K d m0 code base A).G.gs = S.gs from rfl] at q
  simp only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at q
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨50, by decide, by decide, rfl⟩
  · exact .inl ⟨48, by decide, by decide, rfl⟩
  · exact .inl ⟨51, by decide, by decide, rfl⟩
  · exact .inl ⟨57, by decide, by decide, rfl⟩
  · exact .inl ⟨60, by decide, by decide, rfl⟩
  · exact .inl ⟨61, by decide, by decide, rfl⟩
  · exact .inl ⟨62, by decide, by decide, rfl⟩
  · exact .inl ⟨63, by decide, by decide, rfl⟩
  · exact .inr ⟨15, by decide, by decide, e15.symm⟩
  · exact .inr ⟨13, by decide, by decide, e13.symm⟩
  · exact .inl ⟨45, by decide, by decide, rfl⟩
  · exact .inl ⟨54, by decide, by decide, rfl⟩
  · exact .inl ⟨46, by decide, by decide, rfl⟩
  · exact .inl ⟨64, by decide, by decide, rfl⟩
theorem d88r (h : Now S K d i m0) : (Cl S K d m0 code base A).r 0x10000D88 = 0 := by
  have e : K.eaX m0 40 = 0x10000D88 := by simp only [Fxd.eaX]
  have q := h.far (h.ea8 (j := 40) (by decide)) fun j hj => h.eaA (by decide) (by omega) (by omega)
  have z := h.c.d88; rw [readZ_8] at z
  rw [e] at q; rw [r_, q]; exact z
theorem d88D (h : Now S K d i m0) : (Cl S K d m0 code base A).D 0x10000D88 := .inl (.inr (.inl ⟨(193, 0x10000D88), by decide, rfl⟩))
theorem frD (h : Now S K d i m0) {k : Nat} (hk : k < 13) : (Cl S K d m0 code base A).D ((Cl S K d m0 code base A).bp.toNat + 8 * k) := by
  refine .inl (.inl (?_ : Gcp.Rng (Cl S K d m0 code base A).bp (Cl S K d m0 code base A).sE _))
  rw [sE_h, h.se, h.tpv, bp_]
  refine ⟨k, rfl, ?_⟩
  have := h.rsp; have := h.bp; unfold Sys.tpn at *; omega

theorem fin (h : Now S K d i m0) : (Cl S K d m0 code base A).Fin where
  k a q := by
    rcases h.rdx (.tail _ (.tail _ q)) with ⟨n, -, n0, e⟩ | ⟨j, j1, j2, rfl⟩
    · exact ⟨h.kwl n e n0, (h.wlF e n0).l⟩
    · exact ⟨h.ks j1 j2, h.ea8 (by omega)⟩
  kw n hn := by
    rw [nW_h Hosted.no] at hn
    exact ⟨h.kwl n (h.wd hn) (by omega), (h.wlF (h.wd hn) (by omega)).l⟩
  ap n hn a q := by
    rw [nW_h Hosted.no] at hn
    rcases h.rdx q with ⟨k, k1, -, e⟩ | ⟨j, j1, j2, rfl⟩
    · exact pw_ix (h.s.pw i) (h.wd hn) e (by omega)
    · exact h.apS ((h.wlF (h.wd hn) (by omega)).side h) j2
  dj n hn k hk := by
    rw [nW_h Hosted.no] at hn
    exact pw_ix (h.s.pw i) (h.wd hn) (h.wd (by omega)) (by omega)
  reg := h.v (by simp)
  d88 := ⟨h.d88D, h.d88r⟩
  n := by
    have e : (Cl S K d m0 code base A).r 0x10000050 = UInt64.ofNat K.n := h.v (by simp)
    rw [e]; show _ = UInt64.ofNat (d.hi - d.lo); rw [h.num.1, Nat.add_sub_cancel_left]
  te := by show K.ts d + (d.hi - d.lo) ≤ K.ts d + K.n + K.xt; have := h.num; omega
  tm := by show K.ts d + K.n + K.xt < 2 ^ 61; have := h.ts; have := h.s.big; omega
  al := by
    show 128 ∣ d.lo - S.G.bm.pb ∧ 128 ∣ d.hi - d.lo ∧ 128 ∣ d.la - S.G.bm.pb ∧ 128 ∣ d.lb - d.la
    obtain ⟨n1, n2, -, -, n5, -⟩ := h.num
    refine ⟨?_, by rw [n1, Nat.add_sub_cancel_left]; exact h.s.al.2.2.1, by rw [n2]; exact h.s.al.2.2.2.1, n5⟩
    rcases h.ts with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact h.s.al.1
    · exact h.s.al.2.1
  cv := by show S.G.bm.pb ≤ d.lo ∧ d.hi ≤ S.G.bm.pe ∧ S.G.bm.pb ≤ d.la ∧ d.lb ≤ S.G.bm.pe; have := h.num; have := h.ts; have := h.s.cov; omega
  c88 := by
    obtain ⟨v, c, c1, c2⟩ := h.s.c88
    have e : (Cl S K d m0 code base A).r 0x10000C88 = v := (h.farW (n := 63) (a := 0x10000C88) rfl (by decide)).trans (h.cst c)
    rw [e]; show _ ≠ UInt64.ofNat d.lo
    rcases h.ts with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
  arm _ := by rw [h.f15]; decide
  tb _ := by rw [h.tb, r_, h.v (a := 0x10000DA8) (w := K.pg) (by simp)]; rfl
  fc _ := by
    have e : K.eaX m0 19 = 0x10000FC8 := by simp only [Fxd.eaX]
    have q := h.rd (j := 19) (by decide)
    rw [e, show K.evX d m0 19 = 2 by simp only [Fxd.evX]] at q
    rw [r_, q]; decide
  lb _ := by
    have n := h.num
    have w10 : (Cl S K d m0 code base A).wd 10 = (Cl S K d m0 code base A).tb + 136 := by simp only [Rcx.wd]
    rw [w10, h.f22]
    by_cases c : d.la < d.lb
    · rw [ite_eq_left c]; exact .inl fun e => by have := congrArg UInt64.toNat e; rw [on (by omega)] at this; have : d.lb = 0 := this; omega
    · have w11 : (Cl S K d m0 code base A).wd 11 = (Cl S K d m0 code base A).cb + 48136 := by simp only [Rcx.wd]
      have q : d.lb = d.la := by omega
      refine .inr ⟨q.symm, by rw [w11, h.cb, h.lbv, q]; rfl, fun k k1 k2 => ?_⟩
      rw [nW_h Hosted.no] at k2
      have z := h.c.sl (q.trans n.2.1) (k - 12) (by omega)
      have e : (Cl S K d m0 code base A).wd k = K.sl (k - 12) := by
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 12 := ⟨k - 12, by omega⟩
        rw [Nat.add_sub_cancel]; simp only [Rcx.wd]; rw [h.cb]; rfl
      rw [readZ_8, ← e] at z
      rw [r_, h.farW (h.wd k2) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]; exact z
  thr _ := by rw [r_, r_, h.v (a := 0x10000DA8) (w := K.pg) (by simp)]; exact h.v (by simp)
  fr k hk := h.frD hk
  big := by show 0 < d.hi - d.lo; have := h.s.big; have := h.num; omega

/-! ## The entry -/

theorem ev_ {C : Rcx} {j : Nat} (hj : j < 24) (h12 : C.tb = K.tb) (me : C.me = 0) (la : C.r (C.cb + 48128) = UInt64.ofNat d.la) (lb : C.r (C.cb + 48136) = UInt64.ofNat d.lb) (l : d.la < 2 ^ 64 ∧ d.lb < 2 ^ 64) (lo : C.G.lo = d.lo) :
    C.ev m0 j = K.evX d m0 j := by
  have c : (UInt64.ofNat d.la < UInt64.ofNat d.lb) = (d.la < d.lb) := by rw [UInt64.lt_iff_toNat_lt, on l.1, on l.2]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => simp only [Rcx.ev, Fxd.evX]
  | 12, _ => simp only [Rcx.ev, Fxd.evX]
  | 13, _ => simp only [Rcx.ev, Fxd.evX]; exact h12
  | 14, _ => simp only [Rcx.ev, Fxd.evX]; rw [me]; rfl
  | 15, _ | 17, _ | 18, _ | 20, _ => simp only [Rcx.ev, Fxd.evX]
  | 16, _ => simp only [Rcx.ev, Fxd.evX]; rw [me, h12, show (0 : UInt64) <<< 6 = 0 from rfl, UInt64.zero_add]
  | 19, _ => simp only [Rcx.ev, Fxd.evX]; rw [me]; rfl
  | 21, _ => simp only [Rcx.ev, Fxd.evX]; rw [la, lb, h12]; simp only [c]
  | 22, _ => simp only [Rcx.ev, Fxd.evX]; rw [la, lb]; simp only [c]
  | 23, _ => simp only [Rcx.ev, Fxd.evX]; rw [lo]
  | j + 24, h => exact absurd h (by omega)

/-- **The entry goes the way that is proved.** -/
theorem ent (h : Now S K d i m0) (rip : m0.rip + 5 < 2 ^ 64) : Ent (Cl S K d m0 code base A) m0 where
  loc := by
    refine ⟨fun j hj => ?_, fun j hj k hk => ?_⟩
    · rw [h.ea hj]
      refine ⟨h.ea8 hj, ?_⟩
      show _ ∨ (m0.reg 4 - 104 - 64).toNat ≤ _
      show _ ≤ (m0.reg 4 - 104 - 64).toNat ∨ _
      have r := h.rsp; have := h.sp; have := h.hi
      by_cases c : j < 17
      · have := h.eaL c; have : 8 ≤ no j ∧ no j ≤ 152 := by unfold no; split <;> (try split) <;> omega
        omega
      · have := (h.eaS (by omega) hj).2; omega
    · rw [h.ea hj, h.ea (by omega)]; exact h.eaA hj (by omega) (by omega)
  em := by
    refine ⟨fun a _ q => h.kept fun j hj => by rw [← h.ea (code := code) (base := base) (A := A) (by omega)]; exact q j hj, fun j hj => ?_⟩
    rw [h.ea (by omega), ev_ hj h.tb h.me (by rw [h.cb]; exact h.lav) (by rw [h.cb]; exact h.lbv) (by have := h.num; omega) rfl]
    exact h.rd hj
  sp := UInt64.sub_add_cancel _ _
  rsp := (UInt64.sub_add_cancel _ _).symm
  sg := rfl
  rip := rip
  r14 := .inl h.r14
  da := by rw [r_, h.v (a := 0x10000DA8) (w := K.pg) (by simp)]; exact h.s.n0.1
  arm := by
    obtain ⟨v, v0, c⟩ := h.s.arm
    rw [h.tb, r_, h.farW (n := 47) (a := K.tb + 80) rfl (by decide), h.cst c]; exact v0
  fl := by have := h.c.fl; rwa [readZ_8] at this
  cnt := by have := h.c.cnt; rwa [readZ_8] at this
  sn := h.v (by simp)
  sl k hk := by
    rw [h.sN_] at hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · exact .inl (by rw [h.me]; decide)
    · have o := h.s.oth i _ (.slot k0 hk)
      have r := h.rsp; have hi := h.hi
      have s := o.1.side h
      rw [h.sl_]
      refine .inr ⟨by rw [h.slv k0 hk]; decide, o.1.l, fun y q => h.off (by unfold Bw at q; omega), fun j hj => ?_⟩
      rw [h.ea (by omega)]
      by_cases c : j < 17
      · exact (h.apS s c).symm
      · exact (o.2 _ (List.mem_of_getElem? (h.eaH (by omega) (by omega)))).symm
  dc := by
    refine Eq.trans ?_ h.s.dc.2
    have f := h.wlF (n := 53) (a := 0x10000DC0) rfl (by decide)
    have r := h.rsp; have hi := h.hi; have s := f.side h
    refine readZ_congr fun b hb => (h.kept fun j hj q => ?_).trans (h.c.st _ (h.s.dc.1 b (by omega)))
    have bb := Bw.of (a := 0x10000DC0) f.l (i := b) (by omega)
    by_cases c : j < 17
    · exact (h.apS s c).not bb q
    · refine (pw_ix (h.s.pw i) (i := 53) (a := 0x10000DC0) rfl (h.eaH (by omega) (by omega)) ?_).not bb q
      exact fun e => absurd ((by decide : ∀ k, k < 7 → ix (k + 17) ≠ 53) (j - 17) (by omega)) (by rw [show j - 17 + 17 = j by omega]; exact fun q => q e.symm)
  cb := by rw [h.cb]; exact h.s.n0.2.1
  ar := by
    have n := h.num
    rw [h.cb, h.lav, h.lbv]
    refine ⟨fun e => ?_, by rw [UInt64.le_iff_toNat_le, on (by omega), on (by omega)]; omega⟩
    have := congrArg UInt64.toNat e; rw [on (by omega)] at this; have : d.la = 0 := this; omega
  ft := by
    rw [show (Cl S K d m0 code base A).z.1 = m0.fs from rfl, h.fs]
    exact (h.farW (n := 56) (a := S.Y.fs i + 0x10005630) rfl (by decide)).trans (h.cst (h.s.vf i).1)
  lo := by
    have e := h.farW (n := 0) (a := 0x10000040) rfl (by decide)
    refine e.trans ?_
    show _ = UInt64.ofNat d.lo
    rw [← readZ_8]
    rcases h.c.sp with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2]
  k := by rw [h.tb]; exact h.kwl 44 rfl (by decide)

theorem stk (h : Now S K d i m0) : (Cl S K d m0 code base A).G.Stk (K.M1 d m0) (Cl S K d m0 code base A).sp 15 := by
  have r := h.rsp; have hi := h.hi; have sp := h.sp
  have st := h.s.stk i
  have o : ∀ y, (K.Hz y ∨ S.G.bm.In y ∨ Gcp.Low y) → Mvmproof.Off (m0.reg 4 - 104 - 64) 15 y := fun y q => h.off (by
    by_cases c : S.lz i ≤ y ∧ y < S.Y.hi i
    · exact (q.elim (st y c.1 c.2).1 fun q => q.elim (st y c.1 c.2).2.1 (st y c.1 c.2).2.2).elim
    · omega)
  have w : ∀ y, Own (Cl S K d m0 code base A).G (K.M1 d m0) y → Mvmproof.Off (m0.reg 4 - 104 - 64) 15 y := fun y q => by
    obtain ⟨n, a, n0, e, q⟩ := h.ow q
    have s := (h.wlF e n0).side h
    exact h.off (by unfold Bw at q; omega)
  exact {
    fit := by show 8 * 15 ≤ (m0.reg 4 - 104 - 64).toNat; omega
    heap := fun y q => o y (.inl (h.cH q))
    bm := fun y q => o y (.inr (.inl q))
    low := fun y q => o y (.inr (.inr q))
    rgn := fun b hb => w _ (.inr (.inl ⟨b, hb, rfl⟩))
    arw := fun b hb => w _ (.inr (.inr (.inl ⟨b, hb, rfl⟩)))
    gsw := fun b hb => w _ (.inr (.inr (.inr ⟨b, hb, rfl⟩))) }
end Now
end
end Mvmproof.Co
