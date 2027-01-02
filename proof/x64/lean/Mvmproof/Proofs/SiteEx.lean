import Mvmproof.Proofs.SiteWdEx

/-!
# Where things are, in the example

The memory of `CoEx.lean` has the collector's things where `Site` asks.
-/
namespace Mvmproof.Co.SiteEx
open Mvmproof
open Mvmproof.Gcp hiding Rng
open Mvmproof.Co.Ex (ws M0 PG CA CB fs1 look force force_eq osb os osb_in o0_ obs0 mk0 bmr chl chx tr cr hr Rng rng rng_iff O_iff win_iff cc_iff Y ncc vs0 vb apart S_ok)
open Mvmproof.Co.JoinEx (F1 look_app)
attribute [local instance] Gcp.Ex.gca Gcp.Ex.hosted

/-! ## What is in them -/

/-- The word at `a` is `v`; no switch writes it, nor the collector. -/
def cstb (a v : UInt64) : Bool :=
  (List.range 8).all (fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y && !rng Co.Ex.ob y && !rng chx y) && Mvmproof.read64 M0 a == v
theorem st_ {y : UInt64} (h : (!rng tr y.toNat && !rng (cr 0) y.toNat && !rng (cr fs1.toNat) y.toNat && !rng (vs0 ++ vb) y.toNat && !rng Co.Ex.ob y.toNat && !rng chx y.toNat) = true) : K.St y := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, fun q => h.2 (Co.Ex.chx_of q)⟩
theorem cst_ {a v : UInt64} (h : cstb a v = true) : K.Cst a v := by
  unfold cstb at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun i hi => st_ (by have := h.1 i (List.mem_range.mpr hi); rwa [force_eq] at this), show Mvmproof.read64 M0 a = v from eq_of_beq h.2⟩
theorem St_iff {y : UInt64} : K.St y ↔ (¬ Rng tr y.toNat ∧ ¬ Rng (cr 0) y.toNat ∧ ¬ Rng (cr fs1.toNat) y.toNat ∧ ¬ Rng (vs0 ++ vb) y.toNat ∧ ¬ Rng Co.Ex.ob y.toNat ∧ ¬ Co.Ex.Chn y.toNat) := Iff.rfl

theorem rlc : ∀ r ∈ rl, ∃ s ∈ chl, s.1 ≤ r.1 ∧ r.1 + r.2 ≤ s.1 + s.2 := by decide +kernel
theorem rbx_ {b c y : Nat} (h : c = b + 0x10000198 ∨ ∃ k, k < 512 ∧ c = b + 0x10001018 + 32 * k) (h1 : c ≤ y) (h2 : y < c + 8) : Rng (hr b) y ∧ hRbx (y - b) ∧ b ≤ y := by
  rcases h with rfl | ⟨k, h, rfl⟩
  · exact ⟨⟨(b + 0x10000180, 32), .head _, by dsimp only; omega, by dsimp only; omega⟩, .inl (by omega), by omega⟩
  · exact ⟨⟨(b + 0x10001000, 0x4000), .tail _ (.tail _ (.tail _ (.head _))), by dsimp only; omega, by dsimp only; omega⟩, by rw [hRbx_h]; omega, by omega⟩
/-- A byte of one of those words, but for the saved RBX, is in `Ch`. -/
theorem rwC {i : Bool} {c y : Nat} (h : Rw S K i c) (h1 : c ≤ y) (h2 : y < c + 8) : Co.Ex.Chn y ∨ ∃ j, j ≠ i ∧ Rng (hr (S.Y.fs j).toNat) y ∧ hRbx (y - (S.Y.fs j).toNat) ∧ (S.Y.fs j).toNat ≤ y := by
  rcases rwc h with ⟨r, h3, h4, h5, -⟩ | ⟨k, h, rfl⟩ | ⟨j, n, h⟩
  · obtain ⟨s, hs, h6, h7⟩ := rlc r h3
    exact .inl (.inl ⟨s, hs, by omega, by omega⟩)
  · exact .inl (.inr ⟨by omega, by omega, by omega⟩)
  · exact .inr ⟨j, n, rbx_ h h1 h2⟩
theorem wwC {i : Bool} {a : UInt64} {y : Nat} (h : a ∈ K.ww S.gs (S.Y.fs i)) (q : Bw a y) : (Flag y ∨ Rng chl y) ∧ ¬ Rng (hr 0 ++ hr F1) y := by
  have := List.all_eq_true.mp (ww_ok i) a h
  simp only [force_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, Nat.ble_eq] at this
  obtain ⟨h1, h2⟩ := this
  unfold Bw at q
  refine ⟨h1.imp (fun h => by unfold Flag; omega) fun ⟨r, hr, h⟩ => ⟨r, hr, by omega, by omega⟩, Rng.apart ⟨_, List.mem_singleton_self _, q.1, q.2⟩ h2⟩
theorem hrs (j : Bool) {y : Nat} (h : Rng (hr (S.Y.fs j).toNat) y) : Rng (hr 0 ++ hr F1) y := by
  cases j
  · exact Rng.app (.inl h)
  · exact Rng.app (.inr h)
theorem hr2 {y : Nat} (h : Rng (hr 0) y) (h' : Rng (hr F1) y) : False := h.apart (by decide +kernel) h'

theorem s_dj : (K.a0 + K.n + K.xt ≤ K.a1 ∨ K.a1 + K.n + K.xt ≤ K.a0) ∧ (K.a0 + K.n + K.xt ≤ K.la ∨ K.lb ≤ K.a0) ∧ (K.a1 + K.n + K.xt ≤ K.la ∨ K.lb ≤ K.a1) := by decide
theorem s_al : 128 ∣ K.a0 - S.G.bm.pb ∧ 128 ∣ K.a1 - S.G.bm.pb ∧ 128 ∣ K.n ∧ 128 ∣ K.la - S.G.bm.pb ∧ 128 ∣ K.xt := by decide
theorem s_room : K.lb - K.la ≤ K.xt := by decide
theorem s_big : 65536 ≤ K.n ∧ K.a0 + K.n + K.xt < 2 ^ 61 ∧ K.a1 + K.n + K.xt < 2 ^ 61 ∧ 0 < K.la ∧ K.la ≤ K.lb ∧ K.lb < 2 ^ 64 := by decide
theorem s_cov : S.G.bm.pb ≤ K.a0 ∧ K.a0 + K.n + K.xt ≤ S.G.bm.pe ∧ S.G.bm.pb ≤ K.a1 ∧ K.a1 + K.n + K.xt ≤ S.G.bm.pe ∧ S.G.bm.pb ≤ K.la ∧ K.lb ≤ S.G.bm.pe := by decide
theorem s_hz : ∀ y, K.Hz y → ¬ Gcp.Low y ∧ ¬ S.G.bm.In y := by
  intro y h
  have q := hz_ h
  exact ⟨fun l => q.apart (l' := [(0x10000000, 0x1000)]) (by decide) ⟨_, List.mem_singleton_self _, l.1, l.2⟩, fun l => q.apart (by decide) (Co.Ex.bm_iff.mp l)⟩
theorem s_hb : ∀ y : UInt64, K.Hz y.toNat → S.Hb y := by
  intro y h
  exact hz_ h
theorem s_low : ∀ j, 288 ≤ S.Y.lo j ∧ ∀ y : UInt64, S.lz j ≤ y.toNat → y.toNat < S.Y.lo j → S.Y.tab y := fun j => by
  cases j
  · exact ⟨by decide, fun y h1 h2 => .inr (.inl ⟨h1, h2⟩)⟩
  · exact ⟨by decide, fun y h1 h2 => .inr (.inr ⟨h1, h2⟩)⟩
theorem s_stk : ∀ j y, S.lz j ≤ y → y < S.Y.hi j → ¬ K.Hz y ∧ ¬ S.G.bm.In y ∧ ¬ Gcp.Low y := by
  intro j y h1 h2
  have q := stR j ⟨h1, h2⟩
  have a := q.apart (l' := Co.Ex.ob ++ bmr ++ [(0x10000000, 0x1000)]) (by decide)
  exact ⟨fun h => a (Rng.app (.inl (Rng.app (.inl (hz_ h))))), fun h => a (Rng.app (.inl (Rng.app (.inr (Co.Ex.bm_iff.mp h))))), fun l => a (Rng.app (.inr ⟨_, List.mem_singleton_self _, l.1, l.2⟩))⟩
theorem s_top : ∀ j, S.tpn j % 8 = 0 ∧ S.tpn j ≤ S.Y.hi j ∧ S.Y.hi j ≤ S.tpn j + 8 ∧ S.Y.hi j < 2 ^ 61 ∧ S.Y.tp j = S.tpn j ∧ S.Y.lo j ≤ S.tpn j := by decide +kernel
theorem s_rw_ : ∀ i c, Rw S K i c → c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ ∀ y, c ≤ y → y < c + 8 → ¬ K.Hz y ∧ ¬ S.G.bm.In y ∧ ∀ j, ¬ (S.lz j ≤ y ∧ y < S.Y.hi j) := by
  intro i c h
  obtain ⟨h1, r, hr, h2, h3⟩ := rwr h
  have := (by decide : ∀ r ∈ rr, r.1 + r.2 < 2 ^ 64) r hr
  exact ⟨h1, by omega, fun y h4 h5 => outav (r := rr) (by decide +kernel) ⟨r, hr, by omega, by omega⟩⟩
theorem s_pw : ∀ i, (K.wl S.gs (S.Y.fs i)).Pairwise Ap := by
  intro i
  exact (wl_ok i).1
theorem s_free : ∀ i, ∀ a ∈ K.wl S.gs (S.Y.fs i), a ≠ 0x10000D88 → Free S K i a := by
  intro i a h n
  have := List.all_eq_true.mp (wl_ok i).2 a h
  simp only [force_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := this
  exact free_ (r := (a.toNat, 8)) ⟨Nat.le_refl _, Nat.le_refl _⟩ h1 h2 (h3.resolve_left fun e => n (UInt64.toNat_inj.mp e))
theorem s_oth : ∀ i a, Oth S K i a → Free S K i a ∧ ∀ b ∈ K.wl S.gs (S.Y.fs i), Ap a b := by
  intro i a h
  obtain ⟨r, hr, h1⟩ := oth_ h
  obtain ⟨a1, a2, a3⟩ := ol_ok
  have sub : ∀ {l}, apart ol l = true → apart [r] l = true := fun h => List.all_eq_true.mpr fun s hs => by
    rw [List.mem_singleton.mp hs]; exact List.all_eq_true.mp h r hr
  refine ⟨free_ h1 (Nat.le_of_ble_eq_true (List.all_eq_true.mp a3 r hr)) (sub a1) (sub a2), fun b hb => ?_⟩
  have := List.all_eq_true.mp (wl_ok i).2 b hb
  simp only [force_eq, Bool.and_eq_true] at this
  have := List.all_eq_true.mp (List.all_eq_true.mp this.2 _ (List.mem_singleton_self _)) r hr
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  unfold Ap; dsimp only at this; omega
theorem s_sl2 : ∀ i k, k < K.nc.toNat → Free S K i (K.slice k + 48) ∧ Free S K i (K.slice k + 16) := by
  intro i k h
  obtain rfl : k = 0 := by have : K.nc.toNat = 1 := rfl; omega
  exact ⟨free_ (r := (CB + 40960, 56)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), free_ (r := (CB + 40960, 56)) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)⟩
theorem s_gsl : S.gs.toNat + 24 ≤ 2 ^ 64 := by decide
theorem s_bm : S.G.bm.At K.M ∧ ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → K.St (a + i.toUInt64) := by
  have t : (cfgWords.all fun a => cstb a (Mvmproof.read64 M0 a)) = true := by decide +kernel
  exact ⟨obs0.at_, fun a ha => (cst_ (List.all_eq_true.mp t a ha)).1⟩
theorem s_vs : ∀ p ∈ [((0x10000DA8 : UInt64), K.pg), (S.gs + 16, 0), (0x10000EF0, 0), (0x10000F08, 0), (K.tb + 248, K.sn), (K.tb + 88, K.cb), (K.cb + 48128, UInt64.ofNat K.la), (0x10000050, UInt64.ofNat K.n), (K.pg + 0x130c8, 0), (K.tb + 96, K.nc),
    (0x10000CC8, 0), (0x100050D0, S.ct), (0x10000D60, K.d60), (0x10000068, 0)], K.Cst p.1 p.2 := by
  intro p hp
  exact cst_ ((by decide +kernel : ∀ p ∈ [((0x10000DA8 : UInt64), K.pg), (S.gs + 16, 0), (0x10000EF0, 0), (0x10000F08, 0), (K.tb + 248, K.sn), (K.tb + 88, K.cb), (K.cb + 48128, UInt64.ofNat K.la), (0x10000050, UInt64.ofNat K.n), (K.pg + 0x130c8, 0),
  (K.tb + 96, K.nc), (0x10000CC8, 0), (0x100050D0, S.ct), (0x10000D60, K.d60), (0x10000068, 0)], cstb p.1 p.2 = true) p hp)
theorem s_vf : ∀ i, K.Cst (S.Y.fs i + 0x10005630) 0 ∧ K.Cst (S.Y.fs i + 0x10000C30) (S.Y.fs i) := by
  intro i
  exact ⟨cst_ (by revert i; decide +kernel), cst_ (by revert i; decide +kernel)⟩
theorem s_arm : ∃ v, v ≠ 0 ∧ K.Cst (K.tb + 80) v := ⟨1, by decide, cst_ (by decide +kernel)⟩
theorem s_dc : (∀ i : Nat, i < 8 → K.St (0x10000DC0 + i.toUInt64)) ∧ readZ K.M 0x10000DC0 4 = 0 := ⟨(cst_ (v := 0) (by decide +kernel)).1, by decide +kernel⟩
theorem s_c88 : ∃ v, K.Cst 0x10000C88 v ∧ Sh.val .sar v 1 ≠ UInt64.ofNat K.a0 ∧ Sh.val .sar v 1 ≠ UInt64.ofNat K.a1 := ⟨0, cst_ (by decide +kernel), by decide +kernel, by decide +kernel⟩
theorem s_vsl : ∀ k, 0 < k → k < K.ns → K.Cst (K.slot k + 104) 0 := by
  intro k h1 h2
  rw [ns_] at h2
  obtain rfl : k = 1 := by omega
  exact cst_ (by decide +kernel)
theorem s_vsc : ∀ k, k < K.nc.toNat → K.Cst (K.slice k) 0 := by
  intro k h
  obtain rfl : k = 0 := by have : K.nc.toNat = 1 := rfl; omega
  exact cst_ (by decide +kernel)
theorem s_n0 : K.pg ≠ 0 ∧ K.cb ≠ 0 ∧ K.sn.toNat < 2 ^ 56 ∧ K.nc.toNat < 2 ^ 56 := by decide
theorem s_rtop : S.G.rtop = K.tb + 376 := by decide +kernel
theorem s_so : ∀ y, K.St y → S.Y.O y ∧ (∀ k, ¬ CcW (S.Y.fs k) y) ∧ ¬ S.Hb y ∧ ¬ S.Ch y := by
  intro y h
  obtain ⟨h1, h2, h3, -, h4, h5⟩ := St_iff.mp h
  exact ⟨O_iff.mpr h1, fun k => ncc h2 h3, h4, h5⟩
theorem s_wo : ∀ a ∈ K.wds, ∀ i : Nat, i < 8 → S.Y.O (a + i.toUInt64) := by
  intro a ha i hi
  exact (Co.Ex.words_ok (gc := true) (oo := Co.Ex.o0) (List.all_eq_true.mp Co.Ex.wds_ok a ha) i hi).1
theorem s_qw : ∀ i y, S.Y.win i y ∨ (∃ j, S.Y.hk j y) → Cln S K i y.toNat ∧ ¬ S.G.bm.In y.toNat := by
  intro i y h
  have w : ∃ j, Rng (hr (S.Y.fs j).toNat) y.toNat ∧ (j ≠ i → ¬ hRbx (y - S.Y.fs j).toNat) := by
    rcases h with h | ⟨j, h, n⟩
    · exact ⟨i, win_iff.mp h, fun n => absurd rfl n⟩
    · exact ⟨j, win_iff.mp h, fun _ => n⟩
  obtain ⟨j, w, n⟩ := w
  have w2 := hrs j w
  refine ⟨⟨fun c hc q => ?_, fun a ha q => (wwC ha q).2 w2⟩, fun q => w2.apart (by decide +kernel) (Co.Ex.bm_iff.mp q)⟩
  rcases rwC hc q.1 q.2 with q | ⟨k, nk, q, r, l⟩
  · exact w2.apart (by decide +kernel) (Co.Ex.chx_of q)
  · by_cases e : j = k
    · subst e
      refine n nk ?_
      rwa [UInt64.toNat_sub, show (2 ^ 64 - (S.Y.fs j).toNat + y.toNat) % 2 ^ 64 = y.toNat - (S.Y.fs j).toNat by have := toNat_lt64 y; have := toNat_lt64 (S.Y.fs j); omega]
    · cases j <;> cases k
      · exact e rfl
      · exact hr2 w q
      · exact hr2 q w
      · exact e rfl
theorem s_qr : ∀ i y, S.Y.O y → (∀ k, ¬ CcW (S.Y.fs k) y) → ¬ S.Hb y → ¬ S.Ch y → Cln S K i y.toNat ∨ Flag y.toNat := by
  intro i y ho _ _ hc
  have ho := O_iff.mp ho
  by_cases f : Flag y.toNat
  · exact .inr f
  refine .inl ⟨fun c h q => ?_, fun a h q => (wwC h q).1.elim f fun q => hc (.inl q)⟩
  rcases rwC h q.1 q.2 with q | ⟨k, _, q, -⟩
  · exact hc q
  · refine ho (Rng.app (.inr ?_))
    cases k
    · exact Rng.app (.inl (Rng.app (.inr q)))
    · exact Rng.app (.inr q)
theorem s_ra : ∀ w, S.Y.ra w → Npt S.Hb w := by
  intro w h
  have h : w &&& 7 ≠ 1 ∨ w = nilWord := h
  rcases h with h | rfl
  · have e : w &&& 7 = w &&& 15 &&& 7 := by rw [UInt64.and_assoc]; rfl
    exact ⟨fun q => absurd (by rw [e, q]; rfl) h, fun q => absurd (by rw [e, q]; rfl) h⟩
  · exact ⟨fun _ q => (S_ok.hb q).2.2.2.2.1 rfl, fun q => absurd q (by decide)⟩
/-- **All is where it should be.** -/
theorem site : Site S K := ⟨s_dj, s_al, s_room, s_big, s_cov, s_hz, fun _ _ => id, s_hb, s_low, s_stk, s_top, s_rw_, s_pw, s_free, s_oth, s_sl2, s_gsl, s_bm, s_vs, s_vf, s_arm, s_dc, s_c88, s_vsl, s_vsc, s_n0, s_rtop, s_so, s_wo, s_qw, s_qr, s_ra⟩

/-- What is said of a collection there is that it is one. -/
theorem tie : Tie S K where
  cg := Iff.rfl
  col m k := ⟨_, Co.Ex.moved_Y0 m, k⟩
  bd {j M} h c q := by
    unfold Bnw at q
    cases j
    · rw [show bwin K.d60 (S.Y.fs false) = 0 by decide +kernel, ite_eq_left rfl] at q
      obtain ⟨i, h, -⟩ := q; omega
    · obtain ⟨h1, h2⟩ := h rfl
      rw [readZ_8] at h1 h2
      have h1 : (Mvmproof.read64 M (Co.Ex.fs1 + 0x10000C58)).toNat ≤ 200 := h1
      have h2 : Mvmproof.read64 M (Co.Ex.fs1 + 0x10000C60) = 0xC9000000 := h2
      rw [show bwin K.d60 (S.Y.fs true) = Co.Ex.fs1 by decide +kernel, h2, ite_eq_right (by decide), ite_eq_right (by decide)] at q
      obtain ⟨i, hi, e⟩ := q
      have s : (Mvmproof.read64 M (Co.Ex.fs1 + 0x10000C58) >>> 1).toNat ≤ 100 := by rw [UInt64.toNat_shiftRight]; show _ >>> 1 ≤ 100; omega
      refine ⟨rfl, i, ?_, e⟩
      unfold nn at hi; split at hi <;> omega

end Mvmproof.Co.SiteEx
