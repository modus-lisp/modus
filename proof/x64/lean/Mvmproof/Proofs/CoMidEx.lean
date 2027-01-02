import Mvmproof.Proofs.CoEx
import Mvmproof.Proofs.CoFrame
import Mvmproof.Proofs.CoWrap

/-!
# The example has what the middle of `%co-entry` asks

`mid_ok`'s conditions on memory, for the memory of `CoEx.lean`: the coroutine's binding stack, the specials' buckets, the cells, and that the bytes the bindings write are nobody else's.
-/
namespace Mvmproof.Co.Ex
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co Mvmproof.Co.Entry Mvmproof.Co.Bind

/-- The coroutine's binding stack. -/
def bc : Bc := ⟨fs1, 0xC9000000, 800, 0xCA000000⟩

theorem fa_in : (keys.all fun k => force (bc.fa k).toNat (rng vb)) = true := by kernel_rfl
theorem zb_in {y : UInt64} (h : Zb keys bc y) : Rng vb y.toNat := by
  rcases h with h | h | ⟨k, hk, rfl⟩ | h
  · exact ⟨(fs1.toNat + 0x10000C50, 16), by simp [vb], h.1, h.2⟩
  · exact ⟨(0x64800000, 7424), by simp [vb], h.1, h.2⟩
  · have := List.all_eq_true.mp fa_in k hk; rw [force_eq] at this; exact rng_iff.mp this
  · exact ⟨(fs1.toNat + 0x10000C80, 512), by simp [vb], h.1, h.2⟩
theorem ve_in {y : UInt64} (h : El 0x34000018 y) : Rng ve y.toNat := by
  obtain ⟨i, hi, rfl⟩ := h
  exact rng_of (r := (0x34000010, 16)) (by simp [ve]) (a := 0x34000018) (m := 0x34000018) ⟨by decide⟩ (by decide) (by decide) i hi

variable {gc : Bool} {oo : Obj} [Oo oo]

/-- The words the computations know each other by are a switch's. -/
theorem swW0_s {a : UInt64} (h : SwW0 (S gc oo) a) : In8 (fun y => Rng vs0 y.toNat) a := by
  rcases h with (rfl | rfl | ⟨x, hx, rfl | ⟨o, ho, rfl⟩⟩) | ⟨k, rfl | rfl | (rfl | rfl | rfl) | ⟨o, ho, rfl⟩⟩
  · exact sw_s0.cur
  · exact sw_s0.rtop
  · exact (sw_s0.scan _ hx).1
  · exact (sw_s0.scan _ hx).2 o ho
  · exact sw_s0.state _ (S_ok (gc := gc) (oo := oo).id k)
  · exact sw_s0.last _ (S_ok (gc := gc) (oo := oo).id k)
  · exact (sw_s0.scan _ (S_ok (gc := gc) (oo := oo).id k)).1
  · exact (sw_s0.scan _ (S_ok (gc := gc) (oo := oo).id k)).2 16 (by simp)
  · exact (sw_s0.scan _ (S_ok (gc := gc) (oo := oo).id k)).2 32 (by simp)
  · exact sw_s0.save _ (S_ok (gc := gc) (oo := oo).id k) o ho
theorem vs_V {y : UInt64} (h : Rng vs y.toNat) : (S gc oo).V y := by
  rcases h.or with h | ⟨r, hr, h1, h2⟩
  · exact .inl (Rng.app (.inl h))
  · obtain rfl := List.mem_singleton.mp hr
    dsimp only at h1 h2
    refine .inr (.inl ⟨y.toNat - 0x30000018, by omega, .inl (u64_eq ?_)⟩)
    rw [nt_add (by rw [c2n, toU (by omega)]; omega), c2n, toU (by omega)]; omega
theorem swW_s {a : UInt64} (h : SwW (S gc oo) a) : In8 (fun y => Rng vs y.toNat) a := by
  have k : a = (S gc oo).c2 + 7 ∨ SwW0 (S gc oo) a := by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  rcases k with rfl | k
  · exact v2_s
  · exact fun i hi => Rng.app (.inl (swW0_s k i hi))
theorem fa_st : (keys.all fun k => force (bc.fa k).toNat fun y => !rng chx y) = true := by kernel_rfl
theorem bd_ok : BdOk (S gc oo) true bc := fun M n hn h1 h2 _ => ⟨by
  rw [show fs1 + 268438616 = bc.f0 + 268438616 from rfl, h1, ofN (by omega)]; omega, h2⟩
theorem bc_ok : BcOk (S gc oo) true bc where
  bz k hk _ h := absurd h.1 hk
  bd := bd_ok
  V _ h := Rng.app (.inr (zb_in h))
  nc y h := by
    rcases h with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ | ⟨k, hk, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have r : Rng [(fs1.toNat + 0x10000C50, 16)] y.toNat := ⟨_, List.mem_singleton_self _, h1, h2⟩
      exact ⟨Rng.app (.inr (zb_in (.inl ⟨h1, h2⟩))), fun q => r.apart (by decide +kernel) (chx_of q)⟩
    · have a : bc.ex.toNat / 2 = 0x64800000 := by decide
      rw [a] at h1 h2
      refine ⟨Rng.app (.inr ⟨(0x64800000, 7424), by simp [vb], by dsimp only; omega, by dsimp only; omega⟩), fun q => ?_⟩
      rcases q with q | ⟨q1, q2, q3⟩
      · have r : Rng [(0x64800000, 6400)] y.toNat := ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
        exact r.apart (by decide +kernel) q
      · omega
    · have := List.all_eq_true.mp fa_st k hk
      rw [force_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
      exact ⟨Rng.app (.inr (zb_in (.inr (.inr (.inl ⟨k, hk, rfl⟩))))), fun q => this (chx_of q)⟩
    · have a : bc.ex.toNat / 2 = 0x64800000 := by decide
      have b : bc.cw.toNat = 800 := by decide
      rw [a, b] at h1 h2
      have r : Rng [(0x64801900, 1024)] y.toNat := ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
      exact ⟨Rng.app (.inr ⟨(0x64800000, 7424), by simp [vb], by dsimp only; omega, by dsimp only; omega⟩), fun q => r.apart (by decide +kernel) (chx_of q)⟩
    · have r : Rng [(fs1.toNat + 0x10000C80, 512)] y.toNat := ⟨_, List.mem_singleton_self _, h1, h2⟩
      exact ⟨Rng.app (.inr (zb_in (.inr (.inr (.inr ⟨h1, h2⟩))))), fun q => r.apart (by decide +kernel) (chx_of q)⟩
  cap := still_ok (by decide +kernel)
  nb _ hz h := (zb_in hz).apart (by decide +kernel) (bm_iff.mp h)
  off _ h i hi hz := (swW0_s h i hi).apart (by decide +kernel) (zb_in hz)
theorem hp_ok : HpOk (S gc oo) true bc := bc_ok.hp S_ok
theorem zz_ok : Zok (S gc oo) true (Zb keys bc) := hp_ok.zz
/-- With the new objects. -/
theorem zh_in {y : UInt64} (h : Catch.Zh bc 0x41000000 0x50000000 y) : Rng (vb ++ vh) y.toNat := by
  rcases h with h | h
  · exact Rng.app (.inl (zb_in h))
  · exact Rng.app (.inr ⟨_, List.mem_singleton_self _, h.1, h.2⟩)
theorem zh_ok : Entry.Zhk (S gc oo) true bc := hp_ok.zh
theorem ze_ok : Zok (S gc oo) true (El 0x34000018) := (show (S gc oo).el true = 0x34000018 by apply u64_eq; rw [eln]; rfl) ▸ S_ok.elz true

section
variable {κ : Nat → Ans}

theorem w_ {a : UInt64} {n : Nat} {v : UInt64} (h : good a n v = true) : Wd ((Y gc).env true κ) ((S gc oo).W true) (Y.fs true) M0 a n v := good_ok h
theorem car_ {a v : UInt64} (h : a ≠ nilWord ∧ a &&& 15 = 1 ∧ good (a - 1) 8 v = true ∧ osb true (a - 1).toNat = true) : Car ((Y gc).env true κ) ((S gc oo).W true) (S gc oo).e.ob (Y.fs true) M0 a v := ⟨h.1, h.2.1, w_ h.2.2.1, ob_ h.2.2.2⟩
theorem cdr_ {a v : UInt64} (h : a ≠ nilWord ∧ a &&& 15 = 1 ∧ good (a + 7) 8 v = true ∧ osb true (a - 1).toNat = true) : Cdr ((Y gc).env true κ) ((S gc oo).W true) (S gc oo).e.ob (Y.fs true) M0 a v := ⟨h.1, h.2.1, w_ h.2.2.1, ob_ h.2.2.2⟩

/-- Where the special `k`'s bucket is. -/
def bkt (k : UInt64) : UInt64 := 0x50100089 + shlW (mixW k &&& (shlW (shrW 0x100032 8) 1 - 2)) 2 + 7
theorem look_ok {k r b : UInt64} (h : good (bkt k) 8 b = true) (hc : ChainK ((Y gc).env true κ) ((S gc oo).W true) (S gc oo).e.ob (Y.fs true) M0 k r b) : Look ((Y gc).env true κ) ((S gc oo).W true) (S gc oo).e.ob (Y.fs true) M0 k r :=
  ⟨0x50100001, 0x50100011, 0x50100021, 0x50100031, 0x50100041, 0x50100051, 0x50100061, 0x50100071, 0x50100089, 0x100032, b, w_ (by decide +kernel), cdr_ (by decide +kernel), cdr_ (by decide +kernel),
    cdr_ (by decide +kernel), cdr_ (by decide +kernel), cdr_ (by decide +kernel), cdr_ (by decide +kernel), car_ (by decide +kernel), car_ (by decide +kernel), by decide, by decide, by decide, w_ (by decide +kernel),
    by decide, by decide, w_ h, hc, by decide, ob_ (by decide +kernel)⟩

theorem empty_ : (keys.all fun k => k == kh || k == kf || k == kp || force (bkt k).toNat fun a => good (UInt64.ofNat a) 8 nilWord) = true := by kernel_rfl
theorem sk_ok : Sks keys ((Y gc).env true κ) ((S gc oo).W true) (S gc oo).e.ob (Y.fs true) M0 := fun k hk => by
  have e := List.all_eq_true.mp empty_ k hk
  simp only [Bool.or_eq_true, beq_iff_eq, force_eq, UInt64.ofNat_toNat] at e
  rcases e with ((rfl | rfl) | rfl) | h
  · exact ⟨0x30000021, nilWord, look_ok (b := 0x51000031) (by decide +kernel) (.hit (car_ (by decide +kernel)) (car_ (by decide +kernel))), .inr (cdr_ (by decide +kernel))⟩
  · exact ⟨0x30000031, 0x34000009, look_ok (b := 0x51000041) (by decide +kernel) (.hit (car_ (by decide +kernel)) (car_ (by decide +kernel))), .inr (cdr_ (by decide +kernel))⟩
  · exact ⟨0x30000041, nilWord, look_ok (b := 0x51000051) (by decide +kernel) (.hit (car_ (by decide +kernel)) (car_ (by decide +kernel))), .inr (cdr_ (by decide +kernel))⟩
  · exact ⟨nilWord, 195932341, look_ok h (.nil rfl), .inl ⟨rfl, rfl⟩⟩

theorem ky_ : ∀ k ∈ keys, k.toNat % 2 = 0 ∧ k.toNat < 2 ^ 32 := fun k hk => by
  have : (keys.all fun k => k.toNat % 2 == 0 && Nat.blt k.toNat (2 ^ 32)) = true := by kernel_rfl
  have := List.all_eq_true.mp this k hk
  simpa [Nat.blt_eq] using this
theorem cnt_ : (keys.all fun k => readZ M0 (bc.fa k) 1 == 0) = true := by kernel_rfl
theorem zw {y : UInt64} (h : Zb keys bc y) : (S gc oo).W true y := S_ok.VW (zz_ok.V y h)
theorem fresh0 : Entry.Fresh (S gc oo) true bc κ M0 where
  bs := {
    fs_ := rfl, wfe := rfl, exw := w_ (by decide +kernel), cap := w_ (by decide +kernel), f1 := by decide, f2 := by decide, ex0 := by decide, ex1 := by decide, ex2 := by decide, cw0 := by decide, cw1 := by decide
    cw2 := by decide, wf0 := by decide, wf1 := by decide, wf2 := by decide, s1 := by decide, s2 := by decide, s3 := by decide, w1 := fun y h => zw (.inl h), w2 := fun y h => zw (.inr (.inl h))
    w3 := fun k h => zw (.inr (.inr (.inl ⟨k, h, rfl⟩))), w4 := fun y h => zw (.inr (.inr (.inr h))), ky := ky_ }
  lg := w_ (by decide +kernel)
  st := ⟨by decide +kernel, by decide +kernel, trivial, fun k hk => by have := List.all_eq_true.mp cnt_ k hk; simp only [beq_iff_eq] at this; exact this, nofun⟩
  sk := sk_ok
  hc := ⟨0x30000021, nilWord, ⟨w_ (a := 0x20000009 + 3047) (by decide +kernel), by decide, by decide, w_ (by decide +kernel), ob_ (by decide +kernel)⟩, w_ (by decide +kernel), by decide⟩
  pv := ⟨0x30000041, ⟨w_ (a := 0x20000009 + 2903) (by decide +kernel), by decide, by decide, w_ (by decide +kernel), ob_ (by decide +kernel)⟩, w_ (by decide +kernel), by decide⟩

/-- When it is entered, what it counts on is as it was. -/
theorem enter_off {M : Nat → UInt8} {va : UInt64} {e : Ep} (h : (S gc oo).Q e true M va) (y : UInt64) (h0 : ((Y gc).env true κ).O y) (h1 : ¬ CcW (Y.fs true) y) (h2 : ¬ (S gc oo).W true y) : M y.toNat = M0 y.toNat :=
  (h rfl).2.2.2.1 y fun hr => by
    have nc : ∀ j, ¬ CcW (Y.fs j) y := fun j hj => h2 ⟨.inr ⟨j, hj⟩, h1⟩
    rcases hr.or with hr | hr
    · exact O_iff.mp ((Y0_O y).mpr ((Y0_O (gc := gc) y).mp (Lay.env_O.mp h0))) hr
    · rcases hr.or with hr | hr
      · exact nc false (cc_iff.mpr hr)
      · rcases hr.or with hr | hr
        · exact nc true (cc_iff.mpr hr)
        · exact h2 (S_ok.VW (vs_V hr))
theorem enter_w {M : Nat → UInt8} {va : UInt64} {e : Ep} (h : (S gc oo).Q e true M va) {a : UInt64} {n : Nat} {v : UInt64} (g : good a n v = true) : Wd ((Y gc).env true κ) ((S gc oo).W true) (Y.fs true) M a n v :=
  (w_ g).keepO (enter_off h)
/-- As `good`, for what stays while the coroutine runs `%co-run`: objects made before the coroutine was entered are below the allocation pointer. -/
def gm (a : UInt64) (n : Nat) (v : UInt64) : Bool :=
  (List.range n).all (fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng vs y && !rng (vb ++ [(0x41000020, 0xEFFFFE0)]) y) && readZ M0 a n == v
theorem mv_in {s : Stt} (hv : 0x41000020 ≤ (s.reg 12).toNat) {y : UInt64} (nc : ∀ k, ¬ CcW (Y.fs k) y) (h : (S gc oo).Wm bc (s.reg 12).toNat y) : Rng vs y.toNat ∨ Rng (vb ++ [(0x41000020, 0xEFFFFE0)]) y.toNat := by
  rcases h with (⟨k, h⟩ | ⟨h1, h2⟩ | h) | h | ⟨a, h, i, hi, rfl⟩
  · exact absurd h (nc k)
  · have h2 : y.toNat < 0x50000000 := h2
    exact .inr (Rng.app (.inr ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩))
  · exact .inl (Rng.app (.inl (Rng.app (.inr (bm_iff.mp h)))))
  · exact .inr (Rng.app (.inl (zb_in h)))
  · exact .inl (swW_s h i hi)
theorem gm_ok {s : Stt} {e : Ep} (q : (S gc oo).Q e true s.mem (s.reg 12)) {a : UInt64} {n : Nat} {v : UInt64} (h : gm a n v = true) : Wd ((Y gc).env true κ) ((S gc oo).Wm bc (s.reg 12).toNat) (Y.fs true) s.mem a n v := by
  unfold gm at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have b : ∀ k, k < n → _ := fun k hk => by
    have := h.1 k (List.mem_range.mpr hk)
    simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
    exact this
  refine ⟨fun k hk => ?_, (readZ_congr fun k hk => ?_).trans (show readZ M0 a n = v by simpa using h.2)⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := b k hk
    exact ⟨Lay.env_O.mpr (O_iff.mpr h1), ncc h2 h3, fun h => (mv_in (q rfl).2.2.2.2 (fun k => ncc h2 h3) h).elim h4 h5⟩
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := b k hk
    refine (q rfl).2.2.2.1 _ fun h => ?_
    rcases h.or with h | h
    · exact h1 h
    · rcases h.or with h | h
      · exact h2 h
      · exact h.or.elim h3 h4

/-- **Whenever the coroutine is entered, its memory is as it was made**, off the words of a switch. -/
theorem enter_ok {M : Nat → UInt8} {va : UInt64} {e : Ep} (h : (S gc oo).Q e true M va) : Entry.Fresh (S gc oo) true bc κ M := by
  have hO := enter_off (κ := κ) h
  have h := (h rfl).2.2.2.1
  have a1 : apart vb (tr ++ (cr 0 ++ (cr fs1.toNat ++ vs))) = true := by decide +kernel
  have hz : ∀ y, Zb keys bc y → M y.toNat = M0 y.toNat := fun y hy => h y ((zb_in hy).apart a1)
  have k : ∀ {a n v}, Wd ((Y gc).env true κ) ((S gc oo).W true) (Y.fs true) M0 a n v → Wd ((Y gc).env true κ) ((S gc oo).W true) (Y.fs true) M a n v := fun h => h.keepO hO
  have kg : ∀ {o x c v}, Gvc ((Y gc).env true κ) ((S gc oo).W true) (gp true oo) (Y.fs true) M0 o x c v → Gvc ((Y gc).env true κ) ((S gc oo).W true) (gp true oo) (Y.fs true) M o x c v := fun h =>
    ⟨⟨k h.cell.at_, h.cell.nn, h.cell.tag, k h.cell.car, h.cell.hp⟩, k h.val, h.nu⟩
  have f := fresh0 (gc := gc) (oo := oo) (κ := κ)
  exact { bs := { f.bs with exw := k f.bs.exw, cap := k f.bs.cap }, lg := k f.lg, st := stk_off f.st f.bs (by decide) hz
          sk := fun q hq => by
            obtain ⟨c, v, h⟩ := f.sk q hq
            exact ⟨c, v, h.keepO hO⟩
          hc := f.hc.imp fun _ h => h.imp fun _ h => kg h
          pv := f.pv.imp fun _ h => kg h }
end
end Mvmproof.Co.Ex
