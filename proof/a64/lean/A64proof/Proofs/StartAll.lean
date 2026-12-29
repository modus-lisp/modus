import A64proof.StartAll
import A64proof.Proofs.Start
import A64proof.Proofs.SettledOn

/-!
# The check of a collection for all means what it says

`SnapA.okS_sound`: if `SnapA.okS` says yes, the process is one that the theorems are about (`Env.Ok`), what `ReadyS` asks of its memory is so, and what `FitS` asks of a machine with these registers.
`SnapA.okS_run`: so the collector, called there, does what `call_stopped` says, if the others are stopped as their records say and leave the heap alone.
`SnapA.okS_lasts`: and what it leaves is ready for all collections that come after.
-/
namespace A64proof.Start
open Mvmproof A64proof Gcr
attribute [local instance] anyLoc

/-! ## Walks -/

section
variable {M : Nat → UInt8} {g : Sp}
/-- The size of what is marked at `y`. -/
def zAt (M : Nat → UInt8) (g : Sp) (y : Nat) : Nat := oz (bt M g.c g.pb y) (read64 M (UInt64.ofNat y)).toNat

theorem wk_ok {top : Nat} : ∀ {n x f : Nat}, wk M g top n x f = true → ∀ i, i < n → bt M g.b g.pb (x + 16 * i) = true →
    f ≤ x + 16 * i ∧ x + 16 * i + zAt M g (x + 16 * i) ≤ top ∧
    ¬ ((read64 M (UInt64.ofNat (x + 16 * i))).toNat % 16 = 15 ∧ ((g.ts ≤ (read64 M (UInt64.ofNat (x + 16 * i))).toNat ∧ (read64 M (UInt64.ofNat (x + 16 * i))).toNat < g.te) ∨
      (g.lo ≤ (read64 M (UInt64.ofNat (x + 16 * i))).toNat ∧ (read64 M (UInt64.ofNat (x + 16 * i))).toNat < g.hi))) ∧
    ∀ j, i < j → j < n → bt M g.b g.pb (x + 16 * j) = true → x + 16 * i + zAt M g (x + 16 * i) ≤ x + 16 * j
  | 0, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, f, h, i, hi, b => by
    have sh : ∀ j, x + 16 * (j + 1) = x + 16 + 16 * j := fun j => by omega
    unfold wk at h
    split at h
    · dsimp only at h
      split at h
      · rename_i q
        have ih := wk_ok h
        cases i with
        | zero =>
          refine ⟨q.1, q.2.1, q.2.2, fun j j0 jn bj => ?_⟩
          obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [sh] at bj ⊢; exact (ih j (by omega) bj).1
        | succ i =>
          rw [sh] at b ⊢
          obtain ⟨-, a2, a3, a4⟩ := ih i (by omega) b
          refine ⟨by omega, a2, a3, fun j j0 jn bj => ?_⟩
          obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [sh] at bj ⊢; exact a4 j (by omega) (by omega) bj
      · cases h
    · rename_i q
      have ih := wk_ok h
      cases i with
      | zero => exact absurd b q
      | succ i =>
        rw [sh] at b ⊢
        obtain ⟨a1, a2, a3, a4⟩ := ih i (by omega) b
        refine ⟨a1, a2, a3, fun j j0 jn bj => ?_⟩
        obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [sh] at bj ⊢; exact a4 j (by omega) (by omega) bj

theorem zb_ok {b pb : Nat} : ∀ {n x : Nat}, zb M b pb n x = true → ∀ i, i < n → bt M b pb (x + 16 * i) = false
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, h, i, hi => by
    unfold zb at h; split at h
    · cases h
    · rename_i q
      cases i with
      | zero => exact Bool.eq_false_iff.mpr q
      | succ i => rw [show x + 16 * (i + 1) = x + 16 + 16 * i by omega]; exact zb_ok h i (by omega)
/-- For any byte there. -/
theorem zb_at {b pb n x z : Nat} (h : zb M b pb n x = true) (h1 : pb ≤ x) (h2 : (x - pb) % 16 = 0) (h3 : x ≤ z) (h4 : z < x + 16 * n) : Gcr.bitAt M b pb z = false := by
  have := zb_ok h ((z - x) / 16) (by omega)
  have e : (z - pb) / 16 = (x + 16 * ((z - x) / 16) - pb) / 16 := by omega
  show (M (b + (z - pb) / 16 / 8)).toNat.testBit ((z - pb) / 16 % 8) = false
  rw [e]; exact this

theorem wl_ob {e : Nat} : ∀ {n a : Nat}, ∀ o ∈ wl M g e n a, o.2.2 = bt M g.c g.pb o.1 ∧ o.2.1 = zAt M g o.1
  | 0, _, _, h => nomatch h
  | n + 1, a, o, h => by
    unfold wl at h; split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, rfl⟩
      · exact wl_ob o h
    · cases h

/-- As the proofs have it: it stays where it is. -/
def ob (o : Obj) : Ob := ⟨o.1, o.1, o.2.1, o.2.2⟩
theorem lay_ok : ∀ {L : List Obj} {a e : Nat}, lay a L e = true → Lay a (L.map ob) e
  | [], _, _, h => beq_iff_eq.mp (show (_ == _) = true from h)
  | o :: L, a, e, h => by
    simp only [lay, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, lay_ok h.2⟩

theorem lk_of {k : Bool} {h i : Nat} (q : k = true ∨ (h % 256 ∉ leafs ∧ 2 ≤ i ∧ i < 2 + h / 256)) : lk k h i = true := by
  unfold lk
  rcases q with rfl | ⟨q1, q2⟩
  · rfl
  · have : lfs.contains (h % 256) = false := Bool.eq_false_iff.mpr fun c => q1 (List.contains_iff_mem.mp c)
    rw [this, decide_eq_true q2]; simp
end

namespace SnapA
variable (s : SnapA)

/-! ## What the check says -/

/-- The spaces, the arena, and the set: it is what counts. -/
def geo : Geo := { pb := s.pb, pe := s.pe, b := s.b, c := s.c, lo := s.fr, hi := s.fr + s.sz, ts := s.ts, te := s.te, la := s.g.la, lb := s.g.lb, live := fun x => x ∈ s.S }
def PLo (j : Nat) : List Ob := (s.PL j).map ob
def ALo : List Ob := s.AL.map ob
abbrev xA : List UInt64 := s.xwA ++ s.xrA
abbrev rL : List Nat := s.owL ++ s.otL
def iv (c : Nat) : Iv := (c, c + 8)

structure OkA : Prop where
  n : s.NumsA
  who : s.WhoA
  z : ∀ a ∈ s.zeroA, read64 s.M a = 0
  still : ∀ k, k < 16 → (UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 ≠ s.cpu + 2 → read64 s.M (s.rwd k 360) ≠ 3
  big : (Snap.low :: s.bigA).Pairwise fun a b => dj a b = true
  sb : ∀ a ∈ s.sys, ∀ b ∈ s.bigA, dj a b = true
  sc : ∀ a ∈ s.sys.take 5, ∀ b ∈ s.sys.drop 5, dj a b = true
  wt : ∀ a ∈ s.kwA ++ (s.xA ++ [0x10000D88]), a.toNat + 8 < 2 ^ 64
  ww : (s.kwA ++ (s.xA ++ [0x10000D88])).Pairwise Ap
  wb : ∀ a ∈ s.kwA ++ s.xA, ∀ b ∈ s.bigA, dj (wd a) b = true
  ws : ∀ a ∈ s.kwA ++ s.xA, a ∉ Snap.cfg → ∀ b ∈ s.sys, dj (wd a) b = true
  wr : ∀ a ∈ s.kwA.take 11 ++ ([0x10000FC8, s.da + 0x13080, s.da + 0x13088] ++ s.xwA), ∀ b ∈ s.sys, dj (wd a) b = true
  xs : ∀ a ∈ s.xA, ∀ b ∈ s.sys, dj (wd a) b = true
  kt : ∀ a ∈ s.koL, a.toNat + 8 < 2 ^ 64
  kb : ∀ a ∈ s.koL, (∀ b ∈ s.bigA, dj (wd a) b = true) ∧ (∀ b ∈ s.sys, dj (wd a) b = true) ∧ ∀ b ∈ s.kwA.take 11 ++ [0x10000FC8], dj (wd a) (wd b) = true
  kx : ∀ a ∈ s.kpL, ∀ b ∈ [s.da + 0x13080, s.da + 0x13088] ++ s.xwA, dj (wd a) (wd b) = true
  r8 : ∀ c ∈ s.rL, c % 8 = 0 ∧ c + 8 < 2 ^ 64
  rb : ∀ c ∈ s.rL, (∀ b ∈ s.bigA, dj (iv c) b = true) ∧ ∀ b ∈ s.sys, dj (iv c) b = true
  rw : ∀ c ∈ s.rL, ∀ b ∈ s.kwA ++ s.xA ++ s.koL, dj (iv c) (wd b) = true
  pk : ∀ j, j < s.np → s.ps j ≠ 0 → s.pcB (s.ps j).toNat (s.PL j) (s.pq j).toNat = true
  ak : s.anA → s.pcB s.a0 s.AL s.a1 = true
  w1 : wk s.M s.g s.va.toNat (s.sz / 16) s.fr 0 = true
  w2 : wk s.M s.g s.g.lb ((s.g.lb - s.g.la) / 16) s.g.la 0 = true
  c1 : ∀ k, zb s.M (s.geo.base k) s.pb ((s.fr + s.sz - s.va.toNat) / 16) s.va.toNat = true
  c2 : ∀ k, zb s.M (s.geo.base k) s.pb (s.sz / 16) s.ts = true
  sr : ∀ c ∈ s.rL, s.ptB s.g (read64 s.M (UInt64.ofNat c)).toNat = true
  sg : ∀ i ∈ frS, s.ptB s.g (s.reg i).toNat = true
  sk : ∀ c ∈ s.stL, c < s.hi → s.ptB s.g (read64 s.M (UInt64.ofNat c)).toNat = true
  sl : ∀ x ∈ s.S.toList, s.clB s.g x = true
  sm : (s.S.toList.map (s.szB s.g)).sum ≤ s.sz

theorem okA (h : s.okS = true) : s.OkA := by
  have M := fun {l : List UInt64} {a} (h : a ∈ l) => List.mem_map_of_mem (f := wd) h
  simp only [okS, partsA, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h15a, h16, h17, h18a, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := h
  exact
  { n := of_decide_eq_true h1, who := of_decide_eq_true h2, z := fun a ha => by simpa using List.all_eq_true.mp h3 a ha
    still := fun k hk n => by
      have := List.all_eq_true.mp h4 k (List.mem_range.mpr hk)
      rcases Bool.or_eq_true_iff.mp this with q | q
      · exact absurd (beq_iff_eq.mp q) n
      · exact bne_iff_ne.mp q
    big := pw_ok h5, sb := fun a ha b hb => cross_ok h6 ha hb, sc := fun a ha b hb => cross_ok h7 ha hb
    wt := fun a ha => of_decide_eq_true (List.all_eq_true.mp h8 a ha), ww := (List.pairwise_map.mp (pw_ok h9)).imp fun q => of_decide_eq_true q
    wb := fun a ha b hb => cross_ok h10 (M ha) hb
    ws := fun a ha n b hb => by
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h11 a ha) with c | c
      · exact absurd (List.contains_iff_mem.mp c) n
      · exact List.all_eq_true.mp c b hb
    wr := fun a ha b hb => cross_ok h12 (M ha) hb, xs := fun a ha b hb => cross_ok h13 (M ha) hb
    kt := fun a ha => of_decide_eq_true (List.all_eq_true.mp h14 a ha)
    kb := fun a ha => ⟨fun b hb => cross_ok h15 (M ha) (List.mem_append_left _ hb), fun b hb => cross_ok h15 (M ha) (List.mem_append_right _ (List.mem_append_left _ hb)),
      fun b hb => cross_ok h15 (M ha) (List.mem_append_right _ (List.mem_append_right _ (M hb)))⟩
    kx := fun a ha b hb => by
      have a1 := beq_iff_eq.mp (List.all_eq_true.mp h18a a (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ ha)))))
      have a2 := beq_iff_eq.mp (List.all_eq_true.mp h18a b (List.mem_append_left _ ((List.mem_append.mp hb).elim (fun q => List.mem_append_left _ (by
        rcases List.mem_cons.mp q with rfl | q
        · exact List.mem_of_getElem? (i := 23) rfl
        · rw [List.mem_singleton.mp q]; exact List.mem_of_getElem? (i := 24) rfl)) fun q => List.mem_append_right _ (List.mem_append_left _ q))))
      have a3 := List.all_eq_true.mp h15a a ha
      rw [Std.HashSet.contains_ofList] at a3
      have ne : a.toNat ≠ b.toNat := fun e => by
        rw [UInt64.toNat_inj.mp e, List.contains_iff_mem.mpr hb] at a3; cases a3
      exact decide_eq_true (show a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat by omega)
    r8 := fun c hc => of_decide_eq_true (List.all_eq_true.mp h16 c hc)
    rb := fun c hc => ⟨fun b hb => cross_ok h17 (List.mem_map_of_mem (f := iv) hc) (List.mem_append_left _ hb), fun b hb => cross_ok h17 (List.mem_map_of_mem (f := iv) hc) (List.mem_append_right _ hb)⟩
    rw := fun c hc b hb => by
      have a1 := (of_decide_eq_true (List.all_eq_true.mp h16 c hc) : c % 8 = 0 ∧ c + 8 < 2 ^ 64)
      have a2 := beq_iff_eq.mp (List.all_eq_true.mp h18a b hb)
      have a3 := List.all_eq_true.mp h18 c hc
      rw [Std.HashSet.contains_ofList] at a3
      have ne : c ≠ b.toNat := fun e => by
        rw [e, UInt64.ofNat_toNat, List.contains_iff_mem.mpr hb] at a3; cases a3
      exact decide_eq_true (show c + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ c by omega)
    pk := fun j hj n => (Bool.or_eq_true_iff.mp (List.all_eq_true.mp h19 j (List.mem_range.mpr hj))).resolve_left fun q => n (beq_iff_eq.mp q)
    ak := fun a => (Bool.or_eq_true_iff.mp h20).resolve_left fun q => of_decide_eq_true q a
    w1 := h21, w2 := h22, c1 := fun k => by cases k; exact h23.1; exact h23.2
    c2 := fun k => by cases k; exact h24.1; exact h24.2
    sr := fun c hc => List.all_eq_true.mp h25 c hc, sg := fun i hi => List.all_eq_true.mp h26 i hi
    sk := fun c hc l => (Bool.or_eq_true_iff.mp (List.all_eq_true.mp h27 c hc)).resolve_left fun q => by have := of_decide_eq_true q; omega
    sl := fun x hx => List.all_eq_true.mp h28 x hx, sm := of_decide_eq_true h29 }

variable {s}
variable (h : s.OkA)
include h

/-! ## Where things are -/

theorem hanOf {x : UInt64} (hx : Hw s.tp x ∨ Hs s.tp x) : ∃ r ∈ s.sys.drop 5, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  have tl : s.tp.toNat < 2 ^ 63 := by have := h.n; unfold NumsA at this; omega
  have xl := x.toNat_lt
  have g : ∀ n m e : Nat, n < 2 ^ 62 → m < 2 ^ 62 → e = n + m → (x - (s.tp + UInt64.ofNat n)).toNat < m → s.tp.toNat + n ≤ x.toNat ∧ x.toNat < s.tp.toNat + e := fun n m e hn hm he q => by
    rw [toNat_sub, toNat_add, UInt64.toNat_ofNat'] at q; omega
  rcases hx with (h | h) | (h | h)
  · exact ⟨(s.tp.toNat + 0x10000180, s.tp.toNat + 0x10000198), by simp [Snap.sys], g _ _ _ (by decide) (by decide) (by decide) h⟩
  · exact ⟨(s.tp.toNat + 0x10010000, s.tp.toNat + 0x10010FF8), by simp [Snap.sys], g _ _ _ (by decide) (by decide) (by decide) h⟩
  · exact ⟨(s.tp.toNat + 0x1000FFF0, s.tp.toNat + 0x1000FFF8), by simp [Snap.sys], g _ _ _ (by decide) (by decide) (by decide) h⟩
  · exact ⟨(s.tp.toNat + 0x10000C10, s.tp.toNat + 0x10000C28), by simp [Snap.sys], g _ _ _ (by decide) (by decide) (by decide) h⟩
theorem sysOf {x : UInt64} (hx : Cfg x ∨ Hw s.tp x ∨ Hs s.tp x) : ∃ r ∈ s.sys, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  rcases hx with q | q
  · obtain ⟨r, hr, t⟩ := Snap.cfgOf (s := s.toSnap) q; exact ⟨r, List.mem_of_mem_take hr, t⟩
  · obtain ⟨r, hr, t⟩ := hanOf h q; exact ⟨r, List.mem_of_mem_drop hr, t⟩

omit h in
/-- In the heap, a bitmap, or the stack with what is below it. -/
theorem bigs {y : Nat} (hy : s.geo.H y ∨ s.geo.In y ∨ (s.lo ≤ y + 352 ∧ y ≤ s.hi)) : ∃ r ∈ s.bigA, r.1 ≤ y ∧ y < r.2 := by
  rcases hy with (q | q | q) | (q | q) | q
  · exact ⟨(s.fr, s.fr + s.sz), by simp [bigA], q⟩
  · exact ⟨(s.ts, s.te), by simp [bigA], q⟩
  · exact ⟨(s.g.la, s.g.lb), by simp [bigA], q⟩
  · exact ⟨(s.b, s.b + s.g.len), by simp [bigA], q⟩
  · exact ⟨(s.c, s.c + s.g.len), by simp [bigA], q⟩
  · exact ⟨(s.lo - 352, s.hi + 1), by simp [bigA], by dsimp only; omega, by dsimp only; omega⟩
omit h in
theorem out {r : Iv} (hr : ∀ b ∈ s.bigA, dj r b = true) {y : Nat} (hy : r.1 ≤ y ∧ y < r.2) {κ : Nat → Ans} : ¬ s.geo.H y ∧ ¬ s.geo.In y ∧ ¬ Env.Sb (s.env κ) y := by
  have k : ¬ (s.geo.H y ∨ s.geo.In y ∨ (s.lo ≤ y + 352 ∧ y ≤ s.hi)) := fun q => by
    obtain ⟨b, hb, e⟩ := bigs q; exact dj_ok (hr b hb) hy e
  exact ⟨fun q => k (.inl q), fun q => k (.inr (.inl q)), fun q => k (.inr (.inr ⟨q.1, Nat.le_of_lt q.2⟩))⟩
/-- Two of the big ones, low memory first. -/
theorem bigP {i j : Nat} (hi : i < j) (hj : j < 7) {y : Nat} (a : ((Snap.low :: s.bigA).getD i (0, 0)).1 ≤ y ∧ y < ((Snap.low :: s.bigA).getD i (0, 0)).2)
    (b : ((Snap.low :: s.bigA).getD j (0, 0)).1 ≤ y ∧ y < ((Snap.low :: s.bigA).getD j (0, 0)).2) : False := by
  have l : (Snap.low :: s.bigA).length = 7 := rfl
  have := List.pairwise_iff_getElem.mp h.big i j (by omega) (by omega) hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (Snap.low :: s.bigA).length by omega), List.getElem?_eq_getElem (show j < (Snap.low :: s.bigA).length by omega), Option.getD_some] at a b
  exact dj_ok this a b
theorem bigD {i j : Nat} (hi : i < j) (hj : j < 7) : dj ((Snap.low :: s.bigA).getD i (0, 0)) ((Snap.low :: s.bigA).getD j (0, 0)) = true := by
  have l : (Snap.low :: s.bigA).length = 7 := rfl
  have := List.pairwise_iff_getElem.mp h.big i j (by omega) (by omega) hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (Snap.low :: s.bigA).length by omega), List.getElem?_eq_getElem (show j < (Snap.low :: s.bigA).length by omega), Option.getD_some]
  exact this

variable (κ : Nat → Ans)
theorem envOk : (s.env κ).Ok where
  hi := by have := h.n; unfold NumsA at this; show s.hi < _; omega
  cfg _ q := .inl q
  apart x q := by
    obtain ⟨r, hr, t⟩ := sysOf h q
    have := of_decide_eq_true (h.sb r hr (s.lo - 352, s.hi + 1) (by simp [bigA]))
    show x.toNat < s.lo ∨ s.hi ≤ x.toNat
    dsimp only at this; omega
  tab q := absurd (h.z 0x10000CE0 (by simp [zeroA])) q
  bitsT _ q := q.elim
  hT x q := ⟨.inr q, fun c => by
    obtain ⟨r, hr, t⟩ := Snap.cfgOf (s := s.toSnap) c
    obtain ⟨r', hr', t'⟩ := hanOf h q
    exact dj_ok (h.sc r hr r' hr') t t'⟩
  bits _ _ _ _ q := q.elim

/-- A byte of a place apart from all of these is the program's own. -/
theorem ownB {r : Iv} (h1 : ∀ b ∈ s.bigA, dj r b = true) (h2 : ∀ b ∈ s.sys, dj r b = true) {y : Nat} (hy : r.1 ≤ y ∧ y < r.2) (l : r.2 ≤ 2 ^ 64) : (s.env κ).O (UInt64.ofNat y) := by
  have ey : (UInt64.ofNat y).toNat = y := on (by omega)
  have o := (out h1 hy (κ := κ)).2.2
  refine ⟨?_, fun q => ?_⟩
  · rw [ey]; show y < s.lo ∨ s.hi ≤ y; have o : ¬ (s.lo ≤ y + 352 ∧ y < s.hi) := o; omega
  · obtain ⟨b, hb, t⟩ := sysOf h q; rw [ey] at t; exact dj_ok (h2 b hb) hy t

theorem geoOk : s.geo.Ok := by
  have n := h.n; unfold NumsA at n
  have P := fun {i j : Nat} (a : i < j) (b : j < 7) {y : Nat} => bigP h a b (y := y)
  have e : s.te = s.ts + s.sz := rfl
  refine ⟨⟨by show s.pe < _; omega, by show s.b + s.g.len < _; omega, by show s.c + s.g.len < _; omega, of_decide_eq_true (bigD h (i := 4) (j := 5) (by decide) (by decide))⟩, fun y q => ?_, fun y q => ⟨fun l => ?_, fun i => ?_⟩, fun y i l => ?_,
    of_decide_eq_true (bigD h (i := 1) (j := 2) (by decide) (by decide)), of_decide_eq_true (bigD h (i := 1) (j := 3) (by decide) (by decide)), of_decide_eq_true (bigD h (i := 2) (j := 3) (by decide) (by decide)), ?_, ?_, ?_⟩
  · show s.pb ≤ y ∧ y < s.pe
    have q : (s.fr ≤ y ∧ y < s.fr + s.sz) ∨ (s.ts ≤ y ∧ y < s.te) ∨ (s.g.la ≤ y ∧ y < s.g.lb) := q
    omega
  · rcases q with q | q | q
    · exact P (i := 0) (j := 1) (by decide) (by decide) l q
    · exact P (i := 0) (j := 2) (by decide) (by decide) l q
    · exact P (i := 0) (j := 3) (by decide) (by decide) l q
  · rcases q with q | q | q <;> rcases i with i | i
    · exact P (i := 1) (j := 4) (by decide) (by decide) q i
    · exact P (i := 1) (j := 5) (by decide) (by decide) q i
    · exact P (i := 2) (j := 4) (by decide) (by decide) q i
    · exact P (i := 2) (j := 5) (by decide) (by decide) q i
    · exact P (i := 3) (j := 4) (by decide) (by decide) q i
    · exact P (i := 3) (j := 5) (by decide) (by decide) q i
  · rcases i with i | i
    · exact P (i := 0) (j := 4) (by decide) (by decide) l i
    · exact P (i := 0) (j := 5) (by decide) (by decide) l i
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine Nat.dvd_of_mod_eq_zero ?_
    · show s.fr % 16 = 0; omega
    · show (s.fr + s.sz) % 16 = 0; omega
    · show s.ts % 16 = 0; omega
    · show s.te % 16 = 0; omega
    · show s.g.la % 16 = 0; omega
    · show s.g.lb % 16 = 0; omega
    · show s.pb % 16 = 0; omega
  · exact ⟨Nat.le_add_right _ _, by show s.ts ≤ s.te; omega, by show s.g.la ≤ s.g.lb; omega⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show s.fr < _; omega
    · show s.fr + s.sz < _; omega
    · show s.g.la < _; omega
    · show s.g.lb < _; omega

/-! ## The heap -/

omit h in
theorem sz_at {x : Nat} {k : Bool} (t : Sta s.geo s.M x k) : szs s.M x k = zAt s.M s.g x := by
  have e : bt s.M s.g.c s.g.pb x = k := t.kind
  unfold zAt; rw [e]; rfl

theorem kept : Kept s.geo s.M s.va.toNat := by
  have n := h.n; unfold NumsA at n
  have ho := geoOk h
  have e : s.te = s.ts + s.sz := rfl
  have fl : s.fr + s.sz ≤ s.g.la ∨ s.g.lb ≤ s.fr := ho.fl
  -- an object is in the space or in the arena, there by a number of 16 bytes
  have wh : ∀ {x k}, Sta s.geo s.M x k → (∃ i, i < s.sz / 16 ∧ x = s.fr + 16 * i) ∨ ∃ i, i < (s.g.lb - s.g.la) / 16 ∧ x = s.g.la + 16 * i := fun {x k} t => by
    have a := t.al
    rcases t.src with q | q
    · have q : s.fr ≤ x ∧ x < s.fr + s.sz := q; exact .inl ⟨(x - s.fr) / 16, by omega, by omega⟩
    · have q : s.g.la ≤ x ∧ x < s.g.lb := q; exact .inr ⟨(x - s.g.la) / 16, by omega, by omega⟩
  have bd : ∀ {x k}, Sta s.geo s.M x k → bt s.M s.g.b s.g.pb x = true := fun t => t.start
  have pz : ∀ x k, 0 < szs s.M x k := fun x k => Nat.lt_of_lt_of_le (by decide) (osz_16 _ _)
  have ob : ∀ {x k}, Sta s.geo s.M x k → ((s.fr ≤ x ∧ x + szs s.M x k ≤ s.va.toNat) ∨ (s.g.la ≤ x ∧ x + szs s.M x k ≤ s.g.lb)) ∧ ¬ Fwd s.geo (read64 s.M (UInt64.ofNat x)).toNat := fun {x k} t => by
    rw [sz_at t]
    rcases wh t with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain ⟨-, a, b, -⟩ := wk_ok h.w1 i hi (bd t); exact ⟨.inl ⟨by omega, a⟩, b⟩
    · obtain ⟨-, a, b, -⟩ := wk_ok h.w2 i hi (bd t); exact ⟨.inr ⟨by omega, a⟩, b⟩
  refine ⟨⟨fun x k t => ⟨pz x k, (ob t).1⟩, fun x k y j t t' ne => ?_, fun x k t q => ?_, fun k z h1 h2 => ?_, by show s.va.toNat ≤ s.fr + s.sz; omega, by show s.te < _; omega⟩, fun k z h1 h2 => ?_, by show s.fr ≤ _; omega, by omega⟩
  · have o1 := (ob t).1; have o2 := (ob t').1
    have p1 := pz x k; have p2 := pz y j
    have g1 : ∀ {top n a : Nat} {x y : Nat} {k j : Bool}, wk s.M s.g top n a 0 = true → Sta s.geo s.M x k → Sta s.geo s.M y j → (∃ i, i < n ∧ x = a + 16 * i) → (∃ i, i < n ∧ y = a + 16 * i) → x < y → x + szs s.M x k ≤ y :=
      fun w t t' ⟨i, hi, e1⟩ ⟨l, hl, e2⟩ c => by subst e1; subst e2; rw [sz_at t]; exact (wk_ok w i hi (bd t)).2.2.2 l (by omega) hl (bd t')
    rcases wh t with a | a <;> rcases wh t' with b | b
    · rcases Nat.lt_or_gt_of_ne ne with c | c
      · exact .inl (g1 h.w1 t t' a b c)
      · exact .inr (g1 h.w1 t' t b a c)
    · obtain ⟨i, hi, e1⟩ := a; obtain ⟨l, hl, e2⟩ := b; omega
    · obtain ⟨i, hi, e1⟩ := a; obtain ⟨l, hl, e2⟩ := b; omega
    · rcases Nat.lt_or_gt_of_ne ne with c | c
      · exact .inl (g1 h.w2 t t' a b c)
      · exact .inr (g1 h.w2 t' t b a c)
  · have f := (ob t).2; exact ⟨fun p => f ⟨q, .inl p⟩, fun p => f ⟨q, .inr p⟩⟩
  · have h1 : s.ts ≤ z := h1; have h2 : z < s.te := h2
    show Gcr.bitAt s.M (s.geo.base k) s.pb z = false
    exact zb_at (h.c2 k) (by omega) (by omega) h1 (by omega)
  · have h2 : z < s.fr + s.sz := h2
    show Gcr.bitAt s.M (s.geo.base k) s.pb z = false
    exact zb_at (h.c1 k) (by omega) (by omega) h1 (by omega)

/-! ## The words -/

theorem u_eq : useW s.M s.tp = ⟨0x10000040, s.cb, 0, s.da⟩ := by
  obtain ⟨w1, w2, w3, -⟩ := h.who
  have : useW s.M s.tp = ⟨s.rb, s.cb, s.cpu, s.da⟩ := by unfold useW; rw [ite_eq_right w1]; rfl
  rw [this, w2, w3]
theorem kw_eq : Gcr.kws s.M s.tp = s.kwA := by
  show kwL (useW s.M s.tp) s.tp s.hb = _
  rw [u_eq h]; unfold kwL thL; dsimp only
  rw [ite_eq_right h.who.2.2.2.1, ite_eq_left rfl]; rfl
theorem ac_eq : acW s.M s.tp = s.ac := by unfold acW; rw [u_eq h]; rfl
theorem xw_eq : xwW (useW s.M s.tp).da (acW s.M s.tp) s.tp = s.xwA := by rw [ac_eq h, u_eq h]; rfl
theorem xws_eq : xws s.M s.tp = s.xA := by show xwW _ _ _ ++ xwR _ _ = _; rw [ac_eq h, u_eq h]; rfl

omit h in
theorem hb_e (C : Rcx) : C.hb = hbS C.M0 C.z.1 := rfl
omit h in
theorem hn_e (C : Rcx) : C.hn = hnS C.M0 C.z.1 := by unfold Rcx.hn hnS Rcx.hw; rw [hb_e]; rfl
omit h in
theorem hs_e (C : Rcx) : C.hs = hsS C.M0 C.z.1 := by unfold Rcx.hs hsS; rw [hb_e]
omit h in
theorem xn_e (C : Rcx) : C.xn = xnS C.M0 C.z.1 := by unfold Rcx.xn xnS; rfl
omit h in
/-- The values and the bindings are in the lists. -/
theorem rx_in {C : Rcx} {c : Nat} (q : C.RX c) : c ∈ rxL C.M0 C.z.1 := by
  obtain ⟨i, hi, e⟩ := q; rw [xn_e] at hi; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩
omit h in
theorem rb_in {C : Rcx} {c : Nat} (q : C.RB c) : c ∈ rbL C.M0 C.z.1 := by
  obtain ⟨i, hi, e⟩ := q; rw [hn_e] at hi; rw [hs_e] at e; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩

variable (s) in
/-- The others, by the check. -/
def O : Rcx := { rootsAt s.A s.tp with G := s.geo, rb := 0x10000040, cb := s.cb, cpu := s.cpu, da := s.da }
omit h in
theorem o_np : s.O.np = s.np := by unfold Rcx.np np; exact congrArg UInt64.toNat (show s.O.r (s.O.tb + 96) = s.r (s.tb + 96) from rfl)
omit h in
theorem o_hn (k : Nat) : (s.O.at_ (s.O.win k)).hn = hnS s.A (s.win k) := (hn_e _).trans (congrArg (hnS s.A) (show s.O.win k = s.win k from rfl))
omit h in
theorem o_ps (j : Nat) : s.O.ps j = s.ps j := by
  have e : s.O.pw j = s.pwd j := by unfold Rcx.pw pwd; exact congrArg (· + 40960 + UInt64.ofNat j <<< (6 : Nat).toUInt64) (show s.O.r (s.O.tb + 88) = s.r (s.tb + 88) from rfl)
  unfold Rcx.ps ps; rw [e]; rfl
omit h in
theorem o_an : s.O.anA ↔ s.anA := by
  unfold Rcx.anA anA
  rw [show s.O.r (s.O.tb + 136) = s.r (s.tb + 136) from rfl, show s.O.r (s.O.tb + 88) = s.r (s.tb + 88) from rfl]; exact Iff.rfl
omit h in
theorem o_hb (k : Nat) : (s.O.at_ (s.O.win k)).hb = hbS s.A (s.win k) := (hb_e _).trans (congrArg (hbS s.A) (show s.O.win k = s.win k from rfl))
omit h in
theorem in4 {c : Prop} [Decidable c] {w : UInt64} (z : ¬ c) : w ∈ (if c then [] else [w]) := by rw [ite_eq_right z]; exact .head _
theorem o_eq : othAt s.geo s.M s.tp = s.O := by
  have e : asM s.da s.ac s.M = s.A := by
    unfold asM A Ab
    by_cases c : s.arU
    · rw [ite_eq_left c, ite_eq_left (show Rcx.arU s.ac s.M from c)]
    · rw [ite_eq_right c, ite_eq_right (show ¬ Rcx.arU s.ac s.M from c)]
  unfold othAt O; rw [ac_eq h, u_eq h, h.who.2.2.1]; dsimp only; rw [e]

omit h in
theorem kp {w : UInt64} (q : s.O.KP s.PLo s.ALo w) : w ∈ s.kpL := by
  have hd : ∀ {L : List Obj} {o : Ob}, o ∈ L.map ob → o.k = false → UInt64.ofNat o.q ∈ hdL L := fun {L o} ho k => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by have k : p.2.2 = false := k; rw [k]; rfl⟩, rfl⟩
  have i1 : ∀ {w}, w ∈ [s.cpu <<< (6 : Nat).toUInt64 + s.tb + 376, s.tb + 96, s.tb + 88, s.tb + 200] → w ∈ s.kpL := fun q => List.mem_append_left _ q
  have i3 : ∀ {k w}, k < 16 → s.act k → w ∈ [s.rwd k 368, s.rwd k 376, s.rwd k 312, 268435600 + s.win k] ++ ((if s.win k = 0 then [268438880] else []) ++
      ((if hbS s.A (s.win k) = 0 then [] else [268435456 + hbS s.A (s.win k) + 3160]) ++ (if hnS s.A (s.win k) = 0 then [] else [268435456 + hbS s.A (s.win k) + 3168]))) → w ∈ s.kpL := fun {k w} hk a q =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by rw [ite_eq_left a]; exact q⟩)))
  have i4 : ∀ {j w}, j < s.np → w ∈ (s.pwd j :: if s.ps j = 0 then [] else (s.pwd j + 48) :: hdL (s.PL j)) → w ∈ s.kpL := fun {j w} hj q =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, q⟩))))
  have i6 : ∀ {w}, w ∈ (if s.anA then hdL s.AL else []) → w ∈ s.kpL := fun q =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ q)))
  cases q with
  | own => exact i1 (.head _)
  | np => exact i1 (.tail _ (.head _))
  | bd => exact i1 (.tail _ (.tail _ (.head _)))
  | wt => exact i1 (.tail _ (.tail _ (.tail _ (.head _))))
  | r0 hk => exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩))
  | r1 hk a => exact i3 hk a (List.mem_append_left _ (.head _))
  | r2 hk a => exact i3 hk a (List.mem_append_left _ (.tail _ (.head _)))
  | r3 hk a => exact i3 hk a (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  | w1 hk a => exact i3 hk a (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  | w2 hk a z => exact i3 hk a (List.mem_append_right _ (List.mem_append_left _ (by rw [ite_eq_left (show s.win _ = 0 from z)]; exact .head _)))
  | @w3 k hk a z => exact i3 hk a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (by rw [ite_eq_right (show ¬ hbS s.A (s.win k) = 0 from z)]; exact .head _))))
  | @w4 k hk a z =>
    rw [o_hn] at z; rw [o_hb]
    exact i3 hk a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (in4 (Nat.ne_of_gt z)))))
  | p0 hj => rw [o_np] at hj; exact i4 hj (.head _)
  | @p1 j hj n => rw [o_np] at hj; rw [o_ps] at n; exact i4 hj (.tail _ (by rw [ite_eq_right n]; exact .head _))
  | @po j o hj n ho k => rw [o_np] at hj; rw [o_ps] at n; exact i4 hj (.tail _ (by rw [ite_eq_right n]; exact .tail _ (hd ho k)))
  | ao a ho k => exact i6 (by rw [ite_eq_left (o_an.mp a)]; exact hd ho k)
omit h in
theorem ko {w : UInt64} (q : s.O.KO s.PLo s.ALo w) : w ∈ s.koL := by
  cases q with
  | kp q => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (kp q)))
  | ar => exact .head _
  | a0 z => exact List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [ite_eq_left (show s.r (s.tb + 136) = 0 from z)]; exact .head _))
  | a1 a => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (by rw [ite_eq_left (o_an.mp a)]; exact .head _)))

omit h in
theorem ro {L : List Obj} {c : Nat} (q : s.O.RO (L.map ob) c) : c ∈ roL s.A L := by
  obtain ⟨o, ho, i, hi, e, rfl⟩ := q
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
  have hi : 8 * i < p.2.1 := hi
  refine List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩⟩
  rw [decide_eq_true hi, Bool.true_and]; exact lk_of e
omit h in
theorem oth {c : Nat} (q : s.O.Oth s.PLo s.ALo c) : c ∈ s.otL := by
  rcases q with ⟨k, hk, a, q⟩ | ⟨j, hj, n, q⟩ | ⟨a, q⟩
  · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
    rw [ite_eq_left (show s.act k from a)]
    rcases q with ⟨i, e, l⟩ | q | q
    · have e : c = (s.r (s.rwd k 368)).toNat + 8 * i := e
      have l : c < (s.r (s.rwd k 376)).toNat := l
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩, e.symm⟩)
    · have q : c ∈ rxL s.A (s.win k) := rx_in (C := s.O.at_ (s.O.win k)) q
      exact List.mem_append_right _ (List.mem_append_left _ q)
    · have q : c ∈ rbL s.A (s.win k) := rb_in (C := s.O.at_ (s.O.win k)) q
      exact List.mem_append_right _ (List.mem_append_right _ q)
  · rw [o_np] at hj; rw [o_ps] at n
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))
    rw [ite_eq_right n]; exact ro q
  · refine List.mem_append_right _ (List.mem_append_right _ ?_)
    rw [ite_eq_left (o_an.mp a)]; exact ro q
omit h in
theorem own1 {c : Nat} (q : Rw s.M s.tp c) : c ∈ s.owL := by
  rcases q with q | q | q
  · exact List.mem_append_left _ (by rw [show Snap.fix.map (·.toNat) = fixR from rfl]; exact q)
  · have q : c ∈ rxL s.M s.tp := rx_in (C := rootsAt s.M s.tp) q
    exact List.mem_append_right _ (List.mem_append_left _ q)
  · have q : c ∈ rbL s.M s.tp := rb_in (C := rootsAt s.M s.tp) q
    exact List.mem_append_right _ (List.mem_append_right _ q)

theorem rtOk {c : Nat} (hc : c ∈ s.rL) : RtOk (s.env κ) s.geo s.kwA c := by
  obtain ⟨c1, c2⟩ := h.r8 c hc
  obtain ⟨r1, r2⟩ := h.rb c hc
  refine ⟨c1, c2, fun y y1 y2 => ?_⟩
  obtain ⟨o1, o2, o3⟩ := out (r := iv c) r1 ⟨y1, y2⟩ (κ := κ)
  refine ⟨o1, o2, o3, fun a ha b => dj_ok (h.rw c hc a (List.mem_append_left _ (List.mem_append_left _ ha))) ⟨y1, y2⟩ b, fun x ex q => ?_⟩
  obtain ⟨r, hr, t⟩ := sysOf h (x := x) (q.imp_right .inl)
  rw [ex] at t; exact dj_ok (r2 r hr) ⟨y1, y2⟩ t

/-- A word apart from the big ones and the system's. -/
theorem wdOk {a : UInt64} (l : a.toNat + 8 < 2 ^ 64) (h1 : ∀ b ∈ s.bigA, dj (wd a) b = true) (h2 : ∀ b ∈ s.sys, dj (wd a) b = true) : WdOk (s.env κ) s.geo a :=
  ⟨Nat.le_of_lt l, fun _ hy => ⟨ownB h κ (r := wd a) h1 h2 hy (Nat.le_of_lt l), out (r := wd a) h1 hy⟩⟩

omit h in
/-- What is said of a piece. -/
theorem wl0 {a e n : Nat} {L : List Obj} (hL : L = wl s.A s.g e n a) (q : s.pcB a L e = true) : s.O.Wl0 a (L.map ob) e := by
  simp only [pcB, Bool.and_eq_true] at q
  obtain ⟨⟨q1, q2⟩, q3⟩ := q
  have q2 := of_decide_eq_true q2
  refine ⟨lay_ok q1, q2.1, q2.2, fun o ho => ?_, fun o ho => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    exact of_decide_eq_true (List.all_eq_true.mp q3 p hp)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    rw [hL] at hp
    obtain ⟨w1, w2⟩ := wl_ob p hp
    refine ⟨rfl, ?_, w1.symm⟩
    show p.2.1 = osz p.2.2 _
    rw [w2, w1]; rfl

/-- The word that says where the band is, is as it was. -/
theorem band : s.r (s.tb + 88) = s.ac := by
  have W := h.ww
  have e : s.tb + 88 = s.da + 0x13058 := by unfold tb; rw [UInt64.add_assoc]; rfl
  have m1 : (s.kwA ++ (s.xA ++ [0x10000D88]))[23]? = some (s.da + 0x13080) := rfl
  have m2 : (s.kwA ++ (s.xA ++ [0x10000D88]))[24]? = some (s.da + 0x13088) := rfl
  have m3 : (s.kwA ++ (s.xA ++ [0x10000D88]))[34]? = some (s.da + 0x130C0) := rfl
  have m4 : (s.kwA ++ (s.xA ++ [0x10000D88]))[72]? = some (s.da + 0x13058) := by rfl
  have ne : ∀ {i j : Nat} {x y : UInt64}, (s.kwA ++ (s.xA ++ [0x10000D88]))[i]? = some x → (s.kwA ++ (s.xA ++ [0x10000D88]))[j]? = some y → i < j → Ap x y := fun {i j x y} h1 h2 l => by
    obtain ⟨a1, b1⟩ := List.getElem?_eq_some_iff.mp h1
    obtain ⟨a2, b2⟩ := List.getElem?_eq_some_iff.mp h2
    have := List.pairwise_iff_getElem.mp W i j a1 a2 l; rwa [b1, b2] at this
  have T := fun {i : Nat} {x : UInt64} (q : (s.kwA ++ (s.xA ++ [0x10000D88]))[i]? = some x) => h.wt x (List.mem_of_getElem? q)
  have st : ∀ (N : Nat → UInt8) {x : UInt64} (v : UInt64), x.toNat + 8 < 2 ^ 64 → Ap x (s.da + 0x13058) → read64 (write64 N x v) (s.da + 0x13058) = read64 N (s.da + 0x13058) := fun N x v l a => by
    have t := T m4
    have := rd_wr (M := N) (v := v) (a := x.toNat) (b := (s.da + 0x13058).toNat) (Nat.le_of_lt l) (Nat.le_of_lt t) (by unfold Ap at a; omega)
    rwa [UInt64.ofNat_toNat, UInt64.ofNat_toNat] at this
  have k1 := fun N v => st N v (T m1) (ne m1 m4 (by decide))
  have k2 := fun N v => st N v (T m2) (ne m2 m4 (by decide))
  have k3 := fun N v => st N v (T m3) (ne m3 m4 (by decide))
  show read64 s.A (s.tb + 88) = read64 s.M (s.da + 0x13058)
  rw [e]; unfold A Ab
  split
  · rw [k2, k1, k2, k3]
  · rw [k2, k3]

/-! ## The conditions -/

theorem rdy : Rdy (s.env κ) s.geo s.M s.va s.tp := by
  have n := h.n; unfold NumsA at n
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h.who
  have e : s.te = s.ts + s.sz := rfl
  have ho := geoOk h
  have u := u_eq h
  have ek := kw_eq h
  have sumN : ∀ a b : UInt64, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat := fun a b q => by rw [toNat_add]; omega
  have z : ∀ {a}, a ∈ s.zeroA → read64 s.M a = 0 := fun q => h.z _ q
  have kA : ∀ {a}, a ∈ s.kwA → a ∈ s.kwA ++ s.xA := fun q => List.mem_append_left _ q
  have kT : ∀ {a}, a ∈ s.kwA → a.toNat + 8 < 2 ^ 64 := fun q => h.wt _ (List.mem_append_left _ q)
  have d8 : 0x10000D88 ∈ s.rL := by unfold rL owL; exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  exact
  { ok := ho, kept := kept h
    mine := fun y q => by
      have ly : y < 2 ^ 64 := by
        rcases q with q | q | q
        · have := (ho.cov y q).2; have : y < s.pe := this; omega
        · have : y < s.b + s.g.len := q.2; omega
        · have : y < s.c + s.g.len := q.2; omega
      have ey : (UInt64.ofNat y).toNat = y := on ly
      refine ⟨?_, fun t => ?_⟩
      · rw [ey]; show y < s.lo ∨ s.hi ≤ y
        have k : ¬ (s.lo - 352 ≤ y ∧ y < s.hi + 1) := fun k => by
          rcases q with (q | q | q) | q | q
          · exact bigP h (i := 1) (j := 6) (by decide) (by decide) q k
          · exact bigP h (i := 2) (j := 6) (by decide) (by decide) q k
          · exact bigP h (i := 3) (j := 6) (by decide) (by decide) q k
          · exact bigP h (i := 4) (j := 6) (by decide) (by decide) q k
          · exact bigP h (i := 5) (j := 6) (by decide) (by decide) q k
        omega
      · obtain ⟨r, hr, t⟩ := sysOf h t
        rw [ey] at t
        obtain ⟨b, hb, u⟩ := bigs (q.imp_right .inl)
        exact dj_ok (h.sb r hr b hb) t u
    pb := rfl, b := rfl, c := rfl, lo := by rw [u]; rfl, ts := by rw [u]; rfl
    hi := by rw [u]; exact sumN _ _ (by show s.fr + s.sz < _; omega)
    te := by rw [u]; exact sumN _ _ (by show s.ts + s.sz < _; omega)
    whB := .inr ⟨g1, by rw [u]; exact (by decide : (0x10000040 : UInt64) ≠ 0), by rw [u]; exact g4, by rw [u]; exact g5⟩
    cnt := z (by simp [zeroA]), sn := z (by simp [zeroA]), ft := z (by simp [zeroA]), od := fun _ => z (by simp [zeroA]), old := fun _ => z (by simp [zeroA]), fc := z (by simp [zeroA])
    c88 := fun _ => ⟨g8, g9⟩
    sz := by show s.te = s.ts + (s.fr + s.sz - s.fr); omega
    pos := by show s.fr < s.fr + s.sz; omega
    te64 := by show s.te < _; omega
    cv := ⟨by show s.pb ≤ s.fr; omega, by show s.fr + s.sz ≤ s.pe; omega⟩
    b7 := ⟨by show 7 ≤ s.b; omega, by show 7 ≤ s.c; omega⟩
    al := ⟨Nat.dvd_of_mod_eq_zero (by show (s.fr - s.pb) % 128 = 0; omega), Nat.dvd_of_mod_eq_zero (by show (s.fr + s.sz - s.fr) % 128 = 0; omega)⟩
    tsp := ⟨by show s.pb ≤ s.ts; omega, by show s.te ≤ s.pe; omega, Nat.dvd_of_mod_eq_zero (by show (s.ts - s.pb) % 128 = 0; omega)⟩
    sb := by rw [u]; rfl
    s0 := by rw [u]; exact z (by simp [zeroA])
    s1 := by show 352 ≤ s.lo; omega
    s2 := by show s.hi % 8 = 0; omega
    s3 := by show s.hi < _; omega
    stk := fun y h1 h2 => by
      have k : s.lo - 352 ≤ y ∧ y < s.hi + 1 := by
        have h1 : s.lo ≤ y + 352 := h1; have h2 : y ≤ s.hi := h2; omega
      refine ⟨fun q => ?_, fun q => ?_, fun q => bigP h (i := 0) (j := 6) (by decide) (by decide) q k⟩
      · rcases q with q | q | q
        · exact bigP h (i := 1) (j := 6) (by decide) (by decide) q k
        · exact bigP h (i := 2) (j := 6) (by decide) (by decide) q k
        · exact bigP h (i := 3) (j := 6) (by decide) (by decide) q k
      · rcases q with q | q
        · exact bigP h (i := 4) (j := 6) (by decide) (by decide) q k
        · exact bigP h (i := 5) (j := 6) (by decide) (by decide) q k
    own := by rw [ek]; exact fun a ha hc y hy => ownB h κ (r := wd a) (h.wb a (kA ha)) (h.ws a (kA ha) hc) hy (Nat.le_of_lt (kT ha))
    kap := by rw [ek]; exact fun a ha => ⟨Nat.le_of_lt (kT ha), fun y hy => out (r := wd a) (h.wb a (kA ha)) hy⟩
    ap := by rw [ek]; exact (List.pairwise_append.mp h.ww).1
    rt := fun c hc => by rw [ek]; exact rtOk h κ (List.mem_append_left _ (own1 hc))
    d88 := fun y hy => ownB h κ (r := iv 0x10000D88) (h.rb _ d8).1 (h.rb _ d8).2 hy (by decide)
    fix := fun x hx => by
      rw [ek]
      obtain ⟨r, hr, t⟩ := sysOf h (x := x) (hx.imp_right .inl)
      obtain ⟨o1, o2, o3⟩ := out (h.sb r hr) t (κ := κ)
      exact ⟨o1, o2, o3, fun a ha b => dj_ok (h.wr a (List.mem_append_left _ ha) r hr) b t⟩ }

/-- **What a collection for all asks of memory is so.** -/
theorem readyS : ReadyS (s.env κ) s.geo s.PLo s.ALo s.M s.va s.tp := by
  have n := h.n; unfold NumsA at n
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h.who
  have u := u_eq h
  have ek := kw_eq h; have ex := xws_eq h; have eo := o_eq h; have ea := ac_eq h; have ew := xw_eq h
  have bn := band h
  have xT : ∀ {a}, a ∈ s.xA → a.toNat + 8 < 2 ^ 64 := fun q => h.wt _ (List.mem_append_right _ (List.mem_append_left _ q))
  exact
  { toRdy := rdy h κ
    on := g1, first := by rw [u], cpu := by rw [u]
    still := by rw [eo]; exact fun k hk n => h.still k hk n
    sbr := by rw [eo, u]; rw [g3] at g7; exact g7
    wt := by rw [eo]; exact h.z (s.tb + 200) (by simp [zeroA])
    ar := by
      rw [ea]
      by_cases c : s.arU
      · have la : s.g.la = (read64 s.M (s.ac + 0xBC00)).toNat := by show (if s.arU then _ else _) = _; rw [ite_eq_left c]
        have lb : s.g.lb = (read64 s.M (s.ac + 0xBC08)).toNat := by show (if s.arU then _ else _) = _; rw [ite_eq_left c]
        rw [ite_eq_left (show Rcx.arU s.ac s.M from c)]
        refine ⟨⟨?_, ?_⟩, ⟨by show s.pb ≤ s.g.la; omega, by show s.g.lb ≤ s.pe; omega⟩, Nat.dvd_of_mod_eq_zero (by show (s.g.la - s.pb) % 128 = 0; omega), Nat.dvd_of_mod_eq_zero (by show (s.g.lb - s.g.la) % 1024 = 0; omega)⟩
        · show _ = UInt64.ofNat s.g.la; rw [la, UInt64.ofNat_toNat]
        · show _ = UInt64.ofNat s.g.lb; rw [lb, UInt64.ofNat_toNat]
      · rw [ite_eq_right (show ¬ Rcx.arU s.ac s.M from c)]
        show (if s.arU then _ else _) = if s.arU then _ else _
        rw [ite_eq_right c, ite_eq_right c]
    pk := by
      rw [eo, o_np]; intro j hj q
      rw [o_ps] at q ⊢
      have e : s.PL j = wl s.A s.g (s.pq j).toNat ((s.pq j).toNat - (s.ps j).toNat) (s.ps j).toNat := by unfold PL; rw [ite_eq_right q]; rfl
      exact wl0 e (h.pk j hj q)
    ak := by
      rw [eo, ea]; intro a
      have a : s.anA := o_an.mp a
      have e : s.AL = wl s.A s.g s.a1 (s.a1 - s.a0) s.a0 := by unfold AL; rw [ite_eq_left a]; rfl
      have := wl0 e (h.ak a)
      unfold a0 a1 at this; rw [bn] at this; exact this
    tb4 := by rw [eo]; exact g6
    z1 := fun q => by
      have q : (s.fr ≤ 0 ∧ 0 < s.fr + s.sz) ∨ (s.ts ≤ 0 ∧ 0 < s.te) ∨ (s.g.la ≤ 0 ∧ 0 < s.g.lb) := q
      omega
    xap := by rw [ek, ex]; exact h.ww
    xO := by rw [ex]; exact fun w hw => wdOk h κ (xT hw) (h.wb w (List.mem_append_right _ hw)) (h.xs w hw)
    kO := by
      rw [eo, ek]; intro w hw
      have hw := ko hw
      obtain ⟨k1, k2, k3⟩ := h.kb w hw
      exact ⟨wdOk h κ (h.kt w hw) k1 k2, fun y hy => ⟨fun a ha b => dj_ok (k3 a (List.mem_append_left _ ha)) hy b, fun b => dj_ok (k3 0x10000FC8 (List.mem_append_right _ (.head _))) hy b⟩⟩
    kX := by
      rw [eo, ew, u]; intro w hw y hy a ha b
      exact dj_ok (h.kx w (kp hw) a ha) hy b
    rO := by rw [eo, ek]; exact fun c hc => rtOk h κ (List.mem_append_right _ (oth hc))
    rX := by
      rw [eo, ex]; intro c hc y y1 y2
      have hc : c ∈ s.rL := hc.elim (fun q => List.mem_append_left _ (own1 q)) fun q => List.mem_append_right _ (oth q)
      exact ⟨fun w hw b => dj_ok (h.rw c hc w (List.mem_append_left _ (List.mem_append_right _ hw))) ⟨y1, y2⟩ b, fun w hw b => dj_ok (h.rw c hc w (List.mem_append_right _ (ko hw))) ⟨y1, y2⟩ b⟩
    fixS := fun x hx a ha b => by
      rw [ew, u] at ha
      obtain ⟨r, hr, t⟩ := sysOf h (x := x) (hx.imp_right .inl)
      exact dj_ok (h.wr a (List.mem_append_right _ ha) r hr) b t }

/-! ## The room -/

omit h in
theorem pt_ok {w : UInt64} {x : Nat} {k : Bool} (q : s.ptB s.g w.toNat = true) (p : Isp s.geo s.M w x k) : x ∈ s.S := by
  have e := p.eq; have a := p.al
  have t : w.toNat / 16 * 16 = x ∧ (w.toNat % 16 = 1 ∨ w.toNat % 16 = 9) ∧ decide (w.toNat % 16 = 1) = k := by
    cases k <;> simp only [tg, Bool.false_eq_true, if_false, if_true] at e
    · exact ⟨by omega, by omega, decide_eq_false (by omega)⟩
    · exact ⟨by omega, by omega, decide_eq_true (by omega)⟩
  obtain ⟨t1, t2, t3⟩ := t
  unfold ptB at q; dsimp only at q
  rw [t1, t3, if_pos ⟨t2, show (s.g.lo ≤ x ∧ x < s.g.hi) ∨ (s.g.la ≤ x ∧ x < s.g.lb) from p.src⟩, show bt s.M s.g.b s.g.pb x = true from p.start, show bt s.M s.g.c s.g.pb x = k from p.kind] at q
  exact Std.HashSet.contains_iff_mem.mp (by simpa using q)

/-- **And there is room**, at a machine with this memory and these registers. -/
theorem fitS {m : A64proof.A} (m1 : m.mem = s.M) (m2 : m.sp = s.sp) (m3 : ∀ i, i < 31 → m.reg i = s.reg i) : FitS (s.env κ) s.geo s.PLo s.ALo s.M s.va s.tp m := by
  have n := h.n; unfold NumsA at n
  have eo := o_eq h
  refine ⟨.inr fun l nd hl => ?_, fun x k i y j t v hi sw q => ?_, fun c hc x k q => ?_, fun i hi x k q => ?_, fun i hi l x k q => ?_⟩
  · have e1 : (l.map fun a => szs s.M a.1 a.2) = (l.map (·.1)).map (s.szB s.g) := by
      rw [List.map_map]; exact List.map_congr_left fun a ha => sz_at (hl a ha).1
    rw [e1]
    refine Nat.le_trans (sum_sub _ _ s.S.toList (List.pairwise_map.mpr nd) fun x hx => ?_) (Nat.le_trans h.sm (by show s.sz ≤ s.te - s.ts; have e : s.te = s.ts + s.sz := rfl; omega))
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact Std.HashSet.mem_toList.mpr (hl a ha).2
  · have c := h.sl x (Std.HashSet.mem_toList.mpr v)
    unfold clB at c; dsimp only at c
    have z := sz_at t; unfold zAt at z
    have sx : szs s.M x k % 16 = 0 := szs16 _ _ _
    have c := List.all_eq_true.mp c i (List.mem_range.mpr (by rw [← z]; omega))
    rw [show bt s.M s.g.c s.g.pb x = k from t.kind, lk_of sw] at c
    exact pt_ok (by simpa using c) q
  · rw [m1] at q; rw [eo] at hc
    exact pt_ok (h.sr c (hc.elim (fun q => List.mem_append_left _ (own1 q)) fun q => List.mem_append_right _ (oth q))) q
  · have k := (by decide : ∀ i, i < 28 → frO.getD i 0 ∈ frS ∧ frO.getD i 0 < 31) i hi
    rw [m3 _ k.2] at q; exact pt_ok (h.sg _ k.1) q
  · rw [m1, m2] at q
    rw [m2] at l
    have l : s.sp.toNat - 304 + 8 * i < s.hi := l
    refine pt_ok (h.sk _ ?_ l) q
    rcases hi with hi | hi
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i - 38, List.mem_range.mpr (by omega), by omega⟩)
omit h

/-- **Yes means ready.** -/
theorem okS_sound (h : s.okS = true) : (s.env κ).Ok ∧ ReadyS (s.env κ) s.geo s.PLo s.ALo s.M s.va s.tp ∧
    ∀ m : A64proof.A, m.mem = s.M → m.sp = s.sp → (∀ i, i < 31 → m.reg i = s.reg i) → FitS (s.env κ) s.geo s.PLo s.ALo s.M s.va s.tp m :=
  ⟨envOk (okA s h) κ, readyS (okA s h) κ, fun _ m1 m2 m3 => fitS (okA s h) κ m1 m2 m3⟩

/-- The machine at the call. -/
theorem atGc (h : s.okS = true) {base : Nat} {a : UInt64} {m : A64proof.A} (m1 : m.mem = s.M) (m2 : m.sp = s.sp) (m3 : ∀ i, i < 31 → m.reg i = s.reg i) (m4 : m.tp = s.tp) (m5 : m.pc = a)
    (r28 : s.reg 28 = a) (r18 : s.reg 18 = 0x10000000) (r24 : s.reg 24 = s.va) (r25 : s.reg 25 ≠ 0) (r30 : ∃ b, (s.reg 30).toNat = base + 4 * b) : AtGc (s.env κ) base a s.M s.va s.tp m := by
  have n := (okA s h).n; unfold NumsA at n
  exact
  { pc := m5, r28 := (m3 28 (by decide)).trans r28, r18 := (m3 18 (by decide)).trans r18, low := by rw [m2]; show s.lo ≤ _; omega, top := by rw [m2]; show _ ≤ s.hi; omega
    r24 := (m3 24 (by decide)).trans r24, heap := fun _ _ => by rw [m1], cfg := fun _ _ => by rw [m1]; rfl, al := by rw [m2]; omega, tp := m4
    r30 := by rw [m3 30 (by decide)]; exact r30, r25 := by rw [m3 25 (by decide)]; exact r25 }

/-- **The collector, called there, comes back** with all that could be got at moved, by the caller or by a stopped thread. -/
theorem okS_run (h : s.okS = true) {code : List UInt32} {base : Nat} {a : UInt64} (hc : CollAtS code base a) {m : A64proof.A} {l : List KEv}
    (m1 : m.mem = s.M) (m2 : m.sp = s.sp) (m3 : ∀ i, i < 31 → m.reg i = s.reg i) (m4 : m.tp = s.tp) (m5 : m.pc = a)
    (r28 : s.reg 28 = a) (r18 : s.reg 18 = 0x10000000) (r24 : s.reg 24 = s.va) (r25 : s.reg 25 ≠ 0) (r30 : ∃ b, (s.reg 30).toNat = base + 4 * b) :
    GoesK κ code base m l fun m' l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧
      ∃ ρ q p, SweptS (rcxS (s.env κ) s.geo s.PLo s.ALo m s.M code base a (κ l.length).ret) (acW s.M s.tp) m m' ρ q p := by
  have o := okA s h
  have A := atGc κ h m1 m2 m3 m4 m5 r28 r18 r24 r25 r30
  have R := readyS o κ
  exact readyS_run hc A R ((fitS o κ m1 m2 m3).fits A R)

/-- The heap is in one space or the other, the arena empty after the first collection; and the thread's window stays. -/
def sps (G : Geo) (tp : UInt64) : Prop := tp = s.tp ∧ (G = s.geo ∨ G = s.geo.em ∨ G = s.geo.em.em)
theorem sps_em : Both (fun _ _ => False) s.sps s.tp where
  own _ _ h := h.elim
  all := by
    rintro _ _ ⟨rfl, rfl | rfl | rfl⟩
    · exact ⟨rfl, rfl, .inr (.inl rfl)⟩
    · exact ⟨rfl, rfl, .inr (.inr rfl)⟩
    · exact ⟨rfl, rfl, .inr (.inl (Geo.em_em _))⟩

/-- **One check is enough.**  The collection leaves the heap ready for the next, with room for whatever there is (`AliveS`).  So it is after every collection of a run of the program that starts there, `gc n` being number `n`,
if the other threads stay stopped and write none of the words that `ReadyS` is about; whether the program's own steps keep it so in between, `AliveS.opM` and the others say. -/
theorem okS_lasts (h : s.okS = true) {code : List UInt32} {base : Nat} {a : UInt64} (hc : CollAtS code base a) {m : A64proof.A} {l : List KEv}
    (m1 : m.mem = s.M) (m2 : m.sp = s.sp) (m3 : ∀ i, i < 31 → m.reg i = s.reg i) (m4 : m.tp = s.tp) (m5 : m.pc = a)
    (r28 : s.reg 28 = a) (r18 : s.reg 18 = 0x10000000) (r24 : s.reg 24 = s.va) (r25 : s.reg 25 ≠ 0) (r30 : ∃ b, (s.reg 30).toNat = base + 4 * b) :
    GoesK κ code base m l fun m' l' => AliveS (s.env κ) s.sps m'.mem (m'.reg 24) (m'.reg 25) s.tp ∧
      ∀ k n, let gc := ((s.env κ).stX (either (s.env κ) (fun _ _ => False) s.sps code base a) code base k a m' l').gc n; AliveS (s.env κ) s.sps gc.mem gc.va gc.vl s.tp := by
  have A := atGc κ h m1 m2 m3 m4 m5 r28 r18 r24 r25 r30
  refine (okS_run κ h hc m1 m2 m3 m4 m5 r28 r18 r24 r25 r30).mono fun m' l' ⟨_, ρ, q, p, S⟩ => ?_
  have L : AliveS (s.env κ) s.sps m'.mem (m'.reg 24) (m'.reg 25) s.tp := .swept ⟨rfl, .inr (.inl rfl)⟩ A (readyS (okA s h) κ) S
  have t : m'.tp = s.tp := S.fx.1.trans m4
  refine ⟨L, fun k n => ?_⟩
  have := st_alv (E := s.env κ) (H := fun _ _ => False) (HS := s.sps) (code := code) (base := base) (k := k) (a := a) (m0 := m') (l0 := l') (by rw [t]; exact sps_em) (.inr (by rw [t]; exact L)) n
  rw [t] at this
  exact this.elim (fun ⟨_, f, _⟩ => f.elim) id
end SnapA
end A64proof.Start
