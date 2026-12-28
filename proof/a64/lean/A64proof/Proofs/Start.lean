import A64proof.Start
import A64proof.Proofs.ReadyOn

/-!
# The check of a program's start means what it says

`Snap.ok_sound`: if `Snap.ok` says yes, the process is one that the theorems are about (`Env.Ok`) and its heap is ready, the allocation limit where a collection puts it (`Alive`).
`Snap.alive`: then the heap is ready after every collection of a run from there.
`Snap.bind_alive`: if `Snap.bindOk` says yes too, it stays ready while the program gives the first thread's bindings their block and binds up to `n` variables there.
-/
namespace A64proof.Start
open Mvmproof A64proof Gcr
attribute [local instance] anyLoc

theorem dj_ok {a b : Iv} (h : dj a b = true) {y : Nat} (h1 : a.1 ≤ y ∧ y < a.2) (h2 : b.1 ≤ y ∧ y < b.2) : False := by
  have := of_decide_eq_true h; omega
theorem pw_ok : ∀ {l : List Iv}, pw l = true → l.Pairwise fun a b => dj a b = true
  | [], _ => .nil
  | a :: l, h => by
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (fun b hb => List.all_eq_true.mp h1 b hb) (pw_ok h2)
theorem cross_ok {l l' : List Iv} (h : cross l l' = true) {a b : Iv} (ha : a ∈ l) (hb : b ∈ l') : dj a b = true := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
theorem zr_ok {M : Nat → UInt8} : ∀ {n a : Nat}, zr M a n = true → ∀ y, a ≤ y → y < a + n → M y = 0
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, a, h, y, h1, h2 => by
    unfold zr at h; split at h
    · rename_i e
      by_cases c : y = a
      · rw [c]; exact e
      · exact zr_ok h y (by omega) (by omega)
    · cases h

/-! ## The process -/

namespace Snap
variable (s : Snap)

/-- The bitmaps are the program's own bytes, as in `Runs.opM`. -/
def env (κ : Nat → Ans) : Env where
  lo := s.lo
  hi := s.hi
  T x := Cfg x ∨ Hw s.tp x ∨ Hs s.tp x
  C _ := False
  H _ := False
  fs := s.tp
  g := s.M
  kern := κ
/-- No lock arena, and both spaces covered. -/
def geo : Geo := { pb := s.pb, pe := s.te, b := s.b, c := s.c, lo := s.fr, hi := s.fr + s.sz, ts := s.ts, te := s.te, la := s.te, lb := s.te }
/-- The heap is in one space or the other, and the thread's window stays. -/
def two (G : Geo) (tp : UInt64) : Prop := tp = s.tp ∧ (G = s.geo ∨ G = s.geo.sw)

/-- What `partsK` says. -/
structure KOk (k : List UInt64) : Prop where
  kt : ∀ a ∈ k, a.toNat + 8 < 2 ^ 64
  kk : (k.map wd).Pairwise fun a b => dj a b = true
  kb : ∀ a ∈ k, ∀ b ∈ s.big, dj (wd a) b = true
  ks : ∀ a ∈ k, a ∉ cfg → ∀ b ∈ s.sys, dj (wd a) b = true
  kw : ∀ a ∈ k.take 11, ∀ b ∈ s.sys, dj (wd a) b = true
  rb : ∀ a ∈ fix, (∀ b ∈ s.big, dj (wd a) b = true) ∧ (∀ b ∈ s.sys, dj (wd a) b = true) ∧ ∀ b ∈ k, dj (wd a) (wd b) = true
structure Ok : Prop extends s.KOk s.kws where
  n : s.Nums
  z : ∀ a ∈ s.zeros, read64 s.M a = 0
  x : slt 0 (s.w (268435600 + s.tp) + 18446744073709551615) = false
  h : s.hb = 0 ∨ slt 0 (s.w (268435456 + s.hb + 3160)) = false
  big : (low :: s.big).Pairwise fun a b => dj a b = true
  sb : ∀ a ∈ s.sys, ∀ b ∈ s.big, dj a b = true
  sc : ∀ a ∈ s.sys.take 5, ∀ b ∈ s.sys.drop 5, dj a b = true
  m1 : ∀ y, s.b ≤ y → y < s.b + s.len → s.M y = 0
  m2 : ∀ y, s.c ≤ y → y < s.c + s.len → s.M y = 0

theorem k_ok {k : List UInt64} (h : (s.partsK k).all (·.2) = true) : s.KOk k := by
  simp only [partsK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h7, h8, h9, h10, h11, h12⟩ := h
  have M := fun (l : List UInt64) a (h : a ∈ l) => List.mem_map_of_mem (f := wd) h
  refine ⟨fun a ha => of_decide_eq_true (List.all_eq_true.mp h7 a ha), pw_ok h8, fun a ha b hb => cross_ok h9 (M _ _ ha) hb, fun a ha n b hb => ?_, fun a ha b hb => cross_ok h11 (M _ _ ha) hb, fun a ha => ?_⟩
  · have := List.all_eq_true.mp h10 a ha
    rcases Bool.or_eq_true_iff.mp this with c | c
    · exact absurd (List.contains_iff_mem.mp c) n
    · exact List.all_eq_true.mp c b hb
  · have k := fun b hb => cross_ok (b := b) h12 (M _ _ ha) hb
    exact ⟨fun b hb => k b (by simp [hb]), fun b hb => k b (by simp [hb]), fun b hb => k _ (List.mem_append.mpr (.inr (M _ _ hb)))⟩

theorem ok_ok (h : s.ok = true) : s.Ok := by
  simp only [ok, parts, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2, ⟨h3, h4⟩, h5, h6, h6'⟩, hk⟩, h13, h14⟩ := h
  exact { k_ok s hk with
    n := of_decide_eq_true h1, z := fun a ha => by simpa using List.all_eq_true.mp h2 a ha, x := by simpa using h3, h := by simpa using h4, big := pw_ok h5
    sb := fun a ha b hb => cross_ok h6 ha hb, sc := fun a ha b hb => cross_ok h6' ha hb, m1 := zr_ok h13, m2 := zr_ok h14 }

/-! ## What it says -/

variable {s}
variable (h : s.Ok)
include h

omit h in
theorem cfgOf {x : UInt64} (hx : Cfg x) : ∃ r ∈ s.sys.take 5, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  have xl := x.toNat_lt
  have k : ∀ {a : UInt64} {n : Nat}, (x - a).toNat < n → a.toNat + n < 2 ^ 64 → a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := fun {a n} h l => by rw [toNat_sub] at h; omega
  rcases hx with h | h | h
  · exact ⟨(0x10000CE0, 0x10000CF8), by simp [sys], k h (by decide)⟩
  · exact ⟨(0x10000DB8, 0x10000DBC), by simp [sys], k h (by decide)⟩
  · unfold NotCfg at h
    simp only [Classical.not_forall] at h
    obtain ⟨cfg, hc, h⟩ := h
    have h := Nat.lt_of_not_le h
    rcases hc with rfl | rfl | rfl
    · exact ⟨(0x10000E00, 0x10000E08), by simp [sys], k h (by decide)⟩
    · exact ⟨(0x10000E18, 0x10000E20), by simp [sys], k h (by decide)⟩
    · exact ⟨(0x10000E40, 0x10000E48), by simp [sys], k h (by decide)⟩

theorem hanOf {x : UInt64} (hx : Hw s.tp x ∨ Hs s.tp x) : ∃ r ∈ s.sys.drop 5, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  have tl : s.tp.toNat < 2 ^ 63 := by have := h.n; unfold Nums at this; omega
  have xl := x.toNat_lt
  have g : ∀ n m e : Nat, n < 2 ^ 62 → m < 2 ^ 62 → e = n + m → (x - (s.tp + UInt64.ofNat n)).toNat < m → s.tp.toNat + n ≤ x.toNat ∧ x.toNat < s.tp.toNat + e := fun n m e hn hm he q => by
    rw [toNat_sub, toNat_add, UInt64.toNat_ofNat'] at q; omega
  rcases hx with (h | h) | (h | h)
  · exact ⟨(s.tp.toNat + 0x10000180, s.tp.toNat + 0x10000198), by simp [sys], g _ _ _ (by decide) (by decide) (by decide) h⟩
  · exact ⟨(s.tp.toNat + 0x10010000, s.tp.toNat + 0x10010FF8), by simp [sys], g _ _ _ (by decide) (by decide) (by decide) h⟩
  · exact ⟨(s.tp.toNat + 0x1000FFF0, s.tp.toNat + 0x1000FFF8), by simp [sys], g _ _ _ (by decide) (by decide) (by decide) h⟩
  · exact ⟨(s.tp.toNat + 0x10000C10, s.tp.toNat + 0x10000C28), by simp [sys], g _ _ _ (by decide) (by decide) (by decide) h⟩

theorem sysOf {x : UInt64} (hx : Cfg x ∨ Hw s.tp x ∨ Hs s.tp x) : ∃ r ∈ s.sys, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  rcases hx with q | q
  · obtain ⟨r, hr, t⟩ := cfgOf (s := s) q; exact ⟨r, List.mem_of_mem_take hr, t⟩
  · obtain ⟨r, hr, t⟩ := hanOf h q; exact ⟨r, List.mem_of_mem_drop hr, t⟩

/-- In the heap, a bitmap, or the stack with what is below it. -/
theorem bigs {y : Nat} (hy : s.geo.H y ∨ s.geo.In y ∨ (s.lo ≤ y + 352 ∧ y ≤ s.hi)) : ∃ r ∈ s.big, r.1 ≤ y ∧ y < r.2 := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, -⟩ := h.n
  rcases hy with q | (q | q) | q
  · refine ⟨(s.fr, s.te), by simp [big], ?_⟩
    have q : (s.fr ≤ y ∧ y < s.fr + s.sz) ∨ (s.ts ≤ y ∧ y < s.te) ∨ (s.te ≤ y ∧ y < s.te) := q
    have e : s.te = s.ts + s.sz := rfl
    exact ⟨by omega, by omega⟩
  · exact ⟨(s.b, s.b + s.len), by simp [big], q⟩
  · exact ⟨(s.c, s.c + s.len), by simp [big], q⟩
  · exact ⟨(s.lo - 352, s.hi + 1), by simp [big], by omega, by omega⟩

/-- What is apart from the big ones. -/
theorem out {r : Iv} (hr : ∀ b ∈ s.big, dj r b = true) {y : Nat} (hy : r.1 ≤ y ∧ y < r.2) {κ : Nat → Ans} : ¬ s.geo.H y ∧ ¬ s.geo.In y ∧ ¬ Env.Sb (s.env κ) y := by
  have k : ¬ (s.geo.H y ∨ s.geo.In y ∨ (s.lo ≤ y + 352 ∧ y ≤ s.hi)) := fun q => by
    obtain ⟨b, hb, e⟩ := bigs h q; exact dj_ok (hr b hb) hy e
  exact ⟨fun q => k (.inl q), fun q => k (.inr (.inl q)), fun q => k (.inr (.inr ⟨q.1, Nat.le_of_lt q.2⟩))⟩

theorem bigP : dj low (s.fr, s.te) = true ∧ dj low (s.b, s.b + s.len) = true ∧ dj low (s.c, s.c + s.len) = true ∧ dj low (s.lo - 352, s.hi + 1) = true ∧
    dj (s.fr, s.te) (s.b, s.b + s.len) = true ∧ dj (s.fr, s.te) (s.c, s.c + s.len) = true ∧ dj (s.fr, s.te) (s.lo - 352, s.hi + 1) = true ∧
    dj (s.b, s.b + s.len) (s.c, s.c + s.len) = true ∧ dj (s.b, s.b + s.len) (s.lo - 352, s.hi + 1) = true ∧ dj (s.c, s.c + s.len) (s.lo - 352, s.hi + 1) = true := by
  have := h.big
  simp only [big, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, and_true, List.Pairwise.nil] at this
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7⟩, ⟨a8, a9⟩, a10⟩ := this
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

theorem heapIv {y : Nat} (q : s.geo.H y) : s.fr ≤ y ∧ y < s.te := by
  obtain ⟨n0, n1, n2, -⟩ := h.n
  have q : (s.fr ≤ y ∧ y < s.fr + s.sz) ∨ (s.ts ≤ y ∧ y < s.te) ∨ (s.te ≤ y ∧ y < s.te) := q
  have e : s.te = s.ts + s.sz := rfl
  omega

theorem geoOk : s.geo.Ok := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, a1, a2, a3, a4, a5, a6, -⟩ := h.n
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := bigP h
  have e : s.te = s.ts + s.sz := rfl
  refine ⟨⟨by show s.te < _; omega, by show s.b + s.len < _; omega, by show s.c + s.len < _; omega, ?_⟩, fun y q => ?_, fun y q => ⟨fun l => dj_ok p1 l (heapIv h q), fun i => ?_⟩, fun y i l => ?_, .inl n2,
    .inl (by show s.fr + s.sz ≤ s.te; omega), .inl (Nat.le_refl _), ?_, ⟨Nat.le_add_right _ _, by show s.ts ≤ s.te; omega, Nat.le_refl _⟩, ?_⟩
  · exact of_decide_eq_true p8
  · have := heapIv h q; exact ⟨Nat.le_trans n1 this.1, this.2⟩
  · rcases i with i | i
    · exact dj_ok p5 (heapIv h q) i
    · exact dj_ok p6 (heapIv h q) i
  · rcases i with i | i
    · exact dj_ok p2 l i
    · exact dj_ok p3 l i
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine Nat.dvd_of_mod_eq_zero ?_
    · exact a2
    · show (s.fr + s.sz) % 16 = 0; omega
    · exact a3
    · show s.te % 16 = 0; omega
    · show s.te % 16 = 0; omega
    · show s.te % 16 = 0; omega
    · exact a1
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show s.fr < _; omega
    · show s.fr + s.sz < _; omega
    · show s.te < _; omega
    · show s.te < _; omega

theorem kept : Kept s.geo s.M s.va.toNat := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, a1, a2, a3, a4, a5, a6, v1, v2, v3, -⟩ := h.n
  have ho := geoOk h
  have e : s.te = s.ts + s.sz := rfl
  have cl : ∀ k z, s.geo.H z → Gcr.bitAt s.M (s.geo.base k) s.geo.pb z = false := fun k z hz => by
    have c := ho.cov z hz
    have z0 : s.M (s.geo.base k + gr s.geo.pb z / 8) = 0 := by
      rcases in_byte (B := s.geo.toBm) k c.1 c.2 with q | q
      · exact h.m1 _ q.1 q.2
      · exact h.m2 _ q.1 q.2
    unfold Gcr.bitAt; rw [z0]; simp
  have no : ∀ x k, ¬ Sta s.geo s.M x k := fun x k t => by
    have := cl false x (t.src.elim .inl fun q => .inr (.inr q))
    exact absurd (t.start.symm.trans this) (by decide)
  exact ⟨⟨fun x k t => (no x k t).elim, fun x k _ _ t => (no x k t).elim, fun x k t => (no x k t).elim, fun k z h1 h2 => cl k z (.inr (.inl ⟨h1, h2⟩)), v2,
    by show (s.va.toNat - s.fr) + (s.te - s.te) ≤ s.te - s.ts ∨ _; omega, by show s.te < _; omega, fun x k _ _ _ t => (no x k t).elim⟩, fun k z h1 h2 => cl k z (.inl ⟨Nat.le_trans v1 h1, h2⟩), v1, v3, fun _ => trivial⟩

variable (κ : Nat → Ans)

/-- **The process** is one that the theorems are about. -/
theorem envOk : (s.env κ).Ok where
  hi := by have := h.n; unfold Nums at this; show s.hi < _; omega
  cfg _ q := .inl q
  apart x q := by
    obtain ⟨r, hr, t⟩ := sysOf h q
    have := of_decide_eq_true (h.sb r hr (s.lo - 352, s.hi + 1) (by simp [big]))
    show x.toNat < s.lo ∨ s.hi ≤ x.toNat
    dsimp only at this; omega
  tab q := absurd (h.z 0x10000CE0 (by simp [zeros])) q
  bitsT _ q := q.elim
  hT x q := ⟨.inr q, fun c => by
    obtain ⟨r, hr, t⟩ := cfgOf (s := s) c
    obtain ⟨r', hr', t'⟩ := hanOf h q
    exact dj_ok (h.sc r hr r' hr') t t'⟩
  bits _ _ _ _ q := q.elim

/-- A byte of a place apart from all of these is the program's own. -/
theorem ownB {r : Iv} (h1 : ∀ b ∈ s.big, dj r b = true) (h2 : ∀ b ∈ s.sys, dj r b = true) {y : Nat} (hy : r.1 ≤ y ∧ y < r.2) (l : r.2 ≤ 2 ^ 64) : (s.env κ).O (UInt64.ofNat y) := by
  have ey : (UInt64.ofNat y).toNat = y := on (by omega)
  have o := (out h h1 hy (κ := κ)).2.2
  refine ⟨?_, fun q => ?_⟩
  · rw [ey]; show y < s.lo ∨ s.hi ≤ y; have o : ¬ (s.lo ≤ y + 352 ∧ y < s.hi) := o; omega
  · obtain ⟨b, hb, t⟩ := sysOf h q; rw [ey] at t; exact dj_ok (h2 b hb) hy t

omit h κ in
theorem fx : ∀ c ∈ fixR, ∃ a ∈ fix, a.toNat = c ∧ c % 8 = 0 ∧ c + 8 < 2 ^ 64 := fun c hc => by
  simp only [fixR, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x10000FA0, by simp [fix], rfl, by omega, by omega⟩
  · exact ⟨0x10000FB0, by simp [fix], rfl, by omega, by omega⟩
  · exact ⟨0x10000080, by simp [fix], rfl, by omega, by omega⟩
  · exact ⟨0x10000088, by simp [fix], rfl, by omega, by omega⟩
  · exact ⟨0x10000148, by simp [fix], rfl, by omega, by omega⟩
  · exact ⟨0x10000170, by simp [fix], rfl, by omega, by omega⟩
  · exact ⟨0x10000FD0, by simp [fix], rfl, by omega, by omega⟩
  · exact ⟨0x10000D88, by simp [fix], rfl, by omega, by omega⟩

omit h κ in
/-- By their place in the list the others are none of the config words. -/
theorem KOk.ncf {hb : UInt64} (h : s.KOk (s.kwsAt hb)) : ∀ i x, (s.kwsAt hb)[i]? = some x → i ≠ 18 → i ≠ 19 → i ≠ 20 → x ∉ cfg := fun i x q i1 i2 i3 m => by
  have P := List.pairwise_iff_getElem.mp h.kk
  obtain ⟨l, q⟩ := List.getElem?_eq_some_iff.mp q
  have l' : i < ((s.kwsAt hb).map wd).length := by rw [List.length_map]; exact l
  have ei : ((s.kwsAt hb).map wd)[i] = wd x := by rw [List.getElem_map, q]
  have go : ∀ j (hj : j < ((s.kwsAt hb).map wd).length), i ≠ j → ((s.kwsAt hb).map wd)[j] = wd x → False := fun j hj ne ej => by
    have b : (wd x).1 ≤ x.toNat ∧ x.toNat < (wd x).2 := ⟨Nat.le_refl _, by show _ < x.toNat + 8; omega⟩
    rcases Nat.lt_or_gt_of_ne ne with c | c
    · have := P i j l' hj c; rw [ei, ej] at this; exact dj_ok this b b
    · have := P j i hj l' c; rw [ei, ej] at this; exact dj_ok this b b
  simp only [cfg, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact go 18 (by rw [List.length_map]; exact of_decide_eq_true rfl) i1 rfl
  · exact go 19 (by rw [List.length_map]; exact of_decide_eq_true rfl) i2 rfl
  · exact go 20 (by rw [List.length_map]; exact of_decide_eq_true rfl) i3 rfl

omit h κ in
/-- `Snap.kws` are the collector's words. -/
theorem kw_eq (hg : readZ s.M 0x10000FF8 4 = 0) : Gcr.kws s.M s.tp = s.kws := by show kwL (useW s.M s.tp) _ _ = _; rw [use_1 hg]; rfl

/-- **Its heap is ready.** -/
theorem ready : Ready (s.env κ) s.geo s.M s.va s.tp := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, a1, a2, a3, a4, a5, a6, v1, v2, v3, v4, b1, b2, b3, b4, b5, b6, b7⟩ := h.n
  have e : s.te = s.ts + s.sz := rfl
  have ho := geoOk h
  have rw1 : ∀ {c}, Rw s.M s.tp c → c ∈ fixR := fun {c} q => by
    rcases q with q | ⟨i, hi, _⟩ | ⟨i, hi, _⟩
    · exact q
    · have e : (rootsAt s.M s.tp).xn = 0 := by
        have x : slt 0 (rootsAt s.M s.tp).xw = false := h.x
        unfold Rcx.xn nn; rw [x]; split <;> rfl
      rw [e] at hi; exact absurd hi (Nat.not_lt_zero _)
    · have e : (rootsAt s.M s.tp).hn = 0 := by
        unfold Rcx.hn
        rcases h.h with q | q
        · exact ite_eq_left q
        · have x : slt 0 (rootsAt s.M s.tp).hw = false := q
          unfold nn; rw [x]; split <;> rfl
      rw [e] at hi; exact absurd hi (Nat.not_lt_zero _)
  have ofN : ∀ x : UInt64, UInt64.ofNat x.toNat = x := fun _ => UInt64.ofNat_toNat
  have sumN : ∀ a b : UInt64, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat := fun a b q => by rw [toNat_add]; omega
  have z := h.z
  simp only [zeros, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at z
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12⟩ := z
  have c88 : sarW (read64 s.M 0x10000C88) 1 = 0 := by rw [z11]; rfl
  have nz : ∀ n : Nat, 0 < n → n < 2 ^ 64 → (0 : UInt64) ≠ UInt64.ofNat n := fun n p l q => by
    have := congrArg UInt64.toNat q; rw [on l] at this; have e0 : (0 : UInt64).toNat = 0 := rfl; omega
  have g0 : readZ s.M 0x10000FF8 4 = 0 := by
    have : readZ s.M 0x10000FF8 4 = readZ (fun _ => 0) 0x10000FF8 4 := gate_of (z5.trans (by decide))
    exact this.trans (by decide)
  have u : useW s.M s.tp = .one := use_1 g0
  have ek := kw_eq (s := s) g0
  exact
  { ok := ho, kept := kept h
    mine := fun y q => by
      have ly : y < 2 ^ 64 := by
        rcases q with q | q | q
        · have := heapIv h q; omega
        · have : y < s.b + s.len := q.2; omega
        · have : y < s.c + s.len := q.2; omega
      have ey : (UInt64.ofNat y).toNat = y := on ly
      refine ⟨?_, fun t => ?_⟩
      · rw [ey]; show y < s.lo ∨ s.hi ≤ y
        obtain ⟨-, -, -, -, -, -, p7, -, p9, p10⟩ := bigP h
        have k : ¬ (s.lo - 352 ≤ y ∧ y < s.hi + 1) := fun k => by
          rcases q with q | q | q
          · exact dj_ok p7 (heapIv h q) k
          · exact dj_ok p9 q k
          · exact dj_ok p10 q k
        omega
      · obtain ⟨r, hr, t⟩ := sysOf h t
        rw [ey] at t
        obtain ⟨b, hb, u⟩ := bigs h (q.imp_right .inl)
        exact dj_ok (h.sb r hr b hb) t u
    pb := rfl, b := rfl, c := rfl, lo := by rw [u]; rfl, ts := by rw [u]; rfl
    hi := by rw [u]; exact sumN _ _ (by show s.fr + s.sz < _; omega)
    te := by rw [u]; exact sumN _ _ (by show s.ts + s.sz < _; omega)
    whB := .inl ⟨g0, z6, z2⟩
    nf := fun q => absurd g0 q
    cnt := z3, sn := z4
    ft := z7, od := fun _ => z8, old := fun _ => z9, fc := z10
    c88 := fun _ => by rw [c88]; exact ⟨nz _ n0 (by show s.fr < _; omega), nz _ (by show 0 < s.ts; omega) (by show s.ts < _; omega)⟩
    la := rfl
    sz := by show s.te = s.ts + (s.fr + s.sz - s.fr); omega
    pos := by show s.fr < s.fr + s.sz; omega
    te64 := by show s.te < _; omega
    cv := ⟨n1, by show s.fr + s.sz ≤ s.te; omega⟩
    b7 := ⟨n6, n7⟩
    al := ⟨Nat.dvd_of_mod_eq_zero a4, Nat.dvd_of_mod_eq_zero (by show (s.fr + s.sz - s.fr) % 128 = 0; omega)⟩
    tsp := ⟨by show s.pb ≤ s.ts; omega, Nat.le_refl _, Nat.dvd_of_mod_eq_zero a5⟩
    sb := by rw [u]; rfl
    s0 := by rw [u]; exact z12
    s1 := b1, s2 := b3, s3 := by show s.hi < _; omega
    stk := fun y h1 h2 => by
      obtain ⟨-, -, -, p4, -, -, p7, -, p9, p10⟩ := bigP h
      have k : s.lo - 352 ≤ y ∧ y < s.hi + 1 := by
        have h1 : s.lo ≤ y + 352 := h1; have h2 : y ≤ s.hi := h2; omega
      exact ⟨fun q => dj_ok p7 (heapIv h q) k, fun q => q.elim (fun q => dj_ok p9 q k) fun q => dj_ok p10 q k, fun q => dj_ok p4 q k⟩
    own := by rw [ek]; exact fun a ha hc y hy => ownB h κ (r := wd a) (h.kb a ha) (h.ks a ha hc) hy (Nat.le_of_lt (h.kt a ha))
    kap := by rw [ek]; exact fun a ha => ⟨Nat.le_of_lt (h.kt a ha), fun y hy => out h (r := wd a) (h.kb a ha) hy⟩
    ap := by
      rw [ek]
      have P := List.pairwise_map.mp h.kk
      exact P.imp fun q => of_decide_eq_true q
    rt := fun c hc => by
      obtain ⟨a, ha, rfl, c1, c2⟩ := fx c (rw1 hc)
      obtain ⟨r1, r2, r3⟩ := h.rb a ha
      refine ⟨c1, c2, fun y y1 y2 => ?_⟩
      obtain ⟨o1, o2, o3⟩ := out h (r := wd a) r1 ⟨y1, y2⟩ (κ := κ)
      rw [ek]
      refine ⟨o1, o2, o3, fun k hk b => dj_ok (r3 k hk) ⟨y1, y2⟩ b, fun x ex q => ?_⟩
      obtain ⟨r, hr, t⟩ := sysOf h (x := x) (q.imp_right .inl)
      rw [ex] at t; exact dj_ok (r2 r hr) ⟨y1, y2⟩ t
    d88 := fun y hy => by
      obtain ⟨r1, r2, -⟩ := h.rb 0x10000D88 (by decide)
      exact ownB h κ (r := wd 0x10000D88) r1 r2 hy (by decide)
    fix := fun x hx => by
      rw [ek]
      obtain ⟨r, hr, t⟩ := sysOf h (x := x) (hx.imp_right .inl)
      obtain ⟨o1, o2, o3⟩ := out h (h.sb r hr) t (κ := κ)
      exact ⟨o1, o2, o3, fun a ha b => dj_ok (h.kw a ha r hr) b t⟩ }

theorem alive1 : Alive (s.env κ) s.two s.M s.va s.vl s.tp :=
  ⟨s.geo, ⟨rfl, .inl rfl⟩, ready h κ, by
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, a1, a2, a3, a4, a5, a6, v1, v2, v3, v4, -, -, -, -, -, -, b7⟩ := h.n
    show s.vl.toNat + rsv (s.fr + s.sz - s.fr) ≤ s.fr + s.sz ∧ s.vl ≠ 0
    rw [Nat.add_sub_cancel_left]; exact ⟨v4, b7⟩⟩
omit h

/-! ## When the program binds -/

variable (s) in
/-- What `partsB` says. -/
structure BOk (hb : UInt64) (n : Nat) : Prop where
  nz : hb ≠ 0 ∧ hb.toNat < 2 ^ 62 ∧ hb.toNat % 8 = 0 ∧ s.tp.toNat < 2 ^ 62 ∧ s.tp.toNat % 8 = 0 ∧ n < 2 ^ 32
  cb : ∀ c ∈ s.cells hb n, ∀ b ∈ s.big, dj c b = true
  cs : ∀ c ∈ s.cells hb n, ∀ b ∈ s.sys, dj c b = true
  c0 : ∀ c ∈ (s.cells hb n).take 1, ∀ a ∈ s.kws, dj c (wd a) = true
  ck : ∀ c ∈ s.cells hb n, ∀ a ∈ s.kwsAt hb, dj c (wd a) = true
  k : s.KOk (s.kwsAt hb)

variable {hb : UInt64} {n : Nat}
theorem b_ok (h : s.bindOk hb n = true) : s.BOk hb n := by
  simp only [bindOk, partsB, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hk⟩ := h
  exact ⟨of_decide_eq_true h1, fun c hc b hb => cross_ok h2 hc hb, fun c hc b hb => cross_ok h3 hc hb, fun c hc a ha => cross_ok h4 hc (List.mem_map_of_mem ha),
    fun c hc a ha => cross_ok h5 hc (List.mem_map_of_mem ha), k_ok s hk⟩

/-- `bwL`'s are among the collector's words, and none of the config words. -/
theorem bw_mem {a : UInt64} (ha : a ∈ bwL hb) : a ∈ s.kwsAt hb := by
  simp only [bwL, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [kwsAt]

theorem swH {G : Geo} (hG : G = s.geo ∨ G = s.geo.sw) {y : Nat} : G.H y ↔ s.geo.H y := by
  rcases hG with rfl | rfl
  · exact Iff.rfl
  · exact Geo.sw_H rfl
theorem swIn {G : Geo} (hG : G = s.geo ∨ G = s.geo.sw) {y : Nat} : G.In y ↔ s.geo.In y := by rcases hG with rfl | rfl <;> exact Iff.rfl

theorem winOk (h : s.Ok) (k : s.KOk (s.kwsAt hb)) {G : Geo} (hG : G = s.geo ∨ G = s.geo.sw) : WinOk (s.env κ) G .one s.tp hb := by
  have nc : ∀ a ∈ bwL hb, a ∉ cfg := fun a ha => by
    simp only [bwL, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact k.ncf 28 _ rfl (by decide) (by decide) (by decide)
    · exact k.ncf 29 _ rfl (by decide) (by decide) (by decide)
  refine ⟨fun a ha y hy => ownB h κ (r := wd a) (k.kb a (bw_mem ha)) (k.ks a (bw_mem ha) (nc a ha)) hy (Nat.le_of_lt (k.kt a (bw_mem ha))),
    fun a ha => ⟨Nat.le_of_lt (k.kt a (bw_mem ha)), fun y hy => by rw [swH hG, swIn hG]; exact out h (r := wd a) (k.kb a (bw_mem ha)) hy⟩, fun a ha b hb' => ?_⟩
  have P : (s.kwsAt hb).Pairwise Ap := (List.pairwise_map.mp k.kk).imp fun q => of_decide_eq_true q
  obtain ⟨-, a2, a3⟩ := List.pairwise_append.mp (show ((kwL .one s.tp hb).take 28 ++ (bwL hb ++ [0x10000CC8])).Pairwise Ap from P)
  rcases List.mem_append.mp hb' with q | q
  · exact a3 b q a (List.mem_append.mpr (.inl ha))
  · exact ((List.pairwise_append.mp a2).2.2 a ha b q).symm

/-- A place apart from all of these can hold a root. -/
theorem rtOk (h : s.Ok) {G : Geo} (hG : G = s.geo ∨ G = s.geo.sw) {r : Iv} (h1 : ∀ b ∈ s.big, dj r b = true) (h2 : ∀ b ∈ s.sys, dj r b = true) (h3 : ∀ a ∈ s.kwsAt hb, dj r (wd a) = true)
    {c : Nat} (c1 : c % 8 = 0) (c2 : c + 8 < 2 ^ 64) (l : r.1 ≤ c) (u : c + 8 ≤ r.2) : RtOk (s.env κ) G (kwL .one s.tp hb) c := by
  refine ⟨c1, c2, fun y y1 y2 => ?_⟩
  have hy : r.1 ≤ y ∧ y < r.2 := ⟨by omega, by omega⟩
  obtain ⟨o1, o2, o3⟩ := out h h1 hy (κ := κ)
  refine ⟨by rwa [swH hG], by rwa [swIn hG], o3, fun a ha b => dj_ok (h3 a ha) hy b, fun x ex q => ?_⟩
  obtain ⟨r, hr, t⟩ := sysOf h (x := x) (q.imp_right .inl)
  rw [ex] at t; exact dj_ok (h2 r hr) hy t

variable (s) in
/-- **Where the bindings are**: in no window, as at the start, or at `hb`, up to `n` of them in the block. -/
def Win (hb : UInt64) (n : Nat) (M : Nat → UInt8) : Prop :=
  (hbW M s.tp = 0 ∧ s.hb = 0) ∨
  (hbW M s.tp = hb ∧ nn (sarW (read64 M (268435456 + hb + 3160)) 1) ≤ n ∧ sarW (read64 M (268435456 + hb + 3168)) 1 = hb + 0x10001000)

omit h κ in
/-- The values' cells. -/
theorem rx_at {M' : Nat → UInt8} (l : s.tp.toNat < 2 ^ 62) {i : Nat} (hi : i < (rootsAt M' s.tp).xn) : i < 16 ∧ (268435608 + s.tp + UInt64.ofNat (8 * i)).toNat = s.tp.toNat + (0x10000098 + 8 * i) := by
  have i16 : i < 16 := by
    unfold Rcx.xn nn at hi
    split at hi
    · omega
    · rename_i q
      split at hi
      · rename_i p
        have p := (slt0 p).2
        rw [slt_lt (by decide) p] at q
        have q := of_decide_eq_false (Bool.eq_false_iff.mpr q)
        have e16 : (16 : UInt64).toNat = 16 := rfl
        omega
      · omega
  refine ⟨i16, ?_⟩
  have e1 : (268435608 : UInt64).toNat = 0x10000098 := rfl
  rw [toNat_add, toNat_add, UInt64.toNat_ofNat', e1]; omega

omit h κ in
/-- The bindings' cells. -/
theorem rb_at {M' : Nat → UInt8} (l : hb.toNat < 2 ^ 62) (l' : n < 2 ^ 32) (e : hbW M' s.tp = hb) (w1 : nn (sarW (read64 M' (268435456 + hb + 3160)) 1) ≤ n)
    (w2 : sarW (read64 M' (268435456 + hb + 3168)) 1 = hb + 0x10001000) {i : Nat} (hi : i < (rootsAt M' s.tp).hn) :
    i < n ∧ ((rootsAt M' s.tp).hs + UInt64.ofNat (16 * i)).toNat = hb.toNat + (0x10001008 + 16 * i) := by
  have hbM : (rootsAt M' s.tp).hb = hb := e
  have i1 : i < n := by
    unfold Rcx.hn at hi
    split at hi
    · omega
    · refine Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_of_eq ?_) w1)
      unfold Rcx.hw; rw [hbM]; rfl
  refine ⟨i1, ?_⟩
  have e1 : (0x10001000 : UInt64).toNat = 0x10001000 := rfl
  have eb : (hb + 0x10001000).toNat = hb.toNat + 0x10001000 := by rw [toNat_add, e1]; omega
  have hs : (rootsAt M' s.tp).hs = hb + 0x10001000 + 8 := by
    unfold Rcx.hs; rw [hbM]
    have w2 : sarW ((rootsAt M' s.tp).r (268435456 + hb + 3168)) 1 = hb + 0x10001000 := w2
    rw [w2, ite_eq_right]
    intro q; have := congrArg UInt64.toNat q; rw [eb] at this; have z : (0 : UInt64).toNat = 0 := rfl; omega
  have e8 : (8 : UInt64).toNat = 8 := rfl
  rw [hs, toNat_add, toNat_add, eb, UInt64.toNat_ofNat', e8]; omega

/-- What holds of the collector's words, wherever the window is. -/
theorem win_k (h : s.Ok) (b : s.BOk hb n) {M' : Nat → UInt8} (hw : s.Win hb n M') :
    s.KOk (s.kwsAt (hbW M' s.tp)) ∧ ∀ a ∈ s.kwsAt (hbW M' s.tp), ∀ c ∈ (s.cells hb n).take 1, dj c (wd a) = true := by
  rcases hw with ⟨e, e0⟩ | ⟨e, -⟩
  · rw [e]
    have ek : s.kws = s.kwsAt 0 := by unfold kws; rw [e0]
    rw [← ek]; exact ⟨h.toKOk, fun a ha c hc => b.c0 c hc a ha⟩
  · rw [e]; exact ⟨b.k, fun a ha c hc => b.ck c (List.mem_of_mem_take hc) a ha⟩

/-- **The heap stays ready while the program binds**: while it sets the bindings' window and changes how many values and bindings there are. -/
theorem bind_ready (h : s.Ok) (b : s.BOk hb n) {G : Geo} (hG : G = s.geo ∨ G = s.geo.sw) {M M' : Nat → UInt8} {va va' : UInt64} (r : Ready (s.env κ) G M va s.tp)
    (hk : Kept G M' va'.toNat) (hd : read64 M' 0x10000D88 = 0) (hg : readZ M' 0x10000FF8 4 = 0) (hw : s.Win hb n M')
    (hs : ∀ a ∈ Gcr.kws M s.tp, a ∉ cfL → a ∉ cntL s.tp (hbW M s.tp) → a ≠ 268438880 → read64 M' a = read64 M a) : Ready (s.env κ) G M' va' s.tp := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b.nz
  have kx := win_k h b hw
  have u : useW M s.tp = .one := use_1 ((gate_of (hs _ (kwM 13 rfl) (by decide) (r.ncnt 13 (by decide) rfl) (by decide))).symm.trans hg)
  refine r.win hk (fun _ => hd) hs (by rw [u]; exact winOk κ h kx.1 hG) ?_
  rw [u]; intro c hc
  rcases hc with hc | ⟨i, hi, hc⟩ | ⟨i, hi, hc⟩
  · obtain ⟨a, ha, rfl, c1, c2⟩ := fx c hc
    obtain ⟨r1, r2, r3⟩ := kx.1.rb a ha
    exact rtOk κ h hG (r := wd a) r1 r2 r3 c1 c2 (Nat.le_refl _) (Nat.le_refl _)
  · obtain ⟨i1, e⟩ := rx_at b4 hi
    have hc : c = s.tp.toNat + (0x10000098 + 8 * i) := hc.trans e
    have m : (s.tp.toNat + 0x10000098, s.tp.toNat + 0x10000118) ∈ (s.cells hb n).take 1 := List.mem_cons_self ..
    exact rtOk κ h hG (b.cb _ (List.mem_of_mem_take m)) (b.cs _ (List.mem_of_mem_take m)) (fun a ha => kx.2 a ha _ m) (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega)
  · rcases hw with ⟨e, -⟩ | ⟨e, w1, w2⟩
    · have hbM : (rootsAt M' s.tp).hb = 0 := e
      unfold Rcx.hn at hi; rw [ite_eq_left hbM] at hi; omega
    · obtain ⟨i1, e'⟩ := rb_at b2 b6 e w1 w2 hi
      have hc : c = hb.toNat + (0x10001008 + 16 * i) := hc.trans e'
      have m : (hb.toNat + 0x10001000, hb.toNat + 0x10001000 + 16 * n) ∈ s.cells hb n := List.mem_cons_of_mem _ (List.mem_cons_self ..)
      rw [e]
      exact rtOk κ h hG (b.cb _ m) (b.cs _ m) (b.ck _ m) (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega)

/-- **In a run**: `Runs`' stores that change those words. -/
theorem bind_alive (h : s.ok = true) (b : s.bindOk hb n = true) {M M' : Nat → UInt8} {va va' vl : UInt64} (r : Alive (s.env κ) s.two M va vl s.tp)
    (hk : ∀ G, s.two G s.tp → Kept G M va.toNat → Kept G M' va'.toNat) (hd : read64 M' 0x10000D88 = 0) (hg : readZ M' 0x10000FF8 4 = 0) (hw : s.Win hb n M')
    (hs : ∀ a ∈ Gcr.kws M s.tp, a ∉ cfL → a ∉ cntL s.tp (hbW M s.tp) → a ≠ 268438880 → read64 M' a = read64 M a) : Alive (s.env κ) s.two M' va' vl s.tp :=
  r.map fun G g _ r => bind_ready κ (ok_ok s h) (b_ok b) g.2 r (hk G g r.kept) hd hg hw hs

/-- **Yes means ready.** -/
theorem ok_sound (h : s.ok = true) : (s.env κ).Ok ∧ Alive (s.env κ) s.two s.M s.va s.vl s.tp := ⟨envOk (ok_ok s h) κ, alive1 (ok_ok s h) κ⟩

theorem two_sw {G : Geo} {tp : UInt64} (h : s.two G tp) : tp = s.tp ∧ s.two G.sw tp := by
  obtain ⟨rfl, rfl | rfl⟩ := h
  · exact ⟨rfl, rfl, .inr rfl⟩
  · exact ⟨rfl, rfl, .inl rfl⟩

/-- **And so after every collection** of a run that starts there. -/
theorem alive {code : List UInt32} {base k : Nat} {a : UInt64} {m0 : A64proof.A} {l0 : List KEv} (h : s.ok = true) (h1 : m0.mem = s.M) (h2 : m0.reg 24 = s.va) (h3 : m0.reg 25 = s.vl) (h4 : m0.tp = s.tp) (n : Nat) :
    Alive (s.env κ) s.two (((s.env κ).st s.two code base k a m0 l0).gc n).mem (((s.env κ).st s.two code base k a m0 l0).gc n).va (((s.env κ).st s.two code base k a m0 l0).gc n).vl s.tp := by
  have := st_alive (E := s.env κ) (H := s.two) (code := code) (base := base) (k := k) (a := a) (m0 := m0) (l0 := l0) (by rw [h1, h2, h3, h4]; exact (ok_sound κ h).2) (fun G tp q => by rw [h4]; exact two_sw q) n
  rwa [h4] at this
end Snap
end A64proof.Start
