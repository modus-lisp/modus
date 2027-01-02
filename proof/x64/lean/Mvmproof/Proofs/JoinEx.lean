import Mvmproof.Proofs.Carry
import Mvmproof.Proofs.CoRunEx
import Mvmproof.Proofs.CoCollEx
import Mvmproof.Proofs.CollSweptEx

/-!
# What the join asks, met

The memory of `CoEx.lean` has the collector's words as well.  Here the main computation calls the collector in it, and all that `Held` asks is so: the assumptions of the two proofs do not contradict each other.
`swept`: so the collector's code comes back, and the collection is one as the coroutines count on.
-/
namespace Mvmproof.Co.JoinEx
open Mvmproof Mvmproof.Gcp
open Mvmproof.Co.Ex (ws M0 PG CA CB T0 T1 fs1 look force force_eq osb os osb_in o0_ obs0 mk0 va0 vl0 all_ok S_ok bmr chl chx tr cr hr rng rng_iff O_iff win_iff cc_iff Y sub_in)
attribute [local instance] Gcp.Ex.gca Gcp.Ex.hosted

/-! ## The machine -/

/-- RBP in the collector; where it pushes. -/
def bp : UInt64 := 0x6001FF88
def sp : UInt64 := 0x6001FF48
def F1 : Nat := 0xFFFF0008000
/-- What the collector's entry writes: the registers, the return address, its own words. -/
def wv : List (Nat × Nat) := (List.range 12).map (0x6001FF88 + 8 * ·, 0) ++ [(0x6001FFE8, 0x1F00000), (0x6001FF80, PG + 0x13000), (0x6001FF78, 2), (0x6001FF70, 1), (0x6001FF58, PG + 0x13100), (0x10005628, 1), (0x10000EE0, 1),
  (0x10000FC8, 2), (PG + 0x130C0, 0), (PG + 0x13080, 0xC8000000), (PG + 0x13088, 0xC8010000), (0x10000D38, 0x42000040)]
/-- Memory when the first root is looked at. -/
def M1 (x : Nat) : UInt8 := force x (look (wv ++ Ex.ws))
/-- The machine at the call. -/
def mc : X where
  rip := 0x1EFFFFB
  reg p := if p = 4 then 0x6001FFF0 else if p = 12 then va0 else if p = 14 then vl0 else if p = 15 then nilWord else 0
  zf := false
  sf := false
  cf := false
  of := false
  mem := M0
  gs := 0x66000000

theorem look_app {l l' : List (Nat × Nat)} {x : Nat} (h : ∀ p ∈ l, ¬ (p.1 ≤ x ∧ x < p.1 + 8)) : look (l ++ l') x = look l' x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show (if _ then _ else look (l ++ l') x) = _
    rw [ite_eq_right (by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact h p (List.mem_cons_self ..))]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem m1 {a : Nat} (h : ∀ p ∈ wv, ¬ (p.1 ≤ a ∧ a < p.1 + 8)) : M1 a = M0 a := by
  unfold M1 M0; rw [force_eq, force_eq]; exact look_app h

/-! ## The collector's side -/

def G : Geo := { Co.Ex.G.bm with lo := 0x20000000, hi := 0x5FFF0000, ts := 0x80000000, te := 0xC0000000, la := 0xC8000000, lb := 0xC8010000, gs := 0x66000000 }

/-- What is read and stays. -/
def kl : List (Nat × Nat) := lowOwn ++ [(0x66000010, 8), (PG + 0x13080, 16), (0x6001FF70, 24), (0x6001FF58, 8), (PG + 0x13178, 8),
  (0x10000C30, 8), (0x10000090, 8), (0x10000D60, 8), (0x10000CC8, 8), (PG + 0x13058, 16), (PG + 0x130C0, 16), (PG + 0x130F8, 8), (PG + 0x131E8, 8), (CB + 40960, 56),
  (0x100050D0, 8), (CA + 0x1400, 3072), (F1 + 0x10000400, 8), (F1 + 0x10000C58, 16), (0x10000040, 64), (0x10000C88, 8), (0x10000D38, 8), (0x10000EE0, 8), (0x10005010, 8), (0x10005628, 8), (CB + 47152, 992)]
/-- The roots. -/
def dl : List Nat := (List.range 15).map (0x6001FF88 + 8 * ·) ++ [0x10000FA0, 0x10000FB0, 0x10000D88, 0x10000080, 0x10000088, 0x10000148, 0x10000170, 0x10000F00, F1 + 0x10000198]

def C0 : Rcx where
  code := Ex3.code
  base := Ex3.E0
  A := Ex3.A
  G := G
  M0 := M1
  top := 0x51000080
  sp := sp
  z := Sgs mc
  bp := bp
  K a := ∃ p ∈ kl, p.1 ≤ a ∧ a < p.1 + p.2
  D _ := False
  W a := 0x6001FF68 ≤ a ∧ a < 0x6001FF70
def C : Rcx := { C0 with D := fun c => C0.RA bp c ∨ C0.RD c }

theorem ok : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := by simp only [Geo.H, G, Co.Ex.G] at h ⊢; omega
  heap y h := by simp only [Geo.H, Gcp.Low, Bm.In, Bm.len, G, Co.Ex.G] at h ⊢; omega
  low y h := by simp only [Gcp.Low, Bm.In, Bm.len, G, Co.Ex.G] at h ⊢; omega
  nr _ _ := id
  ft := by decide
  fl := by decide
  tl := by decide
  al := by decide
  ne := by decide
  lim := by decide
  gsl := by decide

theorem kw {a : UInt64} (h : ∃ p ∈ kl, p.1 ≤ a.toNat ∧ a.toNat + 8 ≤ p.1 + p.2) : C.Kw a := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := (by decide : ∀ p ∈ kl, p.1 + p.2 < 2 ^ 63) p hp
  intro i hi
  have e := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact ⟨p, hp, by rw [e]; omega, by rw [e]; omega⟩

theorem at_ : G.At M1 where
  bm := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  gate := .inr (by decide +kernel)
  gsw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ts := by decide +kernel
  rgn := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ar := by decide +kernel
  arw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel

theorem spn : sp.toNat = 0x6001FF48 := rfl
theorem stk : G.Stk M1 sp 15 where
  fit := by decide +kernel
  heap y h := by simp only [Geo.H, G, Co.Ex.G] at h; have := spn; unfold Mvmproof.Off; omega
  bm y h := by simp only [Bm.In, Bm.len, G, Co.Ex.G] at h; have := spn; unfold Mvmproof.Off; omega
  low y h := by simp only [Gcp.Low] at h; have := spn; unfold Mvmproof.Off; omega
  rgn := by simp only [Mvmproof.Off]; decide +kernel
  arw := by simp only [Mvmproof.Off]; decide +kernel
  gsw := by simp only [Mvmproof.Off]; decide +kernel

/-! ## The objects -/

theorem inB {y : Nat} (h : G.In y) : 0xD1000000 ≤ y ∧ y < 0xD4A00008 := by simp only [Bm.In, Bm.len, G, Co.Ex.G] at h; omega
theorem m1B {y : Nat} (h : G.In y) : M1 y = M0 y := m1 fun p hp => by
  have := inB h; have := (by decide : ∀ p ∈ wv, p.1 + 8 ≤ 0xD1000000) p hp; omega
theorem m1C {b : UInt64} (hb : b ∈ cfgWords) : Mvmproof.read64 M1 b = Mvmproof.read64 M0 b := read64_agree fun k hk => m1 fun p hp => by
  have t : cfgWords.all (fun b => Nat.blt b.toNat 0x20000000 && wv.all fun p => Nat.ble (b.toNat + 8) p.1 || Nat.ble (p.1 + 8) b.toNat) = true := by decide +kernel
  have t := List.all_eq_true.mp t b hb
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at t
  have q := t.2 p hp
  have e := an (a := b.toNat) (i := k) (by omega)
  rw [UInt64.ofNat_toNat] at e
  omega
/-- The marks are those of the objects. -/
theorem obs1 : Obs G.toBm (fun x k => osb k x = true) M1 := obs0.keep ok.bm (fun _ h => m1C h) fun _ h => m1B h

theorem sta {x : Nat} {k : Bool} (h : Sta G M1 x k) : (x, k) ∈ os := by
  have src := h.src
  have r : G.pb ≤ x ∧ x < G.pe := by unfold Geo.F at src; simp only [G, Co.Ex.G] at src ⊢; omega
  obtain ⟨j, q⟩ := (obs1.start x h.al r.1 r.2 id).mp h.start
  have c := obs1.cons x h.al r.1 r.2 id
  have kd : bitAt M1 (G.toBm.base true) G.pb x = k := h.kind
  rw [kd] at c
  cases k
  · cases j
    · exact osb_in q
    · exact absurd (c.mpr q) nofun
  · exact osb_in (c.mp rfl)

/-- Each object ends before the next begins, below `0x51000080`, and does not begin as one that has been moved does. -/
theorem os_sz : (os.all fun p => force (szs M1 p.1 p.2) fun n => Nat.blt 0 n && Nat.ble 0x20000000 p.1 && Nat.ble (p.1 + n) 0x51000080 && !(Mvmproof.read64 M1 (UInt64.ofNat p.1) &&& 15 == 15) &&
    os.all fun q => Nat.ble q.1 p.1 || Nat.ble (p.1 + n) q.1) = true := by decide +kernel
theorem sz_ {x : Nat} {k : Bool} (h : (x, k) ∈ os) : 0 < szs M1 x k ∧ 0x20000000 ≤ x ∧ x + szs M1 x k ≤ 0x51000080 ∧ Mvmproof.read64 M1 (UInt64.ofNat x) &&& 15 ≠ 15 ∧ ∀ y j, (y, j) ∈ os → y ≤ x ∨ x + szs M1 x k ≤ y := by
  have := List.all_eq_true.mp os_sz _ h
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, h3, h4, fun y j q => h5 _ q⟩

theorem wf0 : Wf0 G M1 0x51000080 where
  obj x k h := by obtain ⟨h1, h2, h3, -⟩ := sz_ (sta h); exact ⟨h1, .inl ⟨h2, h3⟩⟩
  dj x k y j h h' ne := by
    have h1 := (sz_ (sta h)).2.2.2.2 _ _ (sta h'); have h2 := (sz_ (sta h')).2.2.2.2 _ _ (sta h); omega
  fw x k h e := absurd e (sz_ (sta h)).2.2.2.1
  clr k z h1 h2 := by
    have h1 : 0x80000000 ≤ z := h1; have h2 : z < 0xC0000000 := h2
    have pb : G.pb = 0 := rfl
    have e : bitAt M1 (G.toBm.base k) G.pb z = bitAt M1 (G.toBm.base k) G.pb (z / 16 * 16) := by unfold bitAt Gcp.gr; rw [pb, show (z / 16 * 16 - 0) / 16 = (z - 0) / 16 by omega]
    refine e.trans (Bool.eq_false_iff.mpr fun q => ?_)
    have r : G.pb ≤ z / 16 * 16 ∧ z / 16 * 16 < G.pe := ⟨Nat.zero_le _, show _ < 0xD0000000 by omega⟩
    obtain ⟨j, o⟩ : ∃ j, osb j (z / 16 * 16) = true := by
      cases k
      · exact (obs1.start _ (Nat.mul_mod_left _ _) r.1 r.2 id).mp q
      · exact ⟨true, (obs1.cons _ (Nat.mul_mod_left _ _) r.1 r.2 id).mp q⟩
    have := (sz_ (osb_in o)).2.2.1; omega
  hi := by decide
  room := by decide
  lt := by decide
theorem wf : Wf G M1 0x51000080 := wf0.wf (by decide) fun _ _ => trivial

/-! ## Which the roots are -/

theorem klr : ∀ p ∈ kl, (p.1 + p.2 ≤ 0x20000000 ∨ (0x60000000 ≤ p.1 ∧ p.1 + p.2 ≤ 0x80000000) ∨ 0xD5000000 ≤ p.1) ∧ p.1 + p.2 < 2 ^ 63 ∧ (p.1 + p.2 ≤ 0x6001FF68 ∨ 0x6001FF70 ≤ p.1) ∧ (p.1 + p.2 ≤ 0x6001FED0 ∨ 0x6001FF48 ≤ p.1) := by decide
theorem dlr : ∀ c ∈ dl, c % 8 = 0 ∧ (c + 8 ≤ 0x20000000 ∨ (0x60000000 ≤ c ∧ c + 8 ≤ 0x80000000) ∨ 0xD5000000 ≤ c) ∧ c + 8 < 2 ^ 63 ∧ (c + 8 ≤ 0x6001FF68 ∨ 0x6001FF70 ≤ c) ∧ (c + 8 ≤ 0x6001FED0 ∨ 0x6001FF48 ≤ c) := by decide
theorem dkl : ∀ c ∈ dl, ∀ p ∈ kl, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c := by decide
theorem out {a : Nat} (h : a < 0x20000000 ∨ (0x60000000 ≤ a ∧ a < 0x80000000) ∨ 0xD5000000 ≤ a) : ¬ G.H a ∧ ¬ G.In a := by
  constructor <;> intro q
  · simp only [Geo.H, G, Co.Ex.G] at q; omega
  · have := inB q; omega
theorem offs {a : Nat} (h : a < 0x6001FED0 ∨ 0x6001FF48 ≤ a) : Mvmproof.Off sp 15 a := by have := spn; unfold Mvmproof.Off; omega

theorem rg {a e : UInt64} {c n : Nat} (h : Gcp.Rng a e c) (hn : e.toNat ≤ a.toNat + 8 * n) : ∃ i, i < n ∧ c = a.toNat + 8 * i := by
  obtain ⟨i, h1, h2⟩ := h; exact ⟨i, by omega, h1⟩
theorem hf0 {w : UInt64} (e : C0.hn (C0.hb w) = 0) {c : Nat} : ¬ C0.HF w c := fun ⟨i, h, _⟩ => by rw [e] at h; omega

theorem raL {c : Nat} (h : C0.RA bp c) : c ∈ dl := by
  rcases h with h | ⟨q, hq, rfl⟩ | h | h
  · obtain ⟨i, hi, rfl⟩ := rg (n := 15) h (by decide +kernel)
    exact (by decide +kernel : ∀ i, i < 15 → bp.toNat + 8 * i ∈ dl) i hi
  · exact (by decide : ∀ q ∈ fixR, q.2 ∈ dl) q hq
  · obtain ⟨i, hi, -⟩ := h
    rw [show C0.mn (C0.r (C0.z.1 + 0x10000C30)) = 0 by decide +kernel] at hi; omega
  · exact absurd h.2 (hf0 (by decide +kernel))

/-- The table's place of the coroutine; the others are free. -/
def e1 : UInt64 := 0x61001430
theorem ct : C0.ct = 0x61001400 := by decide +kernel
theorem e1_ : (0x61001400 : UInt64) + UInt64.ofNat (48 * 1) = e1 := by decide +kernel
theorem free : ∀ i, i < 64 → i = 1 ∨ C0.r (0x61001400 + UInt64.ofNat (48 * i)) = 0 := by decide +kernel

theorem crL {c : Nat} (h : C0.CR e1 c) : c ∈ dl := by
  obtain ⟨_, h | ⟨h, _⟩ | h | h | h⟩ := h
  · obtain ⟨i, hi, -⟩ := rg (n := 0) h (by decide +kernel); omega
  · exact absurd (by decide +kernel) h
  · rcases h with ⟨i, hi, -⟩ | ⟨q, _⟩
    · rw [show nn (C0.b1 (C0.r (e1 + 24))) = 0 by decide +kernel] at hi; omega
    · exact absurd (by decide +kernel) q
  · rw [h]; decide +kernel
  · exact absurd h (hf0 (by decide +kernel))

theorem dL {c : Nat} (h : C.D c) : c ∈ dl := by
  rcases h with h | ⟨_, i, hi, h⟩
  · exact raL h
  · rw [ct] at h
    rcases free i hi with rfl | q
    · rw [e1_] at h; exact crL h
    · exact absurd q h.1

/-! ## What the collector's proof asks of its words -/

theorem cok : C.Ok where
  ok := ok
  rp _ _ _ _ _ := trivial
  wf := wf
  fit := by decide +kernel
  kp a h := by
    obtain ⟨p, hp, h1, h2⟩ := h
    have := klr p hp
    have o := out (a := a) (by omega)
    exact ⟨by omega, o.1, o.2, fun q => by have q : 0x6001FF68 ≤ a ∧ a < 0x6001FF70 := q; omega, offs (by omega)⟩
  own a h := by
    have r1 : rgn M1 = 0x10000040 := by decide +kernel
    have r2 : arW M1 = 0x62013080 := by decide +kernel
    have h : Own G M1 a := h
    unfold Own at h
    rw [r1, r2] at h
    rcases h with ⟨w, hw, q⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨w, List.mem_append_left _ hw, q⟩
    · exact ⟨(0x10000040, 64), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 0x10000040 ≤ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat ∧ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat < 0x10000040 + 64) i hi⟩
    · exact ⟨(PG + 0x13080, 16), by decide, (by decide +kernel : ∀ i : Nat, i < 16 → 0x62013080 ≤ ((0x62013080 : UInt64) + i.toUInt64).toNat ∧ ((0x62013080 : UInt64) + i.toUInt64).toNat < 0x62013080 + 16) i hi⟩
    · exact ⟨(0x66000010, 8), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 0x66000010 ≤ ((0x66000000 : UInt64) + 16 + i.toUInt64).toNat ∧ ((0x66000000 : UInt64) + 16 + i.toUInt64).toNat < 0x66000010 + 8) i hi⟩
  gs := rfl
  rt c h := by
    have h := dL h
    have := dlr c h
    refine ⟨this.1, by omega, fun i hi => ?_⟩
    have o := out (a := c + i) (by omega)
    exact ⟨o.1, o.2, fun ⟨p, hp, q⟩ => by have := dkl c h p hp; omega, fun q => by have q : 0x6001FF68 ≤ c + i ∧ c + i < 0x6001FF70 := q; omega, offs (by omega)⟩
  xs a h := by
    have h : 0x6001FF68 ≤ a ∧ a < 0x6001FF70 := h
    have o := out (a := a) (by omega)
    exact ⟨o.1, o.2, offs (by omega)⟩

theorem aok : C.AOk bp where
  f1 _ := kw (by decide +kernel)
  f2 _ := kw (by decide +kernel)
  on _ := by decide +kernel
  se _ := kw (by decide +kernel)
  rs := ⟨kw (by decide +kernel), kw (by decide +kernel)⟩
  s0 := by rw [ite_eq_left (by decide +kernel)]; rfl
  w := kw (by decide +kernel)
  mv := kw (by decide +kernel)
  hf _ := ⟨fun _ => kw (by decide +kernel), fun h => absurd (by decide +kernel) h, fun h => absurd h (by decide +kernel)⟩

theorem bok : C.BOk where
  tb := kw (by decide +kernel)
  me := kw (by decide +kernel)
  w := by show ∀ i : Nat, i < 8 → 0x6001FF68 ≤ (bp + 18446744073709551584 + i.toUInt64).toNat ∧ (bp + 18446744073709551584 + i.toUInt64).toNat < 0x6001FF70; decide +kernel
  w64 := by decide +kernel
  n := kw (by decide +kernel)
  n56 := by decide +kernel
  sl i hi := by
    rw [show C.sN.toNat = 2 by decide +kernel] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr ⟨.inl (kw (by decide +kernel)), .inl (by decide +kernel)⟩
  c := kw (by decide +kernel)
  c56 := by decide +kernel
  cb := kw (by decide +kernel)
  sc i hi := by
    rw [show (C.r (C.tb + 96)).toNat = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi
    exact ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), .inl (by decide +kernel)⟩
  ar := kw (by decide +kernel)
  on := .inl (by decide +kernel)

theorem eok : C.EOk e1 where
  k := kw (by decide +kernel)
  s _ := ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel)⟩
  r _ h := absurd (by decide +kernel) h
  b _ := kw (by decide +kernel)
  b' _ h := absurd h (by decide +kernel)
  h _ := ⟨fun h => absurd h (by decide +kernel), fun _ => kw (by decide +kernel), fun _ => kw (by decide +kernel)⟩

theorem dok : C.DOk where
  t := kw (by decide +kernel)
  t64 := by decide +kernel
  e _ i hi := by
    rw [show C.ct = 0x61001400 from ct]
    rcases free i hi with rfl | q
    · rw [e1_]; exact eok
    · have n : ¬ C.r (0x61001400 + UInt64.ofNat (48 * i)) ≠ 0 := fun h => h q
      exact ⟨kw ⟨(CA + 0x1400, 3072), by decide, (by decide +kernel : ∀ i, i < 64 → CA + 0x1400 ≤ ((0x61001400 : UInt64) + UInt64.ofNat (48 * i)).toNat ∧ ((0x61001400 : UInt64) + UInt64.ofNat (48 * i)).toNat + 8 ≤ CA + 0x1400 + 3072) i hi⟩,
        fun h => absurd h n, fun h => absurd h n, fun h => absurd h n, fun h => absurd h n, fun h => absurd h n⟩

theorem all : C.All bp := ⟨cok, at_, aok, fun _ => bok, fun _ => dok, kw (by decide +kernel), by decide +kernel, fun c => (C.noStop (fun i hi => by
  rw [show C.sN.toNat = 2 by decide +kernel] at hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact .inl (by decide +kernel)
  · exact .inr (.inl (by decide +kernel))) (fun i hi => by
  rw [show (C.r (C.tb + 96)).toNat = 1 by decide +kernel] at hi
  cases Nat.lt_one_iff.mp hi; exact .inl (by decide +kernel)) (.inl (by decide +kernel)) c).trans ⟨Or.imp_right fun q => ⟨rfl, q⟩, Or.imp_right And.right⟩, fun _ h => h⟩

/-- Where the words are that are written, and those that are read. -/
def aw : List Nat := [0x10000040, 0x10000048, 0x10000D38, 0x10000060, 0x10000070, 0x10000078, 0x10000FC8, 0x10000EE0, 0x10005010, 0x10005628, 0x62013088, 0x6700BC08] ++ (List.range 32).map fun i => 0x67000000 + 47152 + 64 * (i / 2) + 8 * (i % 2)
def ar : List Nat := [0x10000F08, 0x10000050, 0x10000E00, 0x10000E18, 0x10000F98, 0x10000C88, 0x6001FF70, 0x6001FF80, 0x62013080, 0x62013058, 0x10000DA8, 0x620130C8]
theorem tb_ : C.tb = 0x62013000 := by decide +kernel
theorem cb_ : C.cb = 0x67000000 := by unfold Rcx.cb; rw [tb_]; decide +kernel
theorem da_ : C.r 0x10000DA8 = 0x62000000 := by decide +kernel
theorem wd12 : ∀ i, i < 32 → ((0x67000000 : UInt64) + UInt64.ofNat (47152 + 64 * (i / 2) + 8 * (i % 2))).toNat = aw.getD (i + 12) 0 := by decide +kernel
theorem wdE (i : Nat) (hi : i < 44) : (C.wd i).toNat = aw.getD i 0 :=
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  | 10, _ => by show (C.tb + 136).toNat = _; rw [tb_]; rfl
  | 11, _ => by show (C.cb + 48136).toNat = _; rw [cb_]; rfl
  | i + 12, h => by show (C.cb + UInt64.ofNat (47152 + 64 * (i / 2) + 8 * (i % 2))).toNat = _; rw [cb_]; exact wd12 i (by omega)
theorem rdE : C.rds.map UInt64.toNat = ar := by unfold Rcx.rds; rw [tb_, da_]; rfl
theorem awk : ∀ i, i < 44 → (∃ p ∈ kl, p.1 ≤ aw.getD i 0 ∧ aw.getD i 0 + 8 ≤ p.1 + p.2) ∧ aw.getD i 0 < 2 ^ 63 := by decide +kernel
theorem ark : ∀ a ∈ ar, (∃ p ∈ kl, p.1 ≤ a ∧ a + 8 ≤ p.1 + p.2) ∧ a < 2 ^ 63 := by decide +kernel
theorem awr : ∀ i, i < 44 → ∀ a ∈ 0x10000FF8 :: 0x66000010 :: ar, aw.getD i 0 + 8 ≤ a ∨ a + 8 ≤ aw.getD i 0 := by decide +kernel
theorem aww : ∀ i, i < 44 → ∀ j, j < i → aw.getD i 0 + 8 ≤ aw.getD j 0 ∨ aw.getD j 0 + 8 ≤ aw.getD i 0 := by decide +kernel

theorem fin_ : C.Fin where
  k a h := by
    have := ark a.toNat (rdE ▸ List.mem_map_of_mem h)
    exact ⟨kw this.1, by omega⟩
  kw i hi := by
    have hi : i < 44 := hi
    have := awk i hi; rw [← wdE i hi] at this
    exact ⟨kw this.1, by omega⟩
  ap i hi a h := by
    have hi : i < 44 := hi
    unfold Ap; rw [wdE i hi]
    refine awr i hi _ ?_
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (rdE ▸ List.mem_map_of_mem h))
  dj i hi j hj := by have hi : i < 44 := hi; unfold Ap; rw [wdE i hi, wdE j (by omega)]; exact aww i hi j hj
  reg := by decide +kernel
  d88 := ⟨.inl (.inr (.inl (by decide))), by decide +kernel⟩
  n := by decide +kernel
  te := by decide
  al := by decide +kernel
  cv := by decide
  c88 := by decide +kernel
  tm := by decide +kernel
  arm := by decide +kernel
  tb _ := by rw [tb_, da_]; rfl
  fc := by decide +kernel
  lb _ := .inl (by decide +kernel)
  thr := by rw [da_]; decide +kernel
  fr i hi := .inl (.inl ⟨i, rfl, (by decide +kernel : ∀ i, i < 13 → bp.toNat + 8 * i < (C0.r (C0.r (bp + 18446744073709551568) + 120)).toNat) i hi⟩)
  big := by decide
/-- What is there fits. -/
theorem over_ : ¬ C.Over := fun ⟨_, _, h, l⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (wf0.live h) (by decide +kernel)) l)

/-! ## The entry's words -/

def al : List Nat := wv.map (·.1) ++ [0x10000DA8, 0x62013050, 0x66000010, 0x10000EF0, 0x10000FF8, 0x10000F08, 0x620130F8, 0x10000DC0, 0x62013058, 0x6700BC00, 0x6700BC08, 0x10005630, 0x10000040, 0x10000048, 0x10000050, 0x10000058, 0x10000D88]
theorem eaE : ∀ i, i < 41 → (C.ea i).toNat = al.getD i 0 := by decide +kernel
theorem loc : C.Loc where
  tp i hi := by rw [eaE i hi]; exact (by decide +kernel : ∀ i, i < 41 → al.getD i 0 + 8 ≤ 2 ^ 64 ∧ (al.getD i 0 + 128 ≤ C.sp.toNat ∨ C.sp.toNat ≤ al.getD i 0)) i hi
  ap i hi j hj := by
    unfold Ap; rw [eaE i hi, eaE j (by omega)]
    exact (by decide +kernel : ∀ i, i < 41 → ∀ j, j < i → al.getD i 0 + 8 ≤ al.getD j 0 ∨ al.getD j 0 + 8 ≤ al.getD i 0) i hi j hj

theorem ent : Ent C mc where
  loc := loc
  em := ⟨fun a _ h => m1 fun p hp q => by
    obtain ⟨i, hi, e⟩ := (by decide : ∀ p ∈ wv, ∃ i, i < 24 ∧ p.1 = al.getD i 0) p hp
    refine h i hi ?_
    unfold Bw; rw [eaE i (by omega), ← e]; exact q, by decide +kernel⟩
  sp := by decide +kernel
  rsp := by decide +kernel
  sg := rfl
  rip := by decide
  r14 := by decide +kernel
  da := by decide +kernel
  arm := by decide +kernel
  fl := by decide +kernel
  cnt := by decide +kernel
  sn := by decide +kernel
  sl i hi := by
    rw [show C.sN.toNat = 2 by decide +kernel] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact .inl (by decide +kernel)
    · have e : (C.sl 1 + 104).toNat = 0x620131E8 := by decide +kernel
      refine .inr ⟨by decide +kernel, by rw [e]; decide, fun y h => ?_, fun j hj => ?_⟩
      · unfold Bw at h; rw [e] at h; exact offs (by omega)
      · unfold Ap; rw [e, eaE j (by omega)]
        exact (by decide +kernel : ∀ j, j < 24 → al.getD j 0 + 8 ≤ 0x620131E8 ∨ 0x620131E8 + 8 ≤ al.getD j 0) j hj
  dc := by decide +kernel
  cb := by decide +kernel
  ar := by decide +kernel
  ft := by decide +kernel
  lo := by decide +kernel
  k := kw (by decide +kernel)

/-! ## The coroutines' side -/

abbrev S : Sys Bool := Co.Ex.S true

theorem hbR {y : UInt64} : S.Hb y ↔ (0x20000000 ≤ y.toNat ∧ y.toNat < 0x60000000) ∨ (0x80000000 ≤ y.toNat ∧ y.toNat < 0xC0000000) ∨ (0xC8000000 ≤ y.toNat ∧ y.toNat < 0xC8010000) := by
  show Co.Ex.Rng Co.Ex.ob y.toNat ↔ _
  unfold Co.Ex.Rng Co.Ex.ob
  show _ ↔ (0x20000000 ≤ y.toNat ∧ y.toNat < 0x60000000) ∨ (0x80000000 ≤ y.toNat ∧ y.toNat < 0xC0000000) ∨ (0xC8000000 ≤ y.toNat ∧ y.toNat < 0xC8010000)
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
theorem hb {y : UInt64} (h : C.G.H y.toNat) : S.Hb y := hbR.mpr (by
  have h : (0x20000000 ≤ y.toNat ∧ y.toNat < 0x5FFF0000) ∨ (0x80000000 ≤ y.toNat ∧ y.toNat < 0xC0000000) ∨ (0xC8000000 ≤ y.toNat ∧ y.toNat < 0xC8010000) := h
  omega)

/-- What the collector writes, but for the stack and the word that stops the threads. -/
theorem wr_chl : ∀ c ∈ aw ++ (al.drop 13).take 11 ++ dl, (0x6001FED0 ≤ c ∧ c + 8 ≤ 0x60020000) ∨ c = 0x10000FC8 ∨ c = F1 + 0x10000198 ∨ ∃ r ∈ chl, r.1 ≤ c ∧ c + 8 ≤ r.1 + r.2 := by decide +kernel
/-- So what is not there it leaves alone. -/
theorem quiet {n : Nat} (h1 : ¬ (0x6001FED0 ≤ n ∧ n < 0x60020000)) (h2 : ¬ Flag n) (h3 : ¬ (F1 + 0x10000198 ≤ n ∧ n < F1 + 0x100001A0)) (h4 : ¬ Co.Ex.Rng chl n) : C.Quiet n ∧ C.Unw n := by
  have no : ∀ c ∈ aw ++ (al.drop 13).take 11 ++ dl, ¬ (c ≤ n ∧ n < c + 8) := fun c hc q => by
    rcases wr_chl c hc with h | h | h | ⟨r, hr, h⟩
    · omega
    · exact h2 (by unfold Flag; omega)
    · exact h3 (by omega)
    · exact h4 ⟨r, hr, by omega, by omega⟩
  refine ⟨⟨offs (by omega), fun h => h4 ?_, fun h => ?_, fun c h => no c (List.mem_append_right _ (dL h)), fun i hi h => ?_⟩, fun i h1 h2 b => ?_⟩
  · have h : (0xD1000000 ≤ n ∧ n < 0xD1000000 + 0x1A00008) ∨ (0xD3000000 ≤ n ∧ n < 0xD3000000 + 0x1A00008) := h
    exact h.elim (fun h => ⟨(0xD1000000, 0x1A00008), by decide +kernel, h⟩) fun h => ⟨(0xD3000000, 0x1A00008), by decide +kernel, h⟩
  · have h : 0x6001FF68 ≤ n ∧ n < 0x6001FF70 := h; omega
  · unfold Bw at h; rw [wdE i hi] at h
    refine no _ (List.mem_append_left _ (List.mem_append_left _ ?_)) h
    exact (by decide +kernel : ∀ i, i < 44 → aw.getD i 0 ∈ aw) i hi
  · unfold Bw at b; rw [eaE i (by omega)] at b
    exact no _ (List.mem_append_left _ (List.mem_append_right _ ((by decide +kernel : ∀ i, i < 24 → 12 < i → al.getD i 0 ∈ (al.drop 13).take 11) i h1 h2))) b

/-- **All that the join asks is so here.** -/
theorem held : Held S C false mc where
  all := ⟨_, all⟩
  fin := fin_
  stk := stk
  ent := ent
  h _ := hb
  bm := rfl
  ct := by decide +kernel
  big := by decide
  gs := rfl
  own := by decide +kernel
  fr := frame_on (Y := S.Y) Co.Ex.Y_ok (by decide) (by decide)
  last j c h1 h2 h3 h4 := by
    cases j
    · have h3 : 0x60020000 ≤ c := h3
      have h4 : c < 0x60020000 := h4
      omega
    · have h3 : 0x63010000 ≤ c := h3
      have h4 : c < 0x63010008 := h4
      obtain rfl : c = 0x63010000 := by omega
      have z : Mvmproof.read64 mc.mem (UInt64.ofNat 0x63010000) = 0 := by decide +kernel
      refine ⟨by decide, by rw [z]; exact ⟨fun q => absurd q.1 (by decide), fun q => absurd q.1 (by decide)⟩, fun b h1 h2 => ?_⟩
      obtain ⟨q1, q2⟩ := quiet (n := b) (by omega) (by unfold Flag; omega) (by unfold F1; omega) (Co.Ex.Rng.apart (l := [(0x63010000, 8)]) ⟨_, List.mem_singleton_self _, h1, h2⟩ (by decide +kernel))
      exact ⟨q1, (out (by omega)).1, q2⟩
  tp j := by cases j <;> exact ⟨by decide, by decide⟩
  ra w h := by
    have h : (w &&& 7 ≠ 1 ∨ w = nilWord) ∨ w = UInt64.ofNat (0x1EFFFFB + 5) := h
    rcases h with (h | rfl) | rfl
    · have e : w &&& 7 = w &&& 15 &&& 7 := by rw [UInt64.and_assoc]; rfl
      exact ⟨fun q => absurd (by rw [e, q]; rfl) h, fun q => absurd (by rw [e, q]; rfl) h⟩
    · exact ⟨fun _ q => absurd (hbR.mp q) (by decide), fun q => absurd q (by decide)⟩
    · exact ⟨fun q => absurd q (by decide), fun q => absurd q (by decide)⟩
  win y h := by
    have t : Co.Ex.Rng (hr 0) y.toNat ∨ (Co.Ex.Rng (hr fs1.toNat) y.toNat ∧ ¬ (F1 + 0x10000198 ≤ y.toNat ∧ y.toNat < F1 + 0x100001A0)) := by
      rcases h with h | ⟨j, h, nr⟩
      · exact .inl (win_iff.mp h)
      · cases j
        · exact .inl (win_iff.mp h)
        · refine .inr ⟨win_iff.mp h, fun q => nr (.inl ?_)⟩
          exact (sub_in (x := y) (b := fs1) (lo := 0x10000198) (hi := 0x100001A0) (by decide)).mpr q
    rcases t with t | ⟨t, n⟩
    · have a := t.apart (l' := [(0x6001FED0, 0x130), (0x10000FC8, 8), (F1 + 0x10000198, 8)]) (by decide +kernel)
      refine quiet (fun q => a ⟨_, .head _, q.1, by dsimp only; omega⟩) (fun q => a ⟨_, .tail _ (.head _), q.1, by unfold Flag at q; dsimp only; omega⟩) (fun q => a ⟨_, .tail _ (.tail _ (.head _)), q.1, by dsimp only; omega⟩) (t.apart (by decide +kernel))
    · have a := t.apart (l' := [(0x6001FED0, 0x130), (0x10000FC8, 8)]) (by decide +kernel)
      exact quiet (fun q => a ⟨_, .head _, q.1, by dsimp only; omega⟩) (fun q => a ⟨_, .tail _ (.head _), q.1, by unfold Flag at q; dsimp only; omega⟩) n (t.apart (by decide +kernel))
  rest y ho _ _ hc := by
    have ho := O_iff.mp ho
    by_cases f : Flag y.toNat
    · exact .inr f
    refine .inl (quiet (fun q => ho ⟨(0x60000120, 0x1FEE0), by decide +kernel, by dsimp only; omega, by dsimp only; omega⟩) f (fun q => ho ⟨(fs1.toNat + 0x10000180, 32), by decide +kernel, ?_, ?_⟩) fun q => hc (.inl q))
    · have e : fs1.toNat = F1 := by decide
      dsimp only; omega
    · have e : fs1.toNat = F1 := by decide
      dsimp only; omega
  src x k h := by
    obtain ⟨h1, h2, h3, -⟩ := sz_ (osb_in ((obs0.mo x k).mpr h))
    exact .inl ⟨h2, show x < 0x5FFF0000 by omega⟩

/-- What main knows. -/
def r0 : Roots := ⟨fun i => if i = 12 then some va0 else if i = 14 then some vl0 else if i = 15 then some nilWord else none, fun _ => False⟩
theorem chk : S.Chk false r0 M0 := ⟨S.e, va0, vl0, S_ok, all_ok, ⟨by show readZ M0 Co.Ex.G.cur 8 = shrW 0 1; decide +kernel, by show readZ M0 Co.Ex.G.rtop 8 = shrW (shlW (Co.Ex.G.top 0) 1) 1; decide +kernel, Co.Ex.tab0⟩, Co.Ex.bd0, rfl, rfl, rfl⟩
theorem evok : EvOk (Y true).O ((Y true).stk false) ((Y true).fs false) ((Y true).V false) (.gc r0 M0 ⟨0, 0x66000000⟩) (.gc mc) := by
  refine ⟨fun p w h => ?_, fun _ _ => rfl, rfl, by show 0x60000120 ≤ (0x6001FFF0 : UInt64).toNat ∧ (0x6001FFF0 : UInt64).toNat < 0x60020000; decide, fun _ h => h.elim, by decide, Co.Ex.vt_ (by decide +kernel) _⟩
  have h : (if p = 12 then some va0 else if p = 14 then some vl0 else if p = 15 then some nilWord else none) = some w := h
  split at h
  · rename_i e; subst e; exact ⟨by decide, Option.some.inj h⟩
  split at h
  · rename_i e; subst e; exact ⟨by decide, Option.some.inj h⟩
  split at h
  · rename_i e; subst e; exact ⟨by decide, Option.some.inj h⟩
  · exact absurd h nofun

/-- The collector's code is the example's. -/
theorem inCode : InCode C Ex3.code Ex3.E0 where
  code_ := rfl
  base_ := rfl
  parts := ⟨Ex3.cod.lo, Ex3.cod.a, Ex3.cod.b, Ex3.cod.d, Ex3.cod.e, Ex3.cod.f, Ex3.cod.l⟩
  swap := ⟨Ex3.codS.a, Ex3.codS.b, Ex3.codS.c, Ex3.codS.x, Ex3.codS.d, Ex3.codS.e⟩
  ent := Ex3.entT
  at_ := rfl
  tab := Ex3.cpx.tab

/-- The collector is called with objects in the first space. -/
theorem fits : Fits Co.Ex.K0 Co.Ex.d0 C where
  lo := rfl
  hi := rfl
  ts := .inl ⟨rfl, rfl⟩
  la := rfl
  cb := cb_
  cnt := by decide +kernel
  d88 := ⟨.inl (.inr (.inl (by decide))), by decide +kernel, by decide +kernel⟩
/-- What it leaves is what the next one needs, the words and the heap. -/
theorem cols : Cols S C false mc := fun r M b a hE h A => by
  refine ⟨_, h.lay (fun y => (Co.Ex.Y0_O y).mpr) fun _ => rfl, fun ⟨n, m, d, hc, _⟩ => ?_⟩
  have e : ∀ x, (Y true).O x → M x.toNat = M0 x.toNat := fun x hx => (hE.2.1 x hx).symm
  have h0 : Cwd Co.Ex.K0 Co.Ex.d0 M := Co.Ex.cwd_keep (gc := true) (oo := Co.Ex.o0) Co.Ex.cwd0 fun y o _ _ _ => e y o
  obtain rfl := hc.uniq h0 (by decide) (by decide)
  exact ⟨_, Cwd.aft hc fits h A (fun y ⟨h1, h2, h3, _, h4, h5⟩ => ⟨O_iff.mpr h1, fun k => Co.Ex.ncc h2 h3, h4, h5⟩) (fun a ha i hi => (Co.Ex.words_ok (gc := true) (oo := Co.Ex.o0) (List.all_eq_true.mp Co.Ex.wds_ok a ha) i hi).1), A.mks⟩
/-- **Called there, the collector's code comes back, and the coroutines keep all they count on.** -/
theorem swept : Reaches Ex3.code Ex3.E0 (fun m' => ∃ a, (Y true).Coll false mc a ∧ m' = mc.swept a m') (Gcp.called mc) :=
  (held.swept inCode.parts inCode.swap inCode.ent inCode.at_ inCode.tab S_ok Co.Ex.Y_ok rfl cols chk evok).sure over_
end Mvmproof.Co.JoinEx
