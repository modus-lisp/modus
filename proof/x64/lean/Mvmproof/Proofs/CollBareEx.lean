import Mvmproof.Proofs.CollEntryB
import Mvmproof.Proofs.CollMovedEx

/-!
# A collection of the SEV-SNP builder's kernel

The spaces, the bitmaps and the stack are where that kernel has them: two spaces of 1112 MB from 0x10001000, the bitmaps above 0x9C000000, the stack below 0x0C000000, and the handlers' frames below the heap.
A cons, a vector that is its CAR and a string are pointed to from the stack (the word R11 is taken from), an extra value and a fixed root.
`swept`: what `calledB_fits` asks is so here.
-/
namespace Mvmproof.Gcp.ExB
open Mvmproof Mvmproof.Gcp
open Mvmproof.Co (Rts PtrC PtrO boxed Live Moved)
open Mvmproof.Gcp.Ex3 (Mw mw_nz)

/-- The collector's entry, where it is in the kernel made from 5d3306ff. -/
@[reducible] def gca : Gca := ⟨0x2418270, true⟩
attribute [local instance] gca
/-- There are no others; the words that only the hosted build writes are not written. -/
@[reducible] def oth : Oth := ⟨fun _ => False, Zb, fun _ => False, fun _ h => h.elim⟩
attribute [local instance] oth

def A : Nat := 0x2418270 + 10267
def G : Geo where
  pb := 0x10001000
  pe := 0x9BFFF000
  b := 0x9C08C000
  c := 0x9D88C000
  lo := 0x10001000
  hi := 0x55800000
  ts := 0x55800000
  te := 0x9AFFF000
  la := 0x9B000000
  lb := 0x9B000000

theorem zb {y : Nat} (h : Zb y) : 0x10000C30 ≤ y ∧ y < 0x10000FFC ∧ ((0x10000C30 ≤ y ∧ y < 0x10000C38) ∨ (0x10000D60 ≤ y ∧ y < 0x10000D68) ∨ (0x10000FC8 ≤ y ∧ y < 0x10000FD0) ∨ 0x10000FF8 ≤ y) := by
  obtain ⟨p, hp, h1, h2⟩ := h
  simp only [zw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp only [UInt64.reduceToNat] at h1 h2 <;> omega

theorem ok : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := by simp only [Geo.H, G] at h ⊢; omega
  heap y h := by simp only [Geo.H, Low, Bm.In, Bm.len, G] at h ⊢; omega
  low y h := by simp only [Low, Bm.In, Bm.len, G] at h ⊢; omega
  nr _ _ := id
  ft := by decide
  fl := by decide
  tl := by decide
  al := by decide
  ne := by decide
  lim := by decide
  gsl := by decide

/-- RBP, and RSP, when the first root is looked at. -/
def bp : UInt64 := 0x0BFFFF88
def ws : List (Nat × Nat) := [
  -- the page base, the bitmaps, the spaces, the stack's end, the count, that a collection is under way
  (0x10000E00, 0x10001000), (0x10000E18, 0x9C08C000), (0x10000F98, 0x1800000), (0x10000040, 0x10001000), (0x10000048, 0x55800000), (0x10000050, 0x457FF000), (0x10000058, 0x0C000000), (0x10000060, 6), (0x10000D28, 1),
  -- the objects and their marks
  (0x10001C00, 0x10001C19), (0x10001C08, 5),
  (0x10001C10, 0x232), (0x10001C18, 0), (0x10001C20, 0x10001C01), (0x10001C28, 0x10001C39),
  (0x10001C30, 0x231), (0x10001C38, 0), (0x10001C40, 0x10001C01), (0x10001C48, 7),
  (0x9C08C018, 0xB), (0x9D88C018, 1),
  -- the stack: RBP, R11, R0, the return address; the caller's words
  (0x0BFFFF88, 0x0BFFFFF8), (0x0BFFFF98, 0x10001C01), (0x0BFFFFE0, 0x1234), (0x0BFFFFE8, 0x2000000), (0x0BFFFFF0, 0x10001C19), (0x0BFFFFF8, 5),
  -- two values, a fixed root
  (0x10000090, 4), (0x10000098, 0x10001C19), (0x10000080, 0x10001C39)]
def M : Nat → UInt8 := Mw ws

/-- What is read and stays. -/
def kl : List (Nat × Nat) := lowOwn ++ [(16, 8), (77952, 16), (0x10000040, 64), (0x10000090, 8), (0x10000C30, 8), (0x10000C88, 8), (0x10000CC8, 8), (0x10000D28, 8)]
/-- The roots. -/
def dl : List Nat := (List.range 15).map (0x0BFFFF88 + 8 * ·) ++ [0x10000FA0, 0x10000FB0, 0x10000D88, 0x10000080, 0x10000088, 0x10000148, 0x10000170, 0x10000F00, 0x10000098]

/-- The words the entry writes: those of the frame, and that a collection is under way. -/
def wb : List Nat := (List.range 13).map (0x0BFFFF88 + 8 * ·) ++ [0x10000D28]
/-- Memory at the call. -/
def Mb (a : Nat) : UInt8 := if wb.any fun p => p ≤ a ∧ a < p + 8 then 0 else M a
theorem mb {a : Nat} (h : ∀ p ∈ wb, ¬ (p ≤ a ∧ a < p + 8)) : M a = Mb a := by
  unfold Mb
  refine (ite_eq_right fun q => ?_).symm
  obtain ⟨p, hp, q⟩ := List.any_eq_true.mp q
  exact h p hp (of_decide_eq_true q)

/-- The machine at the call: R11 is the cons, R15 is NIL. -/
def mc : X where
  rip := 0x1FFFFFB
  reg p := if p = 0 then 0x1234 else if p = 4 then 0x0BFFFFF0 else if p = 5 then 0x0BFFFFF8 else if p = 11 then 0x10001C01 else if p = 12 then 0x54000000 else if p = 14 then 0x54000000 else if p = 15 then 0xDEAD0001 else 0
  zf := false
  sf := false
  cf := false
  of := false
  mem := Mb

def C0 : Rcx where
  code := colB.bytes
  base := 0x2418270
  A := A
  G := G
  M0 := M
  top := 0x10001C50
  sp := bp
  z := Sgs mc
  bp := bp
  K a := ∃ p ∈ kl, p.1 ≤ a ∧ a < p.1 + p.2
  D _ := False
  W _ := False
def C : Rcx := { C0 with D := C0.RA bp }

theorem kw {a : UInt64} (h : ∃ p ∈ kl, p.1 ≤ a.toNat ∧ a.toNat + 8 ≤ p.1 + p.2) : C.Kw a := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := (by decide : ∀ p ∈ kl, p.1 + p.2 < 2 ^ 63) p hp
  intro i hi
  have e := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact ⟨p, hp, by rw [e]; omega, by rw [e]; omega⟩

/-- The words among the marks. -/
theorem wsb : ∀ p ∈ ws, p.1 + 8 ≤ 0x9C08C000 ∨ p.1 = 0x9C08C018 ∨ p.1 = 0x9D88C018 := by decide

theorem at_ : G.At M where
  bm := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  gate := .inl (by decide +kernel)
  gsw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ts := by decide +kernel
  rgn := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ar := by decide +kernel
  arw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel

theorem spn : bp.toNat = 0x0BFFFF88 := rfl
theorem stk : G.Stk M bp 15 where
  fit := by decide +kernel
  heap y h := by simp only [Geo.H, G] at h; have := spn; unfold Off; omega
  bm y h := by simp only [Bm.In, Bm.len, G] at h; have := spn; unfold Off; omega
  low y h := by simp only [Low] at h; have := spn; unfold Off; omega
  rgn := by simp only [Off]; decide +kernel
  arw := by simp only [Off]; decide +kernel
  gsw := by simp only [Off]; decide +kernel
  own y h := ⟨id, fun z => h (by have := zb z; have := spn; unfold Off; omega)⟩
  hbO y h := ⟨id, fun z => by have := zb z; simp only [Geo.H, Bm.In, Bm.len, G] at h; omega⟩

theorem nzb {a j : Nat} (h : (M a).toNat.testBit j = true) : ∃ p ∈ ws, p.1 ≤ a ∧ a < p.1 + 8 := mw_nz h

theorem sta {x : Nat} {k : Bool} (h : Sta G M x k) : (x = 0x10001C00 ∧ k = true) ∨ (x = 0x10001C10 ∧ k = false) ∨ (x = 0x10001C30 ∧ k = false) := by
  have src : 0x10001000 ≤ x ∧ x < 0x9B000000 := by
    have := h.src; unfold Geo.F at this; simp only [G] at this; omega
  have al := h.al
  have s : (M (0x9C08C000 + (x - 0x10001000) / 16 / 8)).toNat.testBit ((x - 0x10001000) / 16 % 8) = true := h.start
  have e : 0x9C08C018 ≤ 0x9C08C000 + (x - 0x10001000) / 16 / 8 ∧ 0x9C08C000 + (x - 0x10001000) / 16 / 8 < 0x9C08C020 := by
    obtain ⟨p, hp, q⟩ := nzb s
    have := wsb p hp; omega
  have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x9C08C018 + j)).toNat.testBit b = true → j = 0 ∧ (b = 0 ∨ b = 1 ∨ b = 3) := by decide +kernel
  have := t ((x - 0x10001000) / 16 / 8 - 0x18) (by omega) ((x - 0x10001000) / 16 % 8) (by omega) (by rw [show 0x9C08C018 + ((x - 0x10001000) / 16 / 8 - 0x18) = 0x9C08C000 + (x - 0x10001000) / 16 / 8 by omega]; exact s)
  have hx : x = 0x10001C00 ∨ x = 0x10001C10 ∨ x = 0x10001C30 := by omega
  have hk := h.kind
  rcases hx with rfl | rfl | rfl
  · exact .inl ⟨rfl, hk.symm.trans (by decide +kernel)⟩
  · exact .inr (.inl ⟨rfl, hk.symm.trans (by decide +kernel)⟩)
  · exact .inr (.inr ⟨rfl, hk.symm.trans (by decide +kernel)⟩)

theorem z1 : szs M 0x10001C00 true = 16 := by decide +kernel
theorem z2 : szs M 0x10001C10 false = 32 := by decide +kernel
theorem z3 : szs M 0x10001C30 false = 32 := by decide +kernel

theorem wf0 : Wf0 G M 0x10001C50 where
  obj x k h := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [z1]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z2]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z3]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
  dj x k y j h h' ne := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases sta h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [z1, z2, z3] <;> omega
  fw x k h e := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd e (by decide +kernel)
  clr k z h1 h2 := by
    simp only [G] at h1 h2
    cases e : bitAt M (G.base k) G.pb z with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨p, hp, q⟩ := nzb (show (M (G.base k + (z - 0x10001000) / 16 / 8)).toNat.testBit ((z - 0x10001000) / 16 % 8) = true from e)
      have hb : G.base k = 0x9C08C000 ∨ G.base k = 0x9D88C000 := by cases k; exact .inl rfl; exact .inr rfl
      have := wsb p hp; omega
  hi := by decide
  room := by decide
  lt := by decide
theorem wf : Wf G M 0x10001C50 := wf0.wf (by decide) fun _ _ => trivial

theorem klr : ∀ p ∈ kl, (p.1 + p.2 ≤ 0x0BFFFF00 ∨ (0x0C000000 ≤ p.1 ∧ p.1 + p.2 ≤ 0x10001000)) := by decide
theorem dlr : ∀ c ∈ dl, c % 8 = 0 ∧ 0x0BFFFF88 ≤ c ∧ c + 8 ≤ 0x10001000 ∧ (c + 8 ≤ 0x10000C30 ∨ 0x10000C38 ≤ c) ∧ (c + 8 ≤ 0x10000D60 ∨ 0x10000D68 ≤ c) ∧ c + 8 ≤ 0x10000FC8 := by decide
theorem dkl : ∀ c ∈ dl, ∀ p ∈ kl, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c := by decide
theorem out {a : Nat} (h : a < 0x10001000) : ¬ G.H a ∧ ¬ G.In a := by
  constructor <;> intro q
  · simp only [Geo.H, G] at q; omega
  · simp only [Bm.In, Bm.len, G] at q; omega

/-! ## Which the roots are -/

theorem raL {c : Nat} (h : C0.RA bp c) : c ∈ dl := by
  rcases h with h | ⟨q, hq, rfl⟩ | h | ⟨h, -⟩
  · obtain ⟨i, hi, rfl⟩ := Ex3.rng (n := 15) h (by decide +kernel)
    exact (by decide +kernel : ∀ i, i < 15 → bp.toNat + 8 * i ∈ dl) i hi
  · exact (by decide : ∀ q ∈ fixR, q.2 ∈ dl) q hq
  · obtain ⟨i, hi, rfl⟩ := h
    rw [show C0.mn (C0.r (C0.z.1 + 0x10000C30)) = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi; decide +kernel
  · cases h
theorem dL {c : Nat} (h : C.D c) : c ∈ dl := raL h

/-! ## What the theorem asks -/

theorem cok : C.Ok where
  ok := ok
  rp _ _ _ _ _ := trivial
  wf := wf
  fit := by decide +kernel
  kp a h := by
    obtain ⟨p, hp, h1, h2⟩ := h
    have := klr p hp
    have o := out (a := a) (by omega)
    exact ⟨by omega, o.1, o.2, id, by show Off bp 15 a; have := spn; unfold Off; omega⟩
  own a h := by
    have r1 : rgn M = 0x10000040 := by decide +kernel
    have r2 : arW M = 77952 := by decide +kernel
    have h : Own G M a := h
    unfold Own at h
    rw [r1, r2] at h
    rcases h with ⟨w, hw, q⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨w, List.mem_append_left _ hw, q⟩
    · exact ⟨(0x10000040, 64), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 0x10000040 ≤ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat ∧ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat < 0x10000040 + 64) i hi⟩
    · exact ⟨(77952, 16), by decide, (by decide +kernel : ∀ i : Nat, i < 16 → 77952 ≤ ((77952 : UInt64) + i.toUInt64).toNat ∧ ((77952 : UInt64) + i.toUInt64).toNat < 77952 + 16) i hi⟩
    · exact ⟨(16, 8), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 16 ≤ ((0 : UInt64) + 16 + i.toUInt64).toNat ∧ ((0 : UInt64) + 16 + i.toUInt64).toNat < 16 + 8) i hi⟩
  gs := rfl
  rt c h := by
    have h := dL h
    have := dlr c h
    refine ⟨this.1, by omega, fun i hi => ?_⟩
    have o := out (a := c + i) (by omega)
    exact ⟨o.1, o.2, fun ⟨p, hp, q⟩ => by have := dkl c h p hp; omega, id, by show Off bp 15 (c + i); have := spn; unfold Off; omega⟩
  xs _ h := h.elim
  rR c h _ _ _ i hi z := by
    have := dlr c (dL h); have := zb z; omega
  xO _ h := h.elim

theorem aok : C.AOk bp where
  f1 h := nomatch h
  f2 h := nomatch h
  on h := nomatch h
  se h := nomatch h
  rs := ⟨kw (by decide +kernel), kw (by decide +kernel)⟩
  s0 := by rw [ite_eq_left (by decide +kernel)]; rfl
  w := kw (by decide +kernel)
  mv := kw (by decide +kernel)
  hf h := nomatch h

theorem all : C.All bp := ⟨cok, at_, aok, (fun h => nomatch h), (fun h => nomatch h), kw (by decide +kernel), by decide +kernel, fun _ => ⟨.inl, fun h => h.resolve_right fun q => nomatch q.1⟩, fun _ h => h⟩

/-- The words that are written at the end, and those that are read. -/
def aw : List Nat := [0x10000040, 0x10000048, 0x10000D28, 0x10000060]
def ar : List Nat := [0x10000F08, 0x10000050, 0x10000E00, 0x10000E18, 0x10000F98, 0x10000C88]
theorem wdE (i : Nat) (hi : i < 4) : (C.wd i).toNat = aw.getD i 0 := match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
theorem rdE : C.rds.map UInt64.toNat = ar := rfl

theorem fin_ : C.Fin where
  k a h := by
    have := (by decide +kernel : ∀ a ∈ ar, (∃ p ∈ kl, p.1 ≤ a ∧ a + 8 ≤ p.1 + p.2) ∧ a < 2 ^ 63) a.toNat (rdE ▸ List.mem_map_of_mem h)
    exact ⟨kw this.1, by omega⟩
  kw i hi := by
    have hi : i < 4 := hi
    have := (by decide +kernel : ∀ i, i < 4 → (∃ p ∈ kl, p.1 ≤ aw.getD i 0 ∧ aw.getD i 0 + 8 ≤ p.1 + p.2) ∧ aw.getD i 0 < 2 ^ 63) i hi
    rw [← wdE i hi] at this
    exact ⟨kw this.1, by omega⟩
  ap i hi a h := by
    have hi : i < 4 := hi
    unfold Ap; rw [wdE i hi]
    refine (by decide +kernel : ∀ i, i < 4 → ∀ a ∈ 0x10000FF8 :: 16 :: ar, aw.getD i 0 + 8 ≤ a ∨ a + 8 ≤ aw.getD i 0) i hi _ ?_
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (rdE ▸ List.mem_map_of_mem h))
  dj i hi j hj := by
    have hi : i < 4 := hi
    unfold Ap; rw [wdE i hi, wdE j (by omega)]
    exact (by decide +kernel : ∀ i, i < 4 → ∀ j, j < i → aw.getD i 0 + 8 ≤ aw.getD j 0 ∨ aw.getD j 0 + 8 ≤ aw.getD i 0) i hi j hj
  reg := by decide +kernel
  d88 := ⟨.inr (.inl ⟨(193, 0x10000D88), by decide, rfl⟩), by decide +kernel⟩
  n := by decide +kernel
  te := by decide
  tm := by decide
  big := by decide
  al := by decide
  cv := by decide
  c88 := by decide +kernel
  arm h := nomatch h
  tb h := nomatch h
  fc h := nomatch h
  lb h := nomatch h
  thr h := nomatch h
  fr i hi := .inl ⟨i, rfl, (by decide +kernel : ∀ i, i < 13 → bp.toNat + 8 * i < C0.sE.toNat) i hi⟩
  wO i hi _ y h := by
    have hi : i < 4 := hi
    have := (by decide +kernel : ∀ i, i < 4 → aw.getD i 0 + 8 ≤ 0x10000C30 ∨ aw.getD i 0 = 0x10000D28) i hi
    unfold Bw at h; rw [wdE i hi] at h
    exact ⟨id, fun z => by have := zb z; omega⟩

/-! ## The code -/

theorem rt : RtAt C.code C.base gcA colB := ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, colB_ok, by decide +kernel, fun u h e => h (by omega)⟩
theorem cat {n o : Nat} {T : Rt} (h : n = 0x2418270 + o := by decide) : CAt C.code C.base n (some o) T := by
  unfold CAt; exact (ite_eq_left (c := (true = true)) rfl).symm ▸ ⟨o, rfl, h, rt⟩
theorem cod : C.Code := ⟨by decide, cat, (fun h => nomatch h), (fun h => nomatch h), cat, cat, cat⟩
theorem codS : C.CodeS := ⟨cat, cat, cat, (fun h => nomatch h), (fun h => nomatch h), cat⟩

theorem ent : EntB C mc where
  sp := rfl
  rsp := rfl
  sg := rfl
  rip := by decide
  fr a _ h1 h2 := mb fun p hp q => by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi := List.mem_range.mp hi
      refine h2 i hi ?_
      unfold Bw; rw [(by decide +kernel : ∀ i, i < 13 → (C.fp i).toNat = 0x0BFFFF88 + 8 * i) i hi]; exact q
    · rw [List.mem_singleton.mp hp] at q; exact h1 q
  v := by decide +kernel
  ra := by decide +kernel
  on := by decide +kernel
  off := by decide +kernel
  lo := by decide +kernel
  d8 := .inr (by decide)
  F := ⟨by decide +kernel, fun y h => ⟨id, fun z => h (by have := zb z; have : (C.bp + 104).toNat = 0x0BFFFFF0 := rfl; unfold Off; omega)⟩⟩
  kb := ⟨rfl, fun y h => ⟨h, by
    obtain ⟨p, hp, h1, h2⟩ := h
    have := (by decide +kernel : ∀ p ∈ zw, ∀ i, i < p.2 → M (p.1.toNat + i) = 0) p hp (y - p.1.toNat) (by omega)
    rwa [show p.1.toNat + (y - p.1.toNat) = y by omega] at this⟩⟩

/-! ## The program that called it -/

/-- One stack, no window; the code is from 0x100000 up to 0x3000000. -/
def Y0 : _root_.Mvmproof.Lay Unit where
  lo _ := 0x0BFFF000
  hi _ := 0x0C000000
  fs _ := 0
  tab x := 0x2418270 ≤ x.toNat ∧ x.toNat < 0x2418270 + 6730
  ra w := 0x100000 ≤ w.toNat ∧ w.toNat < 0x3000000
def Hh (y : UInt64) : Prop := G.H y.toNat
/-- What the collector writes elsewhere: its words, the roots, the bitmaps. -/
def chw : List (Nat × Nat) := aw.map (·, 8) ++ dl.map (·, 8) ++ [(G.b, G.len), (G.c, G.len)]
def Chh (y : UInt64) : Prop := ∃ q ∈ chw, q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2
/-- Of a collection it is said that it is one as `Moved` says, after which the heap is as the next one needs it. -/
def Yb : _root_.Mvmproof.Lay Unit := { Y0 with
  col := fun _ ev a => match ev with
    | .gc r M _ => ∃ h1, Moved Y0 Hh (Rcx.ob C Hh) Chh r M a h1 ∧ Mks G.toBm C.dm (a.oput M) (a.reg 12).toNat h1
    | _ => True }

theorem hB {o : Nat} : hByte o ↔ (0x10000180 ≤ o ∧ o < 0x100001A0) ∨ (0x10000400 ≤ o ∧ o < 0x10000408) ∨ (0x10000C10 ≤ o ∧ o < 0x10000C30) ∨ (0x0FD00000 ≤ o ∧ o < 0x0FD04000) ∨ (0x10000D08 ≤ o ∧ o < 0x10000D30) := Iff.rfl
theorem win_ {j : Unit} {x : UInt64} (h : Yb.win j x) : hByte x.toNat := by
  have h : hByte (x - 0).toNat := h
  rwa [UInt64.sub_zero] at h

/-- Bytes that are the program's. -/
theorem yo {x : UInt64} (h : 0x10000000 ≤ x.toNat) (n : ¬ hByte x.toNat) : Yb.O x := by
  rintro (t | ⟨j, t | t⟩)
  · have t : 0x2418270 ≤ x.toNat ∧ x.toNat < 0x2418270 + 6730 := t; omega
  · have t : 0x0BFFF000 ≤ x.toNat ∧ x.toNat < 0x0C000000 := t; omega
  · exact n (win_ t)
theorem hho {y : UInt64} (h : Hh y) : 0x10001000 ≤ y.toNat ∧ y.toNat < 0x9B000000 := by
  have h : G.H y.toNat := h
  simp only [Geo.H, G] at h; omega

theorem lo5 (b : UInt64) (hb : b ∈ Rts ++ [268435520, 268435536]) (k : Nat) (hk : k < 8) : Yb.O (b + k.toUInt64) := by
  have t : (Rts ++ [268435520, 268435536]).all (fun b => Nat.ble 0x10000040 b.toNat && Nat.ble b.toNat 0x10000FB0 && (Nat.ble (b.toNat + 8) 0x10000180 || Nat.ble 0x10000F00 b.toNat)) = true := by decide +kernel
  have t := List.all_eq_true.mp t b hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at t
  have e := an (a := b.toNat) (i := k) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact yo (by omega) (by rw [e, hB]; omega)

/-- Bytes that are not among those the collector writes. -/
theorem quiet {n : Nat} (no : ∀ q ∈ chw, ¬ (q.1 ≤ n ∧ n < q.1 + q.2)) (st : n < 0x0BFFF000 ∨ 0x0C000000 ≤ n) : C.Quiet n := by
  refine ⟨?_, ?_, id, ?_, ?_⟩
  · show Off bp 15 _; have := spn; unfold Off; omega
  · rintro (h | h)
    · exact no (G.b, G.len) (by unfold chw; simp) h
    · exact no (G.c, G.len) (by unfold chw; simp) h
  · intro c h; exact no (c, 8) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (dL h))))
  · intro i hi h
    have hi : i < 4 := hi
    unfold Bw at h; rw [wdE i hi] at h
    have : aw.getD i 0 ∈ aw := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact hi)]; exact List.getElem_mem _
    exact no (_, 8) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem this))) h
theorem unw {n : Nat} (no : ∀ q ∈ chw, ¬ (q.1 ≤ n ∧ n < q.1 + q.2)) : UnwB n := fun h => no (0x10000D28, 8) (by decide +kernel) h

/-- No byte the collector writes is one of a handler frame, nor of the words beside it, but those of the word that says it is under way. -/
theorem wn : ∀ q ∈ chw, q = (0x10000D28, 8) ∨ ∀ w ∈ [(0x10000180, 0x20), (0x10000400, 8), (0x10000C10, 0x20), (0x0FD00000, 0x4000), (0x10000D08, 0x28)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1 := by decide +kernel
theorem win_q {y : UInt64} (h : hByte y.toNat) : ¬ Hh y ∧ ((C.Quiet y.toNat ∧ UnwB y.toNat) ∨ (bareM = true ∧ Trn y.toNat)) := by
  rw [hB] at h
  refine ⟨fun q => by have := hho q; omega, ?_⟩
  by_cases t : Trn y.toNat
  · exact .inr ⟨rfl, t⟩
  have no : ∀ q ∈ chw, ¬ (q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2) := fun q hq c => by
    rcases wn q hq with rfl | w
    · exact t c
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at w; omega
  exact .inl ⟨quiet no (by omega), unw no⟩

/-! ## The marks -/

theorem bit {k : Bool} {z : Nat} (h : bitAt M (G.base k) G.pb z = true) (h0 : z % 16 = 0) (h1 : G.pb ≤ z) (h2 : z < G.pe) : (z = 0x10001C00 ∨ k = false ∧ (z = 0x10001C10 ∨ z = 0x10001C30)) := by
  have pb : G.pb = 0x10001000 := rfl
  have pe : G.pe = 0x9BFFF000 := rfl
  have h : (M (G.base k + (z - 0x10001000) / 16 / 8)).toNat.testBit ((z - 0x10001000) / 16 % 8) = true := h
  have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x9C08C018 + j)).toNat.testBit b = true → j = 0 ∧ (b = 0 ∨ b = 1 ∨ b = 3) := by decide +kernel
  have t' : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x9D88C018 + j)).toNat.testBit b = true → j = 0 ∧ b = 0 := by decide +kernel
  have r := nzb h
  cases k
  · rw [show G.base false = 0x9C08C000 from rfl] at h r
    have e : 0x18 ≤ (z - 0x10001000) / 16 / 8 ∧ (z - 0x10001000) / 16 / 8 < 0x20 := by
      obtain ⟨p, hp, q⟩ := r
      have := wsb p hp; omega
    have := t ((z - 0x10001000) / 16 / 8 - 0x18) (by omega) ((z - 0x10001000) / 16 % 8) (by omega) (by rw [show 0x9C08C018 + ((z - 0x10001000) / 16 / 8 - 0x18) = 0x9C08C000 + (z - 0x10001000) / 16 / 8 by omega]; exact h)
    exact (by omega : z = 0x10001C00 ∨ z = 0x10001C10 ∨ z = 0x10001C30).imp_right fun h => ⟨rfl, h⟩
  · rw [show G.base true = 0x9D88C000 from rfl] at h r
    have e : 0x18 ≤ (z - 0x10001000) / 16 / 8 ∧ (z - 0x10001000) / 16 / 8 < 0x20 := by
      obtain ⟨p, hp, q⟩ := r
      have := wsb p hp; omega
    have := t' ((z - 0x10001000) / 16 / 8 - 0x18) (by omega) ((z - 0x10001000) / 16 % 8) (by omega) (by rw [show 0x9D88C018 + ((z - 0x10001000) / 16 / 8 - 0x18) = 0x9D88C000 + (z - 0x10001000) / 16 / 8 by omega]; exact h)
    omega
theorem ob3 {x : Nat} {k : Bool} (h : Mo G.toBm M x k) : (x = 0x10001C00 ∧ k = true) ∨ (x = 0x10001C10 ∧ k = false) ∨ (x = 0x10001C30 ∧ k = false) := by
  obtain ⟨⟨h0, h1, h2, -⟩, h3, rfl⟩ := h
  rcases bit h3 h0 h1 h2 with rfl | ⟨-, rfl | rfl⟩
  · exact .inl ⟨rfl, by decide +kernel⟩
  · exact .inr (.inl ⟨rfl, by decide +kernel⟩)
  · exact .inr (.inr ⟨rfl, by decide +kernel⟩)
theorem obsM : Obs G.toBm (Mo G.toBm M) M where
  at_ := at_.bm
  al _ _ h := h.1
  one _ h h' := Bool.noConfusion (h.2.2.symm.trans h'.2.2)
  start _ h0 h1 h2 h3 := ⟨fun h => ⟨_, ⟨h0, h1, h2, h3⟩, h, rfl⟩, fun ⟨_, h⟩ => h.2.1⟩
  cons _ h0 h1 h2 h3 := ⟨fun h => ⟨⟨h0, h1, h2, h3⟩, (by
    rcases bit h h0 h1 h2 with rfl | ⟨h, -⟩
    · decide +kernel
    · cases h), h⟩, fun h => h.2.2⟩

/-- The bitmaps and the words that say where they are are not among those the entry writes. -/
theorem inB {y : Nat} (h : G.In y) : 0x9C08C000 ≤ y := by simp only [Bm.In, G] at h; omega
theorem mbB {y : Nat} (h : G.In y) : Mb y = M y := (mb fun p hp => by
  have := inB h
  have := (by decide : ∀ p ∈ wb, p + 8 ≤ 0x10001000) p hp
  omega).symm
theorem cfgA {b : UInt64} (hb : b ∈ cfgWords) : 0x10000CE0 ≤ b.toNat ∧ b.toNat ≤ 0x10000F98 ∧ (b.toNat + 8 ≤ 0x10000D08 ∨ 0x10000D30 ≤ b.toNat) := by
  have t : cfgWords.all (fun b => Nat.ble 0x10000CE0 b.toNat && Nat.ble b.toNat 0x10000F98 && (Nat.ble (b.toNat + 8) 0x10000D08 || Nat.ble 0x10000D30 b.toNat)) = true := by decide +kernel
  have := List.all_eq_true.mp t b hb
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, and_assoc] using this
theorem cfgE {b : UInt64} (hb : b ∈ cfgWords) {k : Nat} (hk : k < 8) : (b + k.toUInt64).toNat = b.toNat + k := by
  have := cfgA hb
  have e := an (a := b.toNat) (i := k) (by omega)
  rwa [UInt64.ofNat_toNat] at e
theorem cfgO {b : UInt64} (hb : b ∈ cfgWords) {k : Nat} (hk : k < 8) : Yb.O (b + k.toUInt64) := by
  have := cfgA hb
  exact yo (by rw [cfgE hb hk]; omega) (by rw [cfgE hb hk, hB]; omega)
theorem mbC {b : UInt64} (hb : b ∈ cfgWords) : read64 Mb b = read64 M b := read64_agree fun k hk => by
  have := cfgA hb
  rw [cfgE hb hk]
  exact (mb fun p hp => by have := (by decide : ∀ p ∈ wb, p + 8 ≤ 0x0C000000 ∨ p = 0x10000D28) p hp; omega).symm

theorem yok : Yb.Ok where
  stk h := absurd rfl h
  win h := absurd rfl h
  sw {j k x} h h' := by
    have h : 0x0BFFF000 ≤ x.toNat ∧ x.toNat < 0x0C000000 := h
    have h' := win_ h'; rw [hB] at h'; omega
  ts {j x} t h := by
    have t : 0x2418270 ≤ x.toNat ∧ x.toNat < 0x2418270 + 6730 := t
    rcases h with h | h
    · have h : 0x0BFFF000 ≤ x.toNat ∧ x.toNat < 0x0C000000 := h; omega
    · have h := win_ h; rw [hB] at h; omega
  al _ := (by decide : 0x0C000000 % 8 = 0)
  par _ := rfl
  pal {j M s} h := by
    have h : some 0x0BFFF000 = some s := h
    cases h; exact ⟨by decide, Nat.le_refl _⟩

theorem call : CalledU UnwB C Yb () Hh Chh mc where
  ok := yok
  h _ := fun h => h
  ho y h := yo (by have := hho h; omega) (by have := hho h; rw [hB]; omega)
  lo := lo5
  fr := frame_on (Y := Yb) yok (by decide +kernel) (by decide +kernel)
  np p h := by
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨fun q => absurd q.1 (by decide), fun q => absurd q.1 (by decide)⟩
    · exact ⟨fun q => absurd q.1 (by decide), fun q => absurd q.1 (by decide)⟩
    · exact ⟨fun q => absurd q.1 (by decide), fun q => absurd q.1 (by decide)⟩
    · exact ⟨fun q => absurd (hho q.2.1).2 (by decide), fun q => absurd q.1 (by decide)⟩
  ra w h := by
    have h : 0x100000 ≤ w.toNat ∧ w.toNat < 0x3000000 := h.elim id fun h => by rw [h]; decide
    have := UInt64.toNat_sub_of_le w 1 (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    have := UInt64.toNat_sub_of_le w 9 (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    exact ⟨fun q => by have := hho q.2.1; omega, fun q => by have := hho q.2.1; omega⟩
  st j w h q := by have := hho q; have h : 0x0BFFF000 ≤ w.toNat ∧ w.toNat < 0x0C000000 := h; omega
  own c c1 c2 c3 := by
    have c2 : 0x0BFFFFF0 ≤ c := c2
    have c3 : c < 0x0C000000 := c3
    refine .inl (.inl ⟨(c - 0x0BFFFF88) / 8, ?_, ?_⟩)
    · show c = 0x0BFFFF88 + _; omega
    · exact Nat.lt_of_lt_of_eq c3 (by decide +kernel : 0x0C000000 = C0.sE.toNat)
  par j hj := absurd rfl hj
  tw j hj := absurd rfl hj
  rts b hb := by
    rcases Ex3.rt3 hb with rfl | rfl | rfl
    · exact ⟨.inr (.inl ⟨(208, 0x10000080), by decide, rfl⟩), .inr (by decide)⟩
    · exact ⟨.inr (.inl ⟨(163, 0x10000FA0), by decide, rfl⟩), .inr (by decide)⟩
    · exact ⟨.inr (.inl ⟨(178, 0x10000FB0), by decide, rfl⟩), .inr (by decide)⟩
  win y h := win_q (h.elim win_ fun ⟨_, h, _⟩ => win_ h)
  rest y ho _ _ hc := by
    have st : ¬ (0x0BFFF000 ≤ y.toNat ∧ y.toNat < 0x0C000000) := fun h => ho (.inr ⟨(), .inl h⟩)
    have no : ∀ q ∈ chw, ¬ (q.1 ≤ y.toNat ∧ y.toNat < q.1 + q.2) := fun q h h' => hc ⟨q, h, h'⟩
    exact .inl ⟨quiet no (by omega), unw no⟩
  bo y h := yo (by have := inB h; omega) (by have := inB h; rw [hB]; omega)
  co _ hb _ hk := cfgO hb hk
  mks := (obsM.keep ok.bm (fun _ hb => mbC hb) fun _ hy => mbB hy).self
  src x k h := by
    rcases ob3 (h.same ok.bm fun _ hy => (mbB hy).symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact .inl ⟨by decide, by decide⟩
  hd x k h := by
    rcases ob3 (h.same ok.bm fun _ hy => (mbB hy).symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .of (by decide +kernel)
    · unfold Hd Hdr; decide +kernel
    · unfold Hd Hdr; decide +kernel
  big := by decide

/-- **The kernel's collector, called at `mc`, comes back with the machine `mc.swept a`, and `a` is as the theorems about a program ask.** -/
theorem swept : Reaches C.code C.base (fun m' => ∃ a, Yb.Coll () mc a ∧ m' = mc.swept a m') (called mc) :=
  calledB_fits rfl all fin_ cod codS rt rfl cat stk ent call wf0 (by decide) (by decide) fun _ _ _ _ _ h hm => ⟨_, ⟨h.fix, h.ptc, h.pto, h.slot, h.inj, h.root, h.rest, h.free, h.al, h.l8, h.room, h.top, h.lo, h.hi⟩, hm.mks⟩

/-- R11 and a word of the stack. -/
def rk : Roots := ⟨fun p => if p = 11 then some 0x10001C01 else none, fun w => w = 0x10001C19⟩
/-- There is something the program may know: R11, a word of its stack. -/
theorem known : EvOk Yb.O (Yb.stk ()) (Yb.fs ()) (Yb.V ()) (.gc rk Mb ⟨0, 0⟩) (.gc mc) :=
  ⟨fun p w h => by
    have h : (if p = 11 then some 0x10001C01 else none) = some w := h
    split at h
    · rename_i e; cases h; rw [e]; exact ⟨by decide, rfl⟩
    · exact absurd h nofun, fun _ _ => rfl, rfl, by show 0x0BFFF000 ≤ (0x0BFFFFF0 : UInt64).toNat ∧ (0x0BFFFFF0 : UInt64).toNat < 0x0C000000; decide,
    ⟨fun w h => ⟨0x0BFFFFF0, by decide, by show (0x0BFFFFF0 : UInt64).toNat ≤ _; decide, by show 0x0BFFF000 ≤ (0x0BFFFFF0 + 7 : UInt64).toNat ∧ (0x0BFFFFF0 + 7 : UInt64).toNat < 0x0C000000; decide, by
      have h : w = 0x10001C19 := h
      rw [h]; decide +kernel⟩, by decide, fun a h => by have h1 : 0x0C000000 ≤ a.toNat := h.2.1; have h2 : a.toNat + 8 ≤ 0x0C000000 := h.2.2; omega⟩⟩
end Mvmproof.Gcp.ExB
