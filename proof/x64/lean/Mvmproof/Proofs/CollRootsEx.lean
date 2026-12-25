import Mvmproof.Proofs.CollRootsAll
import Mvmproof.Proofs.CollEx

/-!
# The roots and the loop, used

The spaces are a running CLI's, as in `CollEx.lean`.  A cons, a vector that is its CAR and a string are pointed to from the thread's stack, an extra value, a fixed root, and
from a waiting coroutine's stack, second stack, window, binding and handler frame.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
attribute [local instance] Ex.gca
open Mvmproof.Gcp.Ex (G sp ok)

def A : Nat := 0x1f08d79
def B : Nat := 0x1f06e1d
theorem lA : rtAB.length = 501 := by decide +kernel
/-- The pieces, where they are in the image; what is between them is left out. -/
def code : List UInt8 := rtAB ++ (rtBB ++ (List.replicate (1364 - rtBB.length) 0 ++ (rtDB ++ (rtEB ++ (List.replicate (1655 - rtEB.length) 0 ++ (rtFB ++ (loopB ++ (List.replicate 3490 0 ++ scanB))))))))

/-- RBP; the coroutine's window. -/
def bp : UInt64 := 0x7FFC736FC040
def ws : List (Nat × Nat) := [(0x10000E00, 0x2000000400), (0x10000E18, 0x2071071000), (0x10000F98, 0xFE4000), (0x10000DA8, 0x7B4655C30000), (0x10000048, 0x2038000000),
  -- the objects and their marks
  (0x2000001000, 0x2000001019), (0x2000001008, 0x200002C951),
  (0x2000001010, 0x232), (0x2000001018, 0), (0x2000001020, 0x2000001001), (0x2000001028, 0x2000001039),
  (0x2000001030, 0x231), (0x2000001038, 0), (0x2000001040, 0x2000001001), (0x2000001048, 7),
  (0x2071071018, 0xB), (0x2072055018, 1),
  -- the collector's frame: the threads' block, this thread's number, that threads are looked at, its record; the stack's end
  (0x7FFC736FC038, 0x7B4655C00000), (0x7FFC736FC030, 2), (0x7FFC736FC028, 1), (0x7FFC736FC010, 0x7B4655C00100), (0x7B4655C00178, 0x7FFC736FC058),
  -- the stack
  (0x7FFC736FC040, 0x7FFC736FD000), (0x7FFC736FC048, 0x1F00000), (0x7FFC736FC050, 0x2000001001),
  -- two values, a fixed root
  (0x10000090, 4), (0x10000098, 0x2000001019), (0x10000080, 0x2000001039),
  -- the threads' block: slices, the arena, two slots, the second of a thread that is gone
  (0x7B4655C00058, 0x7B4655C10000), (0x7B4655C00060, 1), (0x7B4655C00088, 0x7B4655D80000), (0x7B4655C000F8, 2), (0x7B4655C001E8, 3),
  -- a coroutine: its stack, its window, its second stack
  (0x100050D0, 0x7B4655D00000), (0x7B4655D00000, 1), (0x7B4655D00008, 0x7B4655E00000), (0x7B4655D00010, 0x7B4655E00010), (0x7B4655D00018, 0x7B4600000000), (0x7B4655D00020, 0x7B4655F00000),
  (0x7B4655E00000, 0x2000001019), (0x7B4655E00008, 5),
  (0x7B4655F00000, 0x7B4655F10000), (0x7B4655F00010, 0x1000), (0x7B4655F00030, 0x7B4655F10008), (0x7B4655F10000, 0x2000001001),
  (0x7B4610000400, 1), (0x7B4610001018, 0x2000001039), (0x7B4610000198, 0x2000001001), (0x7B4610000C58, 2), (0x7B4610000C78, 0x2000001019)]
def M (a : Nat) : UInt8 := match ws.find? fun p => p.1 ≤ a ∧ a < p.1 + 8 with
  | some p => UInt8.ofNat (p.2 / 256 ^ (a - p.1))
  | none => 0

/-- What is read and stays. -/
def kl : List (Nat × Nat) := lowOwn ++ [(0x10000048, 8), (0x10000058, 8), (0x10000068, 8), (0x7B4655C43080, 16), (0x7FFC736FC028, 24), (0x7FFC736FC010, 8), (0x7B4655C00178, 8),
  (0x10000C30, 8), (0x10000090, 8), (0x10000D60, 8), (0x10000CC8, 8), (0x7B4655C00058, 16), (0x7B4655C00088, 8), (0x7B4655C000F8, 8), (0x7B4655C001E8, 8), (0x7B4655C1A000, 56),
  (0x100050D0, 8), (0x7B4655D00000, 3072), (0x7B4655F00000, 56), (0x7B4610000400, 8), (0x7B4610000C58, 16)]
/-- The roots. -/
def dl : List Nat := [0x7FFC736FC040, 0x7FFC736FC048, 0x7FFC736FC050, 0x10000FA0, 0x10000FB0, 0x10000D88, 0x10000080, 0x10000088, 0x10000148, 0x10000170, 0x10000F00, 0x10000098,
  0x7B4655E00000, 0x7B4655E00008, 0x7B4655F10000, 0x7B4610001018, 0x7B4610000198, 0x7B4610000C78]

def R (p : Nat) : UInt64 := if p = 1 then 0x2038000000 else if p = 3 then 0x2000000400 else if p = 5 then bp else if p = 13 then 0x2038000000 else 0
def m : X where
  rip := B
  reg p := if p = 4 then sp else R p
  zf := false
  sf := false
  cf := false
  of := false
  mem := M

def C0 : Rcx where
  code := code
  base := B
  A := A
  G := G
  M0 := M
  top := 0x2000001050
  sp := sp
  z := (0, 0, m.xmm)
  bp := bp
  K a := ∃ p ∈ kl, p.1 ≤ a ∧ a < p.1 + p.2
  D _ := False
  W a := 0x7FFC736FC020 ≤ a ∧ a < 0x7FFC736FC028
def C : Rcx := { C0 with D := fun c => C0.RA bp c ∨ C0.RD c }

theorem kw {a : UInt64} (h : ∃ p ∈ kl, p.1 ≤ a.toNat ∧ a.toNat + 8 ≤ p.1 + p.2) : C.Kw a := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := (by decide : ∀ p ∈ kl, p.1 + p.2 < 2 ^ 63) p hp
  intro i hi
  have e := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact ⟨p, hp, by rw [e]; omega, by rw [e]; omega⟩

theorem nzb {a j : Nat} (h : (M a).toNat.testBit j = true) : ∃ p ∈ ws, p.1 ≤ a ∧ a < p.1 + 8 := by
  unfold M at h
  split at h
  · rename_i p e
    exact ⟨p, List.mem_of_find?_eq_some e, of_decide_eq_true (List.find?_some (p := fun p : Nat × Nat => decide (p.1 ≤ a ∧ a < p.1 + 8)) e)⟩
  · exfalso; revert h; show Nat.testBit 0 j = true → False; simp
/-- The words among the marks. -/
theorem wsb : ∀ p ∈ ws, p.1 + 8 ≤ 0x2071071000 ∨ 0x2073000000 + 0x100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018 := by decide

theorem at_ : G.At M where
  bm := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  gate := by decide +kernel
  ts := by decide +kernel
  rgn := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ar := by decide +kernel
  arw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel

theorem spn : sp.toNat = 0x7FFC736FC000 := rfl
theorem stk : G.Stk M sp 14 where
  fit := by decide +kernel
  heap y h := by simp only [Geo.H, G] at h; have := spn; unfold Off; omega
  bm y h := by simp only [Bm.In, Bm.len, G] at h; have := spn; unfold Off; omega
  low y h := by simp only [Low] at h; have := spn; unfold Off; omega
  rgn := by simp only [Off]; decide +kernel
  arw := by simp only [Off]; decide +kernel

theorem sta {x : Nat} {k : Bool} (h : Sta G M x k) : (x = 0x2000001000 ∧ k = true) ∨ (x = 0x2000001010 ∧ k = false) ∨ (x = 0x2000001030 ∧ k = false) := by
  have src : 0x2000000400 ≤ x ∧ x < 0x2038000000 := by
    have := h.src; unfold Geo.F at this; simp only [G] at this; omega
  have al := h.al
  have s : (M (0x2071071000 + (x - 0x2000000400) / 16 / 8)).toNat.testBit ((x - 0x2000000400) / 16 % 8) = true := h.start
  have e : 0x2071071018 ≤ 0x2071071000 + (x - 0x2000000400) / 16 / 8 ∧ 0x2071071000 + (x - 0x2000000400) / 16 / 8 < 0x2071071020 := by
    obtain ⟨p, hp, q⟩ := nzb s
    have := wsb p hp; omega
  have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x2071071018 + j)).toNat.testBit b = true → j = 0 ∧ (b = 0 ∨ b = 1 ∨ b = 3) := by decide +kernel
  have := t ((x - 0x2000000400) / 16 / 8 - 0x18) (by omega) ((x - 0x2000000400) / 16 % 8) (by omega) (by rw [show 0x2071071018 + ((x - 0x2000000400) / 16 / 8 - 0x18) = 0x2071071000 + (x - 0x2000000400) / 16 / 8 by omega]; exact s)
  have hx : x = 0x2000001000 ∨ x = 0x2000001010 ∨ x = 0x2000001030 := by omega
  have hk := h.kind
  rcases hx with rfl | rfl | rfl
  · exact .inl ⟨rfl, hk.symm.trans (by decide +kernel)⟩
  · exact .inr (.inl ⟨rfl, hk.symm.trans (by decide +kernel)⟩)
  · exact .inr (.inr ⟨rfl, hk.symm.trans (by decide +kernel)⟩)

theorem z1 : szs M 0x2000001000 true = 16 := by decide +kernel
theorem z2 : szs M 0x2000001010 false = 32 := by decide +kernel
theorem z3 : szs M 0x2000001030 false = 32 := by decide +kernel

theorem wf : Wf G M 0x2000001050 where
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
      obtain ⟨p, hp, q⟩ := nzb (show (M (G.base k + (z - 0x2000000400) / 16 / 8)).toNat.testBit ((z - 0x2000000400) / 16 % 8) = true from e)
      have hb : G.base k = 0x2071071000 ∨ G.base k = 0x2072055000 := by cases k; exact .inl rfl; exact .inr rfl
      have := wsb p hp; omega
  hi := by decide
  room := by decide
  lt := by decide

theorem klr : ∀ p ∈ kl, (p.1 + p.2 ≤ 0x2000000400 ∨ 0x2073100000 ≤ p.1) ∧ p.1 + p.2 < 2 ^ 63 ∧ (p.1 + p.2 ≤ 0x7FFC736FC020 ∨ 0x7FFC736FC028 ≤ p.1) ∧ (p.1 + p.2 ≤ 0x7FFC736FBF00 ∨ 0x7FFC736FC000 ≤ p.1) := by decide
theorem dlr : ∀ c ∈ dl, c % 8 = 0 ∧ (c + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ c) ∧ c + 8 < 2 ^ 63 ∧ (c + 8 ≤ 0x7FFC736FC020 ∨ 0x7FFC736FC028 ≤ c) ∧ (c + 8 ≤ 0x7FFC736FBF00 ∨ 0x7FFC736FC000 ≤ c) := by decide
theorem dkl : ∀ c ∈ dl, ∀ p ∈ kl, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c := by decide
theorem out {a : Nat} (h : a < 0x2000000400 ∨ 0x2073100000 ≤ a) : ¬ G.H a ∧ ¬ G.In a := by
  constructor <;> intro q
  · simp only [Geo.H, G] at q; omega
  · simp only [Bm.In, Bm.len, G] at q; omega

/-! ## Which the roots are -/

theorem rng {a e : UInt64} {c n : Nat} (h : Rng a e c) (hn : e.toNat ≤ a.toNat + 8 * n) : ∃ i, i < n ∧ c = a.toNat + 8 * i := by
  obtain ⟨i, h1, h2⟩ := h; exact ⟨i, by omega, h1⟩
theorem hf0 {c : Nat} : ¬ C0.HF 0 c := fun ⟨i, h, _⟩ => absurd h (by rw [show C0.hn (C0.hb 0) = 0 by decide +kernel]; omega)

theorem raL {c : Nat} (h : C0.RA bp c) : c ∈ dl := by
  rcases h with h | ⟨q, hq, rfl⟩ | h | h
  · obtain ⟨i, hi, rfl⟩ := rng (n := 3) h (by decide +kernel)
    exact (by decide +kernel : ∀ i, i < 3 → bp.toNat + 8 * i ∈ dl) i hi
  · exact (by decide : ∀ q ∈ fixR, q.2 ∈ dl) q hq
  · obtain ⟨i, hi, rfl⟩ := h
    rw [show C0.mn (C0.r (C0.z.1 + 0x10000C30)) = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi; decide +kernel
  · rw [show C0.r (C0.z.1 + 0x10000C30) = 0 by decide +kernel] at h; exact absurd h hf0

def e0 : UInt64 := 0x7B4655D00000
theorem ct : C0.ct = e0 := by decide +kernel
/-- The other places of the table are free. -/
theorem free : ∀ i, i < 64 → i = 0 ∨ C0.r (e0 + UInt64.ofNat (48 * i)) = 0 := by decide +kernel

theorem crL {c : Nat} (h : C0.CR e0 c) : c ∈ dl := by
  obtain ⟨_, h | ⟨_, h⟩ | h | h | h⟩ := h
  · obtain ⟨i, hi, rfl⟩ := rng (n := 2) h (by decide +kernel)
    exact (by decide +kernel : ∀ i, i < 2 → (C0.r (e0 + 8)).toNat + 8 * i ∈ dl) i hi
  · obtain ⟨i, hi, rfl⟩ := rng (n := 1) h (by decide +kernel)
    cases Nat.lt_one_iff.mp hi; decide +kernel
  · rcases h with ⟨i, hi, rfl⟩ | ⟨q, _⟩
    · rw [show nn (C0.b1 (C0.r (e0 + 24))) = 1 by decide +kernel] at hi
      cases Nat.lt_one_iff.mp hi; decide +kernel
    · exact absurd (by decide +kernel) q
  · rw [h]; decide +kernel
  · obtain ⟨i, hi, rfl⟩ := h
    rw [show C0.hn (C0.hb (C0.r (e0 + 24))) = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi; decide +kernel

theorem dL {c : Nat} (h : C.D c) : c ∈ dl := by
  rcases h with h | ⟨_, i, hi, h⟩
  · exact raL h
  · rw [ct] at h
    rcases free i hi with rfl | q
    · exact crL h
    · exact absurd q h.1

/-! ## What the theorem asks -/

theorem cok : C.Ok where
  ok := ok
  wf := wf
  fit := by decide +kernel
  kp a h := by
    obtain ⟨p, hp, h1, h2⟩ := h
    have := klr p hp
    have o := out (a := a) (by omega)
    exact ⟨by omega, o.1, o.2, fun q => by have q : 0x7FFC736FC020 ≤ a ∧ a < 0x7FFC736FC028 := q; omega, by show Off sp 14 a; have := spn; unfold Off; omega⟩
  own a h := by
    have r1 : rgn M = 0x10000040 := by decide +kernel
    have r2 : arW M = 0x7B4655C43080 := by decide +kernel
    have h : Own M a := h
    unfold Own at h
    rw [r1, r2] at h
    rcases h with ⟨w, hw, q⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨w, List.mem_append_left _ hw, q⟩
    · exact ⟨(0x10000048, 8), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 0x10000048 ≤ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat ∧ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat < 0x10000048 + 8) i hi⟩
    · exact ⟨(0x7B4655C43080, 16), by decide, (by decide +kernel : ∀ i : Nat, i < 16 → 0x7B4655C43080 ≤ ((0x7B4655C43080 : UInt64) + i.toUInt64).toNat ∧ ((0x7B4655C43080 : UInt64) + i.toUInt64).toNat < 0x7B4655C43080 + 16) i hi⟩
  rt c h := by
    have h := dL h
    have := dlr c h
    refine ⟨this.1, by omega, fun i hi => ?_⟩
    have o := out (a := c + i) (by omega)
    exact ⟨o.1, o.2, fun ⟨p, hp, q⟩ => by have := dkl c h p hp; omega, fun q => by have q : 0x7FFC736FC020 ≤ c + i ∧ c + i < 0x7FFC736FC028 := q; omega, by show Off sp 14 (c + i); have := spn; unfold Off; omega⟩
  xs a h := by
    have h : 0x7FFC736FC020 ≤ a ∧ a < 0x7FFC736FC028 := h
    have o := out (a := a) (by omega)
    exact ⟨o.1, o.2, by show Off sp 14 a; have := spn; unfold Off; omega⟩

theorem aok : C.AOk bp where
  f1 := kw (by decide +kernel)
  f2 := kw (by decide +kernel)
  on := by decide +kernel
  se := kw (by decide +kernel)
  rs := ⟨kw (by decide +kernel), kw (by decide +kernel)⟩
  s0 := by rw [ite_eq_left (by decide +kernel)]; rfl
  w := kw (by decide +kernel)
  mv := kw (by decide +kernel)
  hf := ⟨fun _ => kw (by decide +kernel), fun h => absurd (by decide +kernel) h, fun h => absurd h (by decide +kernel)⟩

theorem bok : C.BOk where
  tb := kw (by decide +kernel)
  me := kw (by decide +kernel)
  w := by show ∀ i : Nat, i < 8 → 0x7FFC736FC020 ≤ (bp + 18446744073709551584 + i.toUInt64).toNat ∧ (bp + 18446744073709551584 + i.toUInt64).toNat < 0x7FFC736FC028; decide +kernel
  w64 := by decide +kernel
  n := kw (by decide +kernel)
  n56 := by decide +kernel
  sl i hi := by
    rw [show C.sN.toNat = 2 by decide +kernel] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr ⟨kw (by decide +kernel), .inr (by decide +kernel)⟩
  c := kw (by decide +kernel)
  c56 := by decide +kernel
  cb := kw (by decide +kernel)
  sc i hi := by
    rw [show (C.r (C.tb + 96)).toNat = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi
    exact ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), .inl (by decide +kernel)⟩
  ar := kw (by decide +kernel)
  on := by decide +kernel

theorem eok : C.EOk e0 where
  k := kw (by decide +kernel)
  s _ := ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel)⟩
  r _ _ := ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel)⟩
  b _ := kw (by decide +kernel)
  b' _ h := absurd h (by decide +kernel)
  h _ := ⟨fun h => absurd h (by decide +kernel), fun _ => kw (by decide +kernel), fun _ => kw (by decide +kernel)⟩

theorem dok : C.DOk where
  t := kw (by decide +kernel)
  t64 := by decide +kernel
  e _ i hi := by
    rw [show C.ct = e0 from ct]
    rcases free i hi with rfl | q
    · exact eok
    · have n : ¬ C.r (e0 + UInt64.ofNat (48 * i)) ≠ 0 := fun h => h q
      exact ⟨kw ⟨(0x7B4655D00000, 3072), by decide, (by decide +kernel : ∀ i, i < 64 → 0x7B4655D00000 ≤ (e0 + UInt64.ofNat (48 * i)).toNat ∧ (e0 + UInt64.ofNat (48 * i)).toNat + 8 ≤ 0x7B4655D00000 + 3072) i hi⟩,
        fun h => absurd h n, fun h => absurd h n, fun h => absurd h n, fun h => absurd h n, fun h => absurd h n⟩

theorem all : C.All bp := ⟨cok, at_, aok, bok, dok, kw (by decide +kernel), by decide +kernel, fun _ => Iff.rfl⟩

theorem tab {n k : Nat} {t : Rt} (h : k + n = 8028) (hb : (code.drop k).take t.bytes.length = t.bytes) (hk : t.Ok 0) (ht : t.bytes.length < 2 ^ 32) : RtAt C.code C.base (C.A - n) t := by
  have e : C.A - n = B + k := by show 0x1f08d79 - n = 0x1f06e1d + k; omega
  rw [e]
  exact ⟨Nat.le_add_right _ _, ⟨(code.drop k).drop t.bytes.length, by
    show code.drop (B + k - B) = _
    rw [Nat.add_sub_cancel_left]; conv => lhs; rw [← List.take_append_drop t.bytes.length (code.drop k), hb]⟩, hk, by unfold B; omega, fun u _ h => by unfold gcA B at h; simp only at h; omega⟩
theorem cod : C.Code where
  lo := by decide
  a := tab (k := 0) rfl (by decide +kernel) rtA_ok (by decide +kernel)
  b := tab (k := 501) rfl (by decide +kernel) rtB_ok (by decide +kernel)
  d := tab (k := 1865) rfl (by decide +kernel) rtD_ok (by decide +kernel)
  e := tab (k := 2380) rfl (by decide +kernel) rtE_ok (by decide +kernel)
  f := tab (k := 4035) rfl (by decide +kernel) rtF_ok (by decide +kernel)
  l := tab (k := 4137) rfl (by decide +kernel) loop_ok (by decide +kernel)

theorem cpx : Cpx C.code C.base C.A C.G C.sp 14 C.M0 R :=
  ⟨tab (n := 0) (k := 8028) rfl (by decide +kernel) scan_ok (by decide +kernel), ok, at_, stk, rfl, rfl, rfl, rfl⟩

theorem pt : Pt (C.A - 8028) C.sp 14 C.z 0 C.M0 R [] m where
  rip := rfl
  stk := ⟨fun _ _ => rfl, by decide +kernel, trivial, by decide, fun _ _ => rfl⟩
  reg p _ h4 := by show (if p = 4 then _ else _) = _; rw [ite_eq_right h4]
  sg := rfl

/-! ## What comes out -/

theorem root (c : Nat) (h : c ∈ [0x7FFC736FC050, 0x10000080, 0x10000098, 0x7B4655E00000, 0x7B4655E00008, 0x7B4655F10000, 0x7B4610001018, 0x7B4610000198, 0x7B4610000C78]) : C.D c := by
  have co : ∀ {c}, C0.CR e0 c → C.D c := fun h => .inr ⟨by decide +kernel, 0, by decide, by rw [ct]; exact h⟩
  have ne : C0.r e0 ≠ 0 := by decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (.inl ⟨2, by decide +kernel, by decide +kernel⟩)
  · exact .inl (.inr (.inl ⟨(208, 0x10000080), by decide, rfl⟩))
  · exact .inl (.inr (.inr (.inl ⟨0, by decide +kernel, by decide +kernel⟩)))
  · exact co ⟨ne, .inl ⟨0, by decide +kernel, by decide +kernel⟩⟩
  · exact co ⟨ne, .inl ⟨1, by decide +kernel, by decide +kernel⟩⟩
  · exact co ⟨ne, .inr (.inl ⟨by decide +kernel, 0, by decide +kernel, by decide +kernel⟩)⟩
  · exact co ⟨ne, .inr (.inr (.inl (.inl ⟨0, by decide +kernel, by decide +kernel⟩)))⟩
  · exact co ⟨ne, .inr (.inr (.inr (.inl (by decide +kernel))))⟩
  · exact co ⟨ne, .inr (.inr (.inr (.inr ⟨0, by decide +kernel, by decide +kernel⟩)))⟩

/-- **The graph has been copied once, and every root points to its copy.**  `q1` is the cons, `q2` the vector, `q3` the string. -/
theorem run : Reaches C.code C.base (fun m' => m'.rip = 0x1f07fd7 ∧ ∃ q1 q2 q3 : Nat, (0x2038000000 ≤ q1 ∧ 0x2038000000 ≤ q2 ∧ 0x2038000000 ≤ q3) ∧
    -- this thread's stack, a fixed root, an extra value
    (read64 m'.mem 0x7FFC736FC050 = UInt64.ofNat (q1 + 1) ∧ read64 m'.mem 0x10000080 = UInt64.ofNat (q3 + 9) ∧ read64 m'.mem 0x10000098 = UInt64.ofNat (q2 + 9)) ∧
    -- the coroutine's: stack, second stack, binding, window, frame
    (read64 m'.mem 0x7B4655E00000 = UInt64.ofNat (q2 + 9) ∧ read64 m'.mem 0x7B4655E00008 = 5 ∧ read64 m'.mem 0x7B4655F10000 = UInt64.ofNat (q1 + 1) ∧
      read64 m'.mem 0x7B4610001018 = UInt64.ofNat (q3 + 9) ∧ read64 m'.mem 0x7B4610000198 = UInt64.ofNat (q1 + 1) ∧ read64 m'.mem 0x7B4610000C78 = UInt64.ofNat (q2 + 9)) ∧
    -- the objects
    (read64 m'.mem (UInt64.ofNat q1) = UInt64.ofNat (q2 + 9) ∧ read64 m'.mem (UInt64.ofNat (q1 + 8)) = 0x200002C951 ∧
      read64 m'.mem (UInt64.ofNat q2) = 0x232 ∧ read64 m'.mem (UInt64.ofNat (q2 + 16)) = UInt64.ofNat (q1 + 1) ∧ read64 m'.mem (UInt64.ofNat (q2 + 24)) = UInt64.ofNat (q3 + 9) ∧
      read64 m'.mem (UInt64.ofNat q3) = 0x231 ∧ read64 m'.mem (UInt64.ofNat (q3 + 16)) = 0x2000001001 ∧ read64 m'.mem (UInt64.ofNat (q3 + 24)) = 7)) m := by
  refine (roots_ok all cod cpx rfl rfl pt).mono fun m3 ⟨L, S, p, M2, R2, E, _, _, _, H3⟩ => ⟨H3.rip, ?_⟩
  have I2 : Inv G M L S p M2 := E.inv
  have C2 : Cur M L S p := E.cur
  -- the machine's memory
  have rd : ∀ a : Nat, a + 8 ≤ 0x7FFC736FBF00 ∨ (0x7FFC736FC000 ≤ a ∧ a + 8 ≤ 2 ^ 64) → read64 m3.mem (UInt64.ofNat a) = read64 M2 (UInt64.ofNat a) := fun a ha =>
    rd_agree (by omega) fun b h1 h2 => H3.stk.oth b (by show Off sp 14 b; have := spn; unfold Off; omega)
  have bd : ∀ o ∈ L, 0x2038000000 ≤ o.q ∧ o.q + o.n ≤ 0x206FFFFC00 := fun o h => by
    have := I2.lay.le.2 o h; have pte := I2.pte wf ok; have e1 : G.ts = 0x2038000000 := rfl; have e2 : G.te = 0x206FFFFC00 := rfl; omega
  -- the pointers
  have p1 : Isp G M 0x2000001001 0x2000001000 true := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have p2 : Isp G M 0x2000001019 0x2000001010 false := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have p3 : Isp G M 0x2000001039 0x2000001030 false := ⟨by decide +kernel, by decide +kernel, by decide, .inl ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel⟩
  have no : ∀ w : UInt64, ¬ w &&& 15 = 1 → ¬ w &&& 15 = 9 → ∀ x k, ¬ Isp G M w x k := fun w h1 h9 x k q => by cases k <;> first | exact h9 q.tag | exact h1 q.tag
  have nl : ∀ x k, ¬ Isp G M 0x200002C951 x k := fun x k q => by
    have e : x = 0x200002C950 := by have := congrArg UInt64.toNat q.adr; rw [on q.lt] at this; rw [← this]; decide +kernel
    have := q.start; subst e; exact absurd this (by decide +kernel)
  -- the roots
  have sc : ∀ c, C.D c → ∀ w, read64 M (UInt64.ofNat c) = w → Sc G M L w (read64 M2 (UInt64.ofNat c)) := fun c h w e => e ▸ E.rt c h
  obtain ⟨o1, h1, x1, k1, e1⟩ := (sc 0x7FFC736FC050 (root _ (by decide)) 0x2000001001 (by decide +kernel)).ptr p1
  obtain ⟨o2, h2, x2, k2, e2⟩ := (sc 0x7B4655E00000 (root _ (by decide)) 0x2000001019 (by decide +kernel)).ptr p2
  obtain ⟨o3, h3, x3, k3, e3⟩ := (sc 0x10000080 (root _ (by decide)) 0x2000001039 (by decide +kernel)).ptr p3
  -- a pointer to one of them points to its one copy
  have g1 : ∀ {v}, Sc G M L 0x2000001001 v → v = UInt64.ofNat (o1.q + 1) := fun h => by
    obtain ⟨o, h', x', _, e⟩ := h.ptr p1; cases I2.uni h1 h' (x1.trans x'.symm); exact e
  have g2 : ∀ {v}, Sc G M L 0x2000001019 v → v = UInt64.ofNat (o2.q + 9) := fun h => by
    obtain ⟨o, h', x', _, e⟩ := h.ptr p2; cases I2.uni h2 h' (x2.trans x'.symm); exact e
  have g3 : ∀ {v}, Sc G M L 0x2000001039 v → v = UInt64.ofNat (o3.q + 9) := fun h => by
    obtain ⟨o, h', x', _, e⟩ := h.ptr p3; cases I2.uni h3 h' (x3.trans x'.symm); exact e
  -- the objects
  have n1 : o1.n = 16 := by rw [(I2.src o1 h1).2, x1, k1]; exact z1
  have n2 : o2.n = 32 := by rw [(I2.src o2 h2).2, x2, k2]; exact z2
  have n3 : o3.n = 32 := by rw [(I2.src o3 h3).2, x3, k3]; exact z3
  have l1 : ¬ Lf M o1 := fun q => by have := q.1; rw [k1] at this; cases this
  have l2 : ¬ Lf M o2 := fun q => by have := q.2; rw [x2] at this; revert this; decide +kernel
  have l3 : Lf M o3 := ⟨k3, by rw [x3]; decide +kernel⟩
  have w1 : ∀ i, i < 2 → ∀ w, read64 M (UInt64.ofNat (0x2000001000 + 8 * i)) = w → Sc G M L w (read64 M2 (UInt64.ofNat (o1.q + 8 * i))) := fun i hi w e => by
    have := (I2.done C2 h1 (i := i) (by omega)).2 l1; rw [x1, e] at this; exact this
  have w2 : ∀ i, i < 4 → ∀ w, read64 M (UInt64.ofNat (0x2000001010 + 8 * i)) = w → Sc G M L w (read64 M2 (UInt64.ofNat (o2.q + 8 * i))) := fun i hi w e => by
    have := (I2.done C2 h2 (i := i) (by omega)).2 l2; rw [x2, e] at this; exact this
  have w3 : ∀ i, i < 4 → read64 M2 (UInt64.ofNat (o3.q + 8 * i)) = read64 M (UInt64.ofNat (0x2000001030 + 8 * i)) := fun i hi => by
    have := (I2.done C2 h3 (i := i) (by omega)).1 l3; rw [x3] at this; exact this
  have d1 := bd o1 h1; have d2 := bd o2 h2; have d3 := bd o3 h3
  exact ⟨o1.q, o2.q, o3.q, ⟨d1.1, d2.1, d3.1⟩,
    ⟨(rd 0x7FFC736FC050 (by decide)).trans e1, (rd 0x10000080 (by decide)).trans e3, (rd 0x10000098 (by decide)).trans (g2 (sc _ (root _ (by decide)) _ (by decide +kernel)))⟩,
    ⟨(rd 0x7B4655E00000 (by decide)).trans e2, (rd 0x7B4655E00008 (by decide)).trans ((sc _ (root _ (by decide)) 5 (by decide +kernel)).non (no _ (by decide) (by decide))),
      (rd 0x7B4655F10000 (by decide)).trans (g1 (sc _ (root _ (by decide)) _ (by decide +kernel))), (rd 0x7B4610001018 (by decide)).trans (g3 (sc _ (root _ (by decide)) _ (by decide +kernel))),
      (rd 0x7B4610000198 (by decide)).trans (g1 (sc _ (root _ (by decide)) _ (by decide +kernel))), (rd 0x7B4610000C78 (by decide)).trans (g2 (sc _ (root _ (by decide)) _ (by decide +kernel)))⟩,
    ⟨(rd _ (by omega)).trans (g2 (w1 0 (by decide) _ (by decide +kernel))), (rd _ (by omega)).trans ((w1 1 (by decide) _ (by decide +kernel)).non nl),
      (rd _ (by omega)).trans ((w2 0 (by decide) 0x232 (by decide +kernel)).non (no _ (by decide) (by decide))), (rd _ (by omega)).trans (g1 (w2 2 (by decide) _ (by decide +kernel))),
      (rd _ (by omega)).trans (g3 (w2 3 (by decide) _ (by decide +kernel))),
      (rd _ (by omega)).trans ((w3 0 (by decide)).trans (by decide +kernel)), (rd _ (by omega)).trans ((w3 2 (by decide)).trans (by decide +kernel)), (rd _ (by omega)).trans ((w3 3 (by decide)).trans (by decide +kernel))⟩⟩
end Mvmproof.Gcp.Ex3
