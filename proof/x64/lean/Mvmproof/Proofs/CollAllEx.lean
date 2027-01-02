import Mvmproof.Proofs.CollSwapAll
import Mvmproof.Proofs.CollEx
import Mvmproof.CollEntry
import Mvmproof.Safe
import Mvmproof.Park

/-!
# A collection, used

The spaces are a running CLI's, as in `CollEx.lean`, with a lock arena.  A cons, a vector that is its CAR and a string are pointed to from the thread's stack (the word R11 is taken from),
an extra value, a fixed root, and from a waiting coroutine's stack, second stack, window, binding and handler frame;
from a stopped thread's stack, extra value and binding, and from a cons in its region.
-/
namespace Mvmproof.Gcp.Ex3
open Mvmproof Mvmproof.Gcp
attribute [local instance] Ex.gca Ex.hosted
open Mvmproof.Gcp.Ex (sp)

/-- `rg`: the stopped thread's region. -/
def G : Geo := { Ex.G with lb := 0x2070100000, rg := fun y => 0x2070200000 ≤ y ∧ y < 0x2070201000 }
theorem ok : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := by simp only [Geo.H, G, Ex.G] at h ⊢; omega
  heap y h := by simp only [Geo.H, Low, Bm.In, Bm.len, G, Ex.G] at h ⊢; omega
  low y h := by simp only [Low, Bm.In, Bm.len, G, Ex.G] at h ⊢; omega
  nr y h := by simp only [Geo.H, G, Ex.G] at h ⊢; omega
  ft := by decide
  fl := by decide
  tl := by decide
  al := by decide
  ne := by decide
  lim := by decide
  gsl := by decide

def A : Nat := 0x1fe656b
def B : Nat := 0x1fe4531
/-- Where the collector begins. -/
def E0 : Nat := 0x1fe3d50
theorem lA : rtAB.length = 521 := by decide +kernel
/-- The pieces, where they are in the image; what is between them is left out, but for `park`, which is before `scan_word`, and the ways out of a safe region and into it, which have been put into one of the gaps. -/
def code : List UInt8 := enB ++ (rtAB ++ (rtBB ++ (List.replicate (1374 - rtBB.length) 0 ++ (rtDB ++ (rtEB ++ (List.replicate (1664 - rtEB.length) 0 ++ (rtFB ++ (swAB ++ (List.replicate 506 0 ++ (swBB ++ (safeT true ++ (safeT false ++ (List.replicate (1227 - ((safeT true).length + (safeT false).length)) 0 ++ (swCB ++ (swXB ++ (swDB ++ (Thr.parkB ++ (scanB ++ swEB))))))))))))))))))

/-- RBP; the coroutine's window. -/
def bp : UInt64 := 0x7FFC736FC040
/-- The stopped thread's stack from the SP that it has published, as the collector's entry and `park` leave it: R12 (its frontier), RDX, RSI, RDI, the way back into the entry; RBP, R13, R11, R10, RDX, RCX, RBX, R9, R8, RDI, RSI, RAX; the way back to its program, and a word of that. -/
def pks : List Nat := [0x2070200030, 4, 0x2000001019, 5, E0 + 137, 0x7B4655F21100, 6, 0x246, 0, 4, 8, 0x2000001001, 10, 12, 5, 0x2000001019, 0x2000001039, 0x1F00100, 0x2000001019]
def ws : List (Nat × Nat) := ((List.range 19).map fun i => (0x7B4655F21000 + 8 * i, pks.getD i 0)) ++ [(0x10000E00, 0x2000000400), (0x10000E18, 0x2071071000), (0x10000F98, 0xFE4000), (0x10000DA8, 0x7B4655BED000), (0x10000048, 0x2038000000),
  (0x10000040, 0x2000000400), (0x10000050, 0x37FFFC00), (0x10000FC8, 2), (0x10000D38, 0x200FF800), (0x10000060, 6), (0x10000EE0, 1), (0x10005628, 1),
  -- the objects and their marks
  (0x2000001000, 0x2000001019), (0x2000001008, 5),
  (0x2000001010, 0x232), (0x2000001018, 0), (0x2000001020, 0x2000001001), (0x2000001028, 0x2000001039),
  (0x2000001030, 0x231), (0x2000001038, 0), (0x2000001040, 0x2000001001), (0x2000001048, 7),
  (0x2071071018, 0xB), (0x2072055018, 1),
  -- the collector's frame: the threads' block, this thread's number, that threads are looked at, its record; the stack's end
  (0x7FFC736FC038, 0x7B4655C00000), (0x7FFC736FC030, 2), (0x7FFC736FC028, 1), (0x7FFC736FC010, 0x7B4655C00100), (0x7B4655C00178, 0x7FFC736FC0B8),
  -- the stack: RBP, R11, R0, the return address; the caller's words
  (0x7FFC736FC040, 0x7FFC736FD000), (0x7FFC736FC050, 0x2000001001), (0x7FFC736FC098, 0x1234), (0x7FFC736FC0A0, 0x1F00000), (0x7FFC736FC0A8, 0x2000001019), (0x7FFC736FC0B0, 5),
  -- two values, a fixed root
  (0x10000090, 4), (0x10000098, 0x2000001019), (0x10000080, 0x2000001039),
  -- the threads' block: that threads are used, slices, the arena, two slots, the second a stopped thread's
  (0x7B4655C00050, 1), (0x7B4655C1BC00, 0x2070000000), (0x7B4655C1BC08, 0x2070100000),
  (0x7B4655C00058, 0x7B4655C10000), (0x7B4655C00060, 1), (0x7B4655C00080, 0x2070000000), (0x7B4655C00088, 0x2070100000), (0x7B4655C000F8, 2),
  -- a coroutine: its stack, its window, its second stack
  (0x100050D0, 0x7B4655D00000), (0x7B4655D00000, 1), (0x7B4655D00008, 0x7B4655E00000), (0x7B4655D00010, 0x7B4655E00010), (0x7B4655D00018, 0x7B4600000000), (0x7B4655D00020, 0x7B4655F00000),
  (0x7B4655E00000, 0x2000001019), (0x7B4655E00008, 0x200002C951),
  (0x7B4655F00000, 0x7B4655F10000), (0x7B4655F00010, 0x1000), (0x7B4655F00030, 0x7B4655F10008), (0x7B4655F10000, 0x2000001001),
  (0x7B4610000400, 1), (0x7B4610001018, 0x2000001039), (0x7B4610000198, 0x2000001001), (0x7B4610000C58, 2), (0x7B4610000C78, 0x2000001019),
  -- the stopped thread: its window, its state, its stack's pointer, the end in the record; it runs a coroutine, whose stack it is
  (0x7B4655C001B8, 0x7B4620000000), (0x7B4655C001E8, 1), (0x7B4655C001F0, 0x7B4655F21000), (0x7B4655C001F8, 0x7B4655F30000),
  (0x7B46300050C0, 0x7B4655F21098), (0x7B46300050C8, 0x7B4655F20000),
  (0x7B4630000090, 4), (0x7B4630000098, 0x2000001039), (0x7B4630000C58, 2), (0x7B4630000C78, 0x2000001001),
  (0x7B4630005010, 6), -- region 0's count, noted when it stopped
  -- its region: where it is, its size, the frontier; a string with a word that looks like a pointer, and a cons; their marks
  (0x7B4655C1A000, 0x2070200000), (0x7B4655C1A010, 0x1000), (0x7B4655C1A030, 0x2070200030),
  (0x2070200000, 0x231), (0x2070200010, 0x2000001001), (0x2070200018, 7), (0x2070200020, 0x2000001019), (0x2070200028, 5), (0x2071E74FF8, 5), (0x2072E58FF8, 4),
  -- each thread has a region: this one's is the first, the stopped one's CPU has the number 2; this thread says RUNNING
  (0x10000FF8, 1), (0x10000F10, 0x7B4655C1A000), (0x7B4620000010, 2), (0x7B4655C00168, 3)]
def M (a : Nat) : UInt8 := match ws.find? fun p => p.1 ≤ a ∧ a < p.1 + 8 with
  | some p => UInt8.ofNat (p.2 / 256 ^ (a - p.1))
  | none => 0

/-- What is read and stays. -/
def kl : List (Nat × Nat) := lowOwn ++ [(16, 8), (0x10000048, 8), (0x10000058, 8), (0x10000068, 8), (0x7B4655C00080, 16), (0x7FFC736FC028, 24), (0x7FFC736FC010, 8), (0x7B4655C00178, 8),
  (0x10000C30, 8), (0x10000090, 8), (0x10000D60, 8), (0x10000CC8, 8), (0x7B4655C00058, 16), (0x7B4655C000C0, 16), (0x7B4655C000F8, 8), (0x7B4655C001B8, 8), (0x7B4655C001E8, 24), (0x7B46300050C0, 16), (0x7B4630000090, 8), (0x7B4630000C58, 16), (0x7B4655C1A000, 56),
  (0x100050D0, 8), (0x7B4655D00000, 3072), (0x7B4655F00000, 56), (0x7B4610000400, 8), (0x7B4610000C58, 16),
  -- what the code after the loop reads and writes
  (0x10000040, 64), (0x10000C88, 8), (0x10000D38, 8), (0x10000EE0, 8), (0x10005010, 8), (0x10005628, 8), (0x7B4655C1B830, 992)]
/-- The roots. -/
def dl : List Nat := (List.range 15).map (0x7FFC736FC040 + 8 * ·) ++ [0x10000FA0, 0x10000FB0, 0x10000D88, 0x10000080, 0x10000088, 0x10000148, 0x10000170, 0x10000F00, 0x10000098,
  0x7B4655E00000, 0x7B4655E00008, 0x7B4655F10000, 0x7B4610001018, 0x7B4610000198, 0x7B4610000C78,
  0x7B4630000098, 0x7B4630000C78, 0x2070200020, 0x2070200028] ++ (List.range 19).map (0x7B4655F21000 + 8 * ·)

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
  base := E0
  A := A
  G := G
  M0 := M
  top := 0x2000001050
  sp := sp
  z := (0, 0, m.xmm, fun p => m.reg (p + 15))
  bp := bp
  K a := ∃ p ∈ kl, p.1 ≤ a ∧ a < p.1 + p.2
  D _ := False
  W a := 0x7FFC736FC018 ≤ a ∧ a < 0x7FFC736FC028
def C : Rcx := { C0 with D := fun c => C0.RA bp c ∨ C0.RO c ∨ C0.RD c }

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
theorem wsb : ∀ p ∈ ws, p.1 + 8 ≤ 0x2071071000 ∨ 0x2073000000 + 0x100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018 ∨ p.1 = 0x2071E74FF8 ∨ p.1 = 0x2072E58FF8 := by decide

theorem at_ : G.At M where
  bm := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  gate := .inr (by decide +kernel)
  gsw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ts := by decide +kernel
  rgn := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel
  ar := by decide +kernel
  arw := by simp only [Geo.H, Bm.In, Bm.len]; decide +kernel

theorem spn : sp.toNat = 0x7FFC736FC000 := rfl
theorem stk : G.Stk M sp 15 where
  fit := by decide +kernel
  heap y h := by simp only [Geo.H, G, Ex.G] at h; have := spn; unfold Off; omega
  bm y h := by simp only [Bm.In, Bm.len, G, Ex.G] at h; have := spn; unfold Off; omega
  low y h := by simp only [Low] at h; have := spn; unfold Off; omega
  rgn := by simp only [Off]; decide +kernel
  arw := by simp only [Off]; decide +kernel
  gsw := by simp only [Off]; decide +kernel

theorem sta {x : Nat} {k : Bool} (h : Sta G M x k) : (x = 0x2000001000 ∧ k = true) ∨ (x = 0x2000001010 ∧ k = false) ∨ (x = 0x2000001030 ∧ k = false) := by
  have src : 0x2000000400 ≤ x ∧ x < 0x2070100000 := by
    have := h.src; unfold Geo.F at this; simp only [G, Ex.G] at this; omega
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

theorem wf0 : Wf0 G M 0x2000001050 where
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
    simp only [G, Ex.G] at h1 h2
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
theorem wf : Wf G M 0x2000001050 := wf0.wf (by decide) fun _ _ => trivial

theorem klr : ∀ p ∈ kl, (p.1 + p.2 ≤ 0x2000000400 ∨ 0x2073100000 ≤ p.1) ∧ p.1 + p.2 < 2 ^ 63 ∧ (p.1 + p.2 ≤ 0x7FFC736FC018 ∨ 0x7FFC736FC028 ≤ p.1) ∧ (p.1 + p.2 ≤ 0x7FFC736FBF00 ∨ 0x7FFC736FC000 ≤ p.1) := by decide
theorem dlr : ∀ c ∈ dl, c % 8 = 0 ∧ (c + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ c ∨ (0x2070100000 ≤ c ∧ c + 8 ≤ 0x2071000000)) ∧ c + 8 < 2 ^ 63 ∧ (c + 8 ≤ 0x7FFC736FC018 ∨ 0x7FFC736FC028 ≤ c) ∧ (c + 8 ≤ 0x7FFC736FBF00 ∨ 0x7FFC736FC000 ≤ c) := by decide
theorem dkl : ∀ c ∈ dl, ∀ p ∈ kl, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c := by decide
theorem out {a : Nat} (h : a < 0x2000000400 ∨ 0x2073100000 ≤ a ∨ (0x2070100000 ≤ a ∧ a < 0x2071000000)) : ¬ G.H a ∧ ¬ G.In a := by
  constructor <;> intro q
  · simp only [Geo.H, G, Ex.G] at q; omega
  · simp only [Bm.In, Bm.len, G, Ex.G] at q; omega

/-! ## Which the roots are -/

theorem rng {a e : UInt64} {c n : Nat} (h : Rng a e c) (hn : e.toNat ≤ a.toNat + 8 * n) : ∃ i, i < n ∧ c = a.toNat + 8 * i := by
  obtain ⟨i, h1, h2⟩ := h; exact ⟨i, by omega, h1⟩
theorem hf0 {c : Nat} : ¬ C0.HF 0 c := fun ⟨i, h, _⟩ => absurd h (by rw [show C0.hn (C0.hb 0) = 0 by decide +kernel]; omega)

theorem raL {c : Nat} (h : C0.RA bp c) : c ∈ dl := by
  rcases h with h | ⟨q, hq, rfl⟩ | h | ⟨-, h⟩
  · obtain ⟨i, hi, rfl⟩ := rng (n := 15) h (by decide +kernel)
    exact (by decide +kernel : ∀ i, i < 15 → bp.toNat + 8 * i ∈ dl) i hi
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

/-- The stopped thread's. -/
theorem rbL {c : Nat} (h : C0.RB 0 c) : c ∈ dl := by
  obtain ⟨k, -, hk, h1, -, -, h⟩ := h
  rw [show C0.sN.toNat = 2 by decide +kernel] at hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact absurd (by decide +kernel) h1
  · rcases h with h | h | h
    · obtain ⟨i, hi, rfl⟩ := rng (n := 19) h (by decide +kernel)
      exact (by decide +kernel : ∀ i, i < 19 → (C0.r (C0.sl 1 + 112)).toNat + 8 * i ∈ dl) i hi
    · obtain ⟨i, hi, rfl⟩ := h
      rw [show C0.mn (C0.tw (C0.sl 1)) = 1 by decide +kernel] at hi
      cases Nat.lt_one_iff.mp hi; decide +kernel
    · obtain ⟨i, hi, rfl⟩ := h
      rw [show C0.hn (C0.hb (C0.tw (C0.sl 1))) = 1 by decide +kernel] at hi
      cases Nat.lt_one_iff.mp hi; decide +kernel

/-- The string in the stopped thread's region is stepped over; what is behind it is a cons. -/
theorem skS : Skp G M 0x2070200030 0x2070200000 := ⟨⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩, .inr ⟨by decide +kernel, by decide +kernel⟩⟩
theorem kcC : bitAt M G.c G.pb 0x2070200020 = true := by decide +kernel
/-- And of the regions. -/
theorem roL {c : Nat} (h : C0.RO c) : c ∈ dl := by
  rcases h with h | ⟨k, -, hk, h1, -, h⟩ | ⟨h, -⟩
  · exact rbL h
  · rw [show (C0.r (C0.tb + 96)).toNat = 1 by decide +kernel] at hk
    cases Nat.lt_one_iff.mp hk
    have h : Wlk G M 0x2070200030 0x2070200000 c := h
    have h := (h.inv.2.resolve_left fun q => q.1 skS).2
    rw [show 0x2070200000 + szs M 0x2070200000 false = 0x2070200020 by decide +kernel] at h
    rcases (h.inv.2.resolve_right fun q => absurd (kcC.symm.trans q.1.1.kind) (by decide)).2 with rfl | h
    · decide
    rcases (h.inv.2.resolve_right fun q => absurd q.1.1.al (by decide)).2 with rfl | h
    · decide
    exact absurd h.inv.1 (by decide)
  · exact absurd h (by decide +kernel)

theorem dL {c : Nat} (h : C.D c) : c ∈ dl := by
  rcases h with h | h | ⟨_, i, hi, h⟩
  · exact raL h
  · exact roL h
  · rw [ct] at h
    rcases free i hi with rfl | q
    · exact crL h
    · exact absurd q h.1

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
    exact ⟨by omega, o.1, o.2, fun q => by have q : 0x7FFC736FC018 ≤ a ∧ a < 0x7FFC736FC028 := q; omega, by show Off sp 15 a; have := spn; unfold Off; omega⟩
  own a h := by
    have r1 : rgn M = 0x10000040 := by decide +kernel
    have r2 : arW M = 0x7B4655C00080 := by decide +kernel
    have h : Own G M a := h
    unfold Own at h
    rw [r1, r2] at h
    rcases h with ⟨w, hw, q⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨w, List.mem_append_left _ hw, q⟩
    · exact ⟨(0x10000048, 8), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 0x10000048 ≤ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat ∧ ((0x10000040 : UInt64) + 8 + i.toUInt64).toNat < 0x10000048 + 8) i hi⟩
    · exact ⟨(0x7B4655C00080, 16), by decide, (by decide +kernel : ∀ i : Nat, i < 16 → 0x7B4655C00080 ≤ ((0x7B4655C00080 : UInt64) + i.toUInt64).toNat ∧ ((0x7B4655C00080 : UInt64) + i.toUInt64).toNat < 0x7B4655C00080 + 16) i hi⟩
    · exact ⟨(16, 8), by decide, (by decide +kernel : ∀ i : Nat, i < 8 → 16 ≤ ((0 : UInt64) + 16 + i.toUInt64).toNat ∧ ((0 : UInt64) + 16 + i.toUInt64).toNat < 16 + 8) i hi⟩
  gs := rfl
  rt c h := by
    have h := dL h
    have := dlr c h
    refine ⟨this.1, by omega, fun i hi => ?_⟩
    have o := out (a := c + i) (by omega)
    exact ⟨o.1, o.2, fun ⟨p, hp, q⟩ => by have := dkl c h p hp; omega, fun q => by have q : 0x7FFC736FC018 ≤ c + i ∧ c + i < 0x7FFC736FC028 := q; omega, by show Off sp 15 (c + i); have := spn; unfold Off; omega⟩
  xs a h := by
    have h : 0x7FFC736FC018 ≤ a ∧ a < 0x7FFC736FC028 := h
    have o := out (a := a) (by omega)
    exact ⟨o.1, o.2, by show Off sp 15 a; have := spn; unfold Off; omega⟩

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

theorem gok : C.GOk 0x2070200000 0x2070200030 where
  a8 := by decide
  e8 := by decide
  hi := by decide
  cov x h1 h2 := by
    have o := out (a := x) (by omega)
    refine ⟨by show 0x2000000400 ≤ x ∧ x < 0x2071000000; omega, o.1, o.2, fun q => by have q : 0x7FFC736FC018 ≤ x ∧ x < 0x7FFC736FC028 := q; omega, by show Off sp 15 x; have := spn; unfold Off; omega⟩
  hd c h1 h2 h16 s k x b q := by
    rcases (by omega : c = 0x2070200000 ∨ c = 0x2070200010 ∨ c = 0x2070200020) with rfl | rfl | rfl
    · have w : read64 M (UInt64.ofNat 0x2070200000) = 0x231 := by decide +kernel
      have a := congrArg UInt64.toNat q.adr
      rw [show C.M0 = M from rfl, w, on q.lt] at a
      have a : 0x230 = x := a
      have f : (0x2000000400 ≤ x ∧ x < 0x2038000000) ∨ (0x2070000000 ≤ x ∧ x < 0x2070100000) := q.src
      omega
    · exact absurd s (by decide +kernel)
    · exact absurd k (by decide +kernel)

theorem bok : C.BOk where
  tb := kw (by decide +kernel)
  me := kw (by decide +kernel)
  w := by show ∀ i : Nat, i < 8 → 0x7FFC736FC018 ≤ (bp + 18446744073709551584 + i.toUInt64).toNat ∧ (bp + 18446744073709551584 + i.toUInt64).toNat < 0x7FFC736FC028; decide +kernel
  w64 := by decide +kernel
  n := kw (by decide +kernel)
  n56 := by decide +kernel
  sl i hi := by
    rw [show C.sN.toNat = 2 by decide +kernel] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr ⟨.inl (kw (by decide +kernel)), .inr ⟨kw (by decide +kernel), .inr ⟨⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), fun _ => kw (by decide +kernel), kw (by decide +kernel),
        fun _ => kw (by decide +kernel), fun _ => kw (by decide +kernel), fun _ => kw (by decide +kernel)⟩,
        by show ∀ j : Nat, j < 8 → 0x7FFC736FC018 ≤ (bp + 18446744073709551576 + j.toUInt64).toNat ∧ (bp + 18446744073709551576 + j.toUInt64).toNat < 0x7FFC736FC028; decide +kernel, by decide +kernel⟩⟩⟩
  c := kw (by decide +kernel)
  c56 := by decide +kernel
  cb := kw (by decide +kernel)
  sc i hi := by
    rw [show (C.r (C.tb + 96)).toNat = 1 by decide +kernel] at hi
    cases Nat.lt_one_iff.mp hi
    exact ⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), .inr (.inr (.inr gok))⟩
  ar := kw (by decide +kernel)
  on := .inl (by decide +kernel)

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

theorem all : C.All bp := ⟨cok, at_, aok, fun _ => bok, fun _ => dok, kw (by decide +kernel), by decide +kernel, fun _ => ⟨Or.imp_right fun h => ⟨rfl, h⟩, Or.imp_right And.right⟩, fun _ h => h⟩

theorem tab {n k : Nat} {t : Rt} (h : k + n = 10267) (hb : (code.drop k).take t.bytes.length = t.bytes) (hk : t.Ok 0) (ht : t.bytes.length < 2 ^ 32) : RtAt C.code C.base (C.A - n) t := by
  have e : C.A - n = E0 + k := by show 0x1fe656b - n = 0x1fe3d50 + k; omega
  rw [e]
  exact ⟨Nat.le_add_right _ _, ⟨(code.drop k).drop t.bytes.length, by
    show code.drop (E0 + k - E0) = _
    rw [Nat.add_sub_cancel_left]; conv => lhs; rw [← List.take_append_drop t.bytes.length (code.drop k), hb]⟩, hk, by unfold E0; omega, fun u _ h => by unfold gcA E0 at h; simp only at h; omega⟩
theorem cod : C.Code where
  lo := by decide
  a := (tab (k := 2017) rfl (by decide +kernel) rtA_ok (by decide +kernel)).c rfl
  b _ := tab (k := 2538) rfl (by decide +kernel) rtB_ok (by decide +kernel)
  d _ := tab (k := 3912) rfl (by decide +kernel) rtD_ok (by decide +kernel)
  e := (tab (k := 4427) rfl (by decide +kernel) rtE_ok (by decide +kernel)).c rfl
  f := (tab (k := 6091) rfl (by decide +kernel) rtF_ok (by decide +kernel)).c rfl
  l := (tab (k := 6193) rfl (by decide +kernel) loop_ok (by decide +kernel)).c rfl
theorem codS : C.CodeS where
  a := (tab (k := 6193) rfl (by decide +kernel) swA_ok (by decide +kernel)).c rfl
  b := (tab (k := 7778) rfl (by decide +kernel) swB_ok (by decide +kernel)).c rfl
  c := (tab (k := 9280) rfl (by decide +kernel) swC_ok (by decide +kernel)).c rfl
  x _ := tab (k := 9447) rfl (by decide +kernel) swX_ok (by decide +kernel)
  d _ := tab (k := 9568) rfl (by decide +kernel) swD_ok (by decide +kernel)
  e := RtAt.c ⟨by decide, ⟨[], by decide +kernel⟩, swE_ok, by decide +kernel, fun u _ h => by have h : 0x1fe656b + 1632 + u = 0x1fe3d50 := h; omega⟩ rfl

theorem cpx : Cpx C.code C.base C.A C.G C.sp 15 C.M0 R :=
  ⟨(tab (n := 0) (k := 10267) rfl (by decide +kernel) scan_ok (by decide +kernel)).c rfl, ok, at_, stk, rfl, rfl, rfl, rfl⟩

theorem pt : Pt (C.A - 8250) C.sp 15 C.z 0 C.M0 R [] m where
  rip := rfl
  stk := ⟨fun _ _ => rfl, by decide +kernel, trivial, by decide, fun _ _ => rfl⟩
  reg p _ h4 := by show (if p = 4 then _ else _) = _; rw [ite_eq_right h4]
  sg := rfl
  kb h := Bool.noConfusion h

end Mvmproof.Gcp.Ex3
