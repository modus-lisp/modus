import Mvmproof.Proofs.CoMid
import Mvmproof.Proofs.Obs
import Mvmproof.Proofs.CoCg

/-!
# A memory that meets what is asked

The theorems about coroutines ask a lot of memory and of the layout.  Here is one that has it all: the main computation and one
coroutine made and not yet entered, its binding stack empty, the control page laid out as `net/hosted-coroutines.lisp` has it.  So what they ask is not
contradictory.
-/
namespace Mvmproof.Co.Ex
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co

/-- The control page, the thread page, the block of the threads' slices, the coroutine's stack top. -/
def CA : Nat := 0x61000000
def PG : Nat := 0x62000000
def CB : Nat := 0x67000000
def T1 : Nat := 0x63010000
/-- Main's. -/
def T0 : Nat := 0x60020000
def fs1 : UInt64 := 0xFFFF0008000
/-- In one of the ranges (start, length). -/
def Rng (l : List (Nat × Nat)) (n : Nat) : Prop := ∃ r ∈ l, r.1 ≤ n ∧ n < r.1 + r.2
def rng (l : List (Nat × Nat)) (n : Nat) : Bool := l.any fun r => Nat.ble r.1 n && Nat.blt n (r.1 + r.2)
/-- Where objects may live. -/
def ob : List (Nat × Nat) := [(0x20000000, 0x40000000), (0x80000000, 0x40000000), (0xC8000000, 0x10000)]
def G : Gc where
  c := UInt64.ofNat (2 * CA)
  pg := UInt64.ofNat (2 * PG)
  win := 0x100000000000
  top x := if x = 2 then UInt64.ofNat T1 else if x = 0 then UInt64.ofNat T0 else 0
  hb y := Rng ob y.toNat
  bm := { pb := 0, pe := 0xD0000000, b := 0xD1000000, c := 0xD3000000 }
/-- The bytes of the two bitmaps. -/
def bmr : List (Nat × Nat) := [(0xD1000000, 0x1A00008), (0xD3000000, 0x1A00008)]

def idn (j : Bool) : UInt64 := if j then 2 else 0
def Y0 : Lay Bool where
  lo j := if j then 0x63000000 else 0x60000120
  hi j := if j then 0x63010008 else 0x60020000
  fs j := if j then fs1 else 0
  tab x := (0x400000 ≤ x.toNat ∧ x.toNat < 0xA23000) ∨ (0x60000000 ≤ x.toNat ∧ x.toNat < 0x60000120) ∨ (0x62FFFEE0 ≤ x.toNat ∧ x.toNat < 0x63000000)
  par j M := parOf (shrW (G.scan (idn j)) 1) (shrW (G.scan (idn j) + 16) 1) (shrW (G.scan (idn j) + 32) 1) (if j then 0x63000000 else 0x60000120) (G.top (idn j)) M
  ra w := w &&& 7 ≠ 1 ∨ w = nilWord
  tp j := if j then 0x63010000 else 0x60020000

/-- What the collector may write where no objects live: the words that point to objects, the values a function returned beyond the first, its own, in low memory, in the coroutine's window and in the threads' block, the bitmaps, and the values in the coroutine's binding stack. -/
def chl : List (Nat × Nat) := [(0x10000080, 16), (0x10000FA0, 8), (0x10000FB0, 8), (0x10000D88, 8), (0x10000148, 8), (0x10000170, 8), (0x10000F00, 8), (0x10000098, 160), (fs1.toNat + 0x10000098, 160), (0x10000040, 16), (0x10000060, 8), (0x10000070, 16),
  (0x10000D38, 8), (0x10000EE0, 8), (0x10005010, 8), (0x10005628, 8), (fs1.toNat + 0x10005010, 8), (fs1.toNat + 0x10005628, 8), (PG + 0x13080, 16), (PG + 0x130C0, 8), (CB + 47152, 976), (CB + 48136, 8)] ++ bmr
def Chn (n : Nat) : Prop := Rng chl n ∨ (0x64800000 ≤ n ∧ n < 0x64801900 ∧ 8 ≤ (n - 0x64800000) % 16)
/-- Those and more. -/
def chx : List (Nat × Nat) := chl ++ [(0x64800000, 6400)]

/-- `f n`, `n` worked out first: the kernel does not do it again at each use. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α := match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- The words a switch writes: those that are no object's, and the value in flight.  With them the bitmaps, which anyone may write. -/
def vs1 : List (Nat × Nat) := [(CA + 8, 8), (CA + 0x100, 64 * 64), (CA + 0x1400, 64 * 48), (CA + 0x2800, 64 * 8), (CA + 0x2A00, 64 * 8), (PG + 78200, 8), (PG + 78136, 8), (0x10000058, 8), (0x10000FC0, 8)]
def vs0 : List (Nat × Nat) := vs1 ++ bmr
def vs : List (Nat × Nat) := vs0 ++ [(0x30000018, 8)]
/-- What a binding on the coroutine writes: its window's two words, its binding stack with the cache, the counters of the keys. -/
def vb : List (Nat × Nat) := [(fs1.toNat + 0x10000C50, 16), (fs1.toNat + 0x10000C80, 512), (0x64800000, 7424),
   (0x6500005e, 1), (0x6500005f, 1), (0x650000f1, 1), (0x65000152, 1), (0x65000161, 1), (0x65000187, 1), (0x6500018d, 1), (0x65000199, 1),
   (0x650001af, 1), (0x650001e5, 1), (0x65000277, 1), (0x650002b9, 1), (0x650002c5, 1), (0x65000329, 1), (0x65000351, 1), (0x650003bd, 1),
   (0x6500046f, 1), (0x65000489, 1), (0x65000493, 1), (0x650004a5, 1), (0x6500055e, 1), (0x650005d5, 1), (0x65000637, 1), (0x650006c0, 1),
   (0x65000718, 1), (0x6500075b, 1), (0x65000774, 1), (0x65000788, 1), (0x65000798, 1), (0x6500079f, 1), (0x650007b2, 1), (0x650007d4, 1), (0x650007de, 1),
   (0x650007f3, 1), (0x650007f5, 1), (0x65000828, 1), (0x65000899, 1), (0x650008a0, 1), (0x650008ab, 1), (0x650008d3, 1), (0x650008fd, 1),
   (0x65000908, 1), (0x65000914, 1), (0x650009a5, 1), (0x650009d6, 1), (0x650009f6, 1), (0x65000a7f, 1), (0x65000a8d, 1), (0x65000b32, 1),
   (0x65000b76, 1), (0x65000bf7, 1), (0x65000c1a, 1), (0x65000c75, 1), (0x65000d18, 1), (0x65000d1b, 1), (0x65000d1e, 1), (0x65000d20, 1),
   (0x65000d54, 1), (0x65000dc7, 1), (0x65000dcf, 1), (0x65000dd4, 1), (0x65000dd7, 1), (0x65000e64, 1), (0x65000e7c, 1), (0x65000eaa, 1),
   (0x65000f34, 1), (0x65000f75, 1), (0x65000f7e, 1)]
/-- The elements of `*co-fns*`, main's and the coroutine's. -/
def ve : List (Nat × Nat) := [(0x34000010, 16)]
/-- New objects. -/
def vh : List (Nat × Nat) := [(0x41000000, 0xF000000)]
/-- What nobody can count on. -/
def vr : List (Nat × Nat) := vs ++ (vb ++ (ve ++ vh))
/-- The calling convention's words in the window at `b`; the handler frames there. -/
def cr (b : Nat) : List (Nat × Nat) := [(b + 0x10000150, 4), (b + 0x10000090, 8)]
def hr (b : Nat) : List (Nat × Nat) := [(b + 0x10000180, 32), (b + 0x10000400, 8), (b + 0x10000C10, 32), (b + 0x10001000, 0x4000)]
/-- The code, and 288 bytes below each stack. -/
def tb : List (Nat × Nat) := [(0x400000, 0x623000), (0x60000000, 288), (0x62FFFEE0, 288)]
def tr : List (Nat × Nat) := tb ++ ([(0x63000000, 0x10008), (0x60000120, 0x1FEE0)] ++ hr 0 ++ hr fs1.toNat)

/-- The objects of this memory: where each starts, and whether it is a cons. -/
def os : List (Nat × Bool) :=
  [(0x20000000, false), (0x30000000, true), (0x30000010, true), (0x30000020, true), (0x30000030, true), (0x30000040, true), (0x30000050, true), (0x34000000, false), (0x34001000, false), (0x34002000, false),
   (0x35000000, false), (0x36000000, false), (0x41000000, false), (0x50100000, true), (0x50100010, true), (0x50100020, true), (0x50100030, true), (0x50100040, true), (0x50100050, true), (0x50100060, true),
   (0x50100070, true), (0x50100080, false), (0x51000000, true), (0x51000010, true), (0x51000020, true), (0x51000030, true), (0x51000040, true), (0x51000050, true), (0x51000060, true), (0x51000070, true)]
def osb (k : Bool) (n : Nat) : Bool := os.any fun p => Nat.beq p.1 n && p.2 == k
def o0 : Obj := fun k y => osb k y.toNat = true
/-- Where `*co-value*`'s bucket is. -/
def bk : UInt64 := 0x50100089 + shlW (kvMix &&& (shlW (shrW 0x100032 8) 1 - 2)) 2 + 7

/-- The address of the user's function, and its closure's environment. -/
def codeW : UInt64 := 0x9103
def envW : UInt64 := 86
/-- The words of memory that are not 0: address, value. -/
def ws : List (Nat × Nat) :=
  [(0x10000DB8, 1), (0x10000FF8, 1), (0x10000FA0, 0x20000009), (0x20000000, 0x4000 * 256 + 0x32), (0x20000009 + 3471, 0x30000001), (0x20000009 + 3495, 0x30000011),
   (0x30000000, 354152202), (0x30000008, 2 * CA), (0x30000010, 512458890), (0x30000018, 0xDEAD0001),
   -- the collector's bitmaps, for addresses from 0; the marks of the objects `os`
   (0x10000E18, 0xD1000000), (0x10000F98, 0x2000000), (0xD1400000, 0x1), (0xD1600000, 0x3f), (0xD1680000, 0x1), (0xD1680020, 0x1), (0xD1680040, 0x1), (0xD16A0000, 0x1), (0xD16C0000, 0x1), (0xD1820000, 0x1),
   (0xD1A02000, 0x1ff), (0xD1A20000, 0xff), (0xD3600000, 0x3f), (0xD3A02000, 0xff), (0xD3A20000, 0xff),
   (0x10000DA8, PG), (0x10000040, 0x20000000), (0x10000048, 0x80000000), (0x10000050, 0x3FFF0000),
   -- the thread block: that threads are used, the slices and how many, how many slots; the arena; the table of the coroutines
   (PG + 0x13050, 1), (PG + 0x13058, CB), (PG + 0x13060, 1), (PG + 0x130F8, 2), (CB + 48128, 0xC8000000), (CB + 48136, 0xC8010000), (0x100050D0, CA + 0x1400),
   -- the control page: started, the windows, main's state and the coroutine's, its stack top; its save area
   (CA, 1), (CA + 0x20, 0x100000000000), (CA + 0x2800, 2), (CA + 0x2808, 1), (CA + 0x2400, T0), (PG + 78200, T0), (CA + 0x2408, T1), (CA + 0x140, T1), (CA + 0x168, 0x7000), (CA + 0x1430, 1), (CA + 0x1438, T1), (CA + 0x1440, T1), (CA + 0x1448, fs1.toNat),
   -- the coroutine's window
   (fs1.toNat + 0x10000C30, fs1.toNat), (fs1.toNat + 0x10000C60, 0xC9000000), (fs1.toNat + 0x10000C70, 0xCA000000),
   -- the globals table
   (0x10000080, 0x50100001), (0x50100008, 0x50100011), (0x50100018, 0x50100021), (0x50100028, 0x50100031), (0x50100038, 0x50100041), (0x50100048, 0x50100051), (0x50100058, 0x50100061),
   (0x50100060, 0x50100071), (0x50100070, 0x50100089), (0x50100080, 4096 * 256 + 0x32), (bk.toNat, 0x51000001),
   -- the bucket: another symbol's cell, then `*co-value*`'s
   (0x51000000, 0x51000021), (0x51000008, 0x51000011), (0x51000010, 0x30000011), (0x51000018, 0xDEAD0001), (0x51000020, 154), (0x51000028, 0),
   -- the coroutine's binding stack: next, depth, capacity
   (fs1.toNat + 0x10000C50, 0xC9000000), (fs1.toNat + 0x10000C58, 0), (0x647FFFF8, 800),
   -- `*handler-clusters*` and `*co-fns*`: cells, cache, buckets; the vector
   (0x30000020, 496030038), (0x30000028, 0xDEAD0001), (0x30000030, 705815946), (0x30000038, 0x34000009), (0x20000009 + 3047, 0x30000021), (0x20000009 + 3487, 0x30000031),
   (0x501070e8, 0x51000031), (0x50107a88, 0x51000041), (0x51000030, 0x30000021), (0x51000038, 0xDEAD0001), (0x51000040, 0x30000031), (0x51000048, 0xDEAD0001), (0x34000000, 64 * 256 + 0x32),
   -- the coroutine's element: a symbol, its hash in the first slot
   (0x34000018, 0x34001009), (0x34001000, 5 * 256 + 80), (0x34001010, 0xEE),
   -- `*native-sym-cache*`: cell, cache, vector, the symbol's place, the cons there of the symbol and its function
   (0x30000050, 661372074), (0x30000058, 0x35000009), (0x20000009 + 959, 0x30000051), (0x35000000, 256 * 256 + 0x32), (0x350003C8, 0x51000061), (0x51000060, 0x34001009), (0x51000068, 0x41000009),
   -- the function, a closure among the new objects: its code (the word `codeW`) and its environment
   (0x41000000, 2 * 256 + 82), (0x41000010, codeW.toNat), (0x41000018, envW.toNat),
   -- the constants, the marks of a generic function and of the interpreter's closures among them; a generic function with the symbol for its name; an interpreter's closure
   (0x10000FB0, 0x36000009), (0x36000000, 512 * 256 + 0x32), (0x360000B0, 0x71000001), (0x36000CD8, 0x71000011), (0x34002000, 4 * 256 + 0x32), (0x34002010, 0x71000001), (0x34002018, 0x34001009), (0x51000070, 0x71000011),
   -- `*per-computation-specials*`: cell, cache, bucket
   (0x30000040, 830243598), (0x30000048, 0xDEAD0001), (0x20000009 + 2903, 0x30000041), (0x50103c50, 0x51000051), (0x51000050, 0x30000041), (0x51000058, 0xDEAD0001),
   -- the other specials' buckets, empty
   (0x50104b70, 0xDEAD0001), (0x501060f8, 0xDEAD0001), (0x50105db0, 0xDEAD0001), (0x501057a8, 0xDEAD0001), (0x50103db0, 0xDEAD0001), (0x50104da8, 0xDEAD0001),
   (0x50107d58, 0xDEAD0001), (0x501002e8, 0xDEAD0001), (0x501050c8, 0xDEAD0001), (0x50104768, 0xDEAD0001), (0x501019e8, 0xDEAD0001), (0x50101158, 0xDEAD0001),
   (0x501001e8, 0xDEAD0001), (0x50102c00, 0xDEAD0001), (0x501038c8, 0xDEAD0001), (0x50107fd0, 0xDEAD0001), (0x50104678, 0xDEAD0001), (0x501068c0, 0xDEAD0001),
   (0x50104848, 0xDEAD0001), (0x50107ee0, 0xDEAD0001), (0x50100a58, 0xDEAD0001), (0x50104930, 0xDEAD0001), (0x50101678, 0xDEAD0001), (0x50103aa8, 0xDEAD0001),
   (0x50105620, 0xDEAD0001), (0x50101d78, 0xDEAD0001), (0x50107890, 0xDEAD0001), (0x50102c90, 0xDEAD0001), (0x50106438, 0xDEAD0001), (0x501071e8, 0xDEAD0001),
   (0x50107b30, 0xDEAD0001), (0x50101b48, 0xDEAD0001), (0x50102098, 0xDEAD0001), (0x501046b8, 0xDEAD0001), (0x501011b8, 0xDEAD0001), (0x50106d00, 0xDEAD0001),
   (0x50107e70, 0xDEAD0001), (0x50104748, 0xDEAD0001), (0x50107708, 0xDEAD0001), (0x501041e0, 0xDEAD0001), (0x50104480, 0xDEAD0001), (0x50107728, 0xDEAD0001),
   (0x501054b0, 0xDEAD0001), (0x50103c68, 0xDEAD0001), (0x50106b90, 0xDEAD0001), (0x50100d18, 0xDEAD0001), (0x501073f0, 0xDEAD0001), (0x50102c58, 0xDEAD0001),
   (0x501031b8, 0xDEAD0001), (0x50103320, 0xDEAD0001), (0x501037c8, 0xDEAD0001), (0x501064f0, 0xDEAD0001), (0x50103c30, 0xDEAD0001), (0x50102338, 0xDEAD0001),
   (0x50103898, 0xDEAD0001), (0x50106820, 0xDEAD0001), (0x50107860, 0xDEAD0001), (0x501000d8, 0xDEAD0001), (0x50104f90, 0xDEAD0001), (0x501021a0, 0xDEAD0001),
   (0x50104c80, 0xDEAD0001), (0x50104300, 0xDEAD0001), (0x50100d30, 0xDEAD0001), (0x501049f0, 0xDEAD0001), (0x50106a68, 0xDEAD0001), (0x50102890, 0xDEAD0001),
   (0x50107c68, 0xDEAD0001)]

def look : List (Nat × Nat) → Nat → UInt8
  | [], _ => 0
  | (a, v) :: l, x => if Nat.ble a x && Nat.blt x (a + 8) then UInt8.ofNat (v / 256 ^ (x - a)) else look l x
def M0 (x : Nat) : UInt8 := force x (look ws)

/-- What the collector's words are about: its two spaces, the lock arena, and what no collection writes. -/
def K0 : Cs0 where
  a0 := 0x20000000
  a1 := 0x80000000
  n := 0x3FFF0000
  la := 0xC8000000
  lb := 0xC8010000
  cb := UInt64.ofNat CB
  M := M0
  St y := ¬ Rng tr y.toNat ∧ ¬ Rng (cr 0) y.toNat ∧ ¬ Rng (cr fs1.toNat) y.toNat ∧ ¬ Rng (vs0 ++ vb) y.toNat ∧ ¬ Rng ob y.toNat ∧ ¬ Chn y.toNat
/-- Where objects are at first. -/
def d0 : Gcp.Dm := ⟨0x20000000, 0x5FFF0000, 0xC8000000, 0xC8010000⟩

/-- The heap is as the collector needs it, and its words, after a collection if they were at it. -/
def MkC (M : Nat → UInt8) (a : Ans) (h1 : Nat) : Prop := (∃ n m d, Cwd K0 d M ∧ Gcp.Mks G.bm d M n m) → ∃ d, Cwd K0 d (a.oput M) ∧ Gcp.Mks G.bm d (a.oput M) (a.reg 12).toNat h1

/-- The objects that are marked; with no collector (`gc` is false), all bytes where they may live. -/
@[reducible] def mkg (gc : Bool) (M : Nat → UInt8) : Obj := Gcp.mkO gc G.hb G.bm M

/-- The layout: of a collection it is said that it is one.  `gc`: whether the marks count. -/
def Y (gc : Bool := true) : Lay Bool := { Y0 with col := fun _ ev a => match ev with
  | .gc r M _ => ∃ h1, Moved Y0 G.hb (mkg gc) (fun y => Chn y.toNat) r M a h1 ∧ MkC M a h1
  | _ => True }

/-- `decide`, `Y`'s parts looked up first: `Y` is for any place of the collector, which those do not depend on. -/
syntax "dY" : tactic
syntax "dYk" : tactic
macro_rules | `(tactic| dY) => `(tactic| ((try dsimp only [Y]); decide))
macro_rules | `(tactic| dYk) => `(tactic| ((try dsimp only [Y]); decide +kernel))

theorem rng_iff {l : List (Nat × Nat)} {n : Nat} : rng l n = true ↔ Rng l n := by
  unfold rng Rng
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, h, h'⟩; rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'; exact ⟨r, h, h'⟩
  · rintro ⟨r, h, h'⟩; exact ⟨r, h, by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact h'⟩

/-- No range of the one meets one of the other. -/
def apart (l l' : List (Nat × Nat)) : Bool := l.all fun r => l'.all fun s => Nat.ble (r.1 + r.2) s.1 || Nat.ble (s.1 + s.2) r.1
theorem Rng.apart {l l' : List (Nat × Nat)} {n : Nat} (h : Rng l n) (ha : apart l l' = true) : ¬ Rng l' n := by
  rintro ⟨s, hs, s1, s2⟩
  obtain ⟨r, hr, r1, r2⟩ := h
  have := List.all_eq_true.mp (List.all_eq_true.mp ha r hr) s hs
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  omega

theorem sub_in {x b : UInt64} {lo hi : Nat} (h : b.toNat + hi ≤ 2 ^ 64) : (lo ≤ (x - b).toNat ∧ (x - b).toNat < hi) ↔ (b.toNat + lo ≤ x.toNat ∧ x.toNat < b.toNat + hi) := by
  have h1 := toNat_lt64 x; have h2 := toNat_lt64 b
  rw [UInt64.toNat_sub]; omega

theorem cc_iff {j : Bool} {y : UInt64} : CcW (Y.fs j) y ↔ Rng (cr (Y.fs j).toNat) y.toNat := by
  unfold CcW Rng cr
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  cases j
  · have a := sub_in (x := y) (b := Y.fs false + nargsA) (lo := 0) (hi := 4) (by dY)
    have b := sub_in (x := y) (b := Y.fs false + mvA) (lo := 0) (hi := 8) (by dY)
    simp only [show (Y.fs false + nargsA).toNat = 0x10000150 from (by dsimp only [Y]; rfl), show (Y.fs false + mvA).toNat = 0x10000090 from (by dsimp only [Y]; rfl), show (Y.fs false).toNat = 0 from (by dsimp only [Y]; rfl)] at a b ⊢
    omega
  · have a := sub_in (x := y) (b := Y.fs true + nargsA) (lo := 0) (hi := 4) (by dY)
    have b := sub_in (x := y) (b := Y.fs true + mvA) (lo := 0) (hi := 8) (by dY)
    simp only [show (Y.fs true + nargsA).toNat = 0xFFFF0008000 + 0x10000150 from (by dsimp only [Y]; rfl), show (Y.fs true + mvA).toNat = 0xFFFF0008000 + 0x10000090 from (by dsimp only [Y]; rfl), show (Y.fs true).toNat = 0xFFFF0008000 from (by dsimp only [Y]; rfl)] at a b ⊢
    omega

theorem win_iff {j : Bool} {y : UInt64} : Y.win j y ↔ Rng (hr (Y.fs j).toNat) y.toNat := by
  unfold Lay.win Rng hr
  simp only [hByte_h, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  have h : (Y.fs j).toNat + 0x10005000 ≤ 2 ^ 64 := by cases j <;> dY
  have a := sub_in (x := y) (b := Y.fs j) (lo := 0x10000180) (hi := 0x100001A0) (by omega)
  have b := sub_in (x := y) (b := Y.fs j) (lo := 0x10000400) (hi := 0x10000408) (by omega)
  have c := sub_in (x := y) (b := Y.fs j) (lo := 0x10000C10) (hi := 0x10000C30) (by omega)
  have d := sub_in (x := y) (b := Y.fs j) (lo := 0x10001000) (hi := 0x10005000) (by omega)
  omega

theorem tab_iff {y : UInt64} : Y.tab y ↔ Rng tb y.toNat := by
  unfold Rng tb
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  exact Iff.rfl

theorem O_iff {y : UInt64} : Y.O y ↔ ¬ Rng tr y.toNat := by
  unfold Lay.O Lay.T Lay.own
  refine not_congr ?_
  rw [Bool.exists_bool, win_iff, win_iff, tab_iff]
  unfold Lay.stk tr Rng
  simp only [List.mem_append, or_and_right, exists_or, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, Y, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro (h | (h | h) | (h | h))
    · exact .inl h
    · exact .inr (.inl (.inl (.inr h)))
    · exact .inr (.inl (.inr h))
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inr h)
  · rintro (h | ((h | h) | h) | h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr (.inr h))

/-- More objects may be known, where objects live. -/
class Oo (oo : Obj) : Prop where
  up : ∀ k y, o0 k y → oo k y
  hb : ∀ k y, oo k y → Rng ob y.toNat
theorem osb_in {k : Bool} {n : Nat} (h : osb k n = true) : (n, k) ∈ os := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  rwa [show (n, k) = p from Prod.ext h.1.symm h.2.symm]

/-- The words of the globals; the vector of `*co-fns*`; the new objects; the objects known. -/
def e0 : Ep := { cv := 0x20000009, c1 := 0x30000001, c2 := 0x30000011, vf := 0x34000009, h0 := 0x41000000, h1 := 0x50000000, ob := o0, d := d0 }
/-- What the two know of the globals: main has no binding stack, the coroutine its own. -/
def gp (j : Bool) (oo : Obj := o0) : Gp := { md := if j then 2 else 0, cv := 0x20000009, c1 := 0x30000001, c2 := 0x30000011, wf := 0xCA000000, ob := oo }

/-- The words that say where the coroutine's binding stack is, and how deep. -/
def bzr : List (Nat × Nat) := [(fs1.toNat + 0x10000C58, 16)]
/-- What is so of them: it is the block at `ex / 2`, and at most 100 are bound. -/
def BdW (f ex : UInt64) (M : Nat → UInt8) : Prop := (readZ M (f + 268438616) 8).toNat ≤ 200 ∧ readZ M (f + 268438624) 8 = ex
/-- The two together.  The coroutine, when entered, counts on main being there to go back to, and having been the one that entered it;
and on the memory the switches leave alone, the objects below `0x41000020` among it. -/
def S (gc : Bool) (oo : Obj := o0) : Sys Bool where
  Y := Y gc
  gc := gc
  G := G
  gs := 0x66000000
  id := idn
  md j := if j then 2 else 0
  wf _ := 0xCA000000
  V0 y := Rng (vs0 ++ vb) y.toNat
  Bz j y := j = true ∧ Rng bzr y.toNat
  Bd j M := j = true → BdW fs1 0xC9000000 M
  Q e j M va := j = true → (({ e with ob := o0 } : Ep) = e0 ∧ ∀ k y, o0 k y → e.ob k y) ∧ readZ M (G.state 0) 8 = 2 ∧ readZ M (G.last 2) 8 = 0 ∧ (∀ y : UInt64, ¬ Rng (tr ++ (cr 0 ++ (cr fs1.toNat ++ vs))) y.toNat → M y.toNat = M0 y.toNat) ∧ 0x41000020 ≤ va.toNat
  Ch y := Chn y.toNat
  Cg := Cwd K0
  Full κ := ∃ n r M h1, Moved Y0 G.hb (mkg gc) (fun y => Chn y.toNat) r M (κ n) h1 ∧ slt ((κ n).reg 12 + 32) ((κ n).reg 14) = false
  e := { e0 with ob := oo }
theorem gp_eq {gc : Bool} {oo : Obj} (j : Bool) : (S gc oo).gp j = gp j oo := rfl
instance {gc : Bool} {oo : Obj} [h : Oo oo] : Oo (S gc oo).e.ob := h
instance {j : Bool} {oo : Obj} [h : Oo oo] : Oo (gp j oo).ob := h
instance {gc : Bool} {oo : Obj} {j : Bool} [h : Oo oo] : Oo ((S gc oo).gp j).ob := h
theorem ob_ {oo : Obj} [Oo oo] {k : Bool} {y : UInt64} (h : osb k y.toNat = true) : oo k y := Oo.up k y h
theorem c2n {gc : Bool} {oo : Obj} : ((S gc oo).c2 + 7).toNat = 0x30000018 := by show ((0x30000011 : UInt64) + 7).toNat = _; decide +kernel
theorem eln {gc : Bool} {oo : Obj} (k : Bool) : ((S gc oo).el k).toNat = if k then 0x34000018 else 0x34000010 := by
  cases k
  · show ((0x34000009 : UInt64) + shlW 0 2 + 7).toNat = 0x34000010; decide +kernel
  · show ((0x34000009 : UInt64) + shlW 2 2 + 7).toNat = 0x34000018; decide +kernel
theorem hp_iff {gc : Bool} {oo : Obj} {y : UInt64} : (S gc oo).Hp y ↔ 0x41000000 ≤ y.toNat ∧ y.toNat < 0x50000000 := Iff.rfl
theorem V_in {gc : Bool} {oo : Obj} {y : UInt64} (h : (S gc oo).V y) : Rng vr y.toNat := by
  unfold vr vs
  rcases h with h | ⟨i, hi, h⟩ | h
  · obtain ⟨r, hr, h⟩ := h
    refine ⟨r, ?_, h⟩
    rcases List.mem_append.mp hr with hr | hr <;> simp only [List.mem_append, hr, true_or, or_true]
  · have ei : i.toUInt64.toNat = i := toU hi
    rcases h with rfl | ⟨k, rfl⟩
    · have e : ((S gc oo).c2 + 7 + i.toUInt64).toNat = 0x30000018 + i := by rw [nt_add (by rw [c2n, ei]; omega), ei, c2n]
      exact ⟨(0x30000018, 8), by simp, by rw [e]; dsimp only; omega, by rw [e]; dsimp only; omega⟩
    · have e : ((S gc oo).el k + i.toUInt64).toNat = (if k then 0x34000018 else 0x34000010) + i := by
        rw [nt_add (by rw [eln, ei]; split <;> omega), ei, eln]
      refine ⟨(0x34000010, 16), by simp [ve], ?_, ?_⟩ <;> rw [e] <;> dsimp only <;> split <;> omega
  · exact ⟨(0x41000000, 0xF000000), by simp [vh], (hp_iff.mp h).1, by have := (hp_iff.mp h).2; dsimp only; omega⟩

/-- `n` bytes at `a`: the program's, nobody's calling convention's, not a switch's. -/
def good (a : UInt64) (n : Nat) (v : UInt64) : Bool :=
  (List.range n).all (fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng vr y) && readZ M0 a n == v

theorem ncc {j : Bool} {y : UInt64} (h0 : ¬ Rng (cr 0) y.toNat) (h1 : ¬ Rng (cr fs1.toNat) y.toNat) : ¬ CcW (Y.fs j) y := by
  rw [cc_iff]; cases j <;> assumption

theorem good_ok {gc : Bool} {oo : Obj} {i j : Bool} {κ : Nat → Ans} {a : UInt64} {n : Nat} {v : UInt64} (h : good a n v = true) : Wd ((Y gc).env i κ) ((S gc oo).W j) (Y.fs j) M0 a n v := by
  unfold good at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun k hk => ?_, by simpa using h.2⟩
  have := h.1 k (List.mem_range.mpr hk)
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨Lay.env_O.mpr (O_iff.mpr h1), ncc h2 h3, fun h => ?_⟩
  rcases h.1 with h | ⟨k, h⟩
  · exact h4 (V_in h)
  · exact ncc h2 h3 h

theorem rng_of {l : List (Nat × Nat)} {a : UInt64} {r : Nat × Nat} (h : r ∈ l) {m : Nat} (ha : IsAt a m) (h1 : r.1 ≤ m ∧ m + 8 ≤ r.1 + r.2) (h2 : m + 8 ≤ 2 ^ 64) : In8 (fun y => Rng l y.toNat) a := by
  intro i hi
  have e := ha.eq
  have hi' : i.toUInt64.toNat = i := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have := nt_add (a := a) (b := i.toUInt64) (by omega)
  exact ⟨r, h, by omega, by omega⟩

theorem ctl_ok : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48 := by decide
theorem c_half : G.c.toNat / 2 = CA := by decide

theorem sw_s1 : WSw (fun y => Rng vs1 y.toNat) G where
  cur := rng_of (r := (CA + 8, 8)) (by simp [vs1]) (m := CA + 8) ⟨by decide⟩ (by decide) (by decide)
  rtop := rng_of (r := (PG + 78200, 8)) (by simp [vs1]) (m := PG + 78200) ⟨by decide⟩ (by decide) (by decide)
  rwin := rng_of (r := (PG + 78136, 8)) (by simp [vs1]) (m := PG + 78136) ⟨by decide⟩ (by decide) (by decide)
  mtop := rng_of (r := (0x10000058, 8)) (by simp [vs1]) (m := 0x10000058) ⟨by decide⟩ (by decide) (by decide)
  lock := rng_of (r := (0x10000FC0, 8)) (by simp [vs1]) (m := 0x10000FC0) ⟨by decide⟩ (by decide) (by decide)
  last x hx := by
    obtain ⟨-, -, -, -, b, -⟩ := cpAt ctl_ok hx
    have := hx.2; rw [c_half] at b
    exact rng_of (r := (CA + 0x2A00, 64 * 8)) (by simp [vs1]) b (by dsimp only; omega) (by unfold CA; omega)
  state x hx := by
    obtain ⟨-, -, -, -, -, b, -⟩ := cpAt ctl_ok hx
    have := hx.2; rw [c_half] at b
    exact rng_of (r := (CA + 0x2800, 64 * 8)) (by simp [vs1]) b (by dsimp only; omega) (by unfold CA; omega)
  save x hx o ho := by
    obtain ⟨b1, b2, b3, b4, -⟩ := cpAt ctl_ok hx
    have := hx.2; rw [c_half] at b1 b2 b3 b4
    have k : ∀ {a : UInt64} {m : Nat}, IsAt a m → CA + 0x100 ≤ m ∧ m + 8 ≤ CA + 0x100 + 64 * 64 → In8 (fun y => Rng vs1 y.toNat) a := fun h h' =>
      rng_of (r := (CA + 0x100, 64 * 64)) (by simp [vs1]) h h' (by unfold CA at h'; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · rw [UInt64.add_zero]; exact k b1 (by omega)
    · exact k b2 (by omega)
    · exact k b3 (by omega)
    · exact k b4 (by omega)
  scan x hx := by
    obtain ⟨-, -, -, -, -, -, -, b1, b2, b3, b4, b5⟩ := cpAt ctl_ok hx
    have := hx.2; rw [c_half] at b1 b2 b3 b4 b5
    have k : ∀ {a : UInt64} {m : Nat}, IsAt a m → CA + 0x1400 ≤ m ∧ m + 8 ≤ CA + 0x1400 + 64 * 48 → In8 (fun y => Rng vs1 y.toNat) a := fun h h' =>
      rng_of (r := (CA + 0x1400, 64 * 48)) (by simp [vs1]) h h' (by unfold CA at h'; omega)
    refine ⟨k b1 (by omega), fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact k b2 (by omega)
    · exact k b3 (by omega)
    · exact k b4 (by omega)
    · exact k b5 (by omega)

theorem Rng.app {l l' : List (Nat × Nat)} {n : Nat} (h : Rng l n ∨ Rng l' n) : Rng (l ++ l') n := by
  rcases h with ⟨r, a, b⟩ | ⟨r, a, b⟩
  · exact ⟨r, List.mem_append_left _ a, b⟩
  · exact ⟨r, List.mem_append_right _ a, b⟩
theorem Rng.or {l l' : List (Nat × Nat)} {n : Nat} : Rng (l ++ l') n → Rng l n ∨ Rng l' n := by
  rintro ⟨r, a, b⟩
  exact (List.mem_append.mp a).imp (fun h => ⟨r, h, b⟩) fun h => ⟨r, h, b⟩
theorem sw_s0 : WSw (fun y => Rng vs0 y.toNat) G := sw_s1.mono fun _ h => Rng.app (.inl h)
theorem sw_s : WSw (fun y => Rng vs y.toNat) G := sw_s0.mono fun _ h => Rng.app (.inl h)
theorem vs_vr {y : UInt64} (h : Rng vs y.toNat) : Rng vr y.toNat := Rng.app (.inl h)
theorem sw_ok : WSw (fun y => Rng vr y.toNat) G := sw_s.mono fun _ => vs_vr
theorem v2_s : In8 (fun y => Rng vs y.toNat) (0x30000011 + 7) := rng_of (r := (0x30000018, 8)) (by simp [vs]) (m := 0x30000018) ⟨by decide +kernel +revert⟩ (by decide) (by decide)

/-- No object is on the control page or the like. -/
theorem clr_ob {c : UInt64} (h : In8 (fun y => Rng ob y.toNat) (c + 7)) : Clr G c := by
  have a : G.rtop.toNat = 0x62013178 := by decide
  have b : G.rwin.toNat = 0x62013138 := by decide
  have c' : mtop.toNat = 0x10000058 := by decide
  have d : schedLock.toNat = 0x10000FC0 := by decide
  have f : G.c.toNat / 2 = 0x61000000 := c_half
  have h0 := h 0 (by decide)
  have h7 := h 7 (by decide)
  rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero] at h0
  obtain ⟨x, hx⟩ : ∃ x, x = c + 7 := ⟨_, rfl⟩
  have e7 : (x + (7 : Nat).toUInt64).toNat = (x.toNat + 7) % 2 ^ 64 := by rw [UInt64.toNat_add]; rfl
  have lx := toNat_lt64 x
  rw [← hx] at h0 h7
  unfold Rng at h0 h7
  simp only [ob, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, e7] at h0 h7
  constructor <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, a, b, c', d, f, ← hx] <;> omega
theorem clr_ok : Clr G 0x30000011 := clr_ob (rng_of (r := (0x20000000, 0x40000000)) (by simp [ob]) (m := 0x30000018) ⟨by decide +kernel +revert⟩ (by decide) (by decide))

theorem hb_ok {gc : Bool} {oo : Obj} {y : UInt64} (h : (S gc oo).Hb y) : Y.O y ∧ (∀ k, ¬ CcW (Y.fs k) y) ∧ ¬ (S gc oo).V0 y ∧ (∀ c ∈ cfgWords, 8 ≤ (y - c).toNat) ∧ y ≠ 0xDEAD0000 ∧ y ≠ 0xDEAD1000 := by
  have h : Rng ob y.toNat := h
  have ly := toNat_lt64 y
  refine ⟨O_iff.mpr (h.apart (by dY)), fun k hk => by have hk : CcW (Y.fs k) y := hk; rw [cc_iff] at hk; cases k <;> exact h.apart (by dY) hk, h.apart (by dY), fun c hc => ?_, ?_, ?_⟩
  · refine Nat.le_of_not_lt fun hl => ?_
    have hc' : c.toNat + 8 ≤ 2 ^ 64 ∧ apart ob [(c.toNat, 8)] = true := by
      simp only [cfgWords, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩
    have := (sub_in (x := y) (b := c) (lo := 0) (hi := 8) hc'.1).mp ⟨Nat.zero_le _, hl⟩
    exact h.apart hc'.2 ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
  all_goals
    rintro rfl
    exact h.apart (l' := [(0xDEAD0000, 0x1001)]) (by decide) ⟨_, List.mem_singleton_self _, by decide, by decide⟩
theorem old_ok {gc : Bool} {oo : Obj} {y : UInt64} (h : (S gc oo).Vo y) : (S gc oo).Hb y ∧ ¬ (S gc oo).Hp y := by
  obtain ⟨i, hi, h⟩ := h
  have ei : i.toUInt64.toNat = i := toU hi
  have k : ∀ {a : UInt64} {m : Nat} {r : Nat × Nat}, a.toNat = m → r ∈ ob → r.1 ≤ m ∧ m + 8 ≤ r.1 + r.2 ∧ m + 8 ≤ 0x41000000 → Rng ob (a + i.toUInt64).toNat ∧ ¬ (S gc oo).Hp (a + i.toUInt64) := fun {a m r} ha hr h => by
    have e : (a + i.toUInt64).toNat = m + i := by rw [nt_add (by omega), ei, ha]
    refine ⟨⟨r, hr, by omega, by omega⟩, fun q => ?_⟩
    have q1 : 0x41000000 ≤ (a + i.toUInt64).toNat := q.1
    omega
  rcases h with rfl | ⟨j, rfl⟩
  · exact k (m := 0x30000018) (r := (0x20000000, 0x40000000)) c2n (by simp [ob]) (by decide)
  · cases j
    · exact k (m := 0x34000010) (r := (0x20000000, 0x40000000)) (eln false) (by simp [ob]) (by decide)
    · exact k (m := 0x34000018) (r := (0x20000000, 0x40000000)) (eln true) (by simp [ob]) (by decide)
theorem ne_ok {gc : Bool} {oo : Obj} (k : Bool) (i : Nat) (hi : i < 8) (i' : Nat) (hi' : i' < 8) : (S gc oo).c2 + 7 + i.toUInt64 ≠ (S gc oo).el k + i'.toUInt64 := by
  intro h
  have e := congrArg UInt64.toNat h
  rw [nt_add (a := (S gc oo).c2 + 7) (b := i.toUInt64) (by rw [c2n, toU hi]; omega), nt_add (a := (S gc oo).el k) (b := i'.toUInt64) (by rw [eln, toU hi']; split <;> omega), toU hi, toU hi', eln, c2n] at e
  split at e <;> omega
theorem cfg0_ok {gc : Bool} {oo : Obj} (a : UInt64) (ha : a ∈ cfgWords) (i : Nat) (hi : i < 8) : Y.O (a + i.toUInt64) ∧ (∀ k, ¬ CcW (Y.fs k) (a + i.toUInt64)) ∧ ¬ (S gc oo).V0 (a + i.toUInt64) := by
  have t : cfgWords.all (fun a => (List.range 8).all fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y) = true := by decide +kernel
  have := List.all_eq_true.mp (List.all_eq_true.mp t a ha) i (List.mem_range.mpr hi)
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact ⟨O_iff.mpr h1, fun k => ncc h2 h3, h4⟩

theorem par_ok {gc : Bool} {oo : Obj} (k : Bool) (M : Nat → UInt8) : (Y gc).par k M = parOf ((S gc oo).fl k) ((S gc oo).ss k) ((S gc oo).tp k) (Y.lo k) ((S gc oo).G.top ((S gc oo).id k)) M := by
  have e1 : (S gc oo).fl k = shrW (G.scan (idn k)) 1 := rfl
  have e2 : (S gc oo).ss k = shrW (G.scan (idn k) + 16) 1 := rfl
  have e4 : (S gc oo).tp k = shrW (G.scan (idn k) + 32) 1 := rfl
  have e5 : (S gc oo).G.top ((S gc oo).id k) = G.top (idn k) := rfl
  have e3 : Y.lo k = if k then 0x63000000 else 0x60000120 := rfl
  rw [e1, e2, e4, e5, e3]
  unfold Y Y0
  with_reducible rfl
theorem Qt_ok {gc : Bool} {oo : Obj} {M M' : Nat → UInt8} (h : ∀ x, Y.O x → M x.toNat = M' x.toNat) (e : Ep) (j : Bool) (va : UInt64) (q : (S gc oo).Q e j M va) : (S gc oo).Q e j M' va := fun e => ⟨(q e).1, (In8.rd (sw_ok.state 0 ⟨by decide, by decide⟩) fun y hy => h y (O_iff.mpr (hy.apart (by decide)))).symm.trans (q e).2.1,
    (In8.rd (sw_ok.last 2 ⟨by decide, by decide⟩) fun y hy => h y (O_iff.mpr (hy.apart (by decide)))).symm.trans (q e).2.2.1,
    fun y hy => (h y (O_iff.mpr fun h => hy (Rng.app (.inl h)))).symm.trans ((q e).2.2.2.1 y hy), (q e).2.2.2.2⟩
theorem chx_of {n : Nat} (h : Chn n) : Rng chx n := by
  rcases h with h | ⟨h1, h2, -⟩
  · exact Rng.app (.inl h)
  · exact Rng.app (.inr ⟨_, List.mem_singleton_self _, h1, by dsimp only; omega⟩)
/-- `n` bytes at `a` where no objects live and the collector does not write. -/
def still (a : UInt64) (n : Nat) : Bool := (List.range n).all fun i => force (a + i.toUInt64).toNat fun y => !rng ob y && !rng chx y
theorem still_ok {gc : Bool} {oo : Obj} {a : UInt64} {n : Nat} (h : still a n = true) : Fix (S gc oo).Hb (S gc oo).Ch a n := fun i hi => by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
  exact ⟨this.1, fun h => this.2 (chx_of h)⟩
theorem st_ok {gc : Bool} {oo : Obj} (k : Bool) : Stl (S gc oo).Hb (S gc oo).Ch G ((S gc oo).md k) 0xCA000000 (Y.fs k) 0x66000000 where
  low := by
    have t : (lowW G).all (fun q => still q.1 q.2) = true := by decide +kernel
    exact fun q hq => still_ok (List.all_eq_true.mp t q hq)
  top x h1 h2 := by
    have t : (List.range 64).all (fun n => still (shrW (G.c + (mulW (UInt64.ofNat (2 * n)) 16 + 18432)) 1) 8) = true := by decide +kernel
    have := List.all_eq_true.mp t (x.toNat / 2) (List.mem_range.mpr (by omega))
    rw [show UInt64.ofNat (2 * (x.toNat / 2)) = x from u64_eq (by rw [UInt64.toNat_ofNat']; omega)] at this
    exact still_ok this
  gs := still_ok (by decide +kernel)
  self := still_ok (by cases k <;> dYk)
  win _ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨still_ok (by cases k <;> dYk), still_ok (by cases k <;> dYk)⟩
  cnt _ k i hi := by
    obtain rfl : i = 0 := by omega
    have a1 := Bind.and_le k 8190
    have a1 : (k &&& 8190).toNat ≤ 8190 := a1
    have e : (shrW ((k &&& 8190) + 0xCA000000) 1).toNat = ((k &&& 8190).toNat + 0xCA000000) / 2 := by
      unfold shrW
      rw [if_pos (by decide), UInt64.toNat_shiftRight, nt_add (a := k &&& 8190) (b := 0xCA000000) (by show _ + 0xCA000000 < _; omega)]
      show (_ + 0xCA000000) >>> 1 = _
      rw [Nat.shiftRight_eq_div_pow]
    have r : Rng [(0x65000000, 0x1000)] (shrW ((k &&& 8190) + 0xCA000000) 1).toNat := ⟨_, List.mem_singleton_self _, by rw [e]; dsimp only; omega, by rw [e]; dsimp only; omega⟩
    rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero]
    exact ⟨r.apart (by decide), fun h => r.apart (by decide) (chx_of h)⟩
theorem words_ok {gc : Bool} {a : UInt64} {n : Nat} {l : List (Nat × Nat)}
    (h : (List.range n).all (fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y && !rng ob y && !rng l y) = true) (i : Nat) (hi : i < n) :
    Y.O (a + i.toUInt64) ∧ (∀ k', ¬ CcW (Y.fs k') (a + i.toUInt64)) ∧ ¬ (S gc oo).V0 (a + i.toUInt64) ∧ ¬ (S gc oo).Hb (a + i.toUInt64) ∧ ¬ Rng l (a + i.toUInt64).toNat := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  exact ⟨O_iff.mpr h1, fun k => ncc h2 h3, h4, h5, h6⟩
theorem chc_ok {gc : Bool} {oo : Obj} (a : UInt64) (ha : a ∈ cfgWords) (i : Nat) (hi : i < 8) : ¬ (S gc oo).Ch (a + i.toUInt64) := by
  have t : cfgWords.all (fun a => still a 8) = true := by decide +kernel
  exact (still_ok (gc := gc) (List.all_eq_true.mp t a ha) i hi).2
theorem gw_ok {gc : Bool} {oo : Obj} (k : Bool) (a : UInt64) (ha : a ∈ guardWords) (i : Nat) (hi : i < 8) : Y.O (Y.fs k + a + i.toUInt64) ∧ (∀ k', ¬ CcW (Y.fs k') (Y.fs k + a + i.toUInt64)) ∧ ¬ (S gc oo).V0 (Y.fs k + a + i.toUInt64) ∧
    ¬ (S gc oo).Hb (Y.fs k + a + i.toUInt64) ∧ ¬ (S gc oo).Ch (Y.fs k + a + i.toUInt64) := by
  have t : guardWords.all (fun a => (List.range 8).all fun i => force (Y.fs k + a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y && !rng ob y && !rng chx y) = true := by
    cases k <;> dYk
  obtain ⟨h1, h2, h3, h4, h5⟩ := words_ok (gc := gc) (List.all_eq_true.mp t a ha) i hi
  exact ⟨h1, h2, h3, h4, fun h => h5 (chx_of h)⟩
theorem rt_ok {gc : Bool} {oo : Obj} (a : UInt64) (ha : a ∈ Rts ++ [268435520, 268435536]) (i : Nat) (hi : i < 8) : Y.O (a + i.toUInt64) ∧ (∀ k, ¬ CcW (Y.fs k) (a + i.toUInt64)) ∧ ¬ (S gc oo).V0 (a + i.toUInt64) ∧ ¬ (S gc oo).Hb (a + i.toUInt64) := by
  have t : (Rts ++ [268435520, 268435536]).all (fun a => (List.range 8).all fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y && !rng ob y && !rng [] y) = true := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4, -⟩ := words_ok (gc := gc) (List.all_eq_true.mp t a ha) i hi
  exact ⟨h1, h2, h3, h4⟩
/-- `Moved` asks of the layout only which bytes are the program's, and the windows. -/
theorem _root_.Mvmproof.Co.Moved.lay {ι : Type} {Y Y' : Lay ι} {H Ch : UInt64 → Prop} {mk : (Nat → UInt8) → Obj} {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat} (h : Moved Y H mk Ch r M a h1) (hO : ∀ y, Y'.O y → Y.O y) (hf : ∀ k, Y'.fs k = Y.fs k) : Moved Y' H mk Ch r M a h1 :=
  { fix := h.fix, ptc := h.ptc, pto := h.pto, slot := h.slot, inj := h.inj, root := h.root, rest := fun y h1 h2 => h.rest y (hO y h1) fun k => hf k ▸ h2 k
    free := h.free, al := h.al, l8 := h.l8, room := h.room, top := h.top, lo := h.lo, hi := h.hi }
/-- Above the outermost frames there is one word, on the coroutine's stack, and it is 0. -/
theorem vt_ {gc : Bool} {M : Nat → UInt8} (z : Mvmproof.read64 M 0x63010000 = 0) (j : Bool) : (Y gc).V j M := fun a ⟨_, h2, h3⟩ => by
  cases j
  · have h2 : 0x60020000 ≤ a.toNat := h2; have h3 : a.toNat + 8 ≤ 0x60020000 := h3; omega
  · have h2 : 0x63010000 ≤ a.toNat := h2; have h3 : a.toNat + 8 ≤ 0x63010008 := h3
    obtain rfl : a = 0x63010000 := UInt64.toNat_inj.mp (by show _ = 0x63010000; omega)
    exact .inl (by rw [z]; decide)

theorem lay_O {ι : Type} {Y Y' : Lay ι} (h1 : Y'.tab = Y.tab) (h2 : Y'.lo = Y.lo) (h3 : Y'.hi = Y.hi) (h4 : Y'.fs = Y.fs) (y : UInt64) : Y'.O y ↔ Y.O y := by
  unfold Lay.O Lay.T Lay.own Lay.stk Lay.win; rw [h1, h2, h3, h4]
theorem Y0_O {gc : Bool} (y : UInt64) : (Y gc).O y ↔ Y0.O y := lay_O (Y := Y0) (Y' := Y gc) (by unfold Y; with_reducible rfl) (by unfold Y; with_reducible rfl) (by unfold Y; with_reducible rfl) (by unfold Y; with_reducible rfl) y
theorem moved_Y {gc : Bool} {mk : (Nat → UInt8) → Obj} {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat} (h : Moved Y0 G.hb mk (fun y => Chn y.toNat) r M a h1) : Moved (Y gc) G.hb mk (fun y => Chn y.toNat) r M a h1 := h.lay (fun y => (Y0_O y).mp) fun _ => rfl
theorem moved_Y0 {gc : Bool} {mk : (Nat → UInt8) → Obj} {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat} (h : Moved (Y gc) G.hb mk (fun y => Chn y.toNat) r M a h1) : Moved Y0 G.hb mk (fun y => Chn y.toNat) r M a h1 := h.lay (fun y => (Y0_O y).mpr) fun _ => rfl
theorem col_ok {gc : Bool} {oo : Obj} {j : Bool} {r : Roots} {M : Nat → UInt8} {b : Bases} {a : Ans} (h : (Y gc).col j (.gc r M b) a) : ∃ h1, Moved (S gc oo).Y (S gc oo).Hb (S gc oo).Mk (S gc oo).Ch r M a h1 ∧ MkC M a h1 := by
  obtain ⟨h1, h, mk⟩ : ∃ h1, Moved Y0 G.hb (mkg gc) (fun y => Chn y.toNat) r M a h1 ∧ MkC M a h1 := h
  exact ⟨h1, moved_Y h, mk⟩
theorem full_ok {gc : Bool} {oo : Obj} {κ : Nat → Ans} {n : Nat} {r : Roots} {M : Nat → UInt8} {h1 : Nat} (h : Moved (S gc oo).Y (S gc oo).Hb (S gc oo).Mk (S gc oo).Ch r M (κ n) h1) (h' : slt ((κ n).reg 12 + 32) ((κ n).reg 14) = false) : (S gc oo).Full κ :=
  ⟨n, r, M, h1, moved_Y0 h, h'⟩
/-- The bitmaps' place. -/
theorem bm_iff {n : Nat} : G.bm.In n ↔ Rng bmr n := by
  unfold Rng bmr
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  exact Iff.rfl
theorem bm_sep : G.bm.Sep where
  ok := ⟨by decide, by decide, by decide, by decide⟩
  low y h q := (bm_iff.mp h).apart (l' := [(0x10000000, 0x1000)]) (by decide) ⟨_, List.mem_singleton_self _, q.1, q.2⟩
  pb := by decide
theorem hbm_ok {y : UInt64} (h : G.hb y) : G.bm.pb ≤ y.toNat ∧ y.toNat < G.bm.pe ∧ ¬ Gcp.Low y.toNat := by
  have h : Rng ob y.toNat := h
  refine ⟨Nat.zero_le _, ?_, fun q => h.apart (l' := [(0x10000000, 0x1000)]) (by decide) ⟨_, List.mem_singleton_self _, q.1, q.2⟩⟩
  show y.toNat < 0xD0000000
  unfold Rng ob at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h
  omega
theorem os_ok : (os.all fun p => rng ob p.1 && p.1 % 16 == 0 && osb p.2 p.1 && !osb (!p.2) p.1 && (Nat.blt p.1 0x41000020 || Nat.ble 0x50000000 p.1)) = true := by decide +kernel
theorem o0_ {k : Bool} {n : Nat} (h : osb k n = true) : Rng ob n ∧ n % 16 = 0 ∧ osb (!k) n = false ∧ (n < 0x41000020 ∨ 0x50000000 ≤ n) := by
  have := List.all_eq_true.mp os_ok _ (osb_in h)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Nat.ble_eq, Nat.blt_eq, rng_iff] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.2, this.2⟩
theorem idn_ok (j : Bool) : IdOk (idn j) := by cases j <;> exact ⟨by decide +kernel, by decide +kernel⟩
theorem idn_inj {j k : Bool} (h : idn j = idn k) : j = k := by cases j <;> cases k <;> first | rfl | exact absurd h (by decide +kernel)
theorem fs_ok (j : Bool) : Y.fs j = sarW (G.dlt (idn j)) 1 := by cases j <;> dYk
theorem hi_ok (k : Bool) : Y.hi k % 8 = 0 := by cases k <;> dY
/-- No byte of the collector's words is one that a switch writes, or an object's. -/
theorem wds_ok : (K0.wds.all fun a => (List.range 8).all fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y && !rng ob y && !rng [] y) = true := by decide +kernel
theorem cwd_keep {gc : Bool} {oo : Obj} {d : Gcp.Dm} {M M' : Nat → UInt8} (h : (S gc oo).Cg d M)
    (hM : ∀ y : UInt64, Y.O y → (∀ k, ¬ CcW (Y.fs k) y) → ¬ (S gc oo).V0 y → ¬ (S gc oo).Hb y → M' y.toNat = M y.toNat) : (S gc oo).Cg d M' :=
  Cwd.keep h (fun y ⟨h1, h2, h3, h4, h5, _⟩ => hM y (O_iff.mpr h1) (fun k => ncc h2 h3) h4 h5) fun a ha i hi => by
    obtain ⟨h1, h2, h3, h4, -⟩ := words_ok (gc := gc) (List.all_eq_true.mp wds_ok a ha) i hi
    exact hM _ h1 h2 h3 h4
theorem cwd_hb {gc : Bool} {oo : Obj} {d : Gcp.Dm} {M : Nat → UInt8} (h : (S gc oo).Cg d M) (y : UInt64) (q : d.In y.toNat) : (S gc oo).Hb y := by
  show Rng ob y.toNat
  rcases Cwd.in_ h q with q | q | q
  · exact ⟨(0x20000000, 0x40000000), by simp [ob], q.1, Nat.lt_of_lt_of_le q.2 (by decide)⟩
  · exact ⟨(0x80000000, 0x40000000), by simp [ob], q.1, Nat.lt_of_lt_of_le q.2 (by decide)⟩
  · exact ⟨(0xC8000000, 0x10000), by simp [ob], q⟩
instance : Oo o0 := ⟨fun _ _ h => h, fun _ _ h => (o0_ h).1⟩
theorem S_ok {gc : Bool} {oo : Obj} [Oo oo] : (S gc oo).Ok where
  bm := ⟨bm_sep, fun _ h => ⟨Rng.app (.inl (Rng.app (.inr (bm_iff.mp h)))), .inl (Rng.app (.inr (bm_iff.mp h)))⟩⟩
  hbm _ h := hbm_ok h
  id j := idn_ok j
  inj {j k} h := idn_inj h
  fs j := fs_ok j
  O0 {y} h := by
    have h : Rng (vs0 ++ vb) y.toNat := h
    exact ⟨O_iff.mpr (h.apart (by dY)), fun k hk => by have hk : CcW (Y.fs k) y := hk; rw [cc_iff] at hk; cases k <;> exact h.apart (by dY) hk⟩
  sw0 := sw_s1.mono fun _ h => ⟨Rng.app (.inl (Rng.app (.inl h))), fun q => h.apart (by decide) (chx_of q)⟩
  sz := sw_s1.mono fun _ h _ q => h.apart (by decide) q.2
  bz {k y} h := by
    have h : Rng bzr y.toNat := h.2
    exact ⟨O_iff.mpr (h.apart (by dY)), fun k hk => by have hk : CcW (Y.fs k) y := hk; rw [cc_iff] at hk; cases k <;> exact h.apart (by dY) hk, h.apart (by dY), fun q => h.apart (by dY) (chx_of q)⟩
  bd {k M M'} hM h e := by
    have r : ∀ a : UInt64, a = fs1 + 268438616 ∨ a = fs1 + 268438624 → readZ M' a 8 = readZ M a 8 := fun a ha => readZ_congr fun i hi => hM _ ⟨e, by
      rcases ha with rfl | rfl
      · exact rng_of (r := (fs1.toNat + 0x10000C58, 16)) (List.mem_singleton_self _) (m := fs1.toNat + 0x10000C58) ⟨by decide⟩ (by decide) (by decide) i hi
      · exact rng_of (r := (fs1.toNat + 0x10000C58, 16)) (List.mem_singleton_self _) (m := fs1.toNat + 0x10000C60) ⟨by decide⟩ (by decide) (by decide) i hi⟩
    unfold BdW; rw [r _ (.inl rfl), r _ (.inr rfl)]; exact h e
  ctl := ctl_ok
  cfg0 := cfg0_ok
  chc := chc_ok
  st := st_ok
  gw := gw_ok
  rt := rt_ok
  cg := cwd_keep
  cgh := cwd_hb
  col := col_ok
  full := full_ok
  hb h := hb_ok h
  clr0 _ h := clr_ob h
  new {y} h := ⟨(0x20000000, 0x40000000), by simp [ob], by have := (hp_iff.mp h).1; dsimp only; omega, by have := (hp_iff.mp h).2; dsimp only; omega⟩
  old h := old_ok h
  ob h := Oo.hb _ _ h
  ne := ne_ok
  par := par_ok
  al k := hi_ok k
  ra _ h := h
  Qup h q e := ⟨(q e).1, (q e).2.1, (q e).2.2.1, (q e).2.2.2.1, Nat.le_trans (q e).2.2.2.2 h⟩
  Q := Qt_ok
  Qob h q j := ⟨⟨(q j).1.1, fun k y z => h k y ((q j).1.2 k y z)⟩, (q j).2⟩

/-- The collector's table while main runs: the coroutine waits, no other entry is used. -/
theorem bd0 {gc : Bool} {oo : Obj} (k : Bool) : (S gc oo).Bd k M0 := fun _ => ⟨by decide +kernel, by decide +kernel⟩
theorem tab0 {gc : Bool} {oo : Obj} : (S gc oo).Tab false M0 := fun x hx => by
  have t : ∀ k, k < 64 → k = 1 ∨ readZ M0 (shrW (G.scan (UInt64.ofNat (2 * k))) 1) 8 = 0 := by decide +kernel
  have w : parOf (shrW (G.scan (idn true)) 1) (shrW (G.scan (idn true) + 16) 1) (shrW (G.scan (idn true) + 32) 1) 0x63000000 (G.top (idn true)) M0 = some 0x63010000 ∧
      readZ M0 (shrW (G.scan 2 + 48) 1) 8 = fs1 ∧ readZ M0 (shrW (G.scan 2 + 64) 1) 8 = 0 := by decide +kernel
  have e : x = UInt64.ofNat (2 * (x.toNat / 2)) := by
    have := hx.1; have := hx.2
    exact u64_eq (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
  rcases t (x.toNat / 2) (by have := hx.2; omega) with q | q
  · rw [q] at e; subst e
    exact .inr ⟨true, nofun, rfl, ⟨0x63010000, w.1⟩, w.2.1, w.2.2⟩
  · exact .inl (by rw [← e] at q; exact q)

/-- VA, inside region 0. -/
def va0 : UInt64 := 0x41000020
/-- VL, a megabyte below the region's end. -/
def vl0 : UInt64 := 0x4FF00000

theorem W_near {gc : Bool} {oo : Obj} {j : Bool} {y : UInt64} (h : (S gc oo).W j y) : Rng (vr ++ cr 0 ++ cr fs1.toNat) y.toNat := by
  rcases h.1 with h | ⟨k, h⟩
  · exact Rng.app (.inl (Rng.app (.inl (V_in h))))
  · have h : CcW (Y.fs k) y := h
    rw [cc_iff] at h
    cases k
    · exact Rng.app (.inl (Rng.app (.inr h)))
    · exact Rng.app (.inr h)


theorem look_nz {x : Nat} : ∀ {l : List (Nat × Nat)}, look l x ≠ 0 → ∃ p ∈ l, p.1 ≤ x ∧ x < p.1 + 8
  | [], h => absurd rfl h
  | (a, v) :: l, h => by
    by_cases e : a ≤ x ∧ x < a + 8
    · exact ⟨_, List.mem_cons_self, e⟩
    · unfold look at h
      rw [if_neg (by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact e)] at h
      obtain ⟨p, hp, h⟩ := look_nz h
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
/-- The marks in the word `p` are those of objects. -/
def ckb (k : Bool) (p : Nat × Nat) : Bool := Nat.ble (p.1 + 8) (G.bm.base k) || Nat.ble (G.bm.base k + 0x1A00008) p.1 ||
  (Nat.ble (G.bm.base k) p.1 && (List.range 64).all fun i => force (16 * ((p.1 - G.bm.base k) * 8 + i)) fun z => !Gcp.bitAt M0 (G.bm.base k) 0 z || osb true z || (!k && osb false z))
theorem bits_ok : (ws.all fun p => ckb false p && ckb true p) = true := by decide +kernel
theorem bits_at : (os.all fun p => Gcp.bitAt M0 (G.bm.base false) 0 p.1 && (!p.2 || Gcp.bitAt M0 (G.bm.base true) 0 p.1)) = true := by decide +kernel
theorem bit_os {k : Bool} {z : Nat} (h0 : z % 16 = 0) (h2 : z < G.bm.pe) (h : Gcp.bitAt M0 (G.bm.base k) G.bm.pb z = true) : osb true z = true ∨ (k = false ∧ osb false z = true) := by
  have h2 : z < 0xD0000000 := h2
  have h : Gcp.bitAt M0 (G.bm.base k) 0 z = true := h
  have g : Gcp.gr 0 z = z / 16 := by unfold Gcp.gr; rw [Nat.sub_zero]
  obtain ⟨p, hp, q1, q2⟩ : ∃ p ∈ ws, p.1 ≤ G.bm.base k + z / 16 / 8 ∧ G.bm.base k + z / 16 / 8 < p.1 + 8 := look_nz fun e => by
    unfold Gcp.bitAt at h
    rw [g, show M0 (G.bm.base k + z / 16 / 8) = look ws (G.bm.base k + z / 16 / 8) from force_eq _ _, e] at h
    simp at h
  have c := List.all_eq_true.mp bits_ok p hp
  rw [Bool.and_eq_true] at c
  have c : ckb k p = true := by cases k; exact c.1; exact c.2
  unfold ckb at c
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at c
  rcases c with (c | c) | ⟨c, d⟩
  · omega
  · omega
  · have := List.all_eq_true.mp d (z / 16 - (p.1 - G.bm.base k) * 8) (List.mem_range.mpr (by omega))
    rw [force_eq, show 16 * ((p.1 - G.bm.base k) * 8 + (z / 16 - (p.1 - G.bm.base k) * 8)) = z by omega, h] at this
    simpa using this
/-- **The marks are those of the objects.** -/
theorem obs0 : Gcp.Obs G.bm (fun x k => osb k x = true) M0 where
  at_ := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  al x k h := ⟨(o0_ h).2.1, Nat.zero_le _, by
    obtain ⟨r, hr, _, h⟩ := (o0_ h).1
    exact Nat.lt_of_lt_of_le h ((by decide : ∀ r ∈ ob, r.1 + r.2 ≤ 0xD0000000) r hr), id⟩
  one x h h' := by have := (o0_ h).2.2.1; rw [show osb (!true) x = true from h'] at this; cases this
  start z a _ c _ := by
    refine ⟨fun h => (bit_os a c h).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.2⟩, fun ⟨k, h⟩ => ?_⟩
    have := List.all_eq_true.mp bits_at _ (osb_in h)
    rw [Bool.and_eq_true] at this; exact this.1
  cons z a _ c _ := by
    refine ⟨fun h => (bit_os a c h).elim id fun h => (nomatch h.1), fun h => ?_⟩
    have := List.all_eq_true.mp bits_at _ (osb_in h)
    simpa using (Bool.and_eq_true _ _ ▸ this).2
/-- Each object is whole, ends before the next begins, and before or after where new ones go; the first word of one that is no cons is a header. -/
theorem os_sz : (os.all fun p => force (Gcp.szs M0 p.1 p.2) fun n => Nat.blt 0 n && Nat.ble 0x20000000 p.1 && Nat.ble (p.1 + n) 0x51000080 && (Nat.ble (p.1 + n) 0x41000020 || Nat.ble 0x50000000 p.1) && os.all fun q => Nat.ble q.1 p.1 || Nat.ble (p.1 + n) q.1) = true := by
  decide +kernel
theorem sz_ {x : Nat} {k : Bool} (h : osb k x = true) : 0 < Gcp.szs M0 x k ∧ 0x20000000 ≤ x ∧ x + Gcp.szs M0 x k ≤ 0x51000080 ∧ (x + Gcp.szs M0 x k ≤ 0x41000020 ∨ 0x50000000 ≤ x) ∧ ∀ y j, osb j y = true → y ≤ x ∨ x + Gcp.szs M0 x k ≤ y := by
  have := List.all_eq_true.mp os_sz _ (osb_in h)
  simp only [force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, h3, h4, fun y j q => h5 _ (osb_in q)⟩
def hdb (h : UInt64) : Bool := !(h &&& 15 == 15) && (Gcp.leafs.contains (h &&& 255) || (!(h &&& 15 == 1) && !(h &&& 15 == 9)))
theorem hdb_ok {h : UInt64} (q : hdb h = true) : Gcp.Hdr h := by
  unfold hdb at q
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.contains_iff_mem] at q
  exact ⟨q.1, fun n => q.2.resolve_left n⟩
theorem os_hd : (os.all fun p => p.2 || hdb (Mvmproof.read64 M0 (UInt64.ofNat p.1))) = true := by decide +kernel
theorem os_cr : (os.all fun p => !(Mvmproof.read64 M0 (UInt64.ofNat p.1) &&& 15 == 15)) = true := by decide +kernel
/-- **The heap is as the collector needs it.** -/
theorem mk0 : Gcp.Mks G.bm d0 M0 0x41000020 0x50000000 := by
  have e : ∀ {x k}, Gcp.Mo G.bm M0 x k → osb k x = true := fun q => (obs0.mo _ _).mpr q
  refine ⟨obs0.self, fun x k q => ?_, fun x k q => (sz_ (e q)).2.2.2.1, fun x k y j q q' n => ?_, fun x q => ?_, fun x q => ?_, fun y q r => ?_, fun _ _ => id, by decide⟩
  · obtain ⟨h1, h2, h3, -⟩ := sz_ (e q)
    exact ⟨h1, .inl ⟨h2, Nat.le_trans h3 (by decide)⟩⟩
  · have h1 := (sz_ (e q)).2.2.2.2 _ _ (e q'); have h2 := (sz_ (e q')).2.2.2.2 _ _ (e q); omega
  · have := List.all_eq_true.mp os_hd _ (osb_in (e q))
    exact hdb_ok (by simpa using this)
  · have := List.all_eq_true.mp os_cr _ (osb_in (e q))
    exact .of (by simpa using this)
  · have r := bm_iff.mp r
    have q : (0x20000000 ≤ y ∧ y < 0x5FFF0000) ∨ (0xC8000000 ≤ y ∧ y < 0xC8010000) := q
    exact r.apart (l' := [(0x20000000, 0x40000000), (0xC8000000, 0x10000)]) (by decide) (q.elim (fun q => ⟨_, .head _, q.1, by dsimp only; omega⟩) fun q => ⟨_, .tail _ (.head _), q⟩)
/-- The collector's words. -/
theorem cwd0 : Cwd K0 d0 M0 where
  st _ _ := rfl
  sp := .inl ⟨rfl, by decide +kernel, by decide +kernel⟩
  hi := rfl
  ar := by decide
  en := by decide +kernel
  sl h := absurd h (by decide)
  fl := by decide +kernel
  cnt := by decide +kernel
  d88 := by decide +kernel
theorem mkd0 : Gcp.Mkd G.bm d0 o0 M0 0x41000020 0x50000000 := ⟨mk0, fun _ _ h => (obs0.mo _ _).mp h⟩

/-- There are no cards. -/
theorem cards {gc : Bool} {a : UInt64} (j : Bool) (κ : Nat → Ans) : CardIn ((Y gc).env j κ).G M0 a := fun h => by
  rw [show Mvmproof.read64 M0 ncardsA = 0 by decide +kernel, UInt64.lt_iff_toNat_lt] at h; exact absurd h (Nat.not_lt_zero _)
/-- `*co-fns*` has its vector. -/
theorem fns_ok {gc : Bool} : ∃ cl L, (∀ j κ, Cell ((Y gc).env j κ) ((S gc).W j) (gp j) (Y.fs j) M0 3487 705815946 cl ∧ Wd ((Y gc).env j κ) ((S gc).W j) (Y.fs j) M0 (cl + 7) 8 0x34000009 ∧
    Vc ((Y gc).env j κ) ((S gc).W j) (S gc).e.ob (Y.fs j) M0 0x34000009 L) ∧ L &&& 255 = 50 ∧ ∀ k, (idn k).toNat < L.toNat / 256 * 2 :=
  ⟨0x30000031, 64 * 256 + 0x32, fun _ _ => ⟨⟨good_ok (a := 0x20000009 + 3487) (by decide +kernel), by decide, by decide, good_ok (by decide +kernel), ob_ (by decide +kernel)⟩, good_ok (by decide +kernel),
    ⟨by decide, good_ok (by decide +kernel), .inl (by decide), ob_ (by decide +kernel)⟩⟩, by decide, fun k => by cases k <;> decide⟩

theorem own0 (k : Bool) : Mvmproof.read64 M0 (Y.fs k + ssSize) = 0 := by revert k; dYk
theorem room_ok {gc : Bool} : (S gc).Room M0 va0 vl0 where
  lo := by show 0x41000000 ≤ va0.toNat; decide
  al := by decide
  l8 := by decide
  nz := by decide
  hi := by show vl0.toNat + 4096 ≤ 0x50000000; decide
  reg := by decide +kernel
  mks _ := mkd0
  cg _ := cwd0
  tabs _ := ⟨fun _ _ j κ => cards j κ, fun k => .inr (own0 k)⟩
  fns := fns_ok

set_option maxHeartbeats 1000000 in
/-- **The invariant holds.** -/
theorem all_ok {gc : Bool} : (S gc).All M0 va0 vl0 := by
  refine ⟨?_, room_ok⟩
  intro k i κ
  have g : ∀ {a n v}, good a n v = true → Wd ((Y gc).env i κ) ((S gc).W k) (Y.fs k) M0 a n v := good_ok
  have car : ∀ {a v}, a ≠ nilWord ∧ a &&& 15 = 1 ∧ good (a - 1) 8 v = true ∧ osb true (a - 1).toNat = true → Car ((Y gc).env i κ) ((S gc).W k) (S gc).e.ob (Y.fs k) M0 a v := fun h => ⟨h.1, h.2.1, g h.2.2.1, ob_ h.2.2.2⟩
  have cdr : ∀ {a v}, a ≠ nilWord ∧ a &&& 15 = 1 ∧ good (a + 7) 8 v = true ∧ osb true (a - 1).toNat = true → Cdr ((Y gc).env i κ) ((S gc).W k) (S gc).e.ob (Y.fs k) M0 a v := fun h => ⟨h.1, h.2.1, g h.2.2.1, ob_ h.2.2.2⟩
  have cO : ∀ {j : Bool} {y : UInt64}, CcW (Y.fs j) y → Y.O y := fun {j y} h => by
    rw [cc_iff] at h; rw [O_iff]
    cases j <;> exact h.apart (by dY)
  show GA ((Y gc).env i κ) gc ((S gc).W k) G (gp k) ⟨Y.fs k, 0x66000000⟩ M0 va0
  have cell : ∀ {o k' c}, good ((gp k).cv + o) 8 c = true ∧ c ≠ nilWord ∧ c &&& 15 = 1 ∧ good (c - 1) 8 k' = true ∧ osb true (c - 1).toNat = true → Cell ((Y gc).env i κ) ((S gc).W k) (gp k) (Y.fs k) M0 o k' c :=
    fun h => ⟨g h.1, h.2.1, h.2.2.1, g h.2.2.2.1, ob_ h.2.2.2.2⟩
  have hc : (gp k).cv = 0x20000009 ∧ (gp k).c1 = 0x30000001 ∧ (gp k).c2 = 0x30000011 := ⟨rfl, rfl, rfl⟩
  have arm : ∃ v, v ≠ 0 ∧ Wd ((Y gc).env i κ) ((S gc).W k) (Y.fs k) M0 268438968 4 v := ⟨1, by decide, g (by decide +kernel)⟩
  have tab : Tab ((Y gc).env i κ) ((S gc).W k) (S gc).e.ob (Y.fs k) M0 0x30000011 :=
    ⟨⟨0x50100001, 0x50100011, 0x50100021, 0x50100031, 0x50100041, 0x50100051, 0x50100061, 0x50100071, 0x50100089, 0x100032, 0x51000001, g (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel),
      cdr (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel), car (by decide +kernel), car (by decide +kernel), by decide, by decide, by decide, g (by decide +kernel),
      by decide, by decide, g (by decide +kernel),
      .next (e := 0x51000021) (k := 154) (d := 0x51000011) (car (by decide +kernel)) (car (by decide +kernel)) (by decide) (cdr (by decide +kernel)) (.hit (car (by decide +kernel))), by decide, ob_ (by decide +kernel)⟩, g (by decide +kernel)⟩
  have me : GMain ((Y gc).env i κ) ((S gc).W k) (gp k) (Y.fs k) M0 ∨ GCo ((Y gc).env i κ) ((S gc).W k) (gp k) (Y.fs k) M0 := by
    cases k
    · exact .inl ⟨g (by dYk), .inl ⟨rfl, g (by dYk)⟩⟩
    · exact .inr ⟨rfl, by dY, by dY, g (by dYk), ⟨0xC9000000, by dY, g (by dYk)⟩, g (by dYk), by dY, g (by dYk), g (by dYk)⟩
  have gs0 : Wd ((Y gc).env i κ) ((S gc).W k) (Y.fs k) M0 (0x66000000 + 16) 8 0 := g (by decide +kernel)
  refine ⟨⟨arm, g (v := 0x20000009) (by decide +kernel), (by rw [hc.1]; decide), ⟨0x400032, g (a := 0x20000009 - 9) (by decide +kernel), by decide, by decide, by decide, ob_ (by rw [hc.1]; decide +kernel)⟩,
    cell (o := 3471) (k' := kc) (c := 0x30000001) ⟨show good (0x20000009 + 3471) 8 0x30000001 = true by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel⟩, g (a := 0x30000001 + 7) (by decide +kernel),
    cell (o := 3495) (k' := kv) (c := 0x30000011) ⟨show good (0x20000009 + 3495) 8 0x30000011 = true by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel⟩,
    fun i hi => S_ok.VW (S_ok.v2 i hi), me, fun y hy => ⟨Lay.env_O.mpr ?_, hy.2, fun _ c hc => ?_⟩, fun _ M' hM v => ?_, ctl_ok, g (by decide +kernel), tab, ⟨g (by decide +kernel), by decide, by decide⟩,
    fun x h1 h2 => ?_, ⟨g (by decide +kernel), by decide⟩⟩,
    ⟨⟨1, by decide, g (by decide +kernel)⟩, gs0⟩, ⟨g (by decide +kernel), 0x20000000, 0x3FFF0000, g (by decide +kernel), g (by decide +kernel), by decide⟩, S_ok.sw.mono fun y h => S_ok.VW h, fun y h => Lay.env_O.mpr (cO h)⟩
  · rcases hy.1 with h | ⟨j, h⟩
    · exact (S_ok (gc := gc).O h).1
    · exact cO h
  · have h := W_near hy
    refine Nat.le_of_not_lt fun hl => ?_
    have hc' : c.toNat + 8 ≤ 2 ^ 64 ∧ apart (vr ++ cr 0 ++ cr fs1.toNat) [(c.toNat, 8)] = true := by
      simp only [cfgWords, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩
    have := (sub_in (x := y) (b := c) (lo := 0) (hi := 8) hc'.1).mp ⟨Nat.zero_le _, hl⟩
    exact h.apart hc'.2 ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
  · have k0 : ∀ {a v}, good a 8 v = true → Mvmproof.read64 M' a = v := fun h => by rw [← readZ_8]; exact ((g h).keepO hM).eq
    refine ⟨fun h => ?_, .inr ⟨fun a ha i hi => Lay.env_O.mpr (O_iff.mpr ?_), ?_⟩⟩
    · have n0 : Mvmproof.read64 M' ncardsA = 0 := k0 (by decide +kernel)
      rw [n0, UInt64.lt_iff_toNat_lt] at h; exact absurd h (Nat.not_lt_zero _)
    · have : guardWords.all (fun a => (List.range 8).all (fun i => !rng tr (Y.fs k + a + i.toUInt64).toNat)) = true := by cases k <;> dYk
      have := List.all_eq_true.mp (List.all_eq_true.mp this a ha) i (List.mem_range.mpr hi)
      rw [← rng_iff]; simpa using this
    · have z : Mvmproof.read64 M' (Y.fs k + ssSize) = 0 := k0 (by cases k <;> dYk)
      have io : ∀ x, inOwn M' (Y.fs k) x = false := fun x => by
        unfold inOwn; rw [z]
        have : ∀ q : UInt64, decide (q < 0) = false := fun q => decide_eq_false fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.not_lt_zero _)
        rw [this, this]; rfl
      unfold guardLets; rw [io]; simp
  · have t : (List.range 64).all (fun n => good (shrW (G.c + (mulW (UInt64.ofNat (2 * n)) 16 + 18432)) 1) 8 (G.top (UInt64.ofNat (2 * n)))) = true := by decide +kernel
    have := List.all_eq_true.mp t (x.toNat / 2) (List.mem_range.mpr (by omega))
    rw [show UInt64.ofNat (2 * (x.toNat / 2)) = x from u64_eq (by rw [UInt64.toNat_ofNat']; omega)] at this
    refine ⟨g this, ?_⟩
    show (if x = 2 then UInt64.ofNat T1 else if x = 0 then UInt64.ofNat T0 else 0).toNat < 2 ^ 48
    split
    · decide
    · split <;> decide
end Mvmproof.Co.Ex
