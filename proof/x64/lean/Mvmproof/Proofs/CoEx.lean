import Mvmproof.Proofs.CoMid

/-!
# A memory that meets what is asked

The theorems about coroutines ask a lot of memory and of the layout.  Here is one that has it all: the main computation and one
coroutine made and not yet entered, its binding stack empty, the control page laid out as `net/hosted-coroutines.lisp` has it.  So what they ask is not
contradictory.
-/
namespace Mvmproof.Co.Ex
variable [Gca]
open Mvmproof Mvmproof.Co

/-- The control page, the thread page, the windows' base, the coroutine's stack top. -/
def CA : Nat := 0x31000000
def PG : Nat := 0x32000000
def T1 : Nat := 0x50010000
def fs1 : UInt64 := 0xFFFF0008000
/-- In one of the ranges (start, length). -/
def Rng (l : List (Nat × Nat)) (n : Nat) : Prop := ∃ r ∈ l, r.1 ≤ n ∧ n < r.1 + r.2
def rng (l : List (Nat × Nat)) (n : Nat) : Bool := l.any fun r => Nat.ble r.1 n && Nat.blt n (r.1 + r.2)
/-- Where objects may live. -/
def ob : List (Nat × Nat) := [(0x20000000, 0x20010), (0x30000000, 0x1000), (0x34000000, 0x10000), (0x35000000, 0x10000), (0x36000000, 0x10000), (0x41000000, 0xF000000), (0x50100000, 0x10000), (0x51000000, 0x1000)]
def G : Gc where
  c := UInt64.ofNat (2 * CA)
  pg := UInt64.ofNat (2 * PG)
  win := 0x100000000000
  top x := if x = 2 then UInt64.ofNat T1 else 0
  hb y := Rng ob y.toNat
  bm := { pb := 0, pe := 0x51001000, b := 0x1000000, c := 0x2000000 }
/-- The bytes of the two bitmaps. -/
def bmr : List (Nat × Nat) := [(0x1000000, 0xA20028), (0x2000000, 0xA20028)]

def idn (j : Bool) : UInt64 := if j then 2 else 0
def Y0 : Lay Bool where
  lo j := if j then 0x50000000 else 0x60000000
  hi j := if j then 0x50010008 else 0x60020000
  fs j := if j then fs1 else 0
  tab x := 0x400000 ≤ x.toNat ∧ x.toNat < 0xA23000
  par j M := parOf (shrW (G.scan (idn j)) 1) (shrW (G.scan (idn j) + 16) 1) (if j then 0x50000000 else 0x60000000) M
  ra w := w &&& 7 ≠ 1 ∨ w = nilWord

/-- What the collector may write where no objects live: the words that point to objects, those of region 0, the bitmaps, and the values in the coroutine's binding stack. -/
def chl : List (Nat × Nat) := [(0x10000080, 8), (0x10000FA0, 8), (0x10000FB0, 8), (0x10000040, 8), (0x10000050, 8)] ++ bmr
def Chn (n : Nat) : Prop := Rng chl n ∨ (0x32800000 ≤ n ∧ n < 0x32801900 ∧ 8 ≤ (n - 0x32800000) % 16)
/-- Those and more. -/
def chx : List (Nat × Nat) := chl ++ [(0x32800000, 6400)]

/-- The marks are right after a collection if they were at it. -/
def MkC (M : Nat → UInt8) (a : Ans) (h1 : Nat) : Prop := (∃ n m, Gcp.Mks G.bm M n m) → Gcp.Mks G.bm (a.oput M) (a.reg 12).toNat h1

/-- The layout: of a collection it is said that it is one. -/
def Y : Lay Bool := { Y0 with col := fun _ ev a => match ev with
  | .gc r M _ => ∃ h1, Moved Y0 G.hb (fun y => Chn y.toNat) r M a h1 ∧ MkC M a h1
  | _ => True }

/-- `f n`, `n` worked out first: the kernel does not do it again at each use. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α := match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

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

/-- The words a switch writes: those that are no object's, and the value in flight.  With them the bitmaps, which anyone may write. -/
def vs1 : List (Nat × Nat) := [(CA + 8, 8), (CA + 0x100, 64 * 64), (CA + 0x1400, 64 * 48), (CA + 0x2800, 64 * 8), (CA + 0x2A00, 64 * 8), (PG + 78200, 8), (PG + 78136, 8), (0x10000058, 8), (0x10000FC0, 8)]
def vs0 : List (Nat × Nat) := vs1 ++ bmr
def vs : List (Nat × Nat) := vs0 ++ [(0x30000018, 8)]
/-- What a binding on the coroutine writes: its window's two words, its binding stack with the cache, the counters of the keys. -/
def vb : List (Nat × Nat) := [(fs1.toNat + 0x10000C50, 16), (0x32800000, 7424),
   (0x3300005e, 1), (0x3300005f, 1), (0x330000f1, 1), (0x33000152, 1), (0x33000161, 1), (0x33000187, 1), (0x3300018d, 1), (0x33000199, 1),
   (0x330001af, 1), (0x330001e5, 1), (0x33000277, 1), (0x330002b9, 1), (0x330002c5, 1), (0x33000329, 1), (0x33000351, 1), (0x330003bd, 1),
   (0x3300046f, 1), (0x33000489, 1), (0x33000493, 1), (0x330004a5, 1), (0x3300055e, 1), (0x330005d5, 1), (0x33000637, 1), (0x330006c0, 1),
   (0x33000718, 1), (0x3300075b, 1), (0x33000774, 1), (0x33000798, 1), (0x3300079f, 1), (0x330007b2, 1), (0x330007d4, 1), (0x330007de, 1),
   (0x330007f3, 1), (0x330007f5, 1), (0x33000828, 1), (0x33000899, 1), (0x330008a0, 1), (0x330008ab, 1), (0x330008d3, 1), (0x330008fd, 1),
   (0x33000908, 1), (0x33000914, 1), (0x330009a5, 1), (0x330009d6, 1), (0x330009f6, 1), (0x33000a7f, 1), (0x33000a8d, 1), (0x33000b32, 1),
   (0x33000b76, 1), (0x33000bf7, 1), (0x33000c1a, 1), (0x33000c75, 1), (0x33000d18, 1), (0x33000d1b, 1), (0x33000d1e, 1), (0x33000d20, 1),
   (0x33000d54, 1), (0x33000dc7, 1), (0x33000dcf, 1), (0x33000dd4, 1), (0x33000dd7, 1), (0x33000e64, 1), (0x33000e7c, 1), (0x33000eaa, 1),
   (0x33000f34, 1), (0x33000f75, 1), (0x33000f7e, 1)]
/-- The elements of `*co-fns*`, main's and the coroutine's. -/
def ve : List (Nat × Nat) := [(0x34000010, 16)]
/-- New objects. -/
def vh : List (Nat × Nat) := [(0x41000000, 0xF000000)]
/-- What nobody can count on. -/
def vr : List (Nat × Nat) := vs ++ (vb ++ (ve ++ vh))
/-- The calling convention's words in the window at `b`; the handler frames there. -/
def cr (b : Nat) : List (Nat × Nat) := [(b + 0x10000150, 4), (b + 0x10000090, 8)]
def hr (b : Nat) : List (Nat × Nat) := [(b + 0x10000180, 32), (b + 0x10000400, 8), (b + 0x10000C10, 32), (b + 0x10001000, 0x4000)]
def tb : List (Nat × Nat) := [(0x400000, 0x623000)]
def tr : List (Nat × Nat) := tb ++ ([(0x50000000, 0x10008), (0x60000000, 0x20000)] ++ hr 0 ++ hr fs1.toNat)

theorem sub_in {x b : UInt64} {lo hi : Nat} (h : b.toNat + hi ≤ 2 ^ 64) : (lo ≤ (x - b).toNat ∧ (x - b).toNat < hi) ↔ (b.toNat + lo ≤ x.toNat ∧ x.toNat < b.toNat + hi) := by
  have h1 := toNat_lt64 x; have h2 := toNat_lt64 b
  rw [UInt64.toNat_sub]; omega

theorem cc_iff {j : Bool} {y : UInt64} : CcW (Y.fs j) y ↔ Rng (cr (Y.fs j).toNat) y.toNat := by
  unfold CcW Rng cr
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  cases j
  · have a := sub_in (x := y) (b := Y.fs false + nargsA) (lo := 0) (hi := 4) (by decide)
    have b := sub_in (x := y) (b := Y.fs false + mvA) (lo := 0) (hi := 8) (by decide)
    simp only [show (Y.fs false + nargsA).toNat = 0x10000150 from rfl, show (Y.fs false + mvA).toNat = 0x10000090 from rfl, show (Y.fs false).toNat = 0 from rfl] at a b ⊢
    omega
  · have a := sub_in (x := y) (b := Y.fs true + nargsA) (lo := 0) (hi := 4) (by decide)
    have b := sub_in (x := y) (b := Y.fs true + mvA) (lo := 0) (hi := 8) (by decide)
    simp only [show (Y.fs true + nargsA).toNat = 0xFFFF0008000 + 0x10000150 from rfl, show (Y.fs true + mvA).toNat = 0xFFFF0008000 + 0x10000090 from rfl, show (Y.fs true).toNat = 0xFFFF0008000 from rfl] at a b ⊢
    omega

theorem win_iff {j : Bool} {y : UInt64} : Y.win j y ↔ Rng (hr (Y.fs j).toNat) y.toNat := by
  unfold Lay.win hByte Rng hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  have h : (Y.fs j).toNat + 0x10005000 ≤ 2 ^ 64 := by cases j <;> decide
  have a := sub_in (x := y) (b := Y.fs j) (lo := 0x10000180) (hi := 0x100001A0) (by omega)
  have b := sub_in (x := y) (b := Y.fs j) (lo := 0x10000400) (hi := 0x10000408) (by omega)
  have c := sub_in (x := y) (b := Y.fs j) (lo := 0x10000C10) (hi := 0x10000C30) (by omega)
  have d := sub_in (x := y) (b := Y.fs j) (lo := 0x10001000) (hi := 0x10005000) (by omega)
  omega

theorem O_iff {y : UInt64} : Y.O y ↔ ¬ Rng tr y.toNat := by
  unfold Lay.O Lay.T Lay.own
  refine not_congr ?_
  rw [Bool.exists_bool, win_iff, win_iff]
  unfold Lay.stk tr Rng
  simp only [List.mem_append, or_and_right, exists_or, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, Y, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro (h | (h | h) | (h | h))
    · exact .inl ⟨_, List.mem_singleton_self _, h⟩
    · exact .inr (.inl (.inl (.inr h)))
    · exact .inr (.inl (.inr h))
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inr h)
  · rintro (h | ((h | h) | h) | h)
    · obtain ⟨r, hr, h⟩ := h
      rw [List.mem_singleton.mp hr] at h; exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr (.inr h))

/-- The words of the globals; the vector of `*co-fns*`; the new objects. -/
def e0 : Ep := { cv := 0x20000009, c1 := 0x30000001, c2 := 0x30000011, vf := 0x34000009, h0 := 0x41000000, h1 := 0x50000000 }
/-- What the two know of the globals: main has no binding stack, the coroutine its own. -/
def gp (j : Bool) : Gp := { md := if j then 2 else 0, cv := 0x20000009, c1 := 0x30000001, c2 := 0x30000011, wf := 0x66000000 }

/-- Where `*co-value*`'s bucket is. -/
def bk : UInt64 := 0x50100089 + shlW (kvMix &&& (shlW (shrW 0x100032 8) 1 - 2)) 2 + 7

/-- The address of the user's function, and its closure's environment. -/
def codeW : UInt64 := 0x9103
def envW : UInt64 := 86
/-- The words of memory that are not 0: address, value. -/
def ws : List (Nat × Nat) :=
  [(0x10000DB8, 1), (0x10000FF8, 1), (0x10000FA0, 0x20000009), (0x20000000, 0x4000 * 256 + 0x32), (0x20000009 + 3303, 0x30000001), (0x20000009 + 3319, 0x30000011),
   (0x30000000, 354152202), (0x30000008, 2 * CA), (0x30000010, 512458890), (0x30000018, 0xDEAD0001),
   -- the collector's bitmaps, for addresses from 0
   (0x10000E18, 0x1000000), (0x10000F98, 0x1000000),
   (0x10000DA8, PG), (0x10000040, 0x40000000), (0x10000050, 0x10000000),
   -- the control page: started, the windows, main's state and the coroutine's, its stack top; its save area
   (CA, 1), (CA + 0x20, 0x100000000000), (CA + 0x2800, 2), (CA + 0x2808, 1), (CA + 0x2408, T1), (CA + 0x140, T1), (CA + 0x168, 0x7000), (CA + 0x1430, 1), (CA + 0x1438, T1),
   -- the coroutine's window
   (fs1.toNat + 0x10000C30, fs1.toNat), (fs1.toNat + 0x10000C60, 0x65000000), (fs1.toNat + 0x10000C70, 0x66000000),
   -- the globals table
   (0x10000080, 0x50100001), (0x50100008, 0x50100011), (0x50100018, 0x50100021), (0x50100028, 0x50100031), (0x50100038, 0x50100041), (0x50100048, 0x50100051), (0x50100058, 0x50100061),
   (0x50100060, 0x50100071), (0x50100070, 0x50100089), (0x50100080, 4096 * 256 + 0x32), (bk.toNat, 0x51000001),
   -- the bucket: another symbol's cell, then `*co-value*`'s
   (0x51000000, 0x51000021), (0x51000008, 0x51000011), (0x51000010, 0x30000011), (0x51000018, 0xDEAD0001), (0x51000020, 154), (0x51000028, 0),
   -- the coroutine's binding stack: next, depth, capacity
   (fs1.toNat + 0x10000C50, 0x65000000), (fs1.toNat + 0x10000C58, 0), (0x327FFFF8, 800),
   -- `*handler-clusters*` and `*co-fns*`: cells, cache, buckets; the vector
   (0x30000020, 496030038), (0x30000028, 0xDEAD0001), (0x30000030, 705815946), (0x30000038, 0x34000009), (0x20000009 + 2879, 0x30000021), (0x20000009 + 3311, 0x30000031),
   (0x501070e8, 0x51000031), (0x50107a88, 0x51000041), (0x51000030, 0x30000021), (0x51000038, 0xDEAD0001), (0x51000040, 0x30000031), (0x51000048, 0xDEAD0001), (0x34000000, 64 * 256 + 0x32),
   -- the coroutine's element: a symbol, its hash in the first slot
   (0x34000018, 0x34001009), (0x34001000, 5 * 256 + 80), (0x34001010, 0xEE),
   -- `*native-sym-cache*`: cell, cache, vector, the symbol's place, the cons there of the symbol and its function
   (0x30000050, 661372074), (0x30000058, 0x35000009), (0x20000009 + 911, 0x30000051), (0x35000000, 256 * 256 + 0x32), (0x350003C8, 0x51000061), (0x51000060, 0x34001009), (0x51000068, 0x41000009),
   -- the function, a closure among the new objects: its code (the word `codeW`) and its environment
   (0x41000000, 2 * 256 + 82), (0x41000010, codeW.toNat), (0x41000018, envW.toNat),
   -- the constants, the marks of a generic function and of the interpreter's closures among them; a generic function with the symbol for its name; an interpreter's closure
   (0x10000FB0, 0x36000009), (0x36000000, 512 * 256 + 0x32), (0x360000B8, 0x71000001), (0x36000CF8, 0x71000011), (0x34002000, 4 * 256 + 0x32), (0x34002010, 0x71000001), (0x34002018, 0x34001009), (0x51000070, 0x71000011),
   -- `*per-computation-specials*`: cell, cache, bucket
   (0x30000040, 830243598), (0x30000048, 0xDEAD0001), (0x20000009 + 2735, 0x30000041), (0x50103c50, 0x51000051), (0x51000050, 0x30000041), (0x51000058, 0xDEAD0001),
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
   (0x50104c80, 0xDEAD0001), (0x50104300, 0xDEAD0001), (0x50100d30, 0xDEAD0001), (0x501049f0, 0xDEAD0001), (0x50106a68, 0xDEAD0001), (0x50102890, 0xDEAD0001)]

def look : List (Nat × Nat) → Nat → UInt8
  | [], _ => 0
  | (a, v) :: l, x => if Nat.ble a x && Nat.blt x (a + 8) then UInt8.ofNat (v / 256 ^ (x - a)) else look l x
def M0 (x : Nat) : UInt8 := force x (look ws)

/-- The two together.  The coroutine, when entered, counts on main being there to go back to, and having been the one that entered it;
and on the memory the switches leave alone, the objects below `0x41000020` among it. -/
def S (gc : Bool) : Sys Bool where
  Y := Y
  gc := gc
  G := G
  gs := 0x21000000
  id := idn
  md j := if j then 2 else 0
  wf _ := 0x66000000
  V0 y := Rng (vs0 ++ vb) y.toNat
  Q e j M va := j = true → e = e0 ∧ readZ M (G.state 0) 8 = 2 ∧ readZ M (G.last 2) 8 = 0 ∧ (∀ y : UInt64, ¬ Rng (tr ++ (cr 0 ++ (cr fs1.toNat ++ vs))) y.toNat → M y.toNat = M0 y.toNat) ∧ 0x41000020 ≤ va.toNat
  Ch y := Chn y.toNat
  Full κ := ∃ n r M h1, Moved Y0 G.hb (fun y => Chn y.toNat) r M (κ n) h1 ∧ slt ((κ n).reg 12 + 32) ((κ n).reg 14) = false
  e := e0
theorem gp_eq {gc : Bool} (j : Bool) : (S gc).gp j = gp j := rfl
theorem c2n {gc : Bool} : ((S gc).c2 + 7).toNat = 0x30000018 := by show ((0x30000011 : UInt64) + 7).toNat = _; decide +kernel
theorem eln {gc : Bool} (k : Bool) : ((S gc).el k).toNat = if k then 0x34000018 else 0x34000010 := by
  cases k
  · show ((0x34000009 : UInt64) + shlW 0 2 + 7).toNat = 0x34000010; decide +kernel
  · show ((0x34000009 : UInt64) + shlW 2 2 + 7).toNat = 0x34000018; decide +kernel
theorem hp_iff {gc : Bool} {y : UInt64} : (S gc).Hp y ↔ 0x41000000 ≤ y.toNat ∧ y.toNat < 0x50000000 := Iff.rfl
theorem V_in {gc : Bool} {y : UInt64} (h : (S gc).V y) : Rng vr y.toNat := by
  unfold vr vs
  rcases h with h | ⟨i, hi, h⟩ | h
  · obtain ⟨r, hr, h⟩ := h
    refine ⟨r, ?_, h⟩
    rcases List.mem_append.mp hr with hr | hr <;> simp only [List.mem_append, hr, true_or, or_true]
  · have ei : i.toUInt64.toNat = i := toU hi
    rcases h with rfl | ⟨k, rfl⟩
    · have e : ((S gc).c2 + 7 + i.toUInt64).toNat = 0x30000018 + i := by rw [nt_add (by rw [c2n, ei]; omega), ei, c2n]
      exact ⟨(0x30000018, 8), by simp, by rw [e]; dsimp only; omega, by rw [e]; dsimp only; omega⟩
    · have e : ((S gc).el k + i.toUInt64).toNat = (if k then 0x34000018 else 0x34000010) + i := by
        rw [nt_add (by rw [eln, ei]; split <;> omega), ei, eln]
      refine ⟨(0x34000010, 16), by simp [ve], ?_, ?_⟩ <;> rw [e] <;> dsimp only <;> split <;> omega
  · exact ⟨(0x41000000, 0xF000000), by simp [vh], (hp_iff.mp h).1, by have := (hp_iff.mp h).2; dsimp only; omega⟩

/-- `n` bytes at `a`: the program's, nobody's calling convention's, not a switch's. -/
def good (a : UInt64) (n : Nat) (v : UInt64) : Bool :=
  (List.range n).all (fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng vr y) && readZ M0 a n == v

theorem ncc {j : Bool} {y : UInt64} (h0 : ¬ Rng (cr 0) y.toNat) (h1 : ¬ Rng (cr fs1.toNat) y.toNat) : ¬ CcW (Y.fs j) y := by
  rw [cc_iff]; cases j <;> assumption

theorem good_ok {gc : Bool} {i j : Bool} {κ : Nat → Ans} {a : UInt64} {n : Nat} {v : UInt64} (h : good a n v = true) : Wd (Y.env i κ) ((S gc).W j) (Y.fs j) M0 a n v := by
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
  have a : G.rtop.toNat = 0x32013178 := by decide
  have b : G.rwin.toNat = 0x32013138 := by decide
  have c' : mtop.toNat = 0x10000058 := by decide
  have d : schedLock.toNat = 0x10000FC0 := by decide
  have f : G.c.toNat / 2 = 0x31000000 := c_half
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
theorem clr_ok : Clr G 0x30000011 := clr_ob (rng_of (r := (0x30000000, 0x1000)) (by simp [ob]) (m := 0x30000018) ⟨by decide +kernel +revert⟩ (by decide) (by decide))

theorem hb_ok {gc : Bool} {y : UInt64} (h : (S gc).Hb y) : Y.O y ∧ (∀ k, ¬ CcW (Y.fs k) y) ∧ ¬ (S gc).V0 y ∧ (∀ c ∈ cfgWords, 8 ≤ (y - c).toNat) ∧ y ≠ 0xDEAD0000 ∧ y ≠ 0xDEAD1000 := by
  have h : Rng ob y.toNat := h
  have ly := toNat_lt64 y
  refine ⟨O_iff.mpr (h.apart (by decide)), fun k hk => by have hk : CcW (Y.fs k) y := hk; rw [cc_iff] at hk; cases k <;> exact h.apart (by decide) hk, h.apart (by decide), fun c hc => ?_, ?_, ?_⟩
  · refine Nat.le_of_not_lt fun hl => ?_
    have hc' : c.toNat + 8 ≤ 2 ^ 64 ∧ apart ob [(c.toNat, 8)] = true := by
      simp only [cfgWords, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩
    have := (sub_in (x := y) (b := c) (lo := 0) (hi := 8) hc'.1).mp ⟨Nat.zero_le _, hl⟩
    exact h.apart hc'.2 ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩
  all_goals
    rintro rfl
    exact h.apart (l' := [(0xDEAD0000, 0x1001)]) (by decide) ⟨_, List.mem_singleton_self _, by decide, by decide⟩
theorem old_ok {gc : Bool} {y : UInt64} (h : (S gc).Vo y) : (S gc).Hb y ∧ ¬ (S gc).Hp y := by
  obtain ⟨i, hi, h⟩ := h
  have ei : i.toUInt64.toNat = i := toU hi
  have k : ∀ {a : UInt64} {m : Nat} {r : Nat × Nat}, a.toNat = m → r ∈ ob → r.1 ≤ m ∧ m + 8 ≤ r.1 + r.2 ∧ m + 8 ≤ 0x41000000 → Rng ob (a + i.toUInt64).toNat ∧ ¬ (S gc).Hp (a + i.toUInt64) := fun {a m r} ha hr h => by
    have e : (a + i.toUInt64).toNat = m + i := by rw [nt_add (by omega), ei, ha]
    refine ⟨⟨r, hr, by omega, by omega⟩, fun q => ?_⟩
    have q1 : 0x41000000 ≤ (a + i.toUInt64).toNat := q.1
    omega
  rcases h with rfl | ⟨j, rfl⟩
  · exact k (m := 0x30000018) (r := (0x30000000, 0x1000)) c2n (by simp [ob]) (by decide)
  · cases j
    · exact k (m := 0x34000010) (r := (0x34000000, 0x10000)) (eln false) (by simp [ob]) (by decide)
    · exact k (m := 0x34000018) (r := (0x34000000, 0x10000)) (eln true) (by simp [ob]) (by decide)
theorem ne_ok {gc : Bool} (k : Bool) (i : Nat) (hi : i < 8) (i' : Nat) (hi' : i' < 8) : (S gc).c2 + 7 + i.toUInt64 ≠ (S gc).el k + i'.toUInt64 := by
  intro h
  have e := congrArg UInt64.toNat h
  rw [nt_add (a := (S gc).c2 + 7) (b := i.toUInt64) (by rw [c2n, toU hi]; omega), nt_add (a := (S gc).el k) (b := i'.toUInt64) (by rw [eln, toU hi']; split <;> omega), toU hi, toU hi', eln, c2n] at e
  split at e <;> omega
theorem cfg0_ok {gc : Bool} (a : UInt64) (ha : a ∈ cfgWords) (i : Nat) (hi : i < 8) : Y.O (a + i.toUInt64) ∧ (∀ k, ¬ CcW (Y.fs k) (a + i.toUInt64)) ∧ ¬ (S gc).V0 (a + i.toUInt64) := by
  have t : cfgWords.all (fun a => (List.range 8).all fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y) = true := by decide +kernel
  have := List.all_eq_true.mp (List.all_eq_true.mp t a ha) i (List.mem_range.mpr hi)
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact ⟨O_iff.mpr h1, fun k => ncc h2 h3, h4⟩

theorem par_ok {gc : Bool} (k : Bool) (M : Nat → UInt8) : Y.par k M = parOf ((S gc).fl k) ((S gc).ss k) (Y.lo k) M := by
  have e1 : (S gc).fl k = shrW (G.scan (idn k)) 1 := rfl
  have e2 : (S gc).ss k = shrW (G.scan (idn k) + 16) 1 := rfl
  have e3 : Y.lo k = if k then 0x50000000 else 0x60000000 := rfl
  rw [e1, e2, e3]
  unfold Y Y0
  with_reducible rfl
theorem Qt_ok {gc : Bool} {M M' : Nat → UInt8} (h : ∀ x, Y.O x → M x.toNat = M' x.toNat) (e : Ep) (j : Bool) (va : UInt64) (q : (S gc).Q e j M va) : (S gc).Q e j M' va := fun e => ⟨(q e).1, (In8.rd (sw_ok.state 0 ⟨by decide, by decide⟩) fun y hy => h y (O_iff.mpr (hy.apart (by decide)))).symm.trans (q e).2.1,
    (In8.rd (sw_ok.last 2 ⟨by decide, by decide⟩) fun y hy => h y (O_iff.mpr (hy.apart (by decide)))).symm.trans (q e).2.2.1,
    fun y hy => (h y (O_iff.mpr fun h => hy (Rng.app (.inl h)))).symm.trans ((q e).2.2.2.1 y hy), (q e).2.2.2.2⟩
theorem chx_of {n : Nat} (h : Chn n) : Rng chx n := by
  rcases h with h | ⟨h1, h2, -⟩
  · exact Rng.app (.inl h)
  · exact Rng.app (.inr ⟨_, List.mem_singleton_self _, h1, by dsimp only; omega⟩)
/-- `n` bytes at `a` where no objects live and the collector does not write. -/
def still (a : UInt64) (n : Nat) : Bool := (List.range n).all fun i => force (a + i.toUInt64).toNat fun y => !rng ob y && !rng chx y
theorem still_ok {gc : Bool} {a : UInt64} {n : Nat} (h : still a n = true) : Fix (S gc).Hb (S gc).Ch a n := fun i hi => by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
  exact ⟨this.1, fun h => this.2 (chx_of h)⟩
theorem st_ok {gc : Bool} (k : Bool) : Stl (S gc).Hb (S gc).Ch G ((S gc).md k) 0x66000000 (Y.fs k) 0x21000000 where
  low := by
    have t : (lowW G).all (fun q => still q.1 q.2) = true := by decide +kernel
    exact fun q hq => still_ok (List.all_eq_true.mp t q hq)
  top x h1 h2 := by
    have t : (List.range 64).all (fun n => still (shrW (G.c + (mulW (UInt64.ofNat (2 * n)) 16 + 18432)) 1) 8) = true := by decide +kernel
    have := List.all_eq_true.mp t (x.toNat / 2) (List.mem_range.mpr (by omega))
    rw [show UInt64.ofNat (2 * (x.toNat / 2)) = x from u64_eq (by rw [UInt64.toNat_ofNat']; omega)] at this
    exact still_ok this
  gs := still_ok (by decide +kernel)
  self := still_ok (by cases k <;> decide +kernel)
  win _ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨still_ok (by cases k <;> decide +kernel), still_ok (by cases k <;> decide +kernel)⟩
  cnt _ k i hi := by
    obtain rfl : i = 0 := by omega
    have a1 := Bind.and_le k 8190
    have a1 : (k &&& 8190).toNat ≤ 8190 := a1
    have e : (shrW ((k &&& 8190) + 0x66000000) 1).toNat = ((k &&& 8190).toNat + 0x66000000) / 2 := by
      unfold shrW
      rw [if_pos (by decide), UInt64.toNat_shiftRight, nt_add (a := k &&& 8190) (b := 0x66000000) (by show _ + 0x66000000 < _; omega)]
      show (_ + 0x66000000) >>> 1 = _
      rw [Nat.shiftRight_eq_div_pow]
    have r : Rng [(0x33000000, 0x1000)] (shrW ((k &&& 8190) + 0x66000000) 1).toNat := ⟨_, List.mem_singleton_self _, by rw [e]; dsimp only; omega, by rw [e]; dsimp only; omega⟩
    rw [show ((0 : Nat).toUInt64) = 0 from rfl, UInt64.add_zero]
    exact ⟨r.apart (by decide), fun h => r.apart (by decide) (chx_of h)⟩
theorem words_ok {gc : Bool} {a : UInt64} {n : Nat} {l : List (Nat × Nat)}
    (h : (List.range n).all (fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y && !rng ob y && !rng l y) = true) (i : Nat) (hi : i < n) :
    Y.O (a + i.toUInt64) ∧ (∀ k', ¬ CcW (Y.fs k') (a + i.toUInt64)) ∧ ¬ (S gc).V0 (a + i.toUInt64) ∧ ¬ (S gc).Hb (a + i.toUInt64) ∧ ¬ Rng l (a + i.toUInt64).toNat := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rng_iff] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  exact ⟨O_iff.mpr h1, fun k => ncc h2 h3, h4, h5, h6⟩
theorem chc_ok {gc : Bool} (a : UInt64) (ha : a ∈ cfgWords) (i : Nat) (hi : i < 8) : ¬ (S gc).Ch (a + i.toUInt64) := by
  have t : cfgWords.all (fun a => still a 8) = true := by decide +kernel
  exact (still_ok (gc := gc) (List.all_eq_true.mp t a ha) i hi).2
theorem gw_ok {gc : Bool} (k : Bool) (a : UInt64) (ha : a ∈ guardWords) (i : Nat) (hi : i < 8) : Y.O (Y.fs k + a + i.toUInt64) ∧ (∀ k', ¬ CcW (Y.fs k') (Y.fs k + a + i.toUInt64)) ∧ ¬ (S gc).V0 (Y.fs k + a + i.toUInt64) ∧
    ¬ (S gc).Hb (Y.fs k + a + i.toUInt64) ∧ ¬ (S gc).Ch (Y.fs k + a + i.toUInt64) := by
  have t : guardWords.all (fun a => (List.range 8).all fun i => force (Y.fs k + a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y && !rng ob y && !rng chx y) = true := by
    cases k <;> decide +kernel
  obtain ⟨h1, h2, h3, h4, h5⟩ := words_ok (gc := gc) (List.all_eq_true.mp t a ha) i hi
  exact ⟨h1, h2, h3, h4, fun h => h5 (chx_of h)⟩
theorem rt_ok {gc : Bool} (a : UInt64) (ha : a ∈ Rts ++ [268435520, 268435536]) (i : Nat) (hi : i < 8) : Y.O (a + i.toUInt64) ∧ (∀ k, ¬ CcW (Y.fs k) (a + i.toUInt64)) ∧ ¬ (S gc).V0 (a + i.toUInt64) ∧ ¬ (S gc).Hb (a + i.toUInt64) := by
  have t : (Rts ++ [268435520, 268435536]).all (fun a => (List.range 8).all fun i => force (a + i.toUInt64).toNat fun y => !rng tr y && !rng (cr 0) y && !rng (cr fs1.toNat) y && !rng (vs0 ++ vb) y && !rng ob y && !rng [] y) = true := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4, -⟩ := words_ok (gc := gc) (List.all_eq_true.mp t a ha) i hi
  exact ⟨h1, h2, h3, h4⟩
/-- `Moved` asks of the layout only which bytes are the program's, and the windows. -/
theorem _root_.Mvmproof.Co.Moved.lay {ι : Type} {Y Y' : Lay ι} {H Ch : UInt64 → Prop} {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat} (h : Moved Y H Ch r M a h1) (hO : ∀ y, Y'.O y → Y.O y) (hf : ∀ k, Y'.fs k = Y.fs k) : Moved Y' H Ch r M a h1 :=
  { fix := h.fix, tag := h.tag, slot := h.slot, inj := h.inj, root := h.root, rest := fun y h1 h2 => h.rest y (hO y h1) fun k => hf k ▸ h2 k
    free := h.free, al := h.al, room := h.room, top := h.top, lo := h.lo, hi := h.hi }
theorem lay_O {ι : Type} {Y Y' : Lay ι} (h1 : Y'.tab = Y.tab) (h2 : Y'.lo = Y.lo) (h3 : Y'.hi = Y.hi) (h4 : Y'.fs = Y.fs) (y : UInt64) : Y'.O y ↔ Y.O y := by
  unfold Lay.O Lay.T Lay.own Lay.stk Lay.win; rw [h1, h2, h3, h4]
theorem Y0_O (y : UInt64) : Y.O y ↔ Y0.O y := lay_O (Y := Y0) (Y' := Y) (by unfold Y; with_reducible rfl) (by unfold Y; with_reducible rfl) (by unfold Y; with_reducible rfl) (by unfold Y; with_reducible rfl) y
theorem moved_Y {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat} (h : Moved Y0 G.hb (fun y => Chn y.toNat) r M a h1) : Moved Y G.hb (fun y => Chn y.toNat) r M a h1 := h.lay (fun y => (Y0_O y).mp) fun _ => rfl
theorem moved_Y0 {r : Roots} {M : Nat → UInt8} {a : Ans} {h1 : Nat} (h : Moved Y G.hb (fun y => Chn y.toNat) r M a h1) : Moved Y0 G.hb (fun y => Chn y.toNat) r M a h1 := h.lay (fun y => (Y0_O y).mpr) fun _ => rfl
theorem col_ok {gc : Bool} {j : Bool} {r : Roots} {M : Nat → UInt8} {b : Bases} {a : Ans} (h : Y.col j (.gc r M b) a) : ∃ h1, Moved (S gc).Y (S gc).Hb (S gc).Ch r M a h1 ∧ MkC M a h1 := by
  obtain ⟨h1, h, mk⟩ : ∃ h1, Moved Y0 G.hb (fun y => Chn y.toNat) r M a h1 ∧ MkC M a h1 := h
  exact ⟨h1, moved_Y h, mk⟩
theorem full_ok {gc : Bool} {κ : Nat → Ans} {n : Nat} {r : Roots} {M : Nat → UInt8} {h1 : Nat} (h : Moved (S gc).Y (S gc).Hb (S gc).Ch r M (κ n) h1) (h' : slt ((κ n).reg 12 + 32) ((κ n).reg 14) = false) : (S gc).Full κ :=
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
  show y.toNat < 0x51001000
  unfold Rng ob at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h
  omega
theorem S_ok {gc : Bool} : (S gc).Ok where
  bm := ⟨bm_sep, fun _ h => ⟨Rng.app (.inl (Rng.app (.inr (bm_iff.mp h)))), .inl (Rng.app (.inr (bm_iff.mp h)))⟩⟩
  hbm _ h := hbm_ok h
  id j := by cases j <;> exact ⟨by decide +kernel +revert, by decide +kernel +revert⟩
  inj {j k} h := by cases j <;> cases k <;> first | rfl | exact absurd h (by decide +kernel +revert)
  fs j := by cases j <;> decide +kernel +revert
  O0 {y} h := by
    have h : Rng (vs0 ++ vb) y.toNat := h
    exact ⟨O_iff.mpr (h.apart (by decide)), fun k hk => by have hk : CcW (Y.fs k) y := hk; rw [cc_iff] at hk; cases k <;> exact h.apart (by decide) hk⟩
  sw0 := sw_s1.mono fun _ h => ⟨Rng.app (.inl (Rng.app (.inl h))), fun q => h.apart (by decide) (chx_of q)⟩
  ctl := ctl_ok
  cfg0 := cfg0_ok
  chc := chc_ok
  st := st_ok
  gw := gw_ok
  rt := rt_ok
  col := col_ok
  full := full_ok
  hb h := hb_ok h
  clr0 _ h := clr_ob h
  new {y} h := ⟨(0x41000000, 0xF000000), by simp [ob], (hp_iff.mp h).1, by have := (hp_iff.mp h).2; dsimp only; omega⟩
  old h := old_ok h
  ne := ne_ok
  par := par_ok
  al k := by cases k <;> decide +revert
  ra _ h := h
  Qup h q e := ⟨(q e).1, (q e).2.1, (q e).2.2.1, (q e).2.2.2.1, Nat.le_trans (q e).2.2.2.2 h⟩
  Q := Qt_ok

/-- VA, inside region 0. -/
def va0 : UInt64 := 0x41000020
/-- VL, a megabyte below the region's end. -/
def vl0 : UInt64 := 0x4FF00000

theorem W_near {gc : Bool} {j : Bool} {y : UInt64} (h : (S gc).W j y) : Rng (vr ++ cr 0 ++ cr fs1.toNat) y.toNat := by
  rcases h.1 with h | ⟨k, h⟩
  · exact Rng.app (.inl (Rng.app (.inl (V_in h))))
  · have h : CcW (Y.fs k) y := h
    rw [cc_iff] at h
    cases k
    · exact Rng.app (.inl (Rng.app (.inr h)))
    · exact Rng.app (.inr h)


theorem look_0 {lo hi x : Nat} (h1 : lo ≤ x) (h2 : x < hi) : ∀ l : List (Nat × Nat), (l.all fun p => Nat.ble (p.1 + 8) lo || Nat.ble hi p.1) = true → look l x = 0
  | [], _ => rfl
  | (a, v) :: l, h => by
    rw [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    unfold look
    have h1 := h.1
    dsimp only at h1
    rw [if_neg (by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega)]
    exact look_0 ‹lo ≤ x› h2 l h.2
/-- The bitmaps are empty. -/
theorem bm_0 {x : Nat} (h : G.bm.In x) : M0 x = 0 := by
  rw [show M0 x = look ws x from force_eq _ _]
  rcases h with h | h
  · exact look_0 h.1 h.2 ws (by decide +kernel)
  · exact look_0 h.1 h.2 ws (by decide +kernel)
/-- So no object has a mark, and the marks are right. -/
theorem mk0 {a b : Nat} : Gcp.Mks G.bm M0 a b := by
  have z : ∀ k x, G.bm.pb ≤ x → x < G.bm.pe → ¬ Gcp.bitAt M0 (G.bm.base k) G.bm.pb x = true := fun k x h1 h2 => by
    unfold Gcp.bitAt; rw [bm_0 (Gcp.in_at bm_sep.ok k h1 h2)]; simp
  exact .of (Ob := fun _ _ => False) ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, fun _ _ h => h.elim, fun _ h => h.elim, fun x _ b c => ⟨fun h => (z false x b c h).elim, fun ⟨_, h⟩ => h.elim⟩,
    fun x _ b c => ⟨fun h => (z true x b c h).elim, fun h => h.elim⟩⟩ fun _ _ h => h.elim

/-- There are no cards. -/
theorem cards {a : UInt64} (j : Bool) (κ : Nat → Ans) : CardIn (Y.env j κ).G M0 a := fun h => by
  rw [show Mvmproof.read64 M0 ncardsA = 0 by decide +kernel, UInt64.lt_iff_toNat_lt] at h; exact absurd h (Nat.not_lt_zero _)
/-- `*co-fns*` has its vector. -/
theorem fns_ok {gc : Bool} : ∃ cl L, (∀ j κ, Cell (Y.env j κ) ((S gc).W j) G (gp j) (Y.fs j) M0 3311 705815946 cl ∧ Wd (Y.env j κ) ((S gc).W j) (Y.fs j) M0 (cl + 7) 8 0x34000009 ∧
    Vc (Y.env j κ) ((S gc).W j) G (Y.fs j) M0 0x34000009 L) ∧ L &&& 255 = 50 ∧ ∀ k, (idn k).toNat < L.toNat / 256 * 2 :=
  ⟨0x30000031, 64 * 256 + 0x32, fun _ _ => ⟨⟨good_ok (a := 0x20000009 + 3311) (by decide +kernel), by decide, by decide, good_ok (by decide +kernel), rng_iff.mp (by decide +kernel)⟩, good_ok (by decide +kernel),
    ⟨by decide, good_ok (by decide +kernel), .inl (by decide), rng_iff.mp (by decide +kernel)⟩⟩, by decide, fun k => by cases k <;> decide⟩

theorem own0 (k : Bool) : Mvmproof.read64 M0 (Y.fs k + ssSize) = 0 := by revert k; decide +kernel
theorem room_ok {gc : Bool} : (S gc).Room M0 va0 vl0 where
  lo := by show 0x41000000 ≤ va0.toNat; decide
  al := by decide
  hi := by show vl0.toNat + 4096 ≤ 0x50000000; decide
  reg := by decide +kernel
  mks _ := mk0
  tabs _ := ⟨fun _ _ j κ => cards j κ, fun k => .inr (own0 k)⟩
  fns := fns_ok

set_option maxHeartbeats 1000000 in
/-- **The invariant holds.** -/
theorem all_ok {gc : Bool} : (S gc).All M0 va0 vl0 := by
  refine ⟨?_, room_ok⟩
  intro k i κ
  have g : ∀ {a n v}, good a n v = true → Wd (Y.env i κ) ((S gc).W k) (Y.fs k) M0 a n v := good_ok
  have car : ∀ {a v}, a ≠ nilWord ∧ a &&& 15 = 1 ∧ good (a - 1) 8 v = true ∧ rng ob (a - 1).toNat = true → Car (Y.env i κ) ((S gc).W k) G (Y.fs k) M0 a v := fun h => ⟨h.1, h.2.1, g h.2.2.1, rng_iff.mp h.2.2.2⟩
  have cdr : ∀ {a v}, a ≠ nilWord ∧ a &&& 15 = 1 ∧ good (a + 7) 8 v = true ∧ rng ob (a - 1).toNat = true → Cdr (Y.env i κ) ((S gc).W k) G (Y.fs k) M0 a v := fun h => ⟨h.1, h.2.1, g h.2.2.1, rng_iff.mp h.2.2.2⟩
  have cO : ∀ {j : Bool} {y : UInt64}, CcW (Y.fs j) y → Y.O y := fun {j y} h => by
    rw [cc_iff] at h; rw [O_iff]
    cases j <;> exact h.apart (by decide)
  show GA (Y.env i κ) gc ((S gc).W k) G (gp k) ⟨Y.fs k, 0x21000000⟩ M0 va0
  have cell : ∀ {o k' c}, good ((gp k).cv + o) 8 c = true ∧ c ≠ nilWord ∧ c &&& 15 = 1 ∧ good (c - 1) 8 k' = true ∧ rng ob (c - 1).toNat = true → Cell (Y.env i κ) ((S gc).W k) G (gp k) (Y.fs k) M0 o k' c :=
    fun h => ⟨g h.1, h.2.1, h.2.2.1, g h.2.2.2.1, rng_iff.mp h.2.2.2.2⟩
  have hc : (gp k).cv = 0x20000009 ∧ (gp k).c1 = 0x30000001 ∧ (gp k).c2 = 0x30000011 := ⟨rfl, rfl, rfl⟩
  have arm : ∃ v, v ≠ 0 ∧ Wd (Y.env i κ) ((S gc).W k) (Y.fs k) M0 268438968 4 v := ⟨1, by decide, g (by decide +kernel)⟩
  have tab : Tab (Y.env i κ) ((S gc).W k) G (Y.fs k) M0 0x30000011 :=
    ⟨⟨0x50100001, 0x50100011, 0x50100021, 0x50100031, 0x50100041, 0x50100051, 0x50100061, 0x50100071, 0x50100089, 0x100032, 0x51000001, g (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel),
      cdr (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel), cdr (by decide +kernel), car (by decide +kernel), car (by decide +kernel), by decide, by decide, by decide, g (by decide +kernel),
      by decide, by decide, g (by decide +kernel),
      .next (e := 0x51000021) (k := 154) (d := 0x51000011) (car (by decide +kernel)) (car (by decide +kernel)) (by decide) (cdr (by decide +kernel)) (.hit (car (by decide +kernel))), by decide, rng_iff.mp (by decide +kernel)⟩, g (by decide +kernel)⟩
  have me : GMain (Y.env i κ) ((S gc).W k) (gp k) (Y.fs k) M0 ∨ GCo (Y.env i κ) ((S gc).W k) (gp k) (Y.fs k) M0 := by
    cases k
    · exact .inl ⟨g (by decide +kernel), .inl ⟨rfl, g (by decide +kernel)⟩⟩
    · exact .inr ⟨rfl, by decide, by decide, g (by decide +kernel), ⟨0x65000000, by decide, g (by decide +kernel)⟩, g (by decide +kernel), by decide, g (by decide +kernel), g (by decide +kernel)⟩
  have gs0 : Wd (Y.env i κ) ((S gc).W k) (Y.fs k) M0 (0x21000000 + 16) 8 0 := g (by decide +kernel)
  refine ⟨⟨arm, g (v := 0x20000009) (by decide +kernel), (by rw [hc.1]; decide), ⟨0x400032, g (a := 0x20000009 - 9) (by decide +kernel), by decide, by decide, by decide, rng_iff.mp (by rw [hc.1]; decide +kernel)⟩,
    cell (o := 3303) (k' := kc) (c := 0x30000001) ⟨show good (0x20000009 + 3303) 8 0x30000001 = true by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel⟩, g (a := 0x30000001 + 7) (by decide +kernel),
    cell (o := 3319) (k' := kv) (c := 0x30000011) ⟨show good (0x20000009 + 3319) 8 0x30000011 = true by decide +kernel, by decide, by decide, by decide +kernel, by decide +kernel⟩,
    fun i hi => S_ok.VW (S_ok.v2 i hi), me, fun y hy => ⟨Lay.env_O.mpr ?_, hy.2, fun _ c hc => ?_⟩, fun _ M' hM v => ?_, ctl_ok, g (by decide +kernel), tab, ⟨g (by decide +kernel), by decide, by decide⟩,
    fun x h1 h2 => ?_, ⟨g (by decide +kernel), by decide⟩⟩,
    ⟨⟨1, by decide, g (by decide +kernel)⟩, gs0⟩, ⟨g (by decide +kernel), 0x40000000, 0x10000000, g (by decide +kernel), g (by decide +kernel), by decide⟩, S_ok.sw.mono fun y h => S_ok.VW h, fun y h => Lay.env_O.mpr (cO h)⟩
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
    · have : guardWords.all (fun a => (List.range 8).all (fun i => !rng tr (Y.fs k + a + i.toUInt64).toNat)) = true := by cases k <;> decide +kernel
      have := List.all_eq_true.mp (List.all_eq_true.mp this a ha) i (List.mem_range.mpr hi)
      rw [← rng_iff]; simpa using this
    · have z : Mvmproof.read64 M' (Y.fs k + ssSize) = 0 := k0 (by cases k <;> decide +kernel)
      have io : ∀ x, inOwn M' (Y.fs k) x = false := fun x => by
        unfold inOwn; rw [z]
        have : ∀ q : UInt64, decide (q < 0) = false := fun q => decide_eq_false fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (Nat.not_lt_zero _)
        rw [this, this]; rfl
      unfold guardLets; rw [io]; simp
  · have t : (List.range 64).all (fun n => good (shrW (G.c + (mulW (UInt64.ofNat (2 * n)) 16 + 18432)) 1) 8 (G.top (UInt64.ofNat (2 * n)))) = true := by decide +kernel
    have := List.all_eq_true.mp t (x.toNat / 2) (List.mem_range.mpr (by omega))
    rw [show UInt64.ofNat (2 * (x.toNat / 2)) = x from u64_eq (by rw [UInt64.toNat_ofNat']; omega)] at this
    refine ⟨g this, ?_⟩
    show (if x = 2 then UInt64.ofNat T1 else 0).toNat < 2 ^ 48
    split <;> decide
end Mvmproof.Co.Ex
