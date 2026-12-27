import Mvmproof.Proofs.Carry

/-!
# Where the collector's things are

`Held` (`Join.lean`) is asked at each call of the collector.  Here it is made from three parts: `Site`, where things are and what is in the words that never change, which is asked once; the invariant (`Cwd`, `Mks`), which the coroutines and the
collector keep; and `Need`, the little that is still asked at each call.

`coll` is the collection itself: memory when the first root is looked at, which words are roots, which objects can be reached.
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof Mvmproof.Gcp

/-! ## Memory with some words written -/

/-- `M`, with these words written, the last first. -/
def puts : List (UInt64 × UInt64) → (Nat → UInt8) → Nat → UInt8
  | [], M => M
  | p :: l, M => Mvmproof.write64 (puts l M) p.1 p.2

theorem puts_out {M : Nat → UInt8} {y : Nat} : ∀ {l : List (UInt64 × UInt64)}, (∀ p ∈ l, p.1.toNat + 8 ≤ 2 ^ 64 ∧ ¬ Bw p.1 y) → puts l M y = M y
  | [], _ => rfl
  | p :: _, h => (wr_out (h p (.head _)).1 (h p (.head _)).2).trans (puts_out fun q hq => h q (.tail _ hq))
theorem puts_far {M : Nat → UInt8} {a : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64) : ∀ {l : List (UInt64 × UInt64)}, (∀ p ∈ l, p.1.toNat + 8 ≤ 2 ^ 64 ∧ Ap a p.1) → Mvmproof.read64 (puts l M) a = Mvmproof.read64 M a
  | [], _ => rfl
  | p :: _, h => (rd_apart (h p (.head _)).1 ha (h p (.head _)).2).trans (puts_far ha fun q hq => h q (.tail _ hq))
theorem puts_rd {M : Nat → UInt8} {a v : UInt64} : ∀ {l : List (UInt64 × UInt64)}, (∀ p ∈ l, p.1.toNat + 8 ≤ 2 ^ 64) → l.Pairwise (fun p q => Ap p.1 q.1) → (a, v) ∈ l → Mvmproof.read64 (puts l M) a = v
  | [], _, _, h => absurd h List.not_mem_nil
  | p :: l, h8, hp, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp h with rfl | h
    · exact read64_write64 _ _ _
    · exact (rd_apart (h8 p (.head _)) (h8 _ (.tail _ h)) (h1 _ h).symm).trans (puts_rd (fun q hq => h8 q (.tail _ hq)) h2 h)

theorem pw_ix {l : List UInt64} (h : l.Pairwise Ap) {i j : Nat} {a b : UInt64} (hi : l[i]? = some a) (hj : l[j]? = some b) (n : i ≠ j) : Ap a b := by
  obtain ⟨i1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨j1, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_or_gt_of_ne n with q | q
  · exact List.pairwise_iff_getElem.mp h _ _ i1 j1 q
  · exact (List.pairwise_iff_getElem.mp h _ _ j1 i1 q).symm

/-! ## Which words -/

/-- What does not change besides `Cs0`: the threads' block; the word with the first thread's window; how many slots the thread table has, and how many slices there are; which words of a computation's binding stack may point to objects. -/
structure Fxd (ι : Type) extends Cs0 where
  pg : UInt64
  d60 : UInt64
  sn : UInt64
  nc : UInt64
  Zb : ι → Nat → Prop

/-- The thread table. -/
def Fxd.tb (K : Fxd ι) : UInt64 := K.pg + 0x13000
/-- The words the collector goes by when it was called in the window `f`: 44 it writes at the end, two more its entry does, and some it only reads. -/
def Fxd.wl (K : Fxd ι) (gs f : UInt64) : List UInt64 :=
  [0x10000040, 0x10000048, 0x10000D38, 0x10000060, 0x10000070, 0x10000078, 0x10000FC8, 0x10000EE0, f + 0x10005010, f + 0x10005628, K.tb + 136, K.cb + 48136] ++ (List.range 32).map K.sl ++
  [K.tb + 192, K.tb + 128, 0x10000DA8, K.tb + 80, gs + 16, 0x10000EF0, 0x10000FF8, 0x10000F08, K.tb + 248, 0x10000DC0, K.tb + 88, K.cb + 48128, f + 0x10005630, 0x10000050, 0x10000058, 0x10000D88, 0x10000E00, 0x10000E18, 0x10000F98, 0x10000C88, K.pg + 0x130c8]
/-- Those it writes. -/
def Fxd.ww (K : Fxd ι) (gs f : UInt64) : List UInt64 := (K.wl gs f).take 46

/-- The window in which are the bindings of the computation whose window is `f`: 0 stands for the first thread's. -/
def bwin (d60 f : UInt64) : UInt64 := if f = 0 then d60 >>> 8 <<< 8 else f
/-- Slot `k` of the thread table; slice `k`; the coroutines' entry `k`. -/
def Fxd.slot (K : Fxd ι) (k : Nat) : UInt64 := UInt64.ofNat k <<< 7 + 256 + K.tb
def Fxd.slice (K : Fxd ι) (k : Nat) : UInt64 := K.cb + (40960 : UInt64) + (UInt64.ofNat k <<< (6 : UInt64))
def Fxd.ns (K : Fxd ι) : Nat := (if K.sn = 0 then 16 else K.sn).toNat
/-- The words of the binding stack in the window `b` that are looked at, in memory `N`: as many as its depth says, in the window or in a block of their own. -/
def Bnw (N : Nat → UInt8) (b : UInt64) (c : Nat) : Prop :=
  Evr (if Mvmproof.read64 N (b + 0x10000C60) >>> 1 = 0 then b + 0x10000C78 else Mvmproof.read64 N (b + 0x10000C60) >>> 1 + 8) 16 (if b = 0 then 0 else nn (Mvmproof.read64 N (b + 0x10000C58) >>> 1)) c

section
variable {ι : Type} [DecidableEq ι] (S : Sys ι) (K : Fxd ι)

/-- The coroutines' table. -/
def Sys.ct : UInt64 := shrW (S.G.c + 10240) 1
def Sys.tpn (j : ι) : Nat := (S.G.top (S.id j)).toNat

/-- Where a word may start that the collector looks at when `i` calls it, the stacks apart: the eight fixed ones; `i`'s values beyond the first; what `i` has bound; and of the others the RBX saved in their handler frames, and what they have bound. -/
def Rw (i : ι) (c : Nat) : Prop := (∃ q ∈ fixR, c = q.2) ∨ Evr (S.Y.fs i + 0x10000098) 8 20 c ∨ K.Zb i c ∨ ∃ j, j ≠ i ∧ (c = (S.Y.fs j + 0x10000198).toNat ∨ Evr (S.Y.fs j + 0x10001018) 32 512 c ∨ K.Zb j c)

/-- Where objects may live. -/
def Fxd.Hz (y : Nat) : Prop := (K.a0 ≤ y ∧ y < K.a0 + K.n) ∨ (K.a1 ≤ y ∧ y < K.a1 + K.n) ∨ (K.la ≤ y ∧ y < K.lb)

/-- A word away from objects, bitmaps, stacks and the words that are looked at. -/
structure Free (i : ι) (a : UInt64) : Prop where
  l : a.toNat + 8 ≤ 2 ^ 64
  h : ∀ y, Bw a y → ¬ K.Hz y ∧ ¬ S.G.bm.In y ∧ ∀ j, ¬ (S.Y.lo j ≤ y ∧ y < S.Y.hi j)
  r : ∀ c, Rw S K i c → a.toNat + 8 ≤ c ∨ c + 8 ≤ a.toNat

/-- The other words the collector reads, when `i` calls it. -/
inductive Oth (i : ι) : UInt64 → Prop
  | low {a} : a ∈ [K.tb + 96, K.tb + 376, 0x10000CC8, 0x100050D0, 0x10000D60, 0x10000068, S.Y.fs i + 0x10000C30, S.Y.fs i + 0x10000090] → Oth i a
  | bnd {a} (j : ι) : bwin K.d60 (S.Y.fs j) ≠ 0 → a = bwin K.d60 (S.Y.fs j) + 0x10000C58 ∨ a = bwin K.d60 (S.Y.fs j) + 0x10000C60 → Oth i a
  | dep {j : ι} : j ≠ i → Oth i (S.Y.fs j + 0x10000400)
  | ent {k : Nat} {o : UInt64} : k < 64 → o ∈ [(0 : UInt64), 8, 16, 24, 32] → Oth i (S.ct + UInt64.ofNat (48 * k) + o)
  | slot {k : Nat} : 0 < k → k < K.ns → Oth i (K.slot k + 104)
  | slice {k : Nat} : k < K.nc.toNat → Oth i (K.slice k)

/-- The word at `a` is `v`, and stays. -/
def Fxd.Cst (a v : UInt64) : Prop := (∀ i : Nat, i < 8 → K.St (a + i.toUInt64)) ∧ Mvmproof.read64 K.M a = v

/-- What the collector does not write, when `i` calls it: no word that is looked at, and none of its own. -/
def Cln (i : ι) (y : Nat) : Prop := (∀ c, Rw S K i c → ¬ (c ≤ y ∧ y < c + 8)) ∧ ∀ a ∈ K.ww S.gs (S.Y.fs i), ¬ Bw a y

/-- **Where things are**, and what is in the words that do not change. -/
structure Site : Prop where
  /-- the two spaces and the arena are apart, covered by the bitmaps, in multiples of 128 -/
  dj : (K.a0 + K.n ≤ K.a1 ∨ K.a1 + K.n ≤ K.a0) ∧ (K.a0 + K.n ≤ K.la ∨ K.lb ≤ K.a0) ∧ (K.a1 + K.n ≤ K.la ∨ K.lb ≤ K.a1)
  al : 128 ∣ K.a0 - S.G.bm.pb ∧ 128 ∣ K.a1 - S.G.bm.pb ∧ 128 ∣ K.n ∧ 128 ∣ K.la - S.G.bm.pb
  big : 65536 ≤ K.n ∧ K.a0 + K.n < 2 ^ 61 ∧ K.a1 + K.n < 2 ^ 61 ∧ 0 < K.la ∧ K.la ≤ K.lb ∧ K.lb < 2 ^ 64
  cov : S.G.bm.pb ≤ K.a0 ∧ K.a0 + K.n ≤ S.G.bm.pe ∧ S.G.bm.pb ≤ K.a1 ∧ K.a1 + K.n ≤ S.G.bm.pe ∧ S.G.bm.pb ≤ K.la ∧ K.lb ≤ S.G.bm.pe
  hz : ∀ y, K.Hz y → ¬ Gcp.Low y ∧ ¬ S.G.bm.In y
  hb : ∀ y : UInt64, K.Hz y.toNat → S.Hb y
  /-- the stacks -/
  stk : ∀ j y, S.Y.lo j ≤ y → y < S.Y.hi j → ¬ K.Hz y ∧ ¬ S.G.bm.In y ∧ ¬ Gcp.Low y
  top : ∀ j, S.tpn j % 8 = 0 ∧ S.tpn j ≤ S.Y.hi j ∧ S.Y.hi j ≤ S.tpn j + 8 ∧ S.Y.hi j < 2 ^ 61
  /-- the words that are looked at -/
  rw_ : ∀ i c, Rw S K i c → c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ ∀ y, c ≤ y → y < c + 8 → ¬ K.Hz y ∧ ¬ S.G.bm.In y ∧ ∀ j, ¬ (S.Y.lo j ≤ y ∧ y < S.Y.hi j)
  /-- the collector's own -/
  pw : ∀ i, (K.wl S.gs (S.Y.fs i)).Pairwise Ap
  free : ∀ i, ∀ a ∈ K.wl S.gs (S.Y.fs i), a ≠ 0x10000D88 → Free S K i a
  oth : ∀ i a, Oth S K i a → Free S K i a ∧ ∀ b ∈ K.wl S.gs (S.Y.fs i), Ap a b
  /-- two more of each slice, some of which it does write -/
  sl2 : ∀ i k, k < K.nc.toNat → Free S K i (K.slice k + 48) ∧ Free S K i (K.slice k + 16)
  /-- what is in them: threads are used; this one is the first; there is no old space, no other thread runs, the slices are not used -/
  gsl : S.gs.toNat + 24 ≤ 2 ^ 64
  bm : S.G.bm.At K.M ∧ ∀ a ∈ cfgWords, ∀ i : Nat, i < 8 → K.St (a + i.toUInt64)
  vs : ∀ p ∈ [((0x10000DA8 : UInt64), K.pg), (S.gs + 16, 0), (0x10000EF0, 0), (0x10000F08, 0), (K.tb + 248, K.sn), (K.tb + 88, K.cb), (K.cb + 48128, UInt64.ofNat K.la), (0x10000050, UInt64.ofNat K.n), (K.pg + 0x130c8, 0), (K.tb + 96, K.nc),
    (0x10000CC8, 0), (0x100050D0, S.ct), (0x10000D60, K.d60), (0x10000068, 0)], K.Cst p.1 p.2
  vf : ∀ i, K.Cst (S.Y.fs i + 0x10005630) 0 ∧ K.Cst (S.Y.fs i + 0x10000C30) (S.Y.fs i)
  arm : ∃ v, v ≠ 0 ∧ K.Cst (K.tb + 80) v
  dc : (∀ i : Nat, i < 8 → K.St (0x10000DC0 + i.toUInt64)) ∧ readZ K.M 0x10000DC0 4 = 0
  c88 : ∃ v, K.Cst 0x10000C88 v ∧ Sh.val .sar v 1 ≠ UInt64.ofNat K.a0 ∧ Sh.val .sar v 1 ≠ UInt64.ofNat K.a1
  vsl : ∀ k, 0 < k → k < K.ns → K.Cst (K.slot k + 104) 0
  vsc : ∀ k, k < K.nc.toNat → K.Cst (K.slice k) 0
  n0 : K.pg ≠ 0 ∧ K.cb ≠ 0 ∧ K.sn.toNat < 2 ^ 56 ∧ K.nc.toNat < 2 ^ 56
  rtop : S.G.rtop = K.tb + 376
  /-- the program knows them, and of what else it knows the collector writes only what `Ch` says, and the word that stops the threads -/
  so : ∀ y, K.St y → S.Y.O y ∧ (∀ k, ¬ CcW (S.Y.fs k) y) ∧ ¬ S.Hb y ∧ ¬ S.Ch y
  wo : ∀ a ∈ K.wds, ∀ i : Nat, i < 8 → S.Y.O (a + i.toUInt64)
  qw : ∀ i y, S.Y.win i y ∨ (∃ j, S.Y.hk j y) → Cln S K i y.toNat ∧ ¬ S.G.bm.In y.toNat
  qr : ∀ i y, S.Y.O y → (∀ k, ¬ CcW (S.Y.fs k) y) → ¬ S.Hb y → ¬ S.Ch y → Cln S K i y.toNat ∨ Flag y.toNat
  /-- no code address looks like a pointer to an object -/
  ra : ∀ w, S.Y.ra w → Npt S.Hb w

/-! ## The collection -/

/-- The space not in use. -/
def Fxd.ts (d : Dm) : Nat := if d.lo = K.a0 then K.a1 else K.a0
/-- The words the entry goes by, called at `m0`, as `Rcx.ea` numbers them: 24 it writes, 17 it reads. -/
def Fxd.eaX (m0 : X) : Nat → UInt64
  | 13 => m0.reg 4 - 104 + 18446744073709551608 | 14 => m0.reg 4 - 104 + 18446744073709551600 | 15 => m0.reg 4 - 104 + 18446744073709551592 | 16 => m0.reg 4 - 104 + 18446744073709551568
  | 17 => m0.fs + 0x10005628 | 18 => 0x10000EE0 | 19 => 0x10000FC8 | 20 => K.tb + 192 | 21 => K.tb + 128 | 22 => K.tb + 136 | 23 => 0x10000D38
  | 24 => 0x10000DA8 | 25 => K.tb + 80 | 26 => m0.gs + 16 | 27 => 0x10000EF0 | 28 => 0x10000FF8 | 29 => 0x10000F08 | 30 => K.tb + 248 | 31 => 0x10000DC0
  | 32 => K.tb + 88 | 33 => K.cb + 48128 | 34 => K.cb + 48136 | 35 => m0.fs + 0x10005630 | 36 => 0x10000040 | 37 => 0x10000048 | 38 => 0x10000050 | 39 => 0x10000058 | 40 => 0x10000D88
  | i => UInt64.ofNat ((m0.reg 4 - 104).toNat + 8 * i)
/-- What it writes: the registers and the return address, and its own words (`Rcx.ev`). -/
def Fxd.evX (d : Dm) (m0 : X) : Nat → UInt64
  | 12 => UInt64.ofNat (m0.rip + 5) | 13 => K.tb | 14 => 2 | 15 => 1 | 16 => K.tb + 256 | 17 => 1 | 18 => 1 | 19 => 2 | 20 => 0
  | 21 => if d.la < d.lb then UInt64.ofNat d.la else Mvmproof.read64 m0.mem (K.tb + 128) | 22 => if d.la < d.lb then UInt64.ofNat d.lb else 0
  | 23 => Mvmproof.read64 m0.mem 0x10000D38 + (m0.reg 12 - UInt64.ofNat d.lo) <<< 1
  | i => m0.reg (frO.getD i 0)
def Fxd.ents (d : Dm) (m0 : X) : List (UInt64 × UInt64) := (List.range 24).map fun j => (K.eaX m0 j, K.evX d m0 j)
/-- Memory when the first root is looked at. -/
def Fxd.M1 (d : Dm) (m0 : X) : Nat → UInt8 := puts (K.ents d m0) m0.mem

/-- The collector whose code is `code`, called at `m0` when objects are where `d` says; no roots yet. -/
def Fxd.coll0 (code : List UInt8) (base A : Nat) (d : Dm) (m0 : X) : Rcx where
  code := code
  base := base
  A := A
  G := { S.G.bm with lo := d.lo, hi := d.hi, ts := K.ts d, te := K.ts d + K.n, la := d.la, lb := d.lb, gs := S.gs }
  M0 := K.M1 d m0
  top := d.hi
  sp := m0.reg 4 - 104 - 64
  z := Sgs m0
  bp := m0.reg 4 - 104
  K _ := False
  D _ := False
  W a := Bw (m0.reg 4 - 104 + 18446744073709551584) a

/-- What can be reached in `M` from the roots `D`. -/
inductive Reach (G : Geo) (M : Nat → UInt8) (D : Nat → Prop) : Nat → Bool → Prop
  | root {c x k} : D c → Isp G M (Mvmproof.read64 M (UInt64.ofNat c)) x k → Reach G M D x k
  | step {x k i y j} : Reach G M D x k → Sta G M x k → (k = false → Mvmproof.read64 M (UInt64.ofNat x) &&& 255 ∉ leafs) → 8 * i < szs M x k → Isp G M (Mvmproof.read64 M (UInt64.ofNat (x + 8 * i))) y j → Reach G M D y j

/-- The roots: this thread's, and the waiting coroutines'. -/
def Rts0 (C : Rcx) (c : Nat) : Prop := C.RA C.bp c ∨ C.RD c
/-- The same with the roots, what can be reached, and the bytes that stay: all that are none of the rest. -/
def fill (C : Rcx) : Rcx := { C with
  G := { C.G with P := Reach C.G C.M0 (Rts0 C) }
  D := Rts0 C
  K := fun a => a < 2 ^ 64 ∧ ¬ C.G.H a ∧ ¬ C.G.In a ∧ ¬ C.W a ∧ Mvmproof.Off C.sp 14 a ∧ ∀ c, Rts0 C c → ¬ (c ≤ a ∧ a < c + 8) }
def Fxd.coll (code : List UInt8) (base A : Nat) (d : Dm) (m0 : X) : Rcx := fill (K.coll0 S code base A d m0)

/-- **What is still asked of each call** of the collector, by `i` at `m0`. -/
structure Need (d : Dm) (i : ι) (m0 : X) : Prop where
  /-- its stack pointer is a multiple of 8, and there is room for what the collector pushes; its bases are its own; the limit is not 0 -/
  sp : (m0.reg 4).toNat % 8 = 0 ∧ S.Y.lo i + 280 ≤ (m0.reg 4).toNat
  sb : m0.sb = S.sb i
  r14 : m0.reg 14 ≠ 0
  /-- each entry of the coroutines' table is free, or that of another computation that waits; its handlers are not more than its window has room for -/
  tab : ∀ k, k < 64 → Mvmproof.read64 m0.mem (S.ct + UInt64.ofNat (48 * k)) = 0 ∨ ∃ j, j ≠ i ∧ S.id j = UInt64.ofNat (2 * k) ∧ (∃ s, S.Y.par j m0.mem = some s) ∧ Mvmproof.read64 m0.mem (S.ct + UInt64.ofNat (48 * k) + 24) = S.Y.fs j ∧
    Mvmproof.read64 m0.mem (S.ct + UInt64.ofNat (48 * k) + 32) = 0 ∧ (Mvmproof.read64 m0.mem (S.Y.fs j + 0x10000400)).toNat ≤ 512
  /-- what the computations have bound is where it was at the start -/
  bnd : ∀ j c, Bnw m0.mem (bwin K.d60 (S.Y.fs j)) c → K.Zb j c
  /-- the word above a stack's top points to nothing -/
  last : ∀ j c, c % 8 = 0 → S.tpn j ≤ c → c < S.Y.hi j → Npt S.Hb (Mvmproof.read64 m0.mem (UInt64.ofNat c))
  /-- the CAR of no cons looks as if the cons had been copied: its low four bits are not all 1, or it is no address in one of the spaces -/
  fw : ∀ x, Gcp.Mo S.G.bm m0.mem x true → Mvmproof.read64 m0.mem (UInt64.ofNat x) &&& 15 = 15 → ¬ K.Hz (Mvmproof.read64 m0.mem (UInt64.ofNat x)).toNat
  /-- what can be reached fits, and something can be allocated after it -/
  fits : ∀ code base A L p, Cps (K.coll S code base A d m0).G (K.coll S code base A d m0).M0 L p → p < K.ts d + K.n - rsv K.n
end
end Mvmproof.Co
