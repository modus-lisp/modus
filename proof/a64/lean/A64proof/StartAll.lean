import A64proof.Start
import Std.Data.HashSet

/-!
# Is all ready where the first thread's space is collected, other threads stopped?

`SnapA`: a process at the call of the collector, threads having been started; its memory, its registers, and a set of objects.  `SnapA.okS` looks whether what `ReadyS` and `FitS` ask is so there: the heap is full of objects as their marks
say, the words that the collector goes by are as it wants them and apart from all else, the other threads are stopped and their roots are where roots can be, and there is room for the set, which has all that can be got at.
`Proofs/StartAll.lean` shows that yes means that; `readycheck --all` asks it of the CLI's own memory.

Nothing is taken from whoever makes the set, nor of `pe`: the check looks whether they will do.
-/
namespace A64proof.Start
open Mvmproof

/-! ## Marks and objects -/

/-- The spaces, the lock arena and the bitmaps, as `Geo` has them. -/
structure Sp where
  (pb pe b c lo hi ts te la lb : Nat)
def Sp.len (g : Sp) : Nat := (g.pe - g.pb) / 128 + 8

/-- The bit of the bitmap at `b`. -/
def bt (M : Nat → UInt8) (b pb y : Nat) : Bool := (M (b + (y - pb) / 16 / 8)).toNat.testBit ((y - pb) / 16 % 8)
/-- The types of the objects of plain bytes. -/
def lfs : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 49, 96, 100, 101, 102]
/-- The size of an object with first word `h`. -/
def oz (k : Bool) (h : Nat) : Nat :=
  if k then 16 else if h % 256 = 17 ∨ h % 256 = 19 then (h / 256 + 31) / 16 * 16
  else if h % 256 = 18 ∨ h % 256 = 21 ∨ h % 256 = 23 then (4 * (h / 256) + 31) / 16 * 16 else (8 * (h / 256) + 31) / 16 * 16
/-- Word `i` of such an object is one that the collector looks at. -/
def lk (k : Bool) (h i : Nat) : Bool := k || (!lfs.contains (h % 256) && decide (2 ≤ i ∧ i < 2 + h / 256))

/-- In the `n` times 16 bytes from `x` on: where an object is marked there is one, that ends by `top`, none in another, the first from `f` on; and no first word looks like a forward. -/
def wk (M : Nat → UInt8) (g : Sp) (top : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, x, f =>
    if bt M g.b g.pb x then
      let h := (read64 M (UInt64.ofNat x)).toNat
      let z := oz (bt M g.c g.pb x) h
      if f ≤ x ∧ x + z ≤ top ∧ ¬ (h % 16 = 15 ∧ ((g.ts ≤ h ∧ h < g.te) ∨ (g.lo ≤ h ∧ h < g.hi))) then wk M g top n (x + 16) (x + z) else false
    else wk M g top n (x + 16) f
/-- No mark there. -/
def zb (M : Nat → UInt8) (b pb : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, x => if bt M b pb x then false else zb M b pb n (x + 16)

/-- Where it is, how long, a cons or not. -/
abbrev Obj := Nat × Nat × Bool
/-- The objects from `a` to `e`, one after the other. -/
def wl (M : Nat → UInt8) (g : Sp) (e : Nat) : Nat → Nat → List Obj
  | 0, _ => []
  | n + 1, a => if a < e then
      let k := bt M g.c g.pb a
      let z := oz k (read64 M (UInt64.ofNat a)).toNat
      (a, z, k) :: wl M g e n (a + z) else []
/-- They fill it. -/
def lay : Nat → List Obj → Nat → Bool
  | a, [], e => a == e
  | a, o :: L, e => o.1 == a && decide (0 < o.2.1) && lay (a + o.2.1) L e
/-- Their words that are looked at. -/
def roL (M : Nat → UInt8) (L : List Obj) : List Nat :=
  L.flatMap fun o => ((List.range o.2.1).filter fun i => decide (8 * i < o.2.1) && lk o.2.2 (read64 M (UInt64.ofNat o.1)).toNat i).map fun i => o.1 + 8 * i
/-- Their first words, but for conses. -/
def hdL (L : List Obj) : List UInt64 := (L.filter fun o => !o.2.2).map fun o => UInt64.ofNat o.1

/-! ## Values and bindings in the window at `z` -/

def nS (s : UInt64) : Nat := if slt 0 s then s.toNat else 0
section
variable (M : Nat → UInt8) (z : UInt64)
def xwS : UInt64 := sarW (read64 M (268435600 + z)) 1 + 18446744073709551615
def xnS : Nat := if slt 16 (xwS M z) then 0 else nS (xwS M z)
def hbS : UInt64 := if z = 0 then read64 M 268438880 >>> 8 <<< 8 else z
def hnS : Nat := if hbS M z = 0 then 0 else nS (sarW (read64 M (268435456 + hbS M z + 3160)) 1)
def hsS : UInt64 := if sarW (read64 M (268435456 + hbS M z + 3168)) 1 = 0 then 268435456 + hbS M z + 3192 else sarW (read64 M (268435456 + hbS M z + 3168)) 1 + 8
def rxL : List Nat := (List.range (xnS M z)).map fun i => (268435608 + z + UInt64.ofNat (8 * i)).toNat
def rbL : List Nat :=
  let h := hsS M z
  (List.range (hnS M z)).map fun i => (h + UInt64.ofNat (16 * i)).toNat
end

/-! ## The process -/

/-- A memory in a box, so that it is made once and not at each byte. -/
structure Mb where
  f : Nat → UInt8
  n : Nat

structure SnapA extends Snap where
  sp : UInt64
  reg : Nat → UInt64
  /-- up to where the bitmaps are taken to say something -/
  pe : Nat
  /-- the objects that count for the room -/
  S : Std.HashSet Nat

namespace SnapA
variable (s : SnapA)

/-- The CPU's block, its number, the space's block, the thread table, its part with the records, the band of the pieces and the arena. -/
def cb : UInt64 := read64 s.M (0x1000FFE8 + s.tp)
def cpu : UInt64 := read64 s.M (s.cb + 16)
def rb : UInt64 := read64 s.M (0x10000F08 + s.cpu <<< (2 : Nat).toUInt64)
def da : UInt64 := read64 s.M 0x10000DA8
def tb : UInt64 := s.da + 0x13000
def ac : UInt64 := read64 s.M (s.da + 0x13058)
/-- The arena is in use, so it will be emptied. -/
def arU : Prop := readZ s.M 0x10000DC0 4 = 0 ∧ s.ac ≠ 0 ∧ read64 s.M (s.ac + 0xBC00) ≠ 0 ∧ (read64 s.M (s.ac + 0xBC00)).toNat < (read64 s.M (s.ac + 0xBC08)).toNat
instance : Decidable s.arU := by unfold arU; infer_instance
def g : Sp :=
  { pb := s.pb, pe := s.pe, b := s.b, c := s.c, lo := s.fr, hi := s.fr + s.sz, ts := s.ts, te := s.te,
    la := if s.arU then (read64 s.M (s.ac + 0xBC00)).toNat else s.te, lb := if s.arU then (read64 s.M (s.ac + 0xBC08)).toNat else s.te }
/-- Memory when the first root is looked at, as far as the others' roots go by it: the arena's bounds have been put aside. -/
def Ab : Mb :=
  if s.arU then .mk (write64 (write64 (write64 (write64 s.M (s.da + 0x130C0) 0) (s.da + 0x13088) 0) (s.da + 0x13080) (read64 s.M (s.ac + 0xBC00))) (s.da + 0x13088) (read64 s.M (s.ac + 0xBC08))) 0
  else .mk (write64 (write64 s.M (s.da + 0x130C0) 0) (s.da + 0x13088) 0) 0
def A : Nat → UInt8 := s.Ab.f

/-! ### The others -/

/-- Word `d` of record `k`. -/
def rwd (k : Nat) (d : UInt64) : UInt64 := UInt64.ofNat (128 * k) + s.tb + d
def r (a : UInt64) : UInt64 := read64 s.A a
/-- Record `k` is that of a thread that is stopped. -/
def act (k : Nat) : Prop := (UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 ≠ s.cpu + 2 ∧ s.r (s.rwd k 360) ≠ 0 ∧ s.r (s.rwd k 360) ≠ 3
instance (k : Nat) : Decidable (s.act k) := by unfold act; infer_instance
def win (k : Nat) : UInt64 := s.r (s.rwd k 312)
/-- The pieces. -/
def np : Nat := (s.r (s.tb + 96)).toNat
def pwd (j : Nat) : UInt64 := s.r (s.tb + 88) + 40960 + UInt64.ofNat j <<< (6 : Nat).toUInt64
def ps (j : Nat) : UInt64 := sarW (s.r (s.pwd j)) 1
def pq (j : Nat) : UInt64 := sarW (s.r (s.pwd j + 48)) 1
def PL (j : Nat) : List Obj := if s.ps j = 0 then [] else wl s.Ab.f s.g (s.pq j).toNat ((s.pq j).toNat - (s.ps j).toNat) (s.ps j).toNat
/-- The arena is not emptied, so it is looked at. -/
def anA : Prop := s.r (s.tb + 136) = 0 ∧ s.r (s.r (s.tb + 88) + 48128) ≠ 0
instance : Decidable s.anA := by unfold anA; infer_instance
def a0 : Nat := (s.r (s.r (s.tb + 88) + 48128)).toNat
def a1 : Nat := (s.r (s.r (s.tb + 88) + 48136)).toNat
def AL : List Obj := if s.anA then wl s.Ab.f s.g s.a1 (s.a1 - s.a0) s.a0 else []

/-- Where the others' roots are. -/
def otL : List Nat :=
  ((List.range 16).flatMap fun k => if s.act k then
      ((List.range ((s.r (s.rwd k 376)).toNat - (s.r (s.rwd k 368)).toNat)).filter fun i => decide ((s.r (s.rwd k 368)).toNat + 8 * i < (s.r (s.rwd k 376)).toNat)).map (fun i => (s.r (s.rwd k 368)).toNat + 8 * i) ++
        (rxL s.Ab.f (s.win k) ++ rbL s.Ab.f (s.win k)) else []) ++
  (((List.range s.np).flatMap fun j => if s.ps j = 0 then [] else roL s.Ab.f (s.PL j)) ++ (if s.anA then roL s.Ab.f s.AL else []))
/-- The words that say so, but for those with the arena's bounds. -/
def kpL : List UInt64 :=
  [s.cpu <<< (6 : Nat).toUInt64 + s.tb + 376, s.tb + 96, s.tb + 88, s.tb + 200] ++ ((List.range 16).map (fun k => s.rwd k 360) ++
  (((List.range 16).flatMap fun k => if s.act k then [s.rwd k 368, s.rwd k 376, s.rwd k 312, 268435600 + s.win k] ++ ((if s.win k = 0 then [268438880] else []) ++
      ((if hbS s.A (s.win k) = 0 then [] else [268435456 + hbS s.A (s.win k) + 3160]) ++ (if hnS s.A (s.win k) = 0 then [] else [268435456 + hbS s.A (s.win k) + 3168]))) else []) ++
  (((List.range s.np).flatMap fun j => s.pwd j :: if s.ps j = 0 then [] else (s.pwd j + 48) :: hdL (s.PL j)) ++ (if s.anA then hdL s.AL else []))))
/-- And those. -/
def koL : List UInt64 := (s.tb + 136) :: ((if s.r (s.tb + 136) = 0 then [s.r (s.tb + 88) + 48128] else []) ++ ((if s.anA then [s.r (s.tb + 88) + 48136] else []) ++ s.kpL))
/-- The caller's own roots that are not on its stack. -/
def owL : List Nat := Snap.fix.map (·.toNat) ++ (rxL s.M s.tp ++ rbL s.M s.tp)

/-! ### The collector's words -/

def kwA : List UInt64 := [0x10005628 + s.tp, 0x10000EE0, 0x1000FF00, 0x10000040, 0x10000048, 0x10000060, 0x1000FF08, 0x1000FF10, 0x1000FF18, 0x1000FF20, 0x1000FF28,
  0x10000DA8, 0x10000EF0, 0x10000FF8, 0x10000F08, 0x10005630 + s.tp, 0x10000050, 0x10000058, 0x10000E00, 0x10000E18, 0x10000E40, 0x10000C88,
  0x10000FC8, s.da + 0x13080, s.da + 0x13088, 0x10000068, 268435600 + s.tp, 268438880, 268435456 + s.hb + 3160, 268435456 + s.hb + 3168, 0x10000CC8, 0x1000FFE8 + s.tp, s.cb + 16, s.da + 0x13050]
/-- Those that only a collection for all writes, and those that only it reads. -/
def xwA : List UInt64 := [s.da + 0x130C0, 0x10000070, 0x10000078, 0x10005010 + s.tp, s.ac + 48136] ++ (List.range 32).map fun j => s.ac + 47104 + UInt64.ofNat (64 * (j / 2)) + UInt64.ofNat (48 + 8 * (j % 2))
def xrA : List UInt64 := [0x10000DC0, s.da + 0x13058, s.ac + 0xBC00, s.da + 0x13000 + 200] ++ (List.range 16).map fun i => s.da + 0x13168 + UInt64.ofNat (128 * i)
/-- Those that are 0. -/
def zeroA : List UInt64 := [0x10000CE0, 0x10000EE0, 0x10000EF0, 0x10005630 + s.tp, 0x10000D88, 0x10000CC8, 0x10000FC8, 0x10000068, s.tb + 200]

/-! ### What is asked -/

/-- The spaces, the arena, the bitmaps, the stack with what the collector has below it. -/
def bigA : List Iv := [(s.fr, s.fr + s.sz), (s.ts, s.te), (s.g.la, s.g.lb), (s.b, s.b + s.g.len), (s.c, s.c + s.g.len), (s.lo - 352, s.hi + 1)]

def NumsA : Prop :=
  0 < s.ts ∧ 0 < s.fr ∧ s.pb ≤ s.fr ∧ s.fr + s.sz ≤ s.pe ∧ s.pb ≤ s.ts ∧ s.te ≤ s.pe ∧ 0 < s.g.la ∧ s.pb ≤ s.g.la ∧ s.g.la ≤ s.g.lb ∧ s.g.lb ≤ s.pe ∧
  s.pe < 2 ^ 63 ∧ s.b + s.g.len < 2 ^ 63 ∧ s.c + s.g.len < 2 ^ 63 ∧ 7 ≤ s.b ∧ 7 ≤ s.c ∧ s.pb % 16 = 0 ∧
  (s.fr - s.pb) % 128 = 0 ∧ (s.ts - s.pb) % 128 = 0 ∧ s.sz % 128 = 0 ∧ (s.g.la - s.pb) % 128 = 0 ∧ (s.g.lb - s.g.la) % 1024 = 0 ∧
  s.fr ≤ s.va.toNat ∧ s.va.toNat ≤ s.fr + s.sz ∧ s.va.toNat % 16 = 0 ∧ 0 < s.sz ∧
  352 ≤ s.lo ∧ s.lo ≤ s.sp.toNat ∧ s.sp.toNat ≤ s.hi ∧ s.sp.toNat % 8 = 0 ∧ s.hi % 8 = 0 ∧ s.hi < 2 ^ 63 ∧ s.tp.toNat < 2 ^ 63
instance : Decidable s.NumsA := by unfold NumsA; infer_instance
/-- Threads are on, the caller is on CPU 0, whose space is the first one. -/
def WhoA : Prop :=
  readZ s.M 0x10000FF8 4 ≠ 0 ∧ s.rb = 0x10000040 ∧ s.cpu = 0 ∧ s.da ≠ 0 ∧ read64 s.M (s.da + 0x13050) ≠ 0 ∧ s.tb.toNat % 4 = 0 ∧
  (s.r (s.cpu <<< (6 : Nat).toUInt64 + s.tb + 376)).toNat = s.hi ∧ s.w 0x10000C88 ≠ UInt64.ofNat s.fr ∧ s.w 0x10000C88 ≠ UInt64.ofNat s.ts
instance : Decidable s.WhoA := by unfold WhoA; infer_instance

/-- From `a` to `e` there are these. -/
def pcB (a : Nat) (L : List Obj) (e : Nat) : Bool :=
  lay a L e && decide (a % 16 = 0 ∧ e < 2 ^ 64) && L.all fun o => decide (s.pb ≤ o.1 ∧ o.1 < s.pe ∧ ¬ (s.ts ≤ o.1 ∧ o.1 < s.te))

/-- A word that points to an object points to one of the set. -/
def ptB (g : Sp) (w : Nat) : Bool :=
  let x := w / 16 * 16
  if (w % 16 = 1 ∨ w % 16 = 9) ∧ ((g.lo ≤ x ∧ x < g.hi) ∨ (g.la ≤ x ∧ x < g.lb)) then !(bt s.M g.b g.pb x && bt s.M g.c g.pb x == decide (w % 16 = 1)) || s.S.contains x else true
/-- So do the words of the object at `x`. -/
def clB (g : Sp) (x : Nat) : Bool :=
  let k := bt s.M g.c g.pb x
  let h := (read64 s.M (UInt64.ofNat x)).toNat
  (List.range (oz k h / 8)).all fun i => !lk k h i || s.ptB g (read64 s.M (UInt64.ofNat (x + 8 * i))).toNat
def szB (g : Sp) (x : Nat) : Nat := oz (bt s.M g.c g.pb x) (read64 s.M (UInt64.ofNat x)).toNat
/-- The registers that the collector saves, in order. -/
def frS : List Nat := (List.range 31).filter fun i => i ≠ 18 ∧ i ≠ 24 ∧ i ≠ 25
/-- Words of its frame that it looks at before it writes them. -/
def stl : List Nat := [4, 5, 6, 7, 26, 37]
/-- The words of the caller's stack, and those six. -/
def stL : List Nat := (stl.map fun i => s.sp.toNat - 304 + 8 * i) ++ (List.range (s.hi - s.sp.toNat)).map fun i => s.sp.toNat + 8 * i

def partsA : List (String × Bool) :=
  let ko := s.koL
  let rl := s.owL ++ s.otL
  let X := Std.HashSet.ofList ([s.da + 0x13080, s.da + 0x13088] ++ s.xwA)
  let W := Std.HashSet.ofList (s.kwA ++ (s.xwA ++ s.xrA) ++ ko)
  [
  ("the spaces, the arena, the frontier and the stack", decide s.NumsA),
  ("threads are on, and this is the first one's space", decide s.WhoA),
  ("words that are 0", s.zeroA.all fun a => read64 s.M a == 0),
  ("no other thread runs", (List.range 16).all fun k => (UInt64.ofNat k + 1) <<< (1 : Nat).toUInt64 == s.cpu + 2 || read64 s.M (s.rwd k 360) != 3),
  ("spaces, arena, bitmaps, stack and low memory apart", pw (Snap.low :: s.bigA)),
  ("the system's words apart from those", cross s.sys s.bigA),
  ("the handlers' words apart from the config words", cross (s.sys.take 5) (s.sys.drop 5)),
  ("the collector's words end in memory", (s.kwA ++ (s.xwA ++ s.xrA ++ [0x10000D88])).all fun a => decide (a.toNat + 8 < 2 ^ 64)),
  ("the collector's words apart from each other", pw ((s.kwA ++ (s.xwA ++ s.xrA ++ [0x10000D88])).map wd)),
  ("the collector's words apart from the big ones", cross ((s.kwA ++ (s.xwA ++ s.xrA)).map wd) s.bigA),
  ("the collector's words are none of the system's", (s.kwA ++ (s.xwA ++ s.xrA)).all fun a => Snap.cfg.contains a || s.sys.all (dj (wd a))),
  ("those it writes, too", cross ((s.kwA.take 11 ++ ([0x10000FC8, s.da + 0x13080, s.da + 0x13088] ++ s.xwA)).map wd) s.sys),
  ("nor those only a collection for all goes by", cross ((s.xwA ++ s.xrA).map wd) s.sys),
  ("the words that say where the others' roots are: where words can be", ko.all fun a => decide (a.toNat + 8 < 2 ^ 64)),
  ("apart from the big ones, the system's, and what the collector writes first", cross (ko.map wd) (s.bigA ++ (s.sys ++ (s.kwA.take 11 ++ [0x10000FC8]).map wd))),
  ("and what it writes last is none that is gone by the next time", s.kpL.all fun a => !X.contains a),
  ("roots are in whole words", rl.all fun c => decide (c % 8 = 0 ∧ c + 8 < 2 ^ 64)),
  ("apart from the big ones and the system's", cross (rl.map fun c => (c, c + 8)) (s.bigA ++ s.sys)),
  ("the words that are gone by are in whole words", (s.kwA ++ (s.xwA ++ s.xrA) ++ ko).all fun a => a.toNat % 8 == 0),
  ("and none is a root", rl.all fun c => !W.contains (UInt64.ofNat c)),
  ("the threads' pieces are filled with objects", (List.range s.np).all fun j => s.ps j == 0 || s.pcB (s.ps j).toNat (s.PL j) (s.pq j).toNat),
  ("the arena, if it is looked at", decide (¬ s.anA) || s.pcB s.a0 s.AL s.a1),
  ("the space: objects as marked", wk s.M s.g s.va.toNat (s.sz / 16) s.fr 0),
  ("the arena: objects as marked", wk s.M s.g s.g.lb ((s.g.lb - s.g.la) / 16) s.g.la 0),
  ("no marks from the frontier on", zb s.M s.b s.pb ((s.fr + s.sz - s.va.toNat) / 16) s.va.toNat && zb s.M s.c s.pb ((s.fr + s.sz - s.va.toNat) / 16) s.va.toNat),
  ("no marks in the other space", zb s.M s.b s.pb (s.sz / 16) s.ts && zb s.M s.c s.pb (s.sz / 16) s.ts),
  ("the set has what the roots point to", let g := s.g; rl.all fun c => s.ptB g (read64 s.M (UInt64.ofNat c)).toNat),
  ("and the registers", let g := s.g; frS.all fun i => s.ptB g (s.reg i).toNat),
  ("and the stack", let g := s.g; s.stL.all fun c => decide (s.hi ≤ c) || s.ptB g (read64 s.M (UInt64.ofNat c)).toNat),
  ("and its own objects", let g := s.g; s.S.toList.all fun x => s.clB g x),
  ("there is room for it", let g := s.g; decide ((s.S.toList.map (s.szB g)).sum ≤ s.sz))]
def okS : Bool := s.partsA.all (·.2)
end SnapA
end A64proof.Start
