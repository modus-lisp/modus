import Mvmproof.Spec

/-!
# Is the heap ready where the program starts?

`Snap`: a process stopped at the entry of a function, its memory and what a collection goes by.  `Snap.ok` looks whether the heap is ready there, nothing having been made yet: what
`Ready` asks, as numbers, on what is in memory.  `Proofs/Start.lean` shows that yes means `Ready`, and `readycheck` asks it of the CLI's own memory.
-/
namespace A64proof.Start
open Mvmproof

structure Snap where
  M : Nat → UInt8
  /-- the lowest byte of the stack that the run may use; its end is in memory -/
  lo : Nat
  va : UInt64
  vl : UInt64
  tp : UInt64

/-- From one byte to before another. -/
abbrev Iv := Nat × Nat
/-- Apart. -/
def dj (a b : Iv) : Bool := decide (a.2 ≤ b.1 ∨ b.2 ≤ a.1)
def pw : List Iv → Bool
  | [] => true
  | a :: l => l.all (dj a) && pw l
def cross (l l' : List Iv) : Bool := l.all fun a => l'.all (dj a)
def wd (a : UInt64) : Iv := (a.toNat, a.toNat + 8)

/-- `n` bytes from `a` on are 0. -/
def zr (M : Nat → UInt8) (a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => if M a = 0 then zr M (a + 1) n else false

namespace Snap
variable (s : Snap)

/-- The number in a word that has it twice. -/
def w (a : UInt64) : UInt64 := sarW (read64 s.M a) 1
def pb : Nat := (s.w 0x10000E00).toNat
def b : Nat := (s.w 0x10000E18).toNat
def c : Nat := (s.w 0x10000E40).toNat
def fr : Nat := (s.w 0x10000040).toNat
def ts : Nat := (s.w 0x10000048).toNat
def sz : Nat := (s.w 0x10000050).toNat
def hi : Nat := (s.w 0x10000058).toNat
def te : Nat := s.ts + s.sz
def len : Nat := (s.te - s.pb) / 128 + 8
/-- The window of the bindings. -/
def hb : UInt64 := if s.tp = 0 then read64 s.M 268438880 >>> 8 <<< 8 else s.tp

/-- The system's addresses. -/
def sys : List Iv := [(0x10000CE0, 0x10000CF8), (0x10000DB8, 0x10000DBC), (0x10000E00, 0x10000E08), (0x10000E18, 0x10000E20), (0x10000E40, 0x10000E48),
  (s.tp.toNat + 0x10000180, s.tp.toNat + 0x10000198), (s.tp.toNat + 0x10010000, s.tp.toNat + 0x10010FF8), (s.tp.toNat + 0x1000FFF0, s.tp.toNat + 0x1000FFF8), (s.tp.toNat + 0x10000C10, s.tp.toNat + 0x10000C28)]
/-- The heap, the two bitmaps, the stack with what the collector has below it, and low memory. -/
def big : List Iv := [(s.fr, s.te), (s.b, s.b + s.len), (s.c, s.c + s.len), (s.lo - 320, s.hi + 1)]
def low : Iv := (0x10000000, 0x10001000)
/-- The collector's words (`kwL`), the config words, the roots that are always there. -/
def kwsAt (hb : UInt64) : List UInt64 := [0x10005628 + s.tp, 0x10000EE0, 0x1000FF00, 0x10000040, 0x10000048, 0x10000060, 0x1000FF08, 0x1000FF10, 0x1000FF18, 0x1000FF20, 0x1000FF28,
  0x10000DA8, 0x10000EF0, 0x10000FF8, 0x10000F08, 0x10005630 + s.tp, 0x10000050, 0x10000058, 0x10000E00, 0x10000E18, 0x10000E40, 0x10000C88,
  0x10000FC8, 0x13080, 0x13088, 0x10000068, 268435600 + s.tp, 268438880, 268435456 + hb + 3160, 268435456 + hb + 3168, 0x10000CC8]
def kws : List UInt64 := s.kwsAt s.hb
def cfg : List UInt64 := [0x10000E00, 0x10000E18, 0x10000E40]
def fix : List UInt64 := [0x10000FA0, 0x10000FB0, 0x10000080, 0x10000088, 0x10000148, 0x10000170, 0x10000FD0, 0x10000D88]

/-- The spaces, the allocation pointer and its limit, the stack. -/
def Nums : Prop :=
  0 < s.fr ∧ s.pb ≤ s.fr ∧ s.fr + s.sz ≤ s.ts ∧ s.te < 2 ^ 63 ∧ s.b + s.len < 2 ^ 63 ∧ s.c + s.len < 2 ^ 63 ∧ 7 ≤ s.b ∧ 7 ≤ s.c ∧
  s.pb % 16 = 0 ∧ s.fr % 16 = 0 ∧ s.ts % 16 = 0 ∧ (s.fr - s.pb) % 128 = 0 ∧ (s.ts - s.pb) % 128 = 0 ∧ s.sz % 128 = 0 ∧
  s.fr ≤ s.va.toNat ∧ s.va.toNat ≤ s.fr + s.sz ∧ s.va.toNat % 16 = 0 ∧ s.vl.toNat + min (s.sz / 16) 0x1000000 ≤ s.fr + s.sz ∧
  320 ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi % 8 = 0 ∧ s.hi < 2 ^ 63 ∧ s.tp.toNat < 2 ^ 63 ∧ 0 < s.sz ∧ s.vl ≠ 0
instance : Decidable s.Nums := by unfold Nums; infer_instance

/-- The words that are 0: no card table, one thread, no old space, nobody collecting. -/
def zeros : List UInt64 := [0x10000CE0, 0x10000DA8, 0x10000EE0, 0x10000EF0, 0x10000FF8, 0x10000F08, 0x10005630 + s.tp, 0x10000D88, 0x10000CC8, 0x10000FC8, 0x10000C88, 0x10000068]

/-- What is asked of the collector's words. -/
def partsK (k : List UInt64) : List (String × Bool) := [
  ("the collector's words end in memory", k.all fun a => decide (a.toNat + 8 < 2 ^ 64)),
  ("the collector's words apart from each other", pw (k.map wd)),
  ("the collector's words apart from the big ones", cross (k.map wd) s.big),
  ("the collector's words are none of the system's", k.all fun a => cfg.contains a || s.sys.all (dj (wd a))),
  ("those it writes, too", cross ((k.take 11).map wd) s.sys),
  ("the roots apart from all of these", cross (fix.map wd) (s.big ++ s.sys ++ k.map wd))]
/-- What is looked at, one after the other, with its name. -/
def parts : List (String × Bool) := [
  ("the spaces, the limit and the stack", decide s.Nums),
  ("words that are 0", s.zeros.all fun a => read64 s.M a == 0),
  ("no values beyond the first, no bindings", !slt 0 (s.w (268435600 + s.tp) + 18446744073709551615) && (s.hb == 0 || !slt 0 (s.w (268435456 + s.hb + 3160)))),
  ("heap, bitmaps, stack and low memory apart", pw (low :: s.big)),
  ("the system's words apart from those", cross s.sys s.big),
  ("the handlers' words apart from the config words", cross (s.sys.take 5) (s.sys.drop 5))  ] ++ s.partsK s.kws ++ [
  ("no object marked", zr s.M s.b s.len),
  ("no cons marked", zr s.M s.c s.len)]
def ok : Bool := s.parts.all (·.2)

/-! ## When the program binds

The first thread's bindings get a block of their own when the program sets the word at 0x10000D60: the block's distance from 0x10000000, with a flag in the low byte.  `n` bindings fit at `at_`,
16 bytes each, a symbol's key and a value. -/

/-- The 16 values beyond the first, and the bindings. -/
def cells (hb : UInt64) (n : Nat) : List Iv := [(s.tp.toNat + 0x10000098, s.tp.toNat + 0x10000118), (hb.toNat + 0x10001000, hb.toNat + 0x10001000 + 16 * n)]
def partsB (hb : UInt64) (n : Nat) : List (String × Bool) := [
  ("a window for the bindings", decide (hb ≠ 0 ∧ hb.toNat < 2 ^ 62 ∧ hb.toNat % 8 = 0 ∧ s.tp.toNat < 2 ^ 62 ∧ s.tp.toNat % 8 = 0 ∧ n < 2 ^ 32)),
  ("values and bindings apart from heap, bitmaps and stack", cross (s.cells hb n) s.big),
  ("and from the system's words", cross (s.cells hb n) s.sys),
  ("and from the collector's, as they are now", cross ((s.cells hb n).take 1) (s.kws.map wd)),
  ("and with the bindings there", cross (s.cells hb n) ((s.kwsAt hb).map wd))] ++ s.partsK (s.kwsAt hb)
/-- The bindings' block can be at `hb`, with up to `n` of them. -/
def bindOk (hb : UInt64) (n : Nat) : Bool := (s.partsB hb n).all (·.2)
end Snap
end A64proof.Start
