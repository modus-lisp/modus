import A64proof.Emit

/-!
# The shared-store guard's routine

Around a store of a tagged word the process with more than one thread calls it, with the value in x10 and the object it goes into in x11
(`a64-emit-shared-store-guard-sub`).  A thread that is not the main one (its TPIDR_EL0 is not 0) may have a heap of its own: two
semispaces, whose addresses and size are in three words of its window (`gwin`).  Another thread must not see an object in it.  So when the value
is a pointer into this thread's own heap and the object is not in it, the store is refused: the routine writes where it was called from and a 1 to
two more words of the window, and comes to the word 0, which the CPU does not have (`refMem`).  Else it returns, with scratch registers changed (`Pass`).
-/

namespace A64proof
open Mvmproof

/-- The guard's gate word: 4 bytes, 0 when the process has one thread. -/
def thr : UInt64 := 0x10000DB8

/-- The routine's words: up to the word 0, the refusal, and then its `ret`. -/
def guardSub : List UInt32 :=
  [0xAA1E03E9, 0x9136E24C, 0xB940018C, 0xB40004AC,              -- x9 := x30; one thread: ret
   0xD28000AC, 0x8A0C014C, 0xF100059F, 0x54000421,              -- the value is no heap object: ret
   0xD53BD04C, 0xB40003EC,                                      -- the main thread: ret
   0xD53BD04D, 0xD28A080C, 0xF2A2000C, 0x8B0D018C, 0xA940398D, 0xF940098F,  -- x13, x14, x15: the semispaces, their size
   0xD344FD4A, 0xD37CED4A, 0xCB0D014C, 0xEB0F019F, 0x54000083, 0xCB0E014C, 0xEB0F019F, 0x54000222,  -- the value in neither: ret
   0xD344FD6B, 0xD37CED6B, 0xCB0D016C, 0xEB0F019F, 0x54000183, 0xCB0E016C, 0xEB0F019F, 0x54000123,  -- the object in one: ret
   0xD53BD04D, 0xD28A080C, 0xF2A2000C, 0x8B0D018C, 0xF9001189, 0xD280002D, 0xF9000D8D,
   0x00000000, 0xD65F03C0]

/-- The `bl` at word `i` goes over `k` words to the routine `t`. -/
def CallTo (code : List UInt32) (base i : Nat) (k : Int) (t : List UInt32) : Prop :=
  (-2 ^ 25 ≤ k ∧ k < 2 ^ 25) ∧ ∃ s : Nat, (i : Int) + k = s ∧ t <+: code.drop s ∧ base + 4 * (s + t.length) < 2 ^ 64

/-- The thread's words for the guard: its semispaces' addresses, their size, a mark that a store was refused, and the site's address. -/
def gwin (tp : UInt64) : UInt64 := 0x10005040 + tp

/-- A tagged pointer without its tag. -/
def unt (v : UInt64) : UInt64 := (v >>> (4 : UInt64)) <<< (4 : UInt64)

/-- The object `v` is in this thread's own heap. -/
def Mine (M : Nat → UInt8) (tp v : UInt64) : Prop :=
  (unt v - read64 M (gwin tp)).toNat < (read64 M (gwin tp + 16)).toNat ∨ (unt v - read64 M (gwin tp + 8)).toNat < (read64 M (gwin tp + 16)).toNat

instance (M : Nat → UInt8) (tp v : UInt64) : Decidable (Mine M tp v) := by unfold Mine; infer_instance

/-- The routine returns: one thread; or no pointer to a heap object (bit 0 set, bit 2 not); or the main thread;
or the value is not this thread's own, or it goes into an object that is. -/
def Pass (M : Nat → UInt8) (tp v t : UInt64) : Prop :=
  readZ M thr 4 = 0 ∨ v &&& 5 ≠ 1 ∨ tp = 0 ∨ ¬ Mine M tp v ∨ Mine M tp t

instance (M : Nat → UInt8) (tp v t : UInt64) : Decidable (Pass M tp v t) := by unfold Pass; infer_instance

/-- Memory after a refusal: the site's address and the mark. -/
def refMem (M : Nat → UInt8) (tp site : UInt64) : Nat → UInt8 := write64 (write64 M (gwin tp + 32) site) (gwin tp + 24) 1

/-- How many words an operand's load is: 1 for V14 and V15, which are in the frame. -/
def enL (v : Nat) : Nat := if (phys v).isSome then 0 else 1

theorem enL_eq [Loc] (v sc : Nat) : (ensureSrc v sc).1.length = enL v := by
  unfold ensureSrc enL; cases phys v <;> rfl

/-- The words of a tagged store up to the one behind the guard's call. -/
def gEnd : Op → Nat
  | .setcar d r | .setcdr d r | .aset d _ r => enL r + enL d + 6
  | .objSet d _ r => enL r + (enL r + enL d + 6)
  | _ => 0

/-- The value a tagged store puts into an object, and the object. -/
def pairOf (r : Nat → UInt64) : Op → Option (UInt64 × UInt64)
  | .setcar d q | .setcdr d q | .objSet d _ q | .aset d _ q => some (r q, r d)
  | _ => none

end A64proof
