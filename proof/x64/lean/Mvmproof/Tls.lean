import Mvmproof.Emit

/-!
# The thread's window words

With the per-thread window on (the hosted CLI), the calling convention's two words live in the
thread's window, `fs:`-relative: the nargs slot (`:set-nargs`, `:get-nargs`; a dword) at
`#x10000150` and the multiple-value count (`:set-mv-count`; a tagged word) at `#x10000090`.  The
spec has them in its memory at the window base `fs` (the environment's) plus those offsets, as
the interpreter has the MV count at `#x10000090` (and its nargs in a state field).
-/
namespace Mvmproof

def nargsA : UInt64 := 0x10000150
def mvA : UInt64 := 0x10000090

inductive TOp where
  /-- `(set-nargs n)`, `n` the imm8 -/
  | setNargs (n : Nat)
  /-- `(set-mv-count n)`: the word `2n` (a fixnum) -/
  | setMv (n : Nat)
  /-- `(get-nargs Vd)`: the nargs dword, as a fixnum -/
  | getNargs (d : Nat)
  deriving Inhabited, DecidableEq

def TOp.ok : TOp → Prop
  | .setNargs n | .setMv n => n < 256
  | .getNargs d => okReg d

/-- The window bytes it reads or writes: offset, count. -/
def TOp.span : TOp → UInt64 × Nat
  | .setNargs _ | .getNargs _ => (nargsA, 4)
  | .setMv _ => (mvA, 8)

/-- What it does, the window at `fs`. -/
def stepT (fs : UInt64) (s : S) : TOp → S
  | .setNargs n => { s with mem := writeN s.mem (fs + nargsA) (UInt64.ofNat n) 4 }
  | .setMv n => { s with mem := writeN s.mem (fs + mvA) (UInt64.ofNat (2 * n)) 8 }
  | .getNargs d => (s.set d (readZ s.mem (fs + nargsA) 4 <<< 1)).clobber

/-- The vregs unknown after it: `:get-nargs` goes through RAX, so VR is lost. -/
def kT (o : TOp) (K : Nat → Bool) : Nat → Bool :=
  match o with
  | .getNargs d => fun v => if v = d then false else K v || v == 16
  | _ => K

/-- The translator's code (`emit-tls-prefix` on). -/
def emitT : TOp → List UInt8
  | .setNargs n => [0x64, 0xC7, 0x04, 0x25] ++ le32 0x10000150 ++ le32 n
  | .setMv n => [0x64, 0x48, 0xC7, 0x04, 0x25] ++ le32 0x10000090 ++ le32 (2 * n)
  | .getNargs d => [0x64, 0xA1] ++ le64 nargsA ++ eShImm 4 0 1 ++
      (if dest d = 0 then [] else eMovRR (dest d) 0) ++ storeScratch d

end Mvmproof
