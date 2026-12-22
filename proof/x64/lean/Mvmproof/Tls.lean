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
  /-- `(load Vd Va w)` with the window bit (`w + 4`): the `2^w` bytes at `fs + Va` -/
  | load (d a w : Nat)
  /-- `(store Va Vs w)` with the window bit: the low `2^w` bytes of `Vs` to `fs + Va` -/
  | store (a v w : Nat)
  deriving Inhabited, DecidableEq

def TOp.ok : TOp → Prop
  | .setNargs n | .setMv n => n < 256
  | .getNargs d => okReg d
  | .load d a w => okReg d ∧ okReg a ∧ w < 4
  | .store a v w => okReg a ∧ okReg v ∧ w < 4

/-- The vregs it reads. -/
def TOp.uses : TOp → List Nat
  | .load _ a _ => [a]
  | .store a v _ => [a, v]
  | _ => []

/-- The window bytes it reads or writes, in state `s`: offset, count. -/
def TOp.span (s : S) : TOp → UInt64 × Nat
  | .setNargs _ | .getNargs _ => (nargsA, 4)
  | .setMv _ => (mvA, 8)
  | .load _ a w | .store a _ w => (s.reg a, 2 ^ w)

/-- What it does, the window at `fs`. -/
def stepT (fs : UInt64) (s : S) : TOp → S
  | .setNargs n => { s with mem := writeN s.mem (fs + nargsA) (UInt64.ofNat n) 4 }
  | .setMv n => { s with mem := writeN s.mem (fs + mvA) (UInt64.ofNat (2 * n)) 8 }
  | .getNargs d => (s.set d (readZ s.mem (fs + nargsA) 4 <<< 1)).clobber
  | .load d a w => s.set d (readZ s.mem (fs + s.reg a) (2 ^ w))
  | .store a v w => { s with mem := writeN s.mem (fs + s.reg a) (s.reg v) (2 ^ w) }

/-- The vregs unknown after it: `:get-nargs` goes through RAX, so VR is lost; so does a load
whose destination or address is spilled (`:load`'s set). -/
def kT (o : TOp) (K : Nat → Bool) : Nat → Bool :=
  match o with
  | .getNargs d => fun v => if v = d then false else K v || v == 16
  | .load d a _ => fun v => (K v && v != d) || ((spilled d || spilled a) && v == 16 && v != d)
  | _ => K

/-- The translator's code (`emit-tls-prefix` on). -/
def emitT : TOp → List UInt8
  | .setNargs n => [0x64, 0xC7, 0x04, 0x25] ++ le32 0x10000150 ++ le32 n
  | .setMv n => [0x64, 0x48, 0xC7, 0x04, 0x25] ++ le32 0x10000090 ++ le32 (2 * n)
  | .getNargs d => [0x64, 0xA1] ++ le64 nargsA ++ eShImm 4 0 1 ++
      (if dest d = 0 then [] else eMovRR (dest d) 0) ++ storeScratch d
  | .load d a w =>
    (match phys a with
     | some _ => []
     | none => loadV a 0) ++
    (0x64 :: (match w with
     | 0 => eMovzx 0xB6 (dest d) ((phys a).getD 0)
     | 1 => eMovzx 0xB7 (dest d) ((phys a).getD 0)
     | 2 => eLoad32 (dest d) ((phys a).getD 0)
     | _ => eLoadM (dest d) ((phys a).getD 0) 0)) ++
    storeScratch d
  | .store a v w =>
    let atmp : Nat := if phys v = some 0 then 13 else 0
    (if phys a = none then ePush atmp ++ loadV a atmp else []) ++
    (if phys v = none then ePush 13 ++ loadV v 13 else []) ++
    (0x64 :: eStoreN w ((phys a).getD atmp) ((phys v).getD 13)) ++
    (if phys v = none then ePop 13 else []) ++
    (if phys a = none then ePop atmp else [])

end Mvmproof
