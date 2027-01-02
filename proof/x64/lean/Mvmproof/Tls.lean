import Mvmproof.Emit

/-!
# The thread's window words

With the per-thread window on (the hosted CLI), the calling convention's two words live in the
thread's window, `fs:`-relative: the nargs slot (`:set-nargs`, `:get-nargs`; a dword) at
`#x10000150` and the multiple-value count (`:set-mv-count`; a tagged word) at `#x10000090`.  The
spec has them in its memory at the window base `fs` (the environment's) plus those offsets, as
the interpreter has the MV count at `#x10000090` (and its nargs in a state field).

The CPU's own words (`:percpu-ref`, `:percpu-set`) are the same with the GS base; and here too
are `:atomic-xchg`, an exchange of a register with a word of the program's (one thread's run, so
no other's store comes between), `:fence`, which one thread does not see, and `:sap-addr`.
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
  /-- `(percpu-ref Vd off)`: the word at `gs + off` -/
  | cpuRef (d off : Nat)
  /-- `(percpu-set off Vs)` -/
  | cpuSet (off v : Nat)
  /-- `(atomic-xchg Vd Va Vs)`: Vd gets the word at `Va`, that gets `Vs` -/
  | xchg (d a v : Nat)
  /-- `(sap-addr Vd Vs)`: the address a system-area pointer holds, as a fixnum -/
  | sapAddr (d s : Nat)
  /-- `(fence)` -/
  | fence
  deriving Inhabited, DecidableEq

def TOp.ok : TOp → Prop
  | .setNargs n | .setMv n => n < 256
  | .getNargs d => okReg d
  | .load d a w => okReg d ∧ okReg a ∧ w < 4
  | .store a v w => okReg a ∧ okReg v ∧ w < 4
  | .cpuRef d off => okReg d ∧ off < 65536
  | .cpuSet off v => okReg v ∧ off < 65536
  | .xchg d a v => okReg d ∧ okReg a ∧ okReg v
  | .sapAddr d s => okReg d ∧ okReg s
  | .fence => True

/-- The vregs it reads. -/
def TOp.uses : TOp → List Nat
  | .load _ a _ => [a]
  | .store a v _ | .xchg _ a v => [a, v]
  | .cpuSet _ v => [v]
  | .sapAddr _ s => [s]
  | _ => []

/-- The bytes it reads or writes, in state `s`: address, count. -/
def TOp.span (fs gs : UInt64) (s : S) : TOp → UInt64 × Nat
  | .setNargs _ | .getNargs _ => (fs + nargsA, 4)
  | .setMv _ => (fs + mvA, 8)
  | .load _ a w | .store a _ w => (fs + s.reg a, 2 ^ w)
  | .cpuRef _ off | .cpuSet off _ => (gs + UInt64.ofNat off, 8)
  | .xchg _ a _ => (s.reg a, 8)
  | .sapAddr _ p => (s.reg p - 1, 8)
  | .fence => (0, 0)

/-- What it does, the window at `fs`, the CPU's words at `gs`. -/
def stepT (fs gs : UInt64) (s : S) : TOp → S
  | .setNargs n => { s with mem := writeN s.mem (fs + nargsA) (UInt64.ofNat n) 4 }
  | .setMv n => { s with mem := writeN s.mem (fs + mvA) (UInt64.ofNat (2 * n)) 8 }
  | .getNargs d => (s.set d (readZ s.mem (fs + nargsA) 4 <<< 1)).clobber
  | .load d a w => s.set d (readZ s.mem (fs + s.reg a) (2 ^ w))
  | .store a v w => { s with mem := writeN s.mem (fs + s.reg a) (s.reg v) (2 ^ w) }
  | .cpuRef d off => s.set d (readZ s.mem (gs + UInt64.ofNat off) 8)
  | .cpuSet off v => { s with mem := writeN s.mem (gs + UInt64.ofNat off) (s.reg v) 8 }
  | .xchg d a v => { s.set d (readZ s.mem (s.reg a) 8) with mem := writeN s.mem (s.reg a) (s.reg v) 8 }
  | .sapAddr d p => (s.set d (readZ s.mem (s.reg p - 1) 8 <<< 1)).clobber
  | .fence => s

/-- The vregs unknown after it: `:get-nargs` goes through RAX, so VR is lost; so does a load
whose destination or address is spilled (`:load`'s set). -/
def kT (o : TOp) (K : Nat → Bool) : Nat → Bool :=
  match o with
  | .getNargs d => fun v => if v = d then false else K v || v == 16
  | .load d a _ => fun v => (K v && v != d) || ((spilled d || spilled a) && v == 16 && v != d)
  | .cpuRef d _ => fun v => (K v || (spilled d && v == 16)) && v != d
  | .cpuSet _ s => fun v => K v || (spilled s && v == 16)
  | .xchg d _ _ | .sapAddr d _ => fun v => (K v || v == 16) && v != d
  | _ => K

/-- `emit-xchg-mem-reg base s` -/
def eXchgM (base s : Nat) : List UInt8 := [rexW s base, 0x87] ++ memEnc s base 0

/-- `:atomic-xchg` up to the old word in RAX. -/
def xchgT (a v : Nat) : List UInt8 :=
  if phys a = some 0 ∧ phys v ≠ some 0 then
    ePush 13 ++ (loadV a 13 ++ (loadV v 0 ++ eXchgM 13 0)) ++ ePop 13
  else loadV v 0 ++
    (match phys a with
     | some p => eXchgM p 0
     | none => ePush 13 ++ (loadV a 13 ++ eXchgM 13 0) ++ ePop 13)

/-- `:sap-addr`'s first: the object's address, untagged, to RAX. -/
def loadSapT (s : Nat) : List UInt8 := (if phys s = none then loadV s 0 else []) ++ eLea 0 ((phys s).getD 0) (-9)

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
  | .cpuRef d off => ([0x65, rexW (dest d) 0, 0x8B, modrm 0 (dest d) 4, 0x25] ++ le32 off) ++ storeScratch d
  | .cpuSet off v =>
    (if phys v = none then loadV v 0 else []) ++
      ([0x65, rexW ((phys v).getD 0) 0, 0x89, modrm 0 ((phys v).getD 0) 4, 0x25] ++ le32 off)
  | .xchg d a v => xchgT a v ++ storeV d 0
  | .sapAddr d s => loadSapT s ++ eLoadM 0 0 8 ++ eAlu 0x01 0 0 ++ (eMovRR (dest d) 0 ++ storeScratch d)
  | .fence => [0x0F, 0xAE, 0xF0]

/-- The bare build's (`emit-tls-prefix` off): the calling convention's words where they are, no FS before them.
(Its code has no window `load` or `store`.) -/
def emitTb : TOp → List UInt8
  | .setNargs n => (emitT (.setNargs n)).tail
  | .setMv n => (emitT (.setMv n)).tail
  | .getNargs d => (emitT (.getNargs d)).tail
  | o => emitT o

end Mvmproof
