import A64proof.Proofs.Lift
import A64proof.SafeWords
import Mvmproof.Tls

/-!
# Slice 7: the opcodes with one more template each

`XOp` is a family: one constructor per opcode, and for each the words (`emitX`), what it does
(`stepX`), what it reads (`uses`), the bytes of the program's memory it touches (`span`), when it
may run (`pre`) and what is unknown after it (`kX`).  `Runs`, `Placed` and the image check have one
case for all of them, so another opcode costs its row in these tables and its lemma.

* `skip`: no words, or a `dmb`: `nop`, the frame-alloc and frame-free traps, `write-barrier`;
* `tls`: `set-nargs`, `get-nargs`, `set-mv-count`, `fence`, and `load`/`store` in the thread's window
  (mvmproof's `TOp` and its `stepT`; the window's base is TPIDR_EL0);
* `lic`: `li-const` (four half-words) and `fn-addr` (two): the word that is in the finished image;
* `logi`: `and-imm`, `or-imm`, `xor-imm`;
* `poll`: `yield` and `safepoint`, when no thread asks for the world to stop (when one does: `Slow.lean`);
* `chk`: `add-checked`, `sub-checked`, when the sum fits (when it does not: `Slow.lean`);
* `u8ref`, `u8set`;
* `arith`: `mul`, `div`, `mod`.  SDIV takes the tagged words, so for the last two both must be fixnums;
* `shv`: `shlv`, `sarv`, a count below 64 in a register;
* `mulc`: `mul-checked`, when the product fits (when not: `Slow.lean`);
* `addi`: `add-imm`;
* `tls (.cpuRef ..)`, `tls (.cpuSet ..)`: `percpu-ref`, `percpu-set`.  The address of the CPU's words is itself a word of the
  thread's window (`cpuA`), so both are the program's (`base`);
* `tls (.xchg ..)`: `atomic-xchg`;
* `sapAddr`, `f32ref`, `f32set`;
* `dsb` (`trap #x0302`) and `iflush` (`#x0533`, `%JIT-ICACHE-FLUSH`): the machine has no caches and one CPU, so they do nothing in it;
* `constV`: `li-const` in code made at run time: the constant is read from a vector the collector knows, whose tagged address is in the word at `r`.  Both are
  the program's memory, so a collection that moves the constants changes what is loaded;
* `safe`: `%GC-SAFE-ENTER` and `%GC-SAFE-LEAVE` (`#x0542`, `#x0543`), when no stop-the-world is armed.
-/

namespace A64proof
open Mvmproof

inductive LogK | and | or | xor
  deriving DecidableEq, Repr, Inhabited

def LogK.val : LogK → UInt64 → UInt64 → UInt64
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y

inductive ArK | mul | div | mod
  deriving DecidableEq, Repr, Inhabited

def ArK.val : ArK → UInt64 → UInt64 → UInt64
  | .mul => mulW
  | .div => divW
  | .mod => modW

/-- A fixnum's word. -/
def isFix (w : UInt64) : Prop := w.toNat % 2 = 0
instance (w : UInt64) : Decidable (isFix w) := by unfold isFix; infer_instance

inductive XOp where
  | skip (dmb : Bool)
  | tls (o : TOp)
  /-- Vd gets the word `w`, made of four half-words or two -/
  | lic (d : Nat) (w : UInt64) (four : Bool)
  | logi (k : LogK) (d a : Nat) (w : UInt64)
  /-- `off`: where its slow way is.  `park`: a `safepoint`, whose slow way ends in the collector's trap, where the thread waits -/
  | poll (off : Int) (park : Bool)
  | chk (sub : Bool) (d a b : Nat) (off : Int)
  | u8ref (d a i : Nat)
  | u8set (a i v : Nat)
  | arith (k : ArK) (d a b : Nat)
  /-- `shlv`, `sarv`: Va's word, by the fixnum in Vr -/
  | shv (right : Bool) (d a r : Nat)
  | mulc (d a b : Nat) (off : Int)
  | addi (d a : Nat) (k : Int)
  /-- `sap-addr`, `f32-ref`, `f32-set`: the 32 bits as they are, a fixnum in the register -/
  | sapAddr (d p : Nat)
  | f32ref (d a i : Nat)
  | f32set (a i v : Nat)
  | dsb
  | iflush
  | safe (out : Bool)
  | constV (d : Nat) (r : UInt64) (i : Nat)
  deriving Inhabited

instance (r : Nat) : Decidable (okReg r) := by unfold okReg; infer_instance

def r19' (off : Int) : Prop := -2 ^ 18 ≤ off ∧ off < 2 ^ 18
instance (off : Int) : Decidable (r19' off) := by unfold r19'; infer_instance

def XOp.ok : XOp → Prop
  | .skip _ => True
  | .tls (.cpuRef d off) | .tls (.cpuSet off d) => okReg d ∧ off < 32768 ∧ off % 8 = 0
  | .tls (.xchg d a v) => okReg d ∧ okReg a ∧ okReg v
  | .tls (.setNargs n) | .tls (.setMv n) => n < 256
  | .tls (.getNargs d) => okReg d
  | .tls (.load d a w) | .tls (.store d a w) => okReg d ∧ okReg a ∧ w < 4
  | .tls .fence => True
  | .lic d w four => okReg d ∧ (four = false → w.toNat < 2 ^ 32)
  | .logi _ d a _ => okReg d ∧ okReg a
  | .poll off _ => r19' off
  | .chk _ d a b off => okReg d ∧ okReg a ∧ okReg b ∧ r19' off
  | .u8ref d a i | .u8set d a i | .f32ref d a i | .f32set d a i => okReg d ∧ okReg a ∧ okReg i
  | .sapAddr d p => okReg d ∧ okReg p
  | .arith _ d a b | .shv _ d a b => okReg d ∧ okReg a ∧ okReg b
  | .mulc d a b off => okReg d ∧ okReg a ∧ okReg b ∧ r19' off
  | .addi d a _ => okReg d ∧ okReg a
  | .dsb | .iflush | .safe _ => True
  | .constV d _ i => okReg d ∧ i < 2 ^ 21

instance (o : XOp) : Decidable o.ok := by
  cases o with
  | tls o => cases o <;> (simp only [XOp.ok]; infer_instance)
  | _ => simp only [XOp.ok]; infer_instance

/-- The vregs it computes with. -/
def XOp.uses : XOp → List Nat
  | .tls o => o.uses
  | .logi _ _ a _ | .addi _ a _ | .sapAddr _ a => [a]
  | .chk _ _ a b _ | .u8ref _ a b | .f32ref _ a b | .arith _ _ a b | .shv _ _ a b | .mulc _ a b _ => [a, b]
  | .u8set a i v | .f32set a i v => [a, i, v]
  | .iflush => [0, 1]
  | .safe _ => [19]
  | _ => []

/-- It goes to the thread's window: TPIDR_EL0 has to be on it. -/
def XOp.win : XOp → Bool
  | .tls .fence => false
  | .tls _ => true
  | _ => false

/-- The word of the thread's window that holds the address of the CPU's words (`a64-load-percpu-base`), and what it holds. -/
def cpuA : UInt64 := 0x1000FFE8
def cpuB (fs : UInt64) (s : S) : UInt64 := readZ s.mem (fs + cpuA) 8

/-- Where element `i` (a fixnum) of a packed single-float vector is. -/
def f32a (s : S) (a i : Nat) : UInt64 := s.reg a + (s.reg i <<< 1) + 7

/-- Where the word is that has the address of the thread table (0 before there is one), what it has, and where the table says that
stop-the-world is armed. -/
def stwA : UInt64 := 0x10000DA8
def stwB (s : S) : UInt64 := readZ s.mem stwA 8
def armA (s : S) : UInt64 := stwB s + 0x13050

/-- Where element `i` of the vector of constants is. -/
def cvA (s : S) (r : UInt64) (i : Nat) : UInt64 := readZ s.mem r 8 + UInt64.ofNat (8 * i + 7)

/-- The bytes it reads or writes: address, count. -/
def XOp.span (fs : UInt64) (s : S) : XOp → UInt64 × Nat
  | .tls o => o.span fs (cpuB fs s) s
  | .sapAddr _ p => (s.reg p - 1, 8)
  | .f32ref _ a i | .f32set a i _ => (f32a s a i, 4)
  | .poll _ _ => (stopFlag, 4)
  | .safe _ => if stwB s = 0 then (0, 0) else (armA s, 8)
  | .u8ref _ a i | .u8set a i _ => (u8a s a i, 1)
  | .constV _ r i => (cvA s r i, 8)
  | _ => (0, 0)

/-- The bytes it reads to know where that is. -/
def XOp.base (fs : UInt64) : XOp → UInt64 × Nat
  | .tls (.cpuRef ..) | .tls (.cpuSet ..) => (fs + cpuA, 8)
  | .safe _ => (stwA, 8)
  | .constV _ r _ => (r, 8)
  | _ => (0, 0)

/-- The count of a shift by a register: the fixnum's number. -/
def shC (w : UInt64) : Nat := (sarW w 1).toNat
def shvW (right : Bool) (x c : UInt64) : UInt64 := if right then sarW x (shC c) else x <<< UInt64.ofNat (shC c)

/-- When it goes the way the spec has. -/
def XOp.pre (s : S) : XOp → Prop
  | .poll _ _ => readZ s.mem stopFlag 4 = 0
  | .chk sub _ a b _ => (if sub then subOv (s.reg a) (s.reg b) else addOv (s.reg a) (s.reg b)) = false
  | .mulc _ a b _ => mulOv (sarW (s.reg a) 1) (s.reg b) = false
  | .arith .mul .. => True
  | .arith _ _ a b => isFix (s.reg a) ∧ isFix (s.reg b) ∧ untag (s.reg b) ≠ 0
  | .shv _ _ _ r => shC (s.reg r) < 64
  -- the span does not run up to the end of memory
  | .iflush => (sarW (s.reg 0) 1 + sarW (s.reg 1) 1).toNat + 16 < 2 ^ 64
  | .safe _ => stwB s = 0 ∨ readZ s.mem (armA s) 8 = 0
  | _ => True

/-- What it does, the thread's window at `fs`. -/
def stepX (fs : UInt64) (s : S) : XOp → S
  | .skip _ => s
  | .tls o => stepT fs (cpuB fs s) s o
  | .sapAddr d p => s.set d (readZ s.mem (s.reg p - 1) 8 <<< 1)
  | .f32ref d a i => s.set d (readZ s.mem (f32a s a i) 4 <<< 1)
  | .f32set a i v => { s with mem := writeN s.mem (f32a s a i) (sarW (s.reg v) 1) 4 }
  | .lic d w _ => (s.set d w).clobber
  | .logi k d a w => (s.set d (k.val (s.reg a) w)).clobber
  | .poll _ _ => s.clobber
  | .chk sub d a b _ => (s.set d (if sub then s.reg a - s.reg b else s.reg a + s.reg b)).clobber
  | .u8ref d a i => (s.set d (readZ s.mem (u8a s a i) 1 <<< 1)).clobber
  | .u8set a i v => { s with mem := writeN s.mem (u8a s a i) (sarW (s.reg v) 1) 1 }.clobber
  | .arith k d a b => (s.set d (k.val (s.reg a) (s.reg b))).clobber
  | .shv k d a r => (s.set d (shvW k (s.reg a) (s.reg r))).clobber
  | .mulc d a b _ => (s.set d (mulW (s.reg a) (s.reg b))).clobber
  | .addi d a k => (s.set d (s.reg a + UInt64.ofInt k)).clobber
  | .dsb => s
  | .iflush => s.clobber
  -- VR is NIL
  | .safe _ => (s.set 16 (s.reg 19)).clobber
  | .constV d r i => (s.set d (readZ s.mem (cvA s r i) 8)).clobber

/-- The meaning of `mul`, `div` and `mod` is mvmproof's. -/
theorem stepX_arith {fs : UInt64} {s : S} {k : ArK} {d a b : Nat} (h : XOp.pre s (.arith k d a b)) :
    step s (match k with | .mul => .mul d a b | .div => .div d a b | .mod => .mod d a b) = .next (stepX fs s (.arith k d a b)) := by
  cases k with
  | mul => rfl
  | div | mod => simp only [step, if_neg h.2.2]; rfl

def XOp.dst : XOp → Option Nat
  | .tls (.getNargs d) | .tls (.load d _ _) | .lic d _ _ | .logi _ d _ _ | .chk _ d _ _ _ | .u8ref d _ _
  | .arith _ d _ _ | .shv _ d _ _ | .mulc d _ _ _ | .addi d _ _
  | .tls (.cpuRef d _) | .tls (.xchg d _ _) | .sapAddr d _ | .f32ref d _ _ | .constV d _ _ => some d
  | .safe _ => some 16
  | _ => none

/-- The vregs unknown after it: V0 when VR was written, and VR when V0 was. -/
def kX (o : XOp) (K : Nat → Bool) : Nat → Bool :=
  match o.dst with
  | some d => kill K d
  | none => K

/-! ## The words -/

def eMrsTp (t : Nat) : UInt32 := enc (0xD53BD040 + t)
def eDmb : UInt32 := enc 0xD5033BBF
def eAddAsr (d n m k : Nat) : UInt32 := enc (0x8B800000 + m * 65536 + k * 1024 + n * 32 + d)
def eLdrbI (t n off : Nat) : UInt32 := enc (0x39400000 + off * 1024 + n * 32 + t)
def eStrbI (t n off : Nat) : UInt32 := enc (0x39000000 + off * 1024 + n * 32 + t)

def eLdaxr (t n : Nat) : UInt32 := enc (0xC85FFC00 + n * 32 + t)
def eStlxr (s t n : Nat) : UInt32 := enc (0xC800FC00 + s * 65536 + n * 32 + t)
/-- CBNZ W10, two words back -/
def eBack2 : UInt32 := enc 0x35FFFFCA

def eMul (d n m : Nat) : UInt32 := enc (0x9B007C00 + m * 65536 + n * 32 + d)
def eMsub (d n m a : Nat) : UInt32 := enc (0x9B008000 + m * 65536 + a * 1024 + n * 32 + d)
def eSmulh (d n m : Nat) : UInt32 := enc (0x9B407C00 + m * 65536 + n * 32 + d)
def eSdiv (d n m : Nat) : UInt32 := enc (0x9AC00C00 + m * 65536 + n * 32 + d)
def eSubsAsr (d n m k : Nat) : UInt32 := enc (0xEB800000 + m * 65536 + k * 1024 + n * 32 + d)
/-- ADD and SUB #i, LSL 12 -/
def eAddImm12 (d n i : Nat) : UInt32 := enc (0x91400000 + i * 1024 + n * 32 + d)
def eSubImm12 (d n i : Nat) : UInt32 := enc (0xD1400000 + i * 1024 + n * 32 + d)

/-- `add-imm`'s words between the load of Va and the store of Vd -/
def addiT (d n : Nat) (k : Int) : List UInt32 :=
  if 0 ≤ k ∧ k ≤ 4095 then [eAddImm d n k.toNat]
  else if -4095 ≤ k ∧ k ≤ -1 then [eSubImm d n (-k).toNat]
  else if 0 < k ∧ k % 4096 = 0 ∧ k < 2 ^ 24 then [eAddImm12 d n (k / 4096).toNat]
  else if k < 0 ∧ k % 4096 = 0 ∧ -k < 2 ^ 24 then [eSubImm12 d n (-k / 4096).toNat]
  else loadImm 17 (UInt64.ofInt k).toNat ++ [eAddReg d n 17]

def LogK.lop : LogK → LOp | .and => .and | .or => .orr | .xor => .eor
def LogK.eReg : LogK → Nat → Nat → Nat → UInt32 | .and => eAndReg | .or => eOrrReg | .xor => eEorReg
def LogK.base : LogK → Nat | .and => 0x92000000 | .or => 0xB2000000 | .xor => 0xD2000000
/-- `a64-logical-imm` -/
def eLogi (k : LogK) (d n nb r s : Nat) : UInt32 := enc (k.base + nb * 4194304 + r * 65536 + s * 1024 + n * 32 + d)

/-- The smallest element (of 2..`size` bits) that `v` repeats in. -/
def bmSize (v : Nat) : Nat → Nat → Nat
  | 0, size => size
  | k + 1, size => if v % 2 ^ (size / 2) = v / 2 ^ (size / 2) % 2 ^ (size / 2) then bmSize v k (size / 2) else size

/-- `a64-logical-imm-fields`: N, immr, imms. -/
def bmFields (v : Nat) : Option (Nat × Nat × Nat) :=
  if v = 0 ∨ v = 2 ^ 64 - 1 then none else
  let size := bmSize v 5 64
  let e := v % 2 ^ size
  let ones := (List.range size).foldl (fun a i => a + e / 2 ^ i % 2) 0
  (List.range size).findSome? fun r =>
    if 2 ^ ones - 1 = (e / 2 ^ r + e * 2 ^ (size - r)) % 2 ^ size then
      some (if size = 64 then 1 else 0, (size - r) % size, (if 32 ≤ size then 0 else 64 - 2 * size) + (ones - 1))
    else none

/-- The fields, when they do decode to `w` (they always do; the test is what the proof uses). -/
def bmImm (w : UInt64) : Option (Nat × Nat × Nat) :=
  (bmFields w.toNat).filter fun f => decide (f.1 < 2 ∧ f.2.1 < 64 ∧ f.2.2 < 64 ∧ decodeBitMasks f.1 f.2.2 f.2.1 = some w)

/-- `trap #x0533`: x9 the start, x10 the end; `dc cvau` every 16 bytes, `dsb ish`; `ic ivau` the same, `dsb ish`, `isb` -/
def iflushT : List UInt32 := [
  0x9341FC09, 0x9341FC2A, 0x8B0A012A, 0xAA0903EE, 0xD50B7B2E, 0x910041CE, 0xEB0A01DF, 0x54FFFFA3, 0xD5033B9F,
  0xAA0903EE, 0xD50B752E, 0x910041CE, 0xEB0A01DF, 0x54FFFFA3, 0xD5033B9F, 0xD5033FDF]

variable [Loc]

/-- The spill store of a destination computed in `sc`. -/
def stored (sc d : Nat) : List UInt32 := if (phys d).isNone then storeDst sc d else []

/-- x17 = the convention word `off` in this thread's window (`a64-load-tls-addr`). -/
def winT (off : Nat) : List UInt32 := [eAddImm 17 18 off, eMrsTp 9, eAddReg 17 17 9]

/-- Xr = the address of the CPU's words -/
def cpuT (r : Nat) : List UInt32 := [eMovz r 0xFFE8 0, eMovk r 0x1000 1, eMrsTp 9, eAddReg r r 9, eLdr r r 0]

/-- `ADD Xp, Xp, #hi, LSL 12` for an index past 4095 -/
def cvHi (p i : Nat) : List UInt32 := if 4095 < i then [eAddImm12 p p (i / 4096 * 8)] else []

def emitX : XOp → List UInt32
  | .constV d r i => (loadImm (dregS 16 d) r.toNat ++ (eLdr (dregS 16 d) (dregS 16 d) 0 :: eAddImm (dregS 16 d) (dregS 16 d) 7 ::
      (cvHi (dregS 16 d) i ++ [eLdr (dregS 16 d) (dregS 16 d) (i % 4096 * 8)]))) ++ stored 16 d
  | .skip b => if b then [eDmb] else []
  | .tls (.setNargs n) => eMovz 16 n 0 :: (winT 0x150 ++ [eStur 2 16 17 0])
  | .tls (.setMv n) => eMovz 16 (2 * n) 0 :: (winT 0x90 ++ [eStr 16 17 0])
  | .tls (.getNargs d) => winT 0x150 ++ [eLdur 2 (dregS 16 d) 17 0, eLsl (dregS 16 d) (dregS 16 d) 1] ++ stored 16 d
  | .tls (.load d a w) => (ensureSrc a 16).1 ++ [eMrsTp 9, eAddReg 9 9 (ensureSrc a 16).2, eLdur w (dregS 17 d) 9 0] ++ stored 17 d
  | .tls (.store a v w) => ((ensureSrc a 16).1 ++ (ensureSrc v 17).1) ++
      [eMrsTp 9, eAddReg 9 9 (ensureSrc a 16).2, eStur w (ensureSrc v 17).2 9 0]
  | .tls .fence => [eDmb]
  | .tls (.cpuRef d off) => (cpuT 17 ++ [eLdr (dregS 16 d) 17 off]) ++ stored 16 d
  | .tls (.cpuSet off v) => (ensureSrc v 17).1 ++ (cpuT 16 ++ [eStr (ensureSrc v 17).2 16 off])
  | .tls (.xchg d a v) => (((ensureSrc a 16).1 ++ (ensureSrc v 17).1) ++ [eLdaxr 9 (ensureSrc a 16).2, eStlxr 10 (ensureSrc v 17).2 (ensureSrc a 16).2]) ++
      (eBack2 :: ([eDmb, eMovReg (dregS 16 d) 9] ++ stored 16 d))
  | .sapAddr d p => (ensureSrc p 16).1 ++ [eLdur 3 (dregS 17 d) (ensureSrc p 16).2 511, eLsl (dregS 17 d) (dregS 17 d) 1] ++ stored 17 d
  | .f32ref d a i => ((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++
      [eAddLsl 9 (ensureSrc a 16).2 (ensureSrc i 17).2 1, eLdur 2 (dregS 16 d) 9 7, eLsl (dregS 16 d) (dregS 16 d) 1] ++ stored 16 d
  | .f32set a i v => (((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++ (ensureSrc v 9).1) ++
      [eAddLsl 10 (ensureSrc a 16).2 (ensureSrc i 17).2 1, eAsr 11 (ensureSrc v 9).2 1, eStur 2 11 10 7]
  | .lic d w four =>
    let c := fun j => w.toNat / 2 ^ (16 * j) % 65536
    eMovz (dregS 16 d) (c 0) 0 :: ((if four then [(1, c 1), (2, c 2), (3, c 3)] else [(1, c 1)]).map fun p => eMovk (dregS 16 d) p.2 p.1) ++
      stored 16 d
  | .logi k d a w => (ensureSrc a 16).1 ++ (match bmImm w with
      | some f => [eLogi k (dregS 16 d) (ensureSrc a 16).2 f.1 f.2.1 f.2.2]
      | none => loadImm 17 w.toNat ++ [k.eReg (dregS 16 d) (ensureSrc a 16).2 17]) ++ stored 16 d
  | .poll off _ => [eAddImm 16 18 0xFC8, eLdur 2 16 16 0, eSubsImm 31 16 0] ++ [eBcondOff 1 off]
  | .chk sub d a b off => (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
      [(if sub then eSubsReg else eAddsReg) 16 (ensureSrc a 16).2 (ensureSrc b 17).2]) ++ (eBcondOff 6 off :: storeDst 16 d)
  | .u8ref d a i => ((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++
      [eAddAsr 9 (ensureSrc a 16).2 (ensureSrc i 17).2 1, eLdrbI (dregS 16 d) 9 7, eLsl (dregS 16 d) (dregS 16 d) 1] ++ stored 16 d
  | .u8set a i v => (((ensureSrc a 16).1 ++ (ensureSrc i 17).1) ++ (ensureSrc v 9).1) ++
      [eAddAsr 10 (ensureSrc a 16).2 (ensureSrc i 17).2 1, eAsr 11 (ensureSrc v 9).2 1, eStrbI 11 10 7]
  | .shv k d a r => (((ensureSrc a 16).1 ++ (ensureSrc r 17).1) ++
      [eAsr 17 (ensureSrc r 17).2 1, (if k then eAsrv else eLslv) (dregS 16 d) (ensureSrc a 16).2 17]) ++ stored 16 d
  | .arith k d a b => ((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++ (match k with
      | .mul => [eAsr 16 (ensureSrc a 16).2 1, eMul (dregS 16 d) 16 (ensureSrc b 17).2]
      | .div => [eSdiv 16 (ensureSrc a 16).2 (ensureSrc b 17).2, eLsl (dregS 16 d) 16 1]
      | .mod => [eSdiv 9 (ensureSrc a 16).2 (ensureSrc b 17).2, eMsub (dregS 16 d) 9 (ensureSrc b 17).2 (ensureSrc a 16).2]) ++ stored 16 d
  | .mulc d a b off => (((ensureSrc a 16).1 ++ (ensureSrc b 17).1) ++
      [eAsr 9 (ensureSrc a 16).2 1, eMovReg 10 (ensureSrc b 17).2, eMul 16 9 10, eSmulh 11 9 10, eSubsAsr 31 11 16 63]) ++
      (eBcondOff 1 off :: storeDst 16 d)
  | .addi d a k => (ensureSrc a 16).1 ++ addiT (dregS 16 d) (ensureSrc a 16).2 k ++ stored 16 d
  | .dsb => [0xD5033F9F]
  | .iflush => iflushT
  | .safe out => if out then safeOutT else safeInT

/-- `set-cenv Vs`, `get-cenv Vd`: x27 is the closure environment. -/
def setCenvT (r : Nat) : List UInt32 := (ensureSrc r 16).1 ++ [eMovReg 27 (ensureSrc r 16).2]
def getCenvT (d : Nat) : List UInt32 := [eMovReg (dregS 16 d) 27] ++ stored 16 d

end A64proof
