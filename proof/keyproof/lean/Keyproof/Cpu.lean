import Keyproof.Sse

/-!
# The CPU the crypto block runs on

64-bit mode at privilege 0, as the entry shim leaves it (`scripts/snp-stage0-builder.lisp`): interrupts off, paging on with the
shim's tables, SSE on.  Nothing in the block changes the mode, the tables, the segments or the interrupt table, so the model has only
what the block's instructions read and write: RIP, the sixteen general registers, RFLAGS' six arithmetic flags, the sixteen XMM
registers, and memory.

**Where the model has no rule, anything may happen** (`Step.wild`), as in stage 0's model (proof/stage0/lean/Stage0/Cpu.lean):
an instruction it does not know, a memory operand where it knows only the register form, an access to a byte the CPU cannot get at,
a store to the block's own page.  So a claim about every run is never true because the model had nothing to say.

Stage 0's model of 64-bit code is snpfw's decoder for its compiler's few fixed instruction shapes, and six more; the crypto block is
written by hand and uses none of those shapes but `ret`, so the decoder here is new.  It takes the encoding rules (prefixes, REX,
ModRM, SIB, RIP-relative displacements) from Intel's SDM vol. 2, ch. 2, and has a rule only for the opcodes listed in `decode`.

What is assumed is marked ASSUMED where it comes in, and all of it together in proof/keyproof/README.md.
-/

namespace Keyproof

set_option autoImplicit false

/-! ## The state -/

/-- RFLAGS' arithmetic flags.  ASSUMED: no instruction of the block changes RFLAGS' other bits (it has none that does). -/
structure Flags where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

structure C where
  rip : UInt64
  /-- RAX 0, RCX 1, RDX 2, RBX 3, RSP 4, RBP 5, RSI 6, RDI 7, R8 .. R15 -/
  reg : Nat → UInt64
  xmm : Nat → V
  fl : Flags
  mem : UInt64 → UInt8
  /-- The bytes the CPU can get at: mapped by the page tables, private, on a validated page.  Nothing in the block changes the
  tables or the RMP, so this is fixed for a run.  ASSUMED: a load or store of any other byte is a fault (or worse), so it has no
  rule; and a byte it can get at holds what was last stored there. -/
  ok : UInt64 → Bool

def C.set (c : C) (r : Nat) (v : UInt64) : C := { c with reg := fun q => if q = r then v else c.reg q }
def C.setX (c : C) (r : Nat) (v : V) : C := { c with xmm := fun q => if q = r then v else c.xmm q }

/-- One byte of memory a step loaded or stored: where, whether it was a store, and if so what. -/
structure Acc where
  addr : UInt64
  write : Bool
  val : UInt8
  deriving DecidableEq, Repr

/-- What around the CPU the claims are about all of. -/
structure Hw where
  /-- AESENC, AESENCLAST, AESKEYGENASSIST and PCLMULQDQ: any functions (`Ops.intel` is what the CPU does). -/
  ops : Ops
  /-- A flag the manual leaves undefined after an instruction: AF after a logical operation or a shift, OF after a shift by more
  than one.  ASSUMED: the CPU sets it to some function of which instruction it is and its operands; any function at all. -/
  undef : Nat → UInt64 → UInt64 → Bool

/-! ## The block's page -/

/-- The page the crypto block is in (`:GCM-CODE`, scripts/snp-stage0-builder.lisp's layout).  The block is
`[blockLo, blockHi)`; the rest of the page is zeros. -/
def codePage : Nat := 0x21000
def blockLo : UInt64 := 0x21000
def blockHi : UInt64 := 0x215C0

/-- The CPU is at an instruction of the block: its run goes on; elsewhere it has left it. -/
def Inside (c : C) : Prop := blockLo ≤ c.rip ∧ c.rip < blockHi
instance (c : C) : Decidable (Inside c) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Memory -/

/-- The `n` bytes at `a`, little-endian, and the record of the load.  `none`: one of them the CPU cannot get at. -/
def C.ld (c : C) (a : UInt64) (n : Nat) : Option (Nat × List Acc) :=
  if (List.range n).all fun i => c.ok (a + .ofNat i) then
    some ((List.range n).foldr (fun i acc => (c.mem (a + .ofNat i)).toNat + 256 * acc) 0,
          (List.range n).map fun i => ⟨a + .ofNat i, false, 0⟩)
  else none

/-- A store of the `n` low bytes of `v` at `a`.  `none`: a byte the CPU cannot get at, or one of the block's page (no rule: the
block does not write its own code). -/
def C.st (c : C) (a : UInt64) (n : Nat) (v : Nat) : Option (C × List Acc) :=
  if (List.range n).all fun i => c.ok (a + .ofNat i) && !(codePage ≤ (a + .ofNat i).toNat && (a + .ofNat i).toNat < codePage + 0x1000) then
    let byteOf := fun (x : UInt64) => UInt8.ofNat (v / 256 ^ (x - a).toNat)
    some ({ c with mem := fun x => if (x - a).toNat < n then byteOf x else c.mem x },
          (List.range n).map fun i => ⟨a + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩)
  else none

/-! ## Instructions -/

/-- An operand's size: 8, 32 or 64 bits. -/
inductive W where | b | d | q
  deriving DecidableEq, Repr

def W.bits : W → Nat | .b => 8 | .d => 32 | .q => 64

/-- A memory operand: `[base + index * scale + disp]`, or `[rip + disp]` (`rel`), RIP being the next instruction's address. -/
structure Addr where
  base : Option Nat
  index : Option (Nat × Nat)
  disp : UInt64
  rel : Bool
  deriving DecidableEq, Repr

inductive Opd where
  | reg (r : Nat)
  | mem (a : Addr)
  | imm (v : UInt64)
  deriving DecidableEq, Repr

inductive Alu where | add | or | and | sub | xor | cmp | test
  deriving DecidableEq, Repr

inductive Sh where | shl | shr | sar
  deriving DecidableEq, Repr

/-- The XMM register-to-register operations. -/
inductive Xk where
  | movdqa | pxor | ptest | pshufb | paddd | pshufd | aesenc | aesenclast | keygen | pclmul | pcmpeqb
  deriving DecidableEq, Repr

inductive I where
  | mov (w : W) (d s : Opd)
  | lea (d : Nat) (a : Addr)
  | alu (k : Alu) (w : W) (d s : Opd)
  | shift (k : Sh) (w : W) (d : Opd) (n : Nat)
  | incdec (inc : Bool) (w : W) (d : Opd)
  | push (r : Nat)
  | pop (r : Nat)
  | call (t : UInt64)
  | ret
  | jmp (t : UInt64)
  | jcc (cc : Nat) (t : UInt64)
  /-- SETcc of a byte register that is a low byte (AL, CL, DL, BL, or one with REX) -/
  | setcc (cc : Nat) (r : Nat)
  /-- MOVDQU: from memory, to memory, or register to register -/
  | movdquLd (x : Nat) (a : Addr)
  | movdquSt (a : Addr) (x : Nat)
  /-- MOVQ xmm, m64: the upper half zero -/
  | movqLd (x : Nat) (a : Addr)
  | xop (k : Xk) (d s : Nat) (imm : UInt8)
  | pslldq (x : Nat) (n : Nat)
  | pmovmskb (r : Nat) (x : Nat)
  deriving DecidableEq, Repr

/-! ## Decoding (Intel SDM vol. 2, ch. 2: legacy prefixes, REX, opcode, ModRM, SIB, displacement, immediate) -/

/-- The `n` bytes at `i` of the code, little-endian, as an unsigned number. -/
def le (f : Nat → UInt8) (i n : Nat) : Nat := (List.range n).foldr (fun k acc => (f (i + k)).toNat + 256 * acc) 0
/-- The same, sign-extended to 64 bits. -/
def sx (f : Nat → UInt8) (i n : Nat) : UInt64 :=
  let v := le f i n; if v ≥ 2 ^ (8 * n - 1) then .ofNat (2 ^ 64 - 2 ^ (8 * n) + v) else .ofNat v

/-- The ModRM byte at `i` and what follows it: the `reg` field (with REX.R), the r/m operand (with REX.B, and REX.X in a SIB),
and where the bytes after them begin. -/
def modrm (rex : Nat) (f : Nat → UInt8) (i : Nat) : Nat × Opd × Nat :=
  let m := (f i).toNat
  let md := m / 64; let reg := m / 8 % 8 + (if rex / 4 % 2 = 1 then 8 else 0); let rm := m % 8
  let b := if rex % 2 = 1 then 8 else 0
  if md = 3 then (reg, .reg (rm + b), i + 1)
  else if rm = 4 then
    let s := (f (i + 1)).toNat
    let scale := 2 ^ (s / 64); let idx := s / 8 % 8 + (if rex / 2 % 2 = 1 then 8 else 0); let base := s % 8
    let index := if idx = 4 then none else some (idx, scale)
    if base = 5 ∧ md = 0 then (reg, .mem ⟨none, index, sx f (i + 2) 4, false⟩, i + 6)
    else
      let dl := if md = 1 then 1 else if md = 2 then 4 else 0
      (reg, .mem ⟨some (base + b), index, if dl = 0 then 0 else sx f (i + 2) dl, false⟩, i + 2 + dl)
  else if rm = 5 ∧ md = 0 then (reg, .mem ⟨none, none, sx f (i + 1) 4, true⟩, i + 5)
  else
    let dl := if md = 1 then 1 else if md = 2 then 4 else 0
    (reg, .mem ⟨some (rm + b), none, if dl = 0 then 0 else sx f (i + 1) dl, false⟩, i + 1 + dl)

def Opd.addr : Opd → Option Addr | .mem a => some a | _ => none
def Opd.regNo : Opd → Option Nat | .reg r => some r | _ => none

def aluOf (n : Nat) : Option Alu :=
  match n with | 0 => some .add | 1 => some .or | 4 => some .and | 5 => some .sub | 6 => some .xor | 7 => some .cmp | _ => none

/-- The instruction whose bytes are `f 0, f 1, ...`, at address `here`, and its length.  `none`: none the model has a rule for. -/
def decode (here : UInt64) (f : Nat → UInt8) : Option (I × Nat) :=
  -- legacy prefixes: 66 (operand size, or SSE's), F3 (SSE's); then perhaps REX
  let p66 := f 0 = 0x66
  let pF3 := f 0 = 0xF3
  let i0 := if p66 ∨ pF3 then 1 else 0
  let hasRex := (f i0).toNat / 16 = 4
  let rex := if hasRex then (f i0).toNat % 16 else 0
  let i := if hasRex then i0 + 1 else i0
  let w : W := if rex / 8 = 1 then .q else .d
  let rb := if rex % 2 = 1 then 8 else 0
  let op := (f i).toNat
  let fin := fun (x : I) (len : Nat) => some (x, len)
  let target := fun (len : Nat) (d : UInt64) => here + .ofNat len + d
  if p66 ∧ op = 0x0F then
    -- 66 0F ..: the SSE integer, AES and PCLMULQDQ instructions, register forms only
    let o2 := (f (i + 1)).toNat
    let x := fun (j : Nat) (k : Xk) (imm : Bool) =>
      match modrm rex f j with
      | (r, .reg s, n) => if imm then fin (.xop k r s (f n)) (n + 1) else fin (.xop k r s 0) n
      | _ => none
    if o2 = 0x38 then
      let o3 := (f (i + 2)).toNat
      if o3 = 0x17 then x (i + 3) .ptest false else if o3 = 0x00 then x (i + 3) .pshufb false
      else if o3 = 0xDC then x (i + 3) .aesenc false else if o3 = 0xDD then x (i + 3) .aesenclast false else none
    else if o2 = 0x3A then
      let o3 := (f (i + 2)).toNat
      if o3 = 0xDF then x (i + 3) .keygen true else if o3 = 0x44 then x (i + 3) .pclmul true else none
    else if o2 = 0x6F then x (i + 2) .movdqa false else if o2 = 0xEF then x (i + 2) .pxor false
    else if o2 = 0xFE then x (i + 2) .paddd false else if o2 = 0x70 then x (i + 2) .pshufd true
    else if o2 = 0x74 then x (i + 2) .pcmpeqb false
    else if o2 = 0x73 then
      match modrm rex f (i + 2) with
      | (r, .reg s, n) => if r % 8 = 7 then fin (.pslldq s (f n).toNat) (n + 1) else none
      | _ => none
    else if o2 = 0xD7 then
      match modrm rex f (i + 2) with
      | (r, .reg s, n) => fin (.pmovmskb r s) n
      | _ => none
    else none
  else if pF3 ∧ op = 0x0F then
    let o2 := (f (i + 1)).toNat
    match modrm rex f (i + 2) with
    | (r, .mem a, n) =>
      if o2 = 0x6F then fin (.movdquLd r a) n else if o2 = 0x7F then fin (.movdquSt a r) n
      else if o2 = 0x7E then fin (.movqLd r a) n else none
    | (r, .reg s, n) => if o2 = 0x6F then fin (.xop .movdqa r s 0) n else none
    | _ => none
  else if p66 ∨ pF3 then none
  else if op = 0x0F then
    let o2 := (f (i + 1)).toNat
    if 0x80 ≤ o2 ∧ o2 < 0x90 then fin (.jcc (o2 - 0x80) (target (i + 6) (sx f (i + 2) 4))) (i + 6)
    else if 0x90 ≤ o2 ∧ o2 < 0xA0 then
      match modrm rex f (i + 2) with
      | (_, .reg r, n) => if hasRex ∨ r < 4 then fin (.setcc (o2 - 0x90) r) n else none
      | _ => none
    else none
  else if 0x50 ≤ op ∧ op < 0x58 then fin (.push (op - 0x50 + rb)) (i + 1)
  else if 0x58 ≤ op ∧ op < 0x60 then fin (.pop (op - 0x58 + rb)) (i + 1)
  else if 0xB8 ≤ op ∧ op < 0xC0 ∧ rex / 8 = 0 then fin (.mov .d (.reg (op - 0xB8 + rb)) (.imm (.ofNat (le f (i + 1) 4)))) (i + 5)
  else if op = 0xE8 then fin (.call (target (i + 5) (sx f (i + 1) 4))) (i + 5)
  else if op = 0xE9 then fin (.jmp (target (i + 5) (sx f (i + 1) 4))) (i + 5)
  else if op = 0xEB then fin (.jmp (target (i + 2) (sx f (i + 1) 1))) (i + 2)
  else if op = 0xC3 then fin .ret (i + 1)
  else
    let (r, rm, n) := modrm rex f (i + 1)
    -- the two-operand ALU forms: 01 03 09 0B 21 23 29 2B 31 33 39 3B (op r/m, r and op r, r/m), 85 (TEST r/m, r)
    let rr := [(0x01, Alu.add), (0x09, .or), (0x21, .and), (0x29, .sub), (0x31, .xor), (0x39, .cmp)]
    match rr.find? (fun (o, _) => o = op ∨ o + 2 = op) with
    | some (o, k) => if o = op then fin (.alu k w rm (.reg r)) n else fin (.alu k w (.reg r) rm) n
    | none =>
      if op = 0x85 then fin (.alu .test w rm (.reg r)) n
      else if op = 0x89 then fin (.mov w rm (.reg r)) n
      else if op = 0x8B then fin (.mov w (.reg r) rm) n
      else if op = 0x8D then match rm with | .mem a => fin (.lea r a) n | _ => none
      else if op = 0x81 then (aluOf (r % 8)).map fun k => (.alu k w rm (.imm (sx f n 4 &&& (if w = .q then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF))), n + 4)
      else if op = 0x83 then (aluOf (r % 8)).map fun k => (.alu k w rm (.imm (sx f n 1 &&& (if w = .q then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF))), n + 1)
      else if op = 0xC7 ∧ r % 8 = 0 then fin (.mov w rm (.imm (sx f n 4 &&& (if w = .q then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF)))) (n + 4)
      else if op = 0xF7 ∧ r % 8 = 0 then fin (.alu .test w rm (.imm (sx f n 4 &&& (if w = .q then 0xFFFFFFFFFFFFFFFF else 0xFFFFFFFF)))) (n + 4)
      else if op = 0xC1 ∨ op = 0xD1 then
        let k : Option Sh := if r % 8 = 4 then some .shl else if r % 8 = 5 then some .shr else if r % 8 = 7 then some .sar else none
        k.map fun k => if op = 0xD1 then (.shift k w rm 1, n) else (.shift k w rm (f n).toNat, n + 1)
      else if op = 0xFF ∧ r % 8 < 2 then fin (.incdec (r % 8 = 0) w rm) n
      else none

/-! ## Executing them -/

def mask (w : W) : Nat := 2 ^ w.bits
def msb (w : W) (v : Nat) : Bool := v / 2 ^ (w.bits - 1) % 2 = 1
/-- PF: the low byte has an even number of ones. -/
def parity (v : Nat) : Bool := (List.range 8).foldl (fun p k => p != (v / 2 ^ k % 2 = 1)) true

/-- The effective address of a memory operand. -/
def C.ea (c : C) (next : UInt64) (a : Addr) : UInt64 :=
  (if a.rel then next else 0) + (match a.base with | some b => c.reg b | none => 0) +
    (match a.index with | some (x, s) => c.reg x * .ofNat s | none => 0) + a.disp

/-- An operand's value, read; `none` if a byte of it cannot be got at. -/
def C.get (c : C) (next : UInt64) (w : W) : Opd → Option (Nat × List Acc)
  | .reg r => some ((c.reg r).toNat % mask w, [])
  | .imm v => some (v.toNat % mask w, [])
  | .mem a => c.ld (c.ea next a) (w.bits / 8)

/-- An operand written: a 32-bit register write clears the upper half, an 8-bit one keeps the rest. -/
def C.put (c : C) (next : UInt64) (w : W) (d : Opd) (v : Nat) : Option (C × List Acc) :=
  match d with
  | .reg r => some (if w = .b then c.set r ((c.reg r &&& 0xFFFFFFFFFFFFFF00) ||| .ofNat (v % 256)) else c.set r (.ofNat (v % mask w)), [])
  | .mem a => c.st (c.ea next a) (w.bits / 8) v
  | .imm _ => none

def C.flags (c : C) (f : Flags) : C := { c with fl := f }

/-- The result flags but CF, OF and AF. -/
def szp (w : W) (r : Nat) (cf of af : Bool) : Flags := ⟨cf, parity r, af, r = 0, msb w r, of⟩

/-- An ALU operation: the result (`none` for CMP and TEST, which only set the flags) and the flags.  `u` is the undefined AF of the
logical ones. -/
def aluVal (k : Alu) (w : W) (a b : Nat) (u : Bool) : Option Nat × Flags :=
  let m := mask w
  match k with
  | .add => let r := (a + b) % m; (some r, szp w r (a + b ≥ m) (msb w a == msb w b && msb w r != msb w a) ((a ^^^ b ^^^ r) / 16 % 2 = 1))
  | .sub | .cmp =>
    let r := (a + m - b) % m
    (if k = .sub then some r else none, szp w r (a < b) (msb w a != msb w b && msb w r != msb w a) ((a ^^^ b ^^^ r) / 16 % 2 = 1))
  | .and => let r := a &&& b; (some r, szp w r false false u)
  | .or => let r := a ||| b; (some r, szp w r false false u)
  | .xor => let r := a ^^^ b; (some r, szp w r false false u)
  | .test => let r := a &&& b; (none, szp w r false false u)

/-- Jcc's and SETcc's conditions, by their encoding (SDM vol. 1, B.1). -/
def cond (f : Flags) (cc : Nat) : Bool :=
  let b := match cc / 2 with
    | 0 => f.of | 1 => f.cf | 2 => f.zf | 3 => f.cf || f.zf | 4 => f.sf | 5 => f.pf
    | 6 => f.sf != f.of | _ => f.zf || (f.sf != f.of)
  if cc % 2 = 0 then b else !b

/-- Tags for `Hw.undef`. -/
def undefAluAf : Nat := 0
def undefShAf : Nat := 1
def undefShOf : Nat := 2

/-- What one instruction does, `next` being the address after it.  `none`: no rule.
ASSUMED: this is what Intel's SDM says of these instructions (and AMD's APM), with the undefined flags as `Hw.undef` gives them. -/
def exec (H : Hw) (next : UInt64) (c0 : C) (ins : I) : Option (C × List Acc) :=
  let c := { c0 with rip := next }
  let r := c.reg
  let x := c.xmm
  match ins with
  | .mov w d s => do let (v, e1) ← c.get next w s; let (c, e2) ← c.put next w d v; pure (c, e1 ++ e2)
  | .lea d a => some (c.set d (c.ea next a), [])
  | .alu k w d s => do
    let (a, e1) ← c.get next w d
    let (b, e2) ← c.get next w s
    let (v, f) := aluVal k w a b (H.undef undefAluAf (.ofNat a) (.ofNat b))
    match v with
    | none => pure (c.flags f, e1 ++ e2)
    | some v => let (c, e3) ← c.put next w d v; pure (c.flags f, e1 ++ e2 ++ e3)
  | .shift k w d n => do
    let (a, e1) ← c.get next w d
    let n := n % (if w = .q then 64 else 32)
    if n = 0 then
      let (c, e2) ← c.put next w d a
      return (c, e1 ++ e2)
    let res := match k with
      | .shl => (a * 2 ^ n) % mask w
      | .shr => a / 2 ^ n
      | .sar => (if msb w a then a + (mask w) * (2 ^ n - 1) else a) / 2 ^ n % mask w
    let cf := match k with
      | .shl => (a * 2 ^ n) / mask w % 2 = 1
      | _ => (if k = .sar ∧ msb w a then a + (mask w) * (2 ^ n - 1) else a) / 2 ^ (n - 1) % 2 = 1
    let of := if n = 1 then (match k with | .shl => msb w res != cf | .shr => msb w a | .sar => false)
              else H.undef undefShOf (.ofNat a) (.ofNat n)
    let (c, e2) ← c.put next w d res
    pure (c.flags (szp w res cf of (H.undef undefShAf (.ofNat a) (.ofNat n))), e1 ++ e2)
  | .incdec inc w d => do
    let (a, e1) ← c.get next w d
    let (v, f) := aluVal (if inc then .add else .sub) w a 1 false
    let (c', e2) ← c.put next w d (v.getD 0)
    pure (c'.flags { f with cf := c.fl.cf }, e1 ++ e2)
  | .push s => do let (c, e) ← c.st (r 4 - 8) 8 (r s).toNat; pure (c.set 4 (r 4 - 8), e)
  | .pop d => do let (v, e) ← c.ld (r 4) 8; pure ((c.set 4 (r 4 + 8)).set d (.ofNat v), e)
  | .call t => do let (c, e) ← c.st (r 4 - 8) 8 next.toNat; pure ({ c.set 4 (r 4 - 8) with rip := t }, e)
  | .ret => do let (v, e) ← c.ld (r 4) 8; pure ({ c.set 4 (r 4 + 8) with rip := .ofNat v }, e)
  | .jmp t => some ({ c with rip := t }, [])
  | .jcc cc t => some ({ c with rip := if cond c.fl cc then t else next }, [])
  | .setcc cc d => c.put next .b (.reg d) (if cond c.fl cc then 1 else 0)
  | .movdquLd d a => do let (v, e) ← c.ld (c.ea next a) 16; pure (c.setX d (BitVec.ofNat 128 v), e)
  | .movdquSt a s => c.st (c.ea next a) 16 (x s).toNat
  | .movqLd d a => do let (v, e) ← c.ld (c.ea next a) 8; pure (c.setX d (BitVec.ofNat 128 v), e)
  | .xop k d s imm =>
    match k with
    | .movdqa => some (c.setX d (x s), [])
    | .pxor => some (c.setX d (x d ^^^ x s), [])
    | .ptest => some (c.flags ⟨(x s &&& ~~~(x d)) = 0, false, false, (x s &&& x d) = 0, false, false⟩, [])
    | .pshufb => some (c.setX d (pshufb (x d) (x s)), [])
    | .paddd => some (c.setX d (paddd (x d) (x s)), [])
    | .pshufd => some (c.setX d (pshufd (x s) imm.toNat), [])
    | .aesenc => some (c.setX d (H.ops.aesenc (x d) (x s)), [])
    | .aesenclast => some (c.setX d (H.ops.aesenclast (x d) (x s)), [])
    | .keygen => some (c.setX d (H.ops.keygen (x s) imm), [])
    | .pclmul => some (c.setX d (H.ops.pclmul (x d) (x s) imm), [])
    | .pcmpeqb => some (c.setX d (pcmpeqb (x d) (x s)), [])
  | .pslldq d n => some (c.setX d (pslldq (x d) n), [])
  | .pmovmskb d s => some (c.set d (pmovmskb (x s)), [])

/-! ## Runs -/

/-- The instruction at RIP: ASSUMED, the CPU fetches what memory holds there. -/
def C.fetch (c : C) : Nat → UInt8 := fun i => c.mem (c.rip + .ofNat i)

/-- The steps the model has a rule for: the instruction at RIP, its bytes ones the CPU can get at, and what it does.  `e`: the
bytes it loaded and stored. -/
inductive Known (H : Hw) (c : C) (e : List Acc) (c' : C) : Prop where
  | step {ins len} : decode c.rip c.fetch = some (ins, len) → (∀ i < len, c.ok (c.rip + .ofNat i) = true) →
      exec H (c.rip + .ofNat len) c ins = some (c', e) → Known H c e c'

inductive Step (H : Hw) (c : C) : List Acc → C → Prop where
  | known {e c'} : Known H c e c' → Step H c e c'
  /-- No rule: anything. -/
  | wild {e c'} : (∀ e1 c1, ¬ Known H c e1 c1) → Step H c e c'

/-- A run in the block, from `c`: each step's accesses and the state after it, oldest first.  Every step is from an instruction of
the block; the state after the last may be outside it (a return to the caller).  The run can end at any moment: the host can stop
the CPU, or inject an event, which goes to the shim's STOP (outside the block); the claims are about what happened until then. -/
inductive Steps (H : Hw) : C → List (List Acc × C) → Prop where
  | nil {c} : Steps H c []
  | cons {c e c' t} : Inside c → Step H c e c' → Steps H c' t → Steps H c ((e, c') :: t)

/-- The states of a run: the first, then after each step. -/
def states (c : C) (t : List (List Acc × C)) : List C := c :: t.map (·.2)

/-- The last state of a run. -/
def last (c : C) (t : List (List Acc × C)) : C := (states c t).getLast (by simp [states])

end Keyproof
