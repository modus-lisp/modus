import Stage0.Statement
import Keyproof.Cpu

/-!
# The CPU the entry shim runs on

One CPU in 64-bit mode at privilege 0, from the blob's first instruction (where stage 0's theorem leaves it, `Stage0.AtBlob`) to the
kernel's.  This model joins the two already used: memory, the RMP's validated bits, the shared bytes, the host's answers and the
record of requests are stage 0's (`Snpfw.St`, `Snpfw/Machine.lean`), and so are the page-table walk (`Stage0.walk`) and the PVALIDATE
rule; the ordinary instructions are keyproof's decoder and `exec` (`Keyproof/Cpu.lean`), taken as they are.  What is new here is
what the shim does and neither of them has: the system instructions (MOV to and from CR0, CR2, CR3, CR4; LGDT, LIDT, LTR), the
string instructions with REP, a few plain forms, and the delivery of an event through a gate of the interrupt table.

**Where the model has no rule, anything may happen** (`Step.wild`, and `Step.lost` for an event it cannot follow): an instruction
it does not know, an access to memory it cannot vouch for, a PVALIDATE of a page that is or was validated, a CR write other than
those it names, a gate other than a present 64-bit interrupt gate on an IST stack.  So a claim about every run is never true because
the model had nothing to say; its proof has to show that the shim never gets to such a place.

What is assumed about the CPU, the PSP and the host is marked ASSUMED where it comes in, and all of it together in
proof/shim/README.md.
-/

namespace Shim

open Snpfw Snpfw.Fwl

set_option autoImplicit false

/-! ## Around the CPU -/

/-- What around the CPU the claims are about all of.  (The host's answers to requests and what it has a shared byte hold are in
the state, `St.host` and `St.hostMem`, as in stage 0's model.) -/
structure Hw where
  /-- The place of the C-bit in a page table entry: stage 0's. -/
  cpos : Nat
  /-- The code PVALIDATE fails with, by how many there were before in the shim; 0: it does not fail.  (The host can make it
  fail.) -/
  pvalidate : Nat → UInt64
  /-- A flag the manual leaves undefined (keyproof's `Hw.undef`): ASSUMED, some function of which instruction and its operands. -/
  undef : Nat → UInt64 → UInt64 → Bool
  /-- AESENC and the like, which keyproof's `exec` takes; the shim has none of them. -/
  ops : Keyproof.Ops

def Hw.k (H : Hw) : Keyproof.Hw := ⟨H.ops, H.undef⟩

/-- One byte an instruction (or an event's delivery) loaded or stored: the instruction's address, the byte's, whether it was a
store and of what (0 for a load), and whether the byte was shared. -/
structure Rec where
  rip : UInt64
  addr : UInt64
  write : Bool
  val : UInt8
  shared : Bool
  deriving DecidableEq, Repr

/-- The CPU. -/
structure S where
  rip : UInt64
  /-- RAX 0, RCX 1, RDX 2, RBX 3, RSP 4, RBP 5, RSI 6, RDI 7, R8 .. R15 -/
  reg : Nat → UInt64
  xmm : Nat → Keyproof.V
  /-- RFLAGS' six arithmetic flags -/
  fl : Keyproof.Flags
  /-- RFLAGS' IF, DF and TF -/
  intr : Bool
  df : Bool
  tf : Bool
  cr0 : UInt64
  cr2 : UInt64
  cr3 : UInt64
  cr4 : UInt64
  efer : UInt64
  /-- CS, as stage 0's model keeps it, and whether it is a 64-bit code segment -/
  cs : Start.Seg × Bool
  gdtr : Start.Tab
  idtr : Start.Tab
  /-- TR: its selector and what the CPU keeps of its descriptor -/
  tr : Start.Seg
  /-- the GHCB's MSR, C001_0130 -/
  msr : UInt64
  /-- stage 0's firmware state: memory, which bytes are shared, which pages are validated, the host's answers, the record of
  requests (`trace`) -/
  st : St
  /-- every byte loaded or stored since the blob's first instruction, oldest first: only a record, nothing reads it -/
  log : List Rec
  /-- how many PVALIDATEs since the blob's first instruction -/
  npv : Nat

def S.set (s : S) (r : Nat) (v : UInt64) : S := { s with reg := fun q => if q = r then v else s.reg q }

/-! ## Memory -/

/-- A byte the CPU can get at: below 4 GB (the page tables map nothing else: `Mapped`), and shared or on a validated page.
ASSUMED: an access to a private page that is not validated is a fault, whatever the host has mapped there. -/
def S.ok (s : S) (a : UInt64) : Bool := decide (a.toNat < 2 ^ 32) && (s.st.shared a || s.st.rmp (pageOf a))

/-- A byte that is the guest's alone: below 4 GB, private, on a validated page. -/
def S.priv (s : S) (a : UInt64) : Bool := decide (a.toNat < 2 ^ 32) && !s.st.shared a && s.st.rmp (pageOf a)

/-- What a load of the byte at `a` sees at this step (stage 0's `byteSeen`): private memory, or the host's choice.
ASSUMED: a private byte is what was last stored there; a shared one is whatever the host wants, each time. -/
def S.see (s : S) (a : UInt64) : UInt8 := Prim.byteSeen s.st a

/-- The CPU as keyproof's model sees it, for its instructions. -/
def S.kc (s : S) : Keyproof.C := ⟨s.rip, s.reg, s.xmm, s.fl, s.see, s.ok⟩

/-- The `n` bytes at `a`, little-endian, and the record of the load; `none` if the CPU cannot get at one. -/
def S.ld (s : S) (a : UInt64) (n : Nat) : Option (Nat × List Keyproof.Acc) := s.kc.ld a n

/-- The 8 bytes at `a`, if they are the guest's alone (the CPU reads the descriptor tables, TSS and gates so). -/
def S.pword (s : S) (a : UInt64) : Option Nat :=
  if (List.range 8).all fun i => s.priv (a + .ofNat i) then some (Stage0.word s.st.mem a.toNat) else none

/-- The record of a store of the `n` low bytes of `v` at `a`; `none` if the CPU cannot get at one of them. -/
def S.wr (s : S) (a : UInt64) (n : Nat) (v : Nat) : Option (List Keyproof.Acc) :=
  if (List.range n).all fun i => s.ok (a + .ofNat i) then
    some ((List.range n).map fun i => ⟨a + .ofNat i, true, UInt8.ofNat (v / 256 ^ i)⟩)
  else none

/-- The state after the loads and stores `e` of the instruction at `s.rip`: the stores done (the last of two to one byte wins),
each byte recorded, and the host's moment advanced (each instruction sees the shared bytes at a moment of their own). -/
def S.after (s : S) (e : List Keyproof.Acc) : S :=
  { s with
    st := { s.st with
      mem := fun x => match (e.filter (·.write)).reverse.find? (·.addr == x) with
        | some a => a.val
        | none => s.st.mem x
      nload := s.st.nload + 1 }
    log := s.log ++ e.map fun a => ⟨s.rip, a.addr, a.write, a.val, s.st.shared a.addr⟩ }

/-! ## The page tables -/

/-- The tables at CR3 = `cr3` map the low 4 GB onto itself, to be read, written and executed, and give the C-bit to exactly what
`sh` does not take as shared; `sh` takes nothing above 4 GB.  `Stage0.walk` is stage 0's: four levels, entries of its `plain`
sort, the tables read from private memory.  CR3's bits above the C-bit must be clear, and the PML4 4 KB-aligned below 4 GB. -/
def Tables (H : Hw) (mem : UInt64 → UInt8) (cr3 : UInt64) (sh : UInt64 → Bool) : Prop :=
  cr3.toNat / 2 ^ H.cpos ≤ 1 ∧ cr3.toNat % 2 ^ H.cpos % 4096 = 0 ∧ cr3.toNat % 2 ^ H.cpos < 2 ^ 32 ∧
  (∀ x : UInt64, 2 ^ 32 ≤ x.toNat → sh x = false) ∧
  ∀ x : UInt64, x.toNat < 2 ^ 32 → Stage0.walk H.cpos mem (.ofNat (cr3.toNat % 2 ^ H.cpos)) x.toNat = some (x.toNat, !sh x)

/-- The tables in force say what the model takes them to say (stage 0's `C.Mapped`).  ASSUMED: the CPU translates by them (no
stale translation: the model requires this at every step, so the tables in force are never changed but to an equal mapping). -/
def Mapped (H : Hw) (s : S) : Prop :=
  ∀ x : UInt64, x.toNat < 2 ^ 32 → Stage0.walk H.cpos s.st.mem (.ofNat (s.cr3.toNat % 2 ^ H.cpos)) x.toNat = some (x.toNat, !s.st.shared x)

/-! ## Instructions -/

/-- The string instructions, with REP. -/
inductive Str where | movsb | movsq | stosb | stosq
  deriving DecidableEq, Repr

def Str.size : Str → Nat | .movsb => 1 | .stosb => 1 | .movsq => 8 | .stosq => 8
def Str.moves : Str → Bool | .movsb => true | .movsq => true | _ => false

/-- Keyproof's instructions, and those of the shim's that keyproof's decoder does not have. -/
inductive I where
  | k (i : Keyproof.I)
  /-- `B0+r ib`: MOV AL/CL/DL/BL, imm8 -/
  | movR8 (r : Nat) (v : UInt8)
  /-- `[REX.W] 05 id`, `0D id`, `25 id`, `3D id`: ADD, OR, AND, CMP EAX, imm32, or RAX, imm32 sign-extended -/
  | aluA (k : Keyproof.Alu) (w : Keyproof.W) (v : UInt64)
  /-- `0F B6 /r`: MOVZX r32, r/m8 (the upper half of the 64-bit register cleared) -/
  | movzx (d : Nat) (s : Keyproof.Opd)
  /-- `REX.W C1 /0 ib`, `/1 ib`: ROL, ROR r64, imm8 -/
  | rot (left : Bool) (r : Nat) (n : Nat)
  /-- `C6 /0 ib`, `66 C7 /0 iw`: MOV m8, imm8; MOV m16, imm16 -/
  | storeImm (n : Nat) (a : Keyproof.Addr) (v : UInt64)
  /-- `FA`, `FC`, `F4` -/
  | cli | cld | hlt
  /-- `0F 20 /r`: MOV r64, CRn; `0F 22 /r`: MOV CRn, r64 -/
  | rdcr (r cr : Nat)
  | wrcr (cr r : Nat)
  /-- `0F 01 /2`, `0F 01 /3`: LGDT, LIDT m; `0F 00 /3`: LTR r16 -/
  | lgdt (a : Keyproof.Addr)
  | lidt (a : Keyproof.Addr)
  | ltr (r : Nat)
  /-- `0F 30`, `0F 32`, `F3 0F 01 D9`, `F2 0F 01 FF` -/
  | wrmsr | rdmsr | vmgexit | pvalidate
  /-- `FF /4`: JMP r64 -/
  | jmpR (r : Nat)
  /-- `F3 A4`, `F3 REX.W A5`, `F3 AA`, `F3 REX.W AB` -/
  | rep (k : Str)
  deriving DecidableEq, Repr

/-- The instructions of the shim that keyproof's decoder does not have, at the code `f`; `none`: not one of them.  The encodings
are Intel's SDM vol. 2 (AMD's APM vol. 3 for VMGEXIT and PVALIDATE).  REX is read as keyproof's `modrm` reads it. -/
def decodeMore (f : Nat → UInt8) : Option (I × Nat) :=
  let b := fun (i : Nat) => (f i).toNat
  let imm32 := fun (i : Nat) => UInt64.ofNat (Keyproof.le f i 4)
  if b 0 = 0xFA then some (.cli, 1)
  else if b 0 = 0xFC then some (.cld, 1)
  else if b 0 = 0xF4 then some (.hlt, 1)
  else if b 0 = 0x0F ∧ b 1 = 0x30 then some (.wrmsr, 2)
  else if b 0 = 0x0F ∧ b 1 = 0x32 then some (.rdmsr, 2)
  else if b 0 = 0xF3 ∧ b 1 = 0x0F ∧ b 2 = 0x01 ∧ b 3 = 0xD9 then some (.vmgexit, 4)
  else if b 0 = 0xF2 ∧ b 1 = 0x0F ∧ b 2 = 0x01 ∧ b 3 = 0xFF then some (.pvalidate, 4)
  else if b 0 = 0xF3 ∧ b 1 = 0xA4 then some (.rep .movsb, 2)
  else if b 0 = 0xF3 ∧ b 1 = 0xAA then some (.rep .stosb, 2)
  else if b 0 = 0xF3 ∧ b 1 = 0x48 ∧ b 2 = 0xA5 then some (.rep .movsq, 3)
  else if b 0 = 0xF3 ∧ b 1 = 0x48 ∧ b 2 = 0xAB then some (.rep .stosq, 3)
  else if 0xB0 ≤ b 0 ∧ b 0 < 0xB4 then some (.movR8 (b 0 - 0xB0) (f 1), 2)
  else if [0x05, 0x0D, 0x25, 0x3D].contains (b 0) ∨ (b 0 = 0x48 ∧ [0x05, 0x0D, 0x25, 0x3D].contains (b 1)) then
    let q := b 0 = 0x48
    let o := if q then b 1 else b 0
    let k : Keyproof.Alu := if o = 0x05 then .add else if o = 0x0D then .or else if o = 0x25 then .and else .cmp
    if q then some (.aluA k .q (Keyproof.sx f 2 4), 6) else some (.aluA k .d (imm32 1), 5)
  else if b 0 = 0xC6 then
    match Keyproof.modrm 0 f 1 with
    | (r, .mem a, n) => if r = 0 then some (.storeImm 1 a (f n).toUInt64, n + 1) else none
    | _ => none
  else if b 0 = 0x66 ∧ b 1 = 0xC7 then
    match Keyproof.modrm 0 f 2 with
    | (r, .mem a, n) => if r = 0 then some (.storeImm 2 a (.ofNat (Keyproof.le f n 2)), n + 2) else none
    | _ => none
  else
    let hasRex := b 0 / 16 = 4
    let rex := if hasRex then b 0 % 16 else 0
    let i := if hasRex then 1 else 0
    if b i = 0x0F ∧ b (i + 1) = 0xB6 then
      match Keyproof.modrm rex f (i + 2) with
      | (d, .reg r, n) => if hasRex ∨ r < 4 then some (.movzx d (.reg r), n) else none
      | (d, .mem a, n) => some (.movzx d (.mem a), n)
      | _ => none
    else if b i = 0x0F ∧ (b (i + 1) = 0x20 ∨ b (i + 1) = 0x22) then
      -- the r/m field is always a register; with REX.R the CR's number is 8 more
      let m := b (i + 2)
      let cr := m / 8 % 8 + (if rex / 4 % 2 = 1 then 8 else 0)
      let r := m % 8 + (if rex % 2 = 1 then 8 else 0)
      if m / 64 ≠ 3 then none else if b (i + 1) = 0x20 then some (.rdcr r cr, i + 3) else some (.wrcr cr r, i + 3)
    else if b i = 0x0F ∧ b (i + 1) = 0x01 then
      match Keyproof.modrm rex f (i + 2) with
      | (r, .mem a, n) => if r % 8 = 2 then some (.lgdt a, n) else if r % 8 = 3 then some (.lidt a, n) else none
      | _ => none
    else if b i = 0x0F ∧ b (i + 1) = 0x00 then
      match Keyproof.modrm rex f (i + 2) with
      | (r, .reg q, n) => if r % 8 = 3 then some (.ltr q, n) else none
      | _ => none
    else if b i = 0xFF then
      match Keyproof.modrm rex f (i + 1) with
      | (r, .reg q, n) => if r % 8 = 4 then some (.jmpR q, n) else none
      | _ => none
    else if b i = 0xC1 ∧ rex / 8 = 1 then
      match Keyproof.modrm rex f (i + 1) with
      | (r, .reg q, n) => if r % 8 = 0 then some (.rot true q (b n), n + 1) else if r % 8 = 1 then some (.rot false q (b n), n + 1) else none
      | _ => none
    else none

/-- The instruction at `here`, with the code `f`, and its length: keyproof's decoder's, or else one of the shim's others. -/
def decode (here : UInt64) (f : Nat → UInt8) : Option (I × Nat) :=
  match Keyproof.decode here f with
  | some (i, n) => some (.k i, n)
  | none => decodeMore f

/-- Of keyproof's instructions, those that are SSE's: they have a rule only with SSE on (CR0.EM and CR0.TS clear, CR4.OSFXSR
set); without, the CPU raises #UD or #NM. -/
def isSse : Keyproof.I → Bool
  | .movdquLd .. | .movdquSt .. | .movqLd .. | .xop .. | .pslldq .. | .pmovmskb .. => true
  | _ => false

def S.sseOn (s : S) : Bool := s.cr0 &&& 0xC == 0 && s.cr4 &&& 0x200 != 0

/-- The flags PVALIDATE leaves: CF as given, the rest whatever (`Hw.undef`, by how many PVALIDATEs came before). -/
def pvFlags (H : Hw) (n : Nat) (cf : Bool) : Keyproof.Flags :=
  ⟨cf, H.undef 3 (.ofNat n) 1, H.undef 3 (.ofNat n) 2, H.undef 3 (.ofNat n) 3, H.undef 3 (.ofNat n) 4, H.undef 3 (.ofNat n) 5⟩

/-- What one instruction does, `next` being the address after it.  `none`: no rule.  (A write of CR3 is `Known.cr3`'s, below.)
ASSUMED: this is what Intel's SDM and AMD's APM say of these instructions, and of keyproof's (`Keyproof.exec`); across a VMGEXIT the
registers and private memory are as they were, and the host sees and changes the shared bytes and the GHCB's MSR, nothing else. -/
def exec (H : Hw) (next : UInt64) (s0 : S) (ins : I) : Option S :=
  let s := { s0 with rip := next }
  let r := s.reg
  match ins with
  | .k i =>
    if isSse i && !s0.sseOn then none else
    (Keyproof.exec H.k next s0.kc i).map fun (c, e) => { s0.after e with rip := c.rip, reg := c.reg, xmm := c.xmm, fl := c.fl }
  | .movR8 d v => if d < 4 then some (s.set d ((r d &&& 0xFFFFFFFFFFFFFF00) ||| v.toUInt64)) else none
  | .aluA k w v =>
    let a := (r 0).toNat % Keyproof.mask w
    let (res, f) := Keyproof.aluVal k w a v.toNat (H.undef Keyproof.undefAluAf (.ofNat a) v)
    some { (match res with | some x => s.set 0 (.ofNat x) | none => s) with fl := f }
  | .movzx d (.reg q) => some (s.set d (r q &&& 0xFF))
  | .movzx d (.mem a) => (s0.ld (s0.kc.ea next a) 1).map fun (v, e) => { (s0.after e).set d (.ofNat v) with rip := next }
  | .movzx _ (.imm _) => none
  | .rot left d n =>
    let n := n % 64
    if n = 0 then some s else
    let v := r d
    let res := if left then (v <<< .ofNat n) ||| (v >>> .ofNat (64 - n)) else (v >>> .ofNat n) ||| (v <<< .ofNat (64 - n))
    let msb := fun (x : UInt64) => x >>> 63 == 1
    let cf := if left then res &&& 1 == 1 else msb res
    let of := if n = 1 then (if left then msb res != cf else msb res != (res >>> 62 &&& 1 == 1)) else H.undef 4 v (.ofNat n)
    some { s.set d res with fl := { s.fl with cf := cf, of := of } }
  | .storeImm n a v => (s0.wr (s0.kc.ea next a) n v.toNat).map fun e => { s0.after e with rip := next }
  | .cli => some { s with intr := false }
  | .cld => some { s with df := false }
  -- the host may run the CPU on
  | .hlt => some s
  | .rdcr d cr =>
    if cr = 0 then some (s.set d s.cr0) else if cr = 2 then some (s.set d s.cr2) else if cr = 3 then some (s.set d s.cr3)
    else if cr = 4 then some (s.set d s.cr4) else none
  /- Of CR0 only MP, EM and TS (bits 1 to 3) may change, of CR4 only OSFXSR and OSXMMEXCPT (bits 9, 10); any other write has no
  rule.  CR3: `Known.cr3`. -/
  | .wrcr cr q =>
    if cr = 0 ∧ (r q ^^^ s.cr0) &&& ~~~0xE = 0 then some { s with cr0 := r q }
    else if cr = 4 ∧ (r q ^^^ s.cr4) &&& ~~~0x600 = 0 then some { s with cr4 := r q }
    else none
  | .lgdt a | .lidt a =>
    let ea := s0.kc.ea next a
    match s0.ld ea 2, s0.ld (ea + 2) 8 with
    | some (lim, e1), some (base, e2) =>
      let s1 := { s0.after (e1 ++ e2) with rip := next }
      some (match ins with | .lgdt _ => { s1 with gdtr := ⟨base, lim⟩ } | _ => { s1 with idtr := ⟨base, lim⟩ })
    | _, _ => none
  /- LTR: the descriptor (16 bytes, in the GDT, the guest's alone) must be a present available 64-bit TSS of privilege 0 with a
  limit of 0x67 or more; the CPU marks it busy, a store to its access byte. -/
  | .ltr q =>
    let sel := (r q).toNat % 65536
    if sel % 8 ≠ 0 ∨ sel < 8 ∨ s0.gdtr.limit < sel + 15 then none else
    let a : UInt64 := .ofNat (s0.gdtr.base + sel)
    match s0.pword a, s0.pword (a + 8) with
    | some lo, some hi =>
      let lim := lo % 65536 + 65536 * (lo / 2 ^ 48 % 16)
      let limit := if lo / 2 ^ 55 % 2 = 1 then 4096 * lim + 4095 else lim
      let base := lo / 65536 % 2 ^ 24 + 2 ^ 24 * (lo / 2 ^ 56 % 256) + 2 ^ 32 * (hi % 2 ^ 32)
      if lo / 2 ^ 40 % 256 ≠ 0x89 ∨ limit < 0x67 then none else
      (s0.wr (a + 5) 1 0x8B).map fun e => { s0.after e with rip := next, tr := ⟨sel, base, limit, 0x8B, false⟩ }
    | _, _ => none
  | .wrmsr => if r 1 &&& 0xFFFFFFFF = 0xC0010130 then some { s with msr := (r 2 <<< (32 : UInt64)) ||| (r 0 &&& 0xFFFFFFFF) } else none
  | .rdmsr => if r 1 &&& 0xFFFFFFFF = 0xC0010130 then some ((s.set 0 (s.msr &&& 0xFFFFFFFF)).set 2 (s.msr >>> (32 : UInt64))) else none
  -- a request to the host: its answer is the MSR's new value, and what it does to the shared bytes (stage 0's `vmgexitMsr`)
  | .vmgexit => match Prim.vmgexitMsr s.msr s.st with | .ok v st => some { s with msr := v, st := st } | _ => none
  /- PVALIDATE of the 4 KB page RAX, to validate (ECX 0, EDX 1).  As stage 0's model: only a private page below 4 GB that is not
  validated has a rule (and, by `Known`, one never asked for before: a host can put another page behind an address, which is then
  not validated, and PVALIDATE of it would take that one).  ASSUMED: with EAX = 0 the page is validated after it (and CF clear,
  since it was not before); otherwise it failed, and nothing has changed but RAX and the flags. -/
  | .pvalidate =>
    let page := r 0
    if page &&& 0xFFF = 0 ∧ page.toNat < 2 ^ 32 ∧ r 1 &&& 0xFFFFFFFF = 0 ∧ r 2 &&& 0xFFFFFFFF = 1 ∧ s.st.shared page = false ∧
        s.st.rmp page = false then
      let st := { s.st with trace := s.st.trace ++ [.pvalidate page 0 1] }
      let code := H.pvalidate s.npv &&& 0xFFFFFFFF
      if code ≠ 0 then some { (s.set 0 code) with st := st, npv := s.npv + 1, fl := pvFlags H s.npv (H.undef 3 (.ofNat s.npv) 0) }
      else some { (s.set 0 0) with st := { st with rmp := fun g => g == page || st.rmp g }, npv := s.npv + 1, fl := pvFlags H s.npv false }
    else none
  | .jmpR q => some { s with rip := r q }
  /- One element of a REP string instruction, with DF clear: RCX 0, it is done; else the element is moved or stored, RSI and RDI
  advance, RCX counts down, and RIP stays.  So an event can come between any two. -/
  | .rep k =>
    if s0.df then none
    else if r 1 = 0 then some s
    else
      let n := k.size
      let val := if k.moves then s0.ld (r 6) n else some ((r 0).toNat % 256 ^ n, [])
      match val with
      | some (v, e1) =>
        (s0.wr (r 7) n v).map fun e2 =>
          (((s0.after (e1 ++ e2)).set 1 (r 1 - 1)).set 7 (r 7 + .ofNat n)).set 6 (if k.moves then r 6 + .ofNat n else r 6)
      | none => none

/-! ## Events -/

/-- An event the host injects, or an exception, delivered through the gate for vector `v`, `frame` being the words the CPU pushes
(lowest address first; SS, RSP, RFLAGS, CS, RIP, and an error code or not).  The model leaves their values open: the claims hold
for any.  Only a present 64-bit interrupt gate of privilege 0 on an IST stack, to a 64-bit code segment of privilege 0, has a rule:
the IDT entry, the GDT entry, the TSS's IST slot and the stack the frame goes to must be the guest's alone.  The CPU clears IF and
TF; the stack is the IST's, aligned down to 16, whatever RSP was (AMD APM vol. 2, 8.9.4).  `none`: anything else, which the model
does not follow (`Step.lost`). -/
def deliver (s : S) (v : Nat) (frame : List UInt64) : Option S :=
  if ¬ (v < 256 ∧ (frame.length = 5 ∨ frame.length = 6) ∧ s.cs.2 = true ∧ s.idtr.limit ≥ 16 * v + 15) then none else
  let g : UInt64 := .ofNat (s.idtr.base + 16 * v)
  match s.pword g, s.pword (g + 8) with
  | some lo, some hi =>
    let off := lo % 65536 + 65536 * (lo / 2 ^ 48) + 2 ^ 32 * (hi % 2 ^ 32)
    let sel := lo / 65536 % 65536
    let ist := lo / 2 ^ 32 % 8
    if lo / 2 ^ 40 % 256 ≠ 0x8E ∨ ist = 0 ∨ sel % 8 ≠ 0 ∨ sel = 0 ∨ s.gdtr.limit < sel + 7 ∨ s.tr.acc ≠ 0x8B ∨
        s.tr.limit < 0x24 + 8 * ist - 1 then none else
    match s.pword (.ofNat (s.gdtr.base + sel)), s.pword (.ofNat (s.tr.base + 0x24 + 8 * (ist - 1))) with
    | some d, some sp =>
      -- present, privilege 0, code, readable, accessed (so the CPU writes nothing to it); L set, D clear
      if d / 2 ^ 40 % 256 ≠ 0x9B ∨ d / 2 ^ 53 % 4 ≠ 1 then none else
      let rsp : UInt64 := .ofNat (sp / 16 * 16 - 8 * frame.length)
      let e := (List.range (8 * frame.length)).map fun i => (⟨rsp + .ofNat i, true, UInt8.ofNat ((frame.getD (i / 8) 0).toNat / 256 ^ (i % 8))⟩ : Keyproof.Acc)
      if sp / 16 * 16 < 8 * frame.length ∨ !(e.all fun a => s.priv a.addr) then none else
      some { (s.after e).set 4 rsp with rip := .ofNat off, intr := false, tf := false, cs := (⟨sel, 0, 0xFFFFFFFF, 0x9B, false⟩, true) }
    | _, _ => none
  | _, _ => none

/-! ## Steps -/

/-- The whole CPU: running, or stopped (not running, and not run again). -/
inductive W where
  | run (s : S)
  | off

/-- The instruction's bytes: from memory.  ASSUMED: the CPU fetches what memory holds, and only from bytes that are the guest's
alone (an SEV-SNP guest's instruction fetches are always private). -/
def S.fetch (s : S) : Nat → UInt8 := fun i => s.st.mem (s.rip + .ofNat i)

/-- PVALIDATE has a rule only for a page it was never asked for before (stage 0's record included). -/
def Fresh (s : S) : I → Prop
  | .pvalidate => s.st.trace.all (· ≠ .pvalidate (s.reg 0) 0 1) = true
  | _ => True

/-- The steps the model has a rule for, instruction by instruction; the tables must say what the model takes them to say. -/
inductive Known (H : Hw) : W → W → Prop where
  | step {s s' i len} : Mapped H s → decode s.rip s.fetch = some (i, len) → (∀ k < len, s.priv (s.rip + .ofNat k) = true) →
      Fresh s i → exec H (s.rip + .ofNat len) s i = some s' → Known H (.run s) (.run s')
  /-- MOV CR3, r64: the new tables must map the low 4 GB onto itself, and say what is shared, which the model then takes. -/
  | cr3 {s q len sh} : Mapped H s → decode s.rip s.fetch = some (.wrcr 3 q, len) → (∀ k < len, s.priv (s.rip + .ofNat k) = true) →
      Tables H s.st.mem (s.reg q) sh →
      Known H (.run s) (.run { s with rip := s.rip + .ofNat len, cr3 := s.reg q, st := { s.st with shared := sh } })

/-- What the host does at a step: let the CPU run an instruction, deliver an event (any vector, any moment), or stop it. -/
inductive Lab where
  | step
  | event (v : Nat) (frame : List UInt64)
  | off
  deriving DecidableEq

/-- The steps with a rule, by what the host does.  An event has a rule only if there is a gate the CPU can read (stage 0's
`GateFor`); with none, ASSUMED as in stage 0's model: nothing changes (the CPU shuts down, which is `off`, or the host runs it again
and it is where it was, which is no step). -/
inductive Go (H : Hw) : Lab → W → W → Prop where
  | step {w w'} : Known H w w' → Go H .step w w'
  | event {s v fr s'} : Stage0.GateFor s.idtr s.st.rmp → deliver s v fr = some s' → Go H (.event v fr) (.run s) (.run s')
  | off {w} : Go H .off w .off

inductive Step (H : Hw) : W → W → Prop where
  | go {l w w'} : Go H l w w' → Step H w w'
  /-- No rule: anything. -/
  | wild {s w'} : (∀ w1, ¬ Known H (.run s) w1) → Step H (.run s) w'
  /-- An event (a vector, and a frame of five or six words) that finds a gate the CPU can read, but the model does not follow:
  anything. -/
  | lost {s v fr w'} : v < 256 → (fr.length = 5 ∨ fr.length = 6) → Stage0.GateFor s.idtr s.st.rmp → deliver s v fr = none →
      Step H (.run s) w'

/-- Any number of steps. -/
inductive Reach (H : Hw) (w0 : W) : W → Prop where
  | refl : Reach H w0 w0
  | step {w w'} : Reach H w0 w → Step H w w' → Reach H w0 w'

end Shim
