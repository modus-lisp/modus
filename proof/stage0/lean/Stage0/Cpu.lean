import Snpfw.Fwl.Start

/-!
# The CPU stage 0 runs on, under SEV-SNP

One CPU, from the reset vector on, in three stretches, each on one of snpfw's machines:

* the first instructions, 16- and 32-bit (`Snpfw/Fwl/Start.lean`, a function);
* the rest of the 32-bit code: the C-bit, the page tables, the switch to 64-bit mode (`Snpfw/Fwl/M32.lean`, a relation);
* the 64-bit code, compiled and not: `exec` below.  It takes snpfw's decoder (`Snpfw/Fwl/Decode.lean`) and what a load, a
  store and an exchange with the host are (`Snpfw/Machine.lean`), and adds the six instructions snpfw has elsewhere.

**Where the model has no rule, anything may happen** (`Step.wild`): an instruction it does not know, an access to memory
it cannot vouch for, a second PVALIDATE of a page.  So a theorem about all runs is never true because the model
had nothing to say; its proof has to show that the ROM never gets to such a place.

There is one CPU: nothing else runs with the guest's key, so nothing but `Known` changes private memory.  ASSUMED: another CPU of the
guest would need registers of its own (a VMSA), which the launch measures.

What is assumed about the CPU, the PSP and the host is said here where it comes in, marked ASSUMED, and all of it together in
proof/stage0/README.md.
-/

namespace Stage0
open Snpfw Snpfw.Fwl

set_option autoImplicit false

/-! ## Around the CPU -/

/-- What is around the CPU.  Every field is any value at all: the theorem is about all of them, but for what `Launch`
(`Stage0/Statement.lean`) asks. -/
structure Hw where
  /-- The SHA-256 in the ROM. -/
  hash : List UInt8
  /-- What RDMSR answers, SEV_STATUS among it. -/
  cpu : Cpu
  /-- The place of the C-bit in a page table entry. -/
  cpos : Nat
  /-- The pages the launch validated, by their first address. -/
  rmp : UInt64 → Bool
  /-- The host's answer to the n-th request. -/
  host : Nat → UInt64
  /-- What the host has a shared byte hold at the n-th load. -/
  hostMem : Nat → UInt64 → UInt8
  /-- The code PVALIDATE fails with, by how many there were before; 0: it does not fail.  (The host can make it fail.) -/
  pvalidate : Nat → UInt64
  /-- Flags the manual leaves undefined, in the first instructions. -/
  o : Start.S → UInt32

/-- The ROM file, as the decoders take it.
ASSUMED: the CPU fetches the bytes of the file.  They are ordinary encrypted memory, which the launch filled and measured;
no store of the ROM's code reaches them (`exec` has no rule for one). -/
def Hw.rom (H : Hw) : List Piece := (Rom.file H.hash).map .byte

/-! ## 64-bit mode -/

/-- RFLAGS' bits that arithmetic changes: CF, PF, AF, ZF, SF, OF. -/
def arithFlags : UInt32 := 0x8D5

/-- What no instruction of the 64-bit code changes (`exec` has none that does). -/
structure Mode where
  /-- CS: its selector and what the CPU keeps of its descriptor, and the descriptor's L bit: 64-bit code -/
  cs : Start.Seg × Bool
  gdtr : Start.Tab
  cr0 : UInt32
  cr4 : UInt32
  efer : UInt64
  /-- RFLAGS but for the arithmetic flags: IF (bit 9), DF, TF among it -/
  rflags : UInt32

/-- The CPU in 64-bit mode.  `st` is snpfw's firmware state: the memory, which bytes are shared with the host, which pages are
validated, how much the host has been asked. -/
structure C where
  rip : Nat
  /-- by number: RAX 0, RCX 1, RDX 2, RBX 3, RSP 4, RBP 5, RSI 6, RDI 7, R8 to R15 -/
  reg : Nat → UInt64
  zf : Bool
  cf : Bool
  /-- the GHCB's MSR, C001_0130 -/
  msr : UInt64
  cr3 : UInt32
  idtr : Start.Tab
  mode : Mode
  st : St

def C.set (c : C) (r : Nat) (v : UInt64) : C := { c with reg := fun q => if q = r then v else c.reg q }
def C.flags (c : C) (f : Bool × Bool) : C := { c with zf := f.1, cf := f.2 }

/-- `n` bytes at `a` the CPU can get at: below 4 GB, and each shared or on a validated page.
ASSUMED: an access to a private page that is not validated is a fault, whatever the host has mapped there. -/
def fine (s : St) (a : UInt64) (n : Nat) : Bool :=
  decide (a.toNat + n ≤ 2 ^ 32) && (List.range n).all fun i => s.shared (a + .ofNat i) || s.rmp (pageOf (a + .ofNat i))

/-- A load.  ASSUMED: a private byte is what was last stored there; a shared one is whatever the host wants, each time. -/
def C.load8 (c : C) (a : UInt64) : Option (UInt64 × C) :=
  if fine c.st a 1 then match Prim.load8 a c.st with | .ok v s => some (v, { c with st := s }) | _ => none else none
def C.load64 (c : C) (a : UInt64) : Option (UInt64 × C) :=
  if fine c.st a 8 then match Prim.load64 a c.st with | .ok v s => some (v, { c with st := s }) | _ => none else none

/-- A store, not to the ROM. -/
def C.store8 (c : C) (a v : UInt64) : Option C :=
  if fine c.st a 1 && decide (a.toNat + 1 ≤ Rom.base) then
    match Prim.store8 a v c.st with | .ok _ s => some { c with st := s } | _ => none else none
def C.store64 (c : C) (a v : UInt64) : Option C :=
  if fine c.st a 8 && decide (a.toNat + 8 ≤ Rom.base) then
    match Prim.store64 a v c.st with | .ok _ s => some { c with st := s } | _ => none else none

/-- What the ALU instructions give, a shift's count being CL's low six bits. -/
def aluVal : BinOp → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b
  | .and, a, b => a &&& b | .or, a, b => a ||| b | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b % 64) | .shr, a, b => a >>> (b % 64)

/-- The instructions of stage 0 that snpfw's decoder for compiled code does not have. -/
inductive I where
  | known (i : MInstr)
  /-- `REX.W C1 /4 ib`: `shl r64, imm8` -/
  | shlImm (r n : Nat)
  /-- `EB cb` -/
  | jmp8 (t : Int)
  /-- `0F 30`, `0F 32`, `F3 0F 01 D9`, `F2 0F 01 FF` -/
  | wrmsr | rdmsr | vmgexit | pvalidate
  deriving DecidableEq, Repr

/-- The instruction at the address `here`, and its length. -/
def decode64 (here : Nat) (l : List Piece) : Option (I × Nat) :=
  match l with
  | .byte 0x48 :: .byte 0xC1 :: .byte m :: .byte n :: _ =>
    if m.toNat / 8 = 0x1C then some (.shlImm (m.toNat % 8) n.toNat, 4) else (decode here l).map fun (i, k) => (.known i, k)
  | .byte 0xEB :: .byte d :: _ => some (.jmp8 (here + 2 + sxI8 d.toNat), 2)
  | .byte 0x0F :: .byte 0x30 :: _ => some (.wrmsr, 2)
  | .byte 0x0F :: .byte 0x32 :: _ => some (.rdmsr, 2)
  | .byte 0xF3 :: .byte 0x0F :: .byte 0x01 :: .byte 0xD9 :: _ => some (.vmgexit, 4)
  | .byte 0xF2 :: .byte 0x0F :: .byte 0x01 :: .byte 0xFF :: _ => some (.pvalidate, 4)
  | _ => (decode here l).map fun (i, k) => (.known i, k)

/-- A jump's target, as RIP. -/
def ripOf (t : Int) : Nat := (t % 2 ^ 64).toNat
def low32 (v : UInt64) : UInt64 := v &&& 0xFFFFFFFF

/-- What one instruction does, `next` being the address after it and `u` the flags where the manual leaves them undefined, or the
code never looks at them.  `none`: no rule.  ASSUMED: this is what the AMD manual says of these instructions; and across a VMGEXIT the
registers and private memory are as they were: the host sees and changes the shared pages and the GHCB's MSR, nothing else. -/
def exec (H : Hw) (next : Nat) (u : Bool × Bool) (c0 : C) (i : I) : Option C :=
  let c := { c0 with rip := next }
  let r := c.reg
  match i with
  | .known (.movabs d v) => some (c.set d v)
  | .known (.movRR d s) => some (c.set d (r s))
  | .known (.movR32 d s) => some (c.set d (low32 (r s)))
  | .known (.movR32Imm d v) => some (c.set d v)
  | .known (.movLoad d disp) => (c.load64 (r 5 + disp)).map fun (v, c) => c.set d v
  | .known (.movStore disp s) => c.store64 (r 5 + disp) (r s)
  | .known (.push s) => (c.store64 (r 4 - 8) (r s)).map (·.set 4 (r 4 - 8))
  | .known (.pop d) => (c.load64 (r 4)).map fun (v, c) => (c.set 4 (r 4 + 8)).set d v
  | .known (.alu op) => some ((c.set 0 (aluVal op (r 0) (r 1))).flags u)
  | .known (.subRsp n) => some ((c.set 4 (r 4 - n)).flags u)
  | .known (.addRsp n) => some ((c.set 4 (r 4 + n)).flags u)
  | .known (.shrImm d n) => some ((c.set d (r d >>> .ofNat (n % 64))).flags u)
  | .shlImm d n => some ((c.set d (r d <<< .ofNat (n % 64))).flags u)
  | .known .xorEax1 => some ((c.set 0 (low32 (r 0) ^^^ 1)).flags u)
  | .known .testEax => some (c.flags (low32 (r 0) == 0, false))
  | .known .cmpRC => some (c.flags (r 0 == r 1, decide (r 0 < r 1)))
  | .known (.cmpImm n) => some (c.flags (r 0 == n, decide (r 0 < n)))
  | .known (.cmpMem disp) => (c.load64 (r 5 + disp)).map fun (v, c) => c.flags (r 0 == v, decide (r 0 < v))
  | .known (.addMem1 disp) => (c.load64 (r 5 + disp)).bind fun (v, c) => (c.store64 (r 5 + disp) (v + 1)).map (·.flags u)
  | .known (.setcc k) => some (c.set 0 ((r 0 &&& 0xFFFFFFFFFFFFFF00) ||| (if k.flags c.zf c.cf then 1 else 0)))
  | .known .movzx => some (c.set 0 (r 0 &&& 0xFF))
  | .known (.leaRip t) => some (c.set 1 (.ofInt t))
  | .known .loadIdx => (c.load64 (r 1 + r 0 * 8)).map fun (v, c) => c.set 0 v
  | .known .loadZx8 => (c.load8 (r 7)).map fun (v, c) => c.set 0 v
  | .known .store8Rdi => c.store8 (r 7) (r 6)
  | .known .storeRdi => c.store64 (r 7) (r 6)
  | .known (.jcc .z t) => some { c with rip := if c.zf then ripOf t else next }
  | .known (.jcc .nz t) => some { c with rip := if c.zf then next else ripOf t }
  | .known (.jcc .ae t) => some { c with rip := if c.cf then next else ripOf t }
  | .known (.jb t) => some { c with rip := if c.cf then ripOf t else next }
  | .known (.jmp t) | .jmp8 t => some { c with rip := ripOf t }
  | .known (.jmpR s) => some { c with rip := (r s).toNat }
  | .known (.call t) => (c.store64 (r 4 - 8) (.ofNat next)).map fun c => { c.set 4 (r 4 - 8) with rip := ripOf t }
  | .known .ret => (c.load64 (r 4)).map fun (v, c) => { c.set 4 (r 4 + 8) with rip := v.toNat }
  -- the host may run the CPU on
  | .known .hlt => some c
  | .wrmsr => if low32 (r 1) = 0xC0010130 then some { c with msr := (r 2 <<< (32 : UInt64)) ||| low32 (r 0) } else none
  | .rdmsr => if low32 (r 1) = 0xC0010130 then some ((c.set 0 (low32 c.msr)).set 2 (c.msr >>> (32 : UInt64))) else none
  -- a request to the host: its answer is the MSR's new value, and what it does to the shared pages
  | .vmgexit => match Prim.vmgexitMsr c.msr c.st with | .ok v s => some { c with msr := v, st := s } | _ => none
  /- PVALIDATE of the 4 KB page RAX.  Only a private page that is not validated, neither by the launch nor by an earlier PVALIDATE, and was never
  asked for before, has a rule.  A host can put another page behind an address, which is then not validated: PVALIDATE of a page that was
  would take that one.  ASSUMED: with EAX = 0 the page is validated after it (and CF is clear, since it was not before); otherwise it
  failed, and nothing has changed. -/
  | .pvalidate =>
    let page := r 0
    if page &&& 0xFFF = 0 ∧ page.toNat < 2 ^ 32 ∧ low32 (r 1) = 0 ∧ low32 (r 2) = 1 ∧ c.st.shared page = false ∧
        c.st.rmp page = false ∧ c.st.trace.all (· ≠ .pvalidate page 0 1) = true then
      let n := c.st.trace.length
      let s := { c.st with trace := c.st.trace ++ [.pvalidate page 0 1] }
      if H.pvalidate n &&& 0xFFFFFFFF ≠ 0 then some (({ c with st := s }.set 0 (low32 (H.pvalidate n))).flags u)
      else some (({ c with st := { s with rmp := fun g => g == page || c.st.rmp g } }.set 0 0).flags (u.1, false))
    else none
  | _ => none

/-! ## The page tables -/

/-- The word at `a`. -/
def word (mem : UInt64 → UInt8) (a : Nat) : Nat :=
  (List.range 8).foldr (fun i v => (mem (.ofNat (a + i))).toNat + 256 * v) 0

/-- An entry of the plainest sort: present, writable, not for user code, write-back (the low five bits), and nothing above the
C-bit: no reserved bit, and not NX, so what it maps can be executed. -/
def plain (cpos e : Nat) : Prop := e % 32 = 3 ∧ e < 2 ^ (cpos + 1)
instance (cpos e : Nat) : Decidable (plain cpos e) := inferInstanceAs (Decidable (_ ∧ _))

/-- The physical address and the C-bit that `va` gets from the four levels of tables at CR3 (AMD APM vol. 2, 5.3), or
`none`; and none too if an entry on the way is not a `plain` one, or a large page's address not aligned.  So what `walk` maps, the
kernel's code can read, write and execute.  ASSUMED: the CPU translates by it, takes the tables themselves from private memory, and with the C-bit set
encrypts with the guest's key (private), without it does not (shared). -/
def walk (cpos : Nat) (mem : UInt64 → UInt8) (cr3 : UInt32) (va : Nat) : Option (Nat × Bool) :=
  let addr := fun e => e % 2 ^ cpos / 4096 * 4096
  let c := fun e => e / 2 ^ cpos % 2 == 1
  let e4 := word mem (cr3.toNat / 4096 * 4096 + 8 * (va / 2 ^ 39 % 512))
  if ¬ plain cpos e4 ∨ e4 / 128 % 2 = 1 then none else
  let e3 := word mem (addr e4 + 8 * (va / 2 ^ 30 % 512))
  if ¬ plain cpos e3 then none else
  if e3 / 128 % 2 = 1 then (if addr e3 % 2 ^ 30 = 0 then some (addr e3 + va % 2 ^ 30, c e3) else none) else
  let e2 := word mem (addr e3 + 8 * (va / 2 ^ 21 % 512))
  if ¬ plain cpos e2 then none else
  if e2 / 128 % 2 = 1 then (if addr e2 % 2 ^ 21 = 0 then some (addr e2 + va % 2 ^ 21, c e2) else none) else
  let e1 := word mem (addr e2 + 8 * (va / 4096 % 512))
  if ¬ plain cpos e1 then none else some (addr e1 + va % 4096, c e1)

/-- The tables in memory map the low 4 GB onto itself, to be read, written and executed, and give the C-bit to exactly what the model takes
as private. -/
def C.Mapped (H : Hw) (c : C) : Prop :=
  ∀ x : UInt64, x.toNat < 2 ^ 32 → walk H.cpos c.st.mem c.cr3 x.toNat = some (x.toNat, !c.st.shared x)

/-! ## The whole CPU -/

inductive W where
  /-- 16- and 32-bit mode: `Start.lean`'s state, and what `M32.lean` adds.  With paging off every access is private. -/
  | low (s : Start.S) (cr3 cr4 : UInt32) (efer : UInt64)
  | high (c : C)
  /-- not running, and not run again -/
  | off

/-- The physical address of the next instruction. -/
def ip (s : Start.S) : Nat := s.cs.base + s.eip

/-- The CPU is in the code that `M32.lean`'s machine runs, which has flat segments. -/
def In32 (s : Start.S) : Prop := Rom.code32 ≤ ip s ∧ ip s < Rom.gdt ∧ s.cs.flat ∧ (s.seg 3).flat

/-- `s'` is `s` after an instruction that leaves `m'` in `M32.lean`'s terms (snpfw's `Whole.With32`): of EFLAGS, none there changes more
than the arithmetic flags. -/
structure With32 (s : Start.S) (m' : S32) (s' : Start.S) : Prop where
  m32 : s'.m32 m'.cr3 m'.cr4 m'.efer = m'
  cs : s'.cs = s.cs
  seg : s'.seg = s.seg
  gdtr : s'.gdtr = s.gdtr
  idtr : s'.idtr = s.idtr
  rflags : s'.eflags &&& ~~~arithFlags = s.eflags &&& ~~~arithFlags

/-- The bytes a 32-bit instruction loads or stores: from where, how many. -/
def touches (m : S32) : I32 → Nat × Nat
  | .movAbsImm a _ | .movAbsR a _ | .movRAbs _ a => (a, 4)
  | .movMemR b d _ | .movMemImm b d _ | .movRMem _ b d | .cmpMem b d _ => ((m.reg b + d).toNat, 4)
  | .repStosd => ((m.reg 7).toNat, 4 * (m.reg 1).toNat)
  | _ => (0, 0)

/-- The CPU just after the far jump into 64-bit mode at `rip`: the same memory and the same low halves of the
registers; the segment `d`, and the control registers, but that EFER.LMA (bit 10) is set, which the CPU did when paging went on; whatever
GHCB's MSR; nothing asked of the host, and nothing loaded or stored, in 64-bit mode yet. -/
structure Enter (H : Hw) (s : Start.S) (cr3 cr4 : UInt32) (efer : UInt64) (d : Start.Seg) (rip : Nat) (c : C) : Prop where
  rip : c.rip = rip
  reg : ∀ r < 8, low32 (c.reg r) = (s.reg r).toUInt64
  cr3 : c.cr3 = cr3
  idtr : c.idtr = s.idtr
  mode : c.mode = ⟨(d, true), s.gdtr, s.cr0, cr4, efer ||| 0x400, s.eflags &&& ~~~arithFlags⟩
  mem : ∀ x : UInt64, x.toNat < 2 ^ 32 → c.st.mem x = s.mem x.toNat
  rmp : c.st.rmp = H.rmp
  host : c.st.host = H.host ∧ c.st.hostMem = H.hostMem ∧ c.st.nexit = 0 ∧ c.st.nload = 0 ∧ c.st.trace = [] ∧ c.st.seen = []
  mapped : c.Mapped H

/-- The steps the model has a rule for. -/
inductive Known (H : Hw) : W → W → Prop where
  | start {s s' cr3 cr4 efer} : ¬ In32 s → Start.step H.o s = some s' → Known H (.low s cr3 cr4 efer) (.low s' cr3 cr4 efer)
  | code32 {s s' cr3 cr4 efer i len m'} : In32 s →
      decode32 s.eip (H.rom.drop (s.eip - Rom.base)) = some (i, len) →
      (∀ k < (touches (s.m32 cr3 cr4 efer) i).2, H.rmp (pageOf (.ofNat ((touches (s.m32 cr3 cr4 efer) i).1 + k))) = true) →
      Exec32 H.cpu (s.eip + len) i (s.m32 cr3 cr4 efer) m' → With32 s m' s' →
      Known H (.low s cr3 cr4 efer) (.low s' m'.cr3 m'.cr4 m'.efer)
  | hlt32 {s cr3 cr4 efer len} : In32 s → decode32 s.eip (H.rom.drop (s.eip - Rom.base)) = some (.hlt, len) →
      Known H (.low s cr3 cr4 efer) (.low { s with eip := s.eip + len } cr3 cr4 efer)
  /-- `EA cd cw`, with paging, PAE and long mode on, and four levels of page tables, not five (CR4.LA57): to a 64-bit code
  segment, present, of privilege 0.  The tables must map the low 4 GB onto itself, or there is no rule. -/
  | far {s cr3 cr4 efer d c} : In32 s →
      (∃ b0 b1 b2 b3 s0 s1 r, H.rom.drop (s.eip - Rom.base) = bytes [0xEA, b0, b1, b2, b3, s0, s1] ++ r ∧
        Start.desc s.gdtr (Start.le16 s0 s1) = some (d, true) ∧ d.acc = 0x9B ∧ d.big = false ∧
        Enter H s cr3 cr4 efer d (Start.le32 b0 b1 b2 b3) c) →
      s.cr0 &&& 0x80000001 = 0x80000001 → cr4 &&& 0x1020 = 0x20 → efer &&& 0x100 ≠ 0 →
      Known H (.low s cr3 cr4 efer) (.high c)
  /-- The 64-bit code; the tables must still say what the model takes them to say. -/
  | code64 {c c' i len} (u : Bool × Bool) : c.Mapped H → Rom.base ≤ c.rip →
      decode64 c.rip (H.rom.drop (c.rip - Rom.base)) = some (i, len) →
      exec H (c.rip + len) u c i = some c' → Known H (.high c) (.high c')

/-- The CPU can read a gate for some vector: it is within IDTR's limit (a gate is 4, 8 or 16 bytes, by the mode) and on a
validated page. -/
def GateFor (t : Start.Tab) (rmp : UInt64 → Bool) : Prop :=
  ∃ v < 256, ∃ n, (n = 4 ∨ n = 8 ∨ n = 16) ∧ n * v + n - 1 ≤ t.limit ∧ rmp (pageOf (.ofNat (t.base + n * v))) = true

def W.Gate (H : Hw) : W → Prop
  | .low s _ _ _ => GateFor s.idtr H.rmp
  | .high c => GateFor c.idtr c.st.rmp
  | .off => False

inductive Step (H : Hw) : W → W → Prop where
  | known {w w'} : Known H w w' → Step H w w'
  /-- No rule: anything. -/
  | wild {w w'} : w ≠ .off → (∀ w1, ¬ Known H w w1) → Step H w w'
  /-- An exception, or an event the host injects, at any moment.  If there is a gate for it, anything: the model does not
  follow it.  ASSUMED: if there is none for any vector, nothing changes: no register, no memory.  (The CPU shuts down, which is `off`;
  or the host runs it again, and it is where it was, which is no step.) -/
  | event {w w'} : w.Gate H → Step H w w'
  /-- The host stops the CPU, which it can at any moment. -/
  | off {w} : Step H w .off

/-- The CPU's next instruction is the ROM's, or it has none. -/
def InRom : W → Prop
  | .low s _ _ _ => Rom.base ≤ ip s ∧ ip s < 2 ^ 32
  | .high c => Rom.base ≤ c.rip ∧ c.rip < 2 ^ 32
  | .off => True

/-- `w` is reached from `w0` by the ROM's instructions alone: every state before `w` was in the ROM.  So a run ends at the
first instruction that is not the ROM's, before the CPU does it. -/
inductive Run (H : Hw) (w0 : W) : W → Prop where
  | refl : Run H w0 w0
  | step {w w'} : Run H w0 w → InRom w → Step H w w' → Run H w0 w'

end Stage0
