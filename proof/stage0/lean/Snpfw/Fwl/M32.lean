import Snpfw.Fwl.Decode

/-!
# A 32-bit machine, for the reset code

`rom/start.S` switches to 32-bit protected mode (flat segments, no paging) and jumps to
`fw_reset32`, bytes Lean writes (`Fwl/Reset32.lean`): SEV detection, the page tables, the
switch to long mode (CR4.PAE, CR3, EFER.LME, CR0.PG) and the far jump to `fw_entry`.  This is
the machine it runs on: a decoder for the instruction forms it uses,
written from the AMD64 manual's opcode tables (32-bit operand and address size, no prefixes
but `F3` on `stos`), and what each does (`Exec32`).  The code is fetched from `img` (the ROM's
bytes; no store reaches them: `Exec32`); the RAM is `mem`, bytes at physical addresses.
CPUID and RDMSR answer whatever the CPU (`Cpu`) answers, but for EFER, which is state here
(`efer`, written by WRMSR), as are CR0, CR3 and CR4.  Reading SEV_STATUS may fault
(`statusFaults`); `rom/start.S`'s #GP handler then makes it read 0, its frame changing only
0x8ff0-0x8fff (proved of its bytes: `served_rdmsr` in `Proofs/Gp32.lean`).

The direction flag is clear and interrupts are off (`start_ok` in `Proofs/Start.lean`).  Assumed:
turning paging on (CR0.PG) changes no fetch: the code runs on the identity map it built, which
covers the ROM.
-/

namespace Snpfw.Fwl

/-- What CPUID (on EAX, ECX) and RDMSR (on ECX) answer. -/
structure Cpu where
  cpuid : UInt32 → UInt32 → UInt32 × UInt32 × UInt32 × UInt32
  msr : UInt32 → UInt64
  /-- Whether RDMSR of SEV_STATUS (`C001_0131`) faults (#GP: KVM without SEV, other vendors) -/
  statusFaults : Bool

/-- What RDMSR of SEV_STATUS leaves in EDX:EAX: the MSR, or 0 from `rom/start.S`'s #GP handler. -/
def Cpu.status (cpu : Cpu) : UInt64 := if cpu.statusFaults then 0 else cpu.msr 0xC0010131

/-- SEV_STATUS says SEV-SNP (bits 0-2: SEV, SEV-ES, SNP). -/
def Cpu.Snp (cpu : Cpu) : Prop := cpu.status.toUInt32 &&& 7 = 7

inductive Alu32 where
  | add | or | and | sub | cmp
  deriving DecidableEq, Repr

inductive Cc32 where
  /-- `jb`: CF -/
  | b
  /-- `jae`: not CF -/
  | ae
  /-- `je`: ZF -/
  | e
  /-- `jne`: not ZF -/
  | ne
  deriving DecidableEq, Repr

inductive I32 where
  /-- `31 /r`, mod 11: `xor r/m32, r32` -/
  | xorRR (d s : Nat)
  /-- `B8+r id` -/
  | movImm (r : Nat) (imm : UInt32)
  /-- `89 /r`, mod 11: `mov r/m32, r32` -/
  | movRR (d s : Nat)
  /-- `0F A2` -/
  | cpuid
  /-- `0F 32` -/
  | rdmsr
  /-- `0F 30` -/
  | wrmsr
  /-- `0F 20 /r`, mod 11: `mov r32, crN` (N = 0, 3, 4) -/
  | movFromCr (r c : Nat)
  /-- `0F 22 /r`, mod 11: `mov crN, r32` (N = 0, 3, 4) -/
  | movToCr (c r : Nat)
  /-- `0F BA /4 ib`, mod 11: `bt r/m32, imm8` -/
  | btImm (r n : Nat)
  /-- `83 /n ib` (sign-extended), `81 /n id`, `05 id`, `0D id`, `3D id`, mod 11: `op r/m32, imm` -/
  | alu (op : Alu32) (r : Nat) (imm : UInt32)
  /-- `D3 /4`, mod 11: `shl r/m32, cl` -/
  | shlCl (r : Nat)
  /-- `F3 AB`: `rep stosd` -/
  | repStosd
  /-- `C7 /0`, mod 00 r/m 101: `mov dword [disp32], imm32` -/
  | movAbsImm (a : Nat) (imm : UInt32)
  /-- `89 /r`, mod 00 r/m 101: `mov [disp32], r32` -/
  | movAbsR (a : Nat) (s : Nat)
  /-- `89 /r`, mod 00 or 01 (no SIB): `mov [base + disp], r32` -/
  | movMemR (base : Nat) (disp : UInt32) (s : Nat)
  /-- `C7 /0`, mod 01 (no SIB): `mov dword [base + disp8], imm32` -/
  | movMemImm (base : Nat) (disp : UInt32) (imm : UInt32)
  /-- `72`/`73`/`74 cb` -/
  | jcc (cc : Cc32) (target : Int)
  /-- `E2 cb`: `loop` -/
  | loop (target : Int)
  /-- `40+r`: `inc r32` -/
  | inc (r : Nat)
  /-- `8B /r`, mod 00 r/m 101: `mov r32, [disp32]` -/
  | movRAbs (d : Nat) (a : Nat)
  /-- `8B /r`, mod 01 (no SIB): `mov r32, [base + disp8]` -/
  | movRMem (d base : Nat) (disp : UInt32)
  /-- `81 /7 id` mod 00, `83 /7 ib` mod 01 (no SIB): `cmp dword [base + disp], imm` -/
  | cmpMem (base : Nat) (disp imm : UInt32)
  /-- `EB cb`, or `E9 cd` with the offset in the bytes: `jmp` -/
  | jmp (target : Int)
  /-- `F4`: the end of a run -/
  | hlt
  /-- `E9` with an offset the assembler fills (`.long s - . - 4`): out of the code -/
  | jmpSym (s : String)
  /-- `EA` with the absolute address of `s` and a selector: `ljmp sel:s`, out of the code -/
  | ljmp (sel : Nat) (s : String)
  deriving DecidableEq, Repr

/-- An 8-bit field as a signed 32-bit value. -/
def sx8 (v : Nat) : UInt32 := if v < 128 then UInt32.ofNat v else UInt32.ofNat (v + (2 ^ 32 - 256))

/-- An 8-bit field as a signed offset. -/
def sxI8 (v : Nat) : Int := if v < 128 then v else (v : Int) - 256

def alu32Of (ext : Nat) : Option Alu32 :=
  if ext = 0 then some .add else if ext = 1 then some .or else if ext = 4 then some .and else if ext = 5 then some .sub
  else if ext = 7 then some .cmp else none

/-- The instruction at byte `here`, and its length. -/
def decode32 (here : Nat) : List Piece → Option (I32 × Nat)
  | .byte o :: r =>
    let b := o.toNat
    if b = 0x31 then
      match r with
      | .byte m :: _ => if m.toNat / 64 = 3 then some (.xorRR (m.toNat % 8) (m.toNat / 8 % 8), 2) else none
      | _ => none
    else if b = 0x8B then
      match r with
      | .byte m :: r' =>
        let md := m.toNat / 64
        let rg := m.toNat / 8 % 8
        let rm := m.toNat % 8
        if md = 0 ∧ rm = 5 then (rd32 r').map fun a => (.movRAbs rg a, 6)
        else if md = 1 ∧ rm ≠ 4 then
          match r' with
          | .byte d :: _ => some (.movRMem rg rm (sx8 d.toNat), 3)
          | _ => none
        else none
      | _ => none
    else if b = 0xF4 then some (.hlt, 1)
    else if b = 0xEB then
      match r with
      | .byte i :: _ => some (.jmp (here + 2 + sxI8 i.toNat), 2)
      | _ => none
    else if b = 0x89 then
      match r with
      | .byte m :: r' =>
        let md := m.toNat / 64
        let rg := m.toNat / 8 % 8
        let rm := m.toNat % 8
        if md = 3 then some (.movRR rm rg, 2)
        else if md = 0 ∧ rm = 5 then (rd32 r').map fun a => (.movAbsR a rg, 6)
        else if md = 0 ∧ rm ≠ 4 then some (.movMemR rm 0 rg, 2)
        else if md = 1 ∧ rm ≠ 4 then
          match r' with
          | .byte d :: _ => some (.movMemR rm (sx8 d.toNat) rg, 3)
          | _ => none
        else none
      | _ => none
    else if 0xB8 ≤ b ∧ b < 0xC0 then (rd32 r).map fun v => (.movImm (b - 0xB8) (UInt32.ofNat v), 5)
    else if b = 0x0F then
      match r with
      | .byte c :: r' =>
        if c.toNat = 0xA2 then some (.cpuid, 2)
        else if c.toNat = 0x32 then some (.rdmsr, 2)
        else if c.toNat = 0x30 then some (.wrmsr, 2)
        else if c.toNat = 0x20 ∨ c.toNat = 0x22 then
          match r' with
          | .byte m :: _ =>
            let n := m.toNat / 8 % 8
            if m.toNat / 64 = 3 ∧ (n = 0 ∨ n = 3 ∨ n = 4) then
              some (if c.toNat = 0x20 then .movFromCr (m.toNat % 8) n else .movToCr n (m.toNat % 8), 3)
            else none
          | _ => none
        else if c.toNat = 0xBA then
          match r' with
          | .byte m :: .byte n :: _ =>
            if m.toNat / 8 = 0x1C then some (.btImm (m.toNat % 8) n.toNat, 4) else none
          | _ => none
        else none
      | _ => none
    else if b = 0x3D then (rd32 r).map fun v => (.alu .cmp 0 (UInt32.ofNat v), 5)
    else if b = 0x05 then (rd32 r).map fun v => (.alu .add 0 (UInt32.ofNat v), 5)
    else if b = 0x0D then (rd32 r).map fun v => (.alu .or 0 (UInt32.ofNat v), 5)
    else if b = 0x83 then
      match r with
      | .byte m :: .byte i :: r' =>
        if m.toNat / 64 = 3 then (alu32Of (m.toNat / 8 % 8)).map fun op => (.alu op (m.toNat % 8) (sx8 i.toNat), 3)
        else if m.toNat / 64 = 1 ∧ m.toNat / 8 % 8 = 7 ∧ m.toNat % 8 ≠ 4 then
          match r' with
          | .byte j :: _ => some (.cmpMem (m.toNat % 8) (sx8 i.toNat) (sx8 j.toNat), 4)
          | _ => none
        else none
      | _ => none
    else if b = 0x81 then
      match r with
      | .byte m :: r' =>
        if m.toNat / 64 = 3 then
          (alu32Of (m.toNat / 8 % 8)).bind fun op => (rd32 r').map fun v => (.alu op (m.toNat % 8) (UInt32.ofNat v), 6)
        else if m.toNat / 64 = 0 ∧ m.toNat / 8 % 8 = 7 ∧ m.toNat % 8 ≠ 4 ∧ m.toNat % 8 ≠ 5 then
          (rd32 r').map fun v => (.cmpMem (m.toNat % 8) 0 (UInt32.ofNat v), 6)
        else none
      | _ => none
    else if b = 0xD3 then
      match r with
      | .byte m :: _ => if m.toNat / 8 = 0x1C then some (.shlCl (m.toNat % 8), 2) else none
      | _ => none
    else if b = 0xF3 then (if isByte r 0xAB then some (.repStosd, 2) else none)
    else if b = 0xC7 then
      match r with
      | .byte m :: r' =>
        if m.toNat = 0x05 then
          (rd32 r').bind fun a => (rd32 (r'.drop 4)).map fun v => (.movAbsImm a (UInt32.ofNat v), 10)
        else if m.toNat / 64 = 1 ∧ m.toNat / 8 % 8 = 0 ∧ m.toNat % 8 ≠ 4 then
          match r' with
          | .byte d :: r'' => (rd32 r'').map fun v => (.movMemImm (m.toNat % 8) (sx8 d.toNat) (UInt32.ofNat v), 7)
          | _ => none
        else none
      | _ => none
    else if 0x40 ≤ b ∧ b < 0x48 then some (.inc (b - 0x40), 1)
    else if b = 0xE9 then
      match r with
      | .rel s 0 :: .rel s1 1 :: .rel s2 2 :: .rel s3 3 :: _ =>
        if s1 = s ∧ s2 = s ∧ s3 = s then some (.jmpSym s, 5) else none
      | _ => (rd32 r).map fun v => (.jmp (here + 5 + sextI v), 5)
    else if b = 0xEA then
      match r with
      | .abs s 0 :: .abs s1 1 :: .abs s2 2 :: .abs s3 3 :: .byte l :: .byte h :: _ =>
        if s1 = s ∧ s2 = s ∧ s3 = s then some (.ljmp (l.toNat + 256 * h.toNat) s, 7) else none
      | _ => none
    else
      match r with
      | .byte i :: _ =>
        let t : Int := here + 2 + sxI8 i.toNat
        if b = 0x72 then some (.jcc .b t, 2)
        else if b = 0x73 then some (.jcc .ae t, 2)
        else if b = 0x74 then some (.jcc .e t, 2)
        else if b = 0x75 then some (.jcc .ne t, 2)
        else if b = 0xE2 then some (.loop t, 2)
        else none
      | _ => none
  | _ => none

/-- The machine: EIP a byte address, the eight registers by number (EAX 0 ... EDI 7), the
flags the code reads, and the RAM. -/
structure S32 where
  eip : Nat
  reg : Nat → UInt32
  zf : Bool
  cf : Bool
  mem : Nat → UInt8
  /-- CR0, CR3, CR4 -/
  cr0 : UInt32
  cr3 : UInt32
  cr4 : UInt32
  /-- EFER (MSR 0xC0000080) -/
  efer : UInt64

/-- CR`c` (0, 3 or 4). -/
def S32.cr (m : S32) (c : Nat) : UInt32 := if c = 0 then m.cr0 else if c = 3 then m.cr3 else m.cr4

/-- The control state: CR0, CR3, CR4, EFER. -/
abbrev Ctl := UInt32 × UInt32 × UInt32 × UInt64

def S32.ctl (m : S32) : Ctl := (m.cr0, m.cr3, m.cr4, m.efer)

def upd32 (f : Nat → UInt32) (r : Nat) (v : UInt32) : Nat → UInt32 := fun q => if q = r then v else f q

/-- A little-endian dword at `a`. -/
def write32 (m : Nat → UInt8) (a : Nat) (v : UInt32) : Nat → UInt8 := fun x =>
  if a ≤ x ∧ x < a + 4 then (v >>> UInt32.ofNat (8 * (x - a))).toUInt8 else m x

/-- The little-endian dword at `a`. -/
def read32 (m : Nat → UInt8) (a : Nat) : UInt32 :=
  UInt32.ofNat ((m a).toNat + 256 * (m (a + 1)).toNat + 65536 * (m (a + 2)).toNat +
    16777216 * (m (a + 3)).toNat)

/-- `rep stosd`: `n` copies of the dword `v` from `a` up. -/
def stos (m : Nat → UInt8) (a : Nat) (v : UInt32) (n : Nat) : Nat → UInt8 := fun x =>
  if a ≤ x ∧ x < a + 4 * n then (v >>> UInt32.ofNat (8 * ((x - a) % 4))).toUInt8 else m x

def Alu32.val : Alu32 → UInt32 → UInt32 → UInt32
  | .add, a, b => a + b
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b
  | .sub, a, b => a - b
  | .cmp, a, _ => a

def Cc32.holds : Cc32 → Bool → Bool → Bool
  | .b, _, cf => cf
  | .ae, _, cf => !cf
  | .e, zf, _ => zf
  | .ne, zf, _ => !zf

/-- What one instruction does; `next` is the address after it.  Flags the code never reads
after an instruction may be anything.  A store has a step only below the ROM (4 GB - 64 KB): the ROM's
pages are memory too, and the proofs show every store the code makes is below them, so that what it
fetches is what the launch put there. -/
inductive Exec32 (cpu : Cpu) (next : Nat) : I32 → S32 → S32 → Prop where
  | xorRR {m d s zf cf} : Exec32 cpu next (.xorRR d s) m
      { m with eip := next, reg := upd32 m.reg d (m.reg d ^^^ m.reg s), zf := zf, cf := cf }
  | movImm {m r imm} : Exec32 cpu next (.movImm r imm) m { m with eip := next, reg := upd32 m.reg r imm }
  | movRR {m d s} : Exec32 cpu next (.movRR d s) m { m with eip := next, reg := upd32 m.reg d (m.reg s) }
  | cpuid {m} : Exec32 cpu next .cpuid m
      (let a := cpu.cpuid (m.reg 0) (m.reg 1)
       { m with eip := next,
                reg := upd32 (upd32 (upd32 (upd32 m.reg 0 a.1) 3 a.2.1) 1 a.2.2.1) 2 a.2.2.2 })
  /-- EFER is state; SEV_STATUS is `cpu.status`, and when the read faults the handler's frame
  (its stack at 0x9000) changes 0x8ff0-0x8fff, nothing else. -/
  | rdmsr {m mem'} :
      (m.reg 1 = 0xC0010131 ∧ cpu.statusFaults = true →
        ∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → mem' x = m.mem x) →
      (¬ (m.reg 1 = 0xC0010131 ∧ cpu.statusFaults = true) → mem' = m.mem) → Exec32 cpu next .rdmsr m
      (let v := if m.reg 1 = 0xC0000080 then m.efer else if m.reg 1 = 0xC0010131 then cpu.status
        else cpu.msr (m.reg 1)
       { m with eip := next, reg := upd32 (upd32 m.reg 0 v.toUInt32) 2 (v >>> 32).toUInt32, mem := mem' })
  | movRAbs {m d a} : Exec32 cpu next (.movRAbs d a) m
      { m with eip := next, reg := upd32 m.reg d (read32 m.mem a) }
  | movRMem {m d base disp} : Exec32 cpu next (.movRMem d base disp) m
      { m with eip := next, reg := upd32 m.reg d (read32 m.mem (m.reg base + disp).toNat) }
  | cmpMem {m base disp imm} : Exec32 cpu next (.cmpMem base disp imm) m
      (let v := read32 m.mem (m.reg base + disp).toNat
       { m with eip := next, zf := v == imm, cf := decide (v < imm) })
  | jmp {m t} : Exec32 cpu next (.jmp t) m { m with eip := t.toNat }
  | wrmsr {m} : m.reg 1 = 0xC0000080 → Exec32 cpu next .wrmsr m
      { m with eip := next, efer := ((m.reg 2).toUInt64 <<< 32) ||| (m.reg 0).toUInt64 }
  | movFromCr {m r c} : Exec32 cpu next (.movFromCr r c) m
      { m with eip := next, reg := upd32 m.reg r (m.cr c) }
  | movToCr {m c r} : Exec32 cpu next (.movToCr c r) m
      { m with eip := next, cr0 := if c = 0 then m.reg r else m.cr0,
               cr3 := if c = 3 then m.reg r else m.cr3, cr4 := if c = 4 then m.reg r else m.cr4 }
  | btImm {m r n} : Exec32 cpu next (.btImm r n) m
      { m with eip := next, cf := (m.reg r >>> UInt32.ofNat (n % 32)) &&& 1 == 1 }
  | alu {m op r imm zf cf} : op ≠ .cmp → Exec32 cpu next (.alu op r imm) m
      { m with eip := next, reg := upd32 m.reg r (op.val (m.reg r) imm), zf := zf, cf := cf }
  | cmp {m r imm} : Exec32 cpu next (.alu .cmp r imm) m
      { m with eip := next, zf := m.reg r == imm, cf := decide (m.reg r < imm) }
  | shlCl {m r zf cf} : Exec32 cpu next (.shlCl r) m
      { m with eip := next, reg := upd32 m.reg r (m.reg r <<< (m.reg 1 &&& 31)), zf := zf, cf := cf }
  | repStosd {m} : (m.reg 7).toNat + 4 * (m.reg 1).toNat ≤ 0xFFFF0000 → Exec32 cpu next .repStosd m
      { m with eip := next, mem := stos m.mem (m.reg 7).toNat (m.reg 0) (m.reg 1).toNat,
               reg := upd32 (upd32 m.reg 7 (m.reg 7 + 4 * m.reg 1)) 1 0 }
  | movAbsImm {m a imm} : a + 4 ≤ 0xFFFF0000 → Exec32 cpu next (.movAbsImm a imm) m
      { m with eip := next, mem := write32 m.mem a imm }
  | movAbsR {m a s} : a + 4 ≤ 0xFFFF0000 → Exec32 cpu next (.movAbsR a s) m
      { m with eip := next, mem := write32 m.mem a (m.reg s) }
  | movMemR {m base disp s} : (m.reg base + disp).toNat + 4 ≤ 0xFFFF0000 → Exec32 cpu next (.movMemR base disp s) m
      { m with eip := next, mem := write32 m.mem (m.reg base + disp).toNat (m.reg s) }
  | movMemImm {m base disp imm} : (m.reg base + disp).toNat + 4 ≤ 0xFFFF0000 → Exec32 cpu next (.movMemImm base disp imm) m
      { m with eip := next, mem := write32 m.mem (m.reg base + disp).toNat imm }
  | jcc {m cc t} : Exec32 cpu next (.jcc cc t) m
      { m with eip := if cc.holds m.zf m.cf then t.toNat else next }
  | loop {m t} : Exec32 cpu next (.loop t) m
      { m with eip := if m.reg 1 - 1 != 0 then t.toNat else next, reg := upd32 m.reg 1 (m.reg 1 - 1) }
  | inc {m r zf} : Exec32 cpu next (.inc r) m
      { m with eip := next, reg := upd32 m.reg r (m.reg r + 1), zf := zf }

/-- One step: decode the bytes at EIP (the code is `img`, at byte `b`) and do it. -/
def Step32 (img : List Piece) (b : Nat) (cpu : Cpu) (m m' : S32) : Prop :=
  ∃ i len, b ≤ m.eip ∧ decode32 m.eip (img.drop (m.eip - b)) = some (i, len) ∧
    Exec32 cpu (m.eip + len) i m m'

/-- Every run from `m` reaches `P`; and under SEV-SNP, where a CPUID is a #VC that nothing handles, none on the way
is at a CPUID. -/
inductive Reaches32 (img : List Piece) (b : Nat) (cpu : Cpu) (P : S32 → Prop) : S32 → Prop where
  | done {m} : P m → Reaches32 img b cpu P m
  | step {m} : (cpu.Snp → ∀ len, decode32 m.eip (img.drop (m.eip - b)) ≠ some (.cpuid, len)) →
      (∃ m', Step32 img b cpu m m') → (∀ m', Step32 img b cpu m m' → Reaches32 img b cpu P m') →
      Reaches32 img b cpu P m

theorem Reaches32.trans {img : List Piece} {b : Nat} {cpu : Cpu} {P Q : S32 → Prop} {m : S32}
    (h : Reaches32 img b cpu P m) (hq : ∀ m', P m' → Reaches32 img b cpu Q m') :
    Reaches32 img b cpu Q m := by
  induction h with
  | done hp => exact hq _ hp
  | step hc he _ ih => exact .step hc he ih

theorem Reaches32.mono {img : List Piece} {b : Nat} {cpu : Cpu} {P Q : S32 → Prop} {m : S32}
    (h : Reaches32 img b cpu P m) (hpq : ∀ m', P m' → Q m') : Reaches32 img b cpu Q m :=
  h.trans fun m' hp => .done (hpq m' hp)

/-- One instruction at `r`, then `P` from wherever it leads. -/
theorem Reaches32.at {img : List Piece} {b : Nat} {cpu : Cpu} {P : S32 → Prop} {m : S32} {r : Nat}
    {i : I32} {len : Nat} (hr : m.eip = r) (hb : b ≤ r)
    (hd : decode32 r (img.drop (r - b)) = some (i, len))
    (hex : ∃ m', Exec32 cpu (r + len) i m m')
    (h : ∀ m', Exec32 cpu (r + len) i m m' → Reaches32 img b cpu P m')
    (hc : i = .cpuid → ¬ cpu.Snp := by intro e; cases e) : Reaches32 img b cpu P m := by
  subst hr
  obtain ⟨m', hm⟩ := hex
  refine .step (fun hs l hl => hc (by rw [hd] at hl; cases hl; rfl) hs) ⟨m', i, len, hb, hd, hm⟩
    fun m'' ⟨i', len', _, hd', hm'⟩ => ?_
  rw [hd] at hd'; cases hd'
  exact h _ hm'

end Snpfw.Fwl
