import Snpfw.Fwl.M32
import Stage0.Rom

/-!
# The start: the machine from the reset vector to flat 32-bit code

Stage 0's first instructions are the jump at the reset vector, the 16-bit switch to protected mode, and the data segment
and the empty interrupt table (stage0/rom.lisp, *START*).  This is the machine they run on: CS with its base and width, the
other segment registers, GDTR, IDTR, CR0, EFLAGS, the eight registers, the RAM; the instruction forms, from the AMD64 manual
(vol. 3's opcode tables, vol. 2 for segments).  Descriptors are read from the ROM's bytes.

It is a function (`step`), and `none` where something is not modelled, or faults: a segment that is not present, of the
wrong type, beyond the GDT's limit, whose accessed bit is clear (the CPU would write it).  What an instruction leaves
undefined, or the code never looks at (the arithmetic flags but ZF), is up to `o`, any function at all.
-/

namespace Snpfw.Fwl.Start
open Stage0

/-! ## Instructions -/

inductive I where
  /-- `E9 cw/cd`, `EB cb`: the offset from the next instruction -/
  | jmp (d : Int)
  /-- `75 cb` -/
  | jne (d : Int)
  | cli
  | cld
  | hlt
  /-- `2E 66 0F 01 /2`, 16-bit: `lgdtl cs:[disp16]` -/
  | lgdtCs (a : Nat)
  /-- `0F 01 /3`, 32-bit: `lidt [disp32]` -/
  | lidt (a : Nat)
  /-- `0F 20 C0`: `mov eax, cr0` -/
  | getCr0
  /-- `0F 22 C0`: `mov cr0, eax` -/
  | setCr0
  /-- `66 83 C8 ib`, 16-bit: `or eax, imm8` -/
  | orEax (v : UInt32)
  /-- `66 EA cd cw`, 16-bit: `ljmp sel:off32` -/
  | ljmp (sel off : Nat)
  /-- `66 B8 iw`, 32-bit: `mov ax, imm16` -/
  | movAx (v : UInt32)
  /-- `8E /r`, mod 11, r/m AX: `mov sreg, ax` (ES 0, SS 2, DS 3, FS 4, GS 5) -/
  | movSeg (s : Nat)
  /-- `B8+r id` -/
  | movI (r : Nat) (v : UInt32)
  /-- `81 7C 24 ib id`: `cmp dword [esp + disp8], imm32` -/
  | cmpSp (d : Nat) (v : UInt32)
  /-- `83 C4 ib`: `add esp, imm8` -/
  | addSp (v : UInt32)
  /-- `83 04 24 ib`: `add dword [esp], imm8` -/
  | addM (v : UInt32)
  /-- `31 /r`, mod 11, a register with itself -/
  | zero (r : Nat)
  /-- `CF`: `iretd` -/
  | iret
  deriving DecidableEq, Repr

def le16 (a b : UInt8) : Nat := a.toNat + 256 * b.toNat
def le32 (a b c d : UInt8) : Nat := a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

/-- The instruction at the head of `l`, and its length; `big`: the code segment is 32-bit.
Immediates of 8 bits are only read where positive. -/
def decode (big : Bool) (l : List UInt8) : Option (I × Nat) :=
  match big, l with
  | _, 0xFA :: _ => some (.cli, 1)
  | _, 0xFC :: _ => some (.cld, 1)
  | _, 0xF4 :: _ => some (.hlt, 1)
  | _, 0x0F :: 0x20 :: 0xC0 :: _ => some (.getCr0, 3)
  | _, 0x0F :: 0x22 :: 0xC0 :: _ => some (.setCr0, 3)
  | _, 0xEB :: d :: _ => some (.jmp (sxI8 d.toNat), 2)
  | false, 0xE9 :: a :: b :: _ => some (.jmp (le16 a b), 3)
  | false, 0x2E :: 0x66 :: 0x0F :: 0x01 :: 0x16 :: a :: b :: _ => some (.lgdtCs (le16 a b), 7)
  | false, 0x66 :: 0x83 :: 0xC8 :: v :: _ =>
    if v.toNat < 128 then some (.orEax v.toUInt32, 4) else none
  | false, 0x66 :: 0xEA :: a :: b :: c :: d :: s :: t :: _ => some (.ljmp (le16 s t) (le32 a b c d), 8)
  | true, 0xE9 :: a :: b :: c :: d :: _ => some (.jmp (sextI (le32 a b c d)), 5)
  | true, 0x75 :: d :: _ => some (.jne (sxI8 d.toNat), 2)
  | true, 0x0F :: 0x01 :: 0x1D :: a :: b :: c :: d :: _ => some (.lidt (le32 a b c d), 7)
  | true, 0x66 :: 0xB8 :: a :: b :: _ => some (.movAx (UInt32.ofNat (le16 a b)), 4)
  | true, 0x8E :: m :: _ =>
    if m.toNat % 8 = 0 ∧ m.toNat / 64 = 3 then some (.movSeg (m.toNat / 8 % 8), 2) else none
  | true, 0x81 :: 0x7C :: 0x24 :: d :: a :: b :: c :: e :: _ =>
    if d.toNat < 128 then some (.cmpSp d.toNat (UInt32.ofNat (le32 a b c e)), 8) else none
  | true, 0x83 :: 0xC4 :: v :: _ => if v.toNat < 128 then some (.addSp v.toUInt32, 3) else none
  | true, 0x83 :: 0x04 :: 0x24 :: v :: _ => if v.toNat < 128 then some (.addM v.toUInt32, 4) else none
  | true, 0x31 :: m :: _ =>
    if m.toNat / 64 = 3 ∧ m.toNat % 8 = m.toNat / 8 % 8 then some (.zero (m.toNat % 8), 2) else none
  | true, 0xCF :: _ => some (.iret, 1)
  | true, b :: a1 :: a2 :: a3 :: a4 :: _ =>
    if 0xB8 ≤ b.toNat ∧ b.toNat < 0xC0 then some (.movI (b.toNat - 0xB8) (UInt32.ofNat (le32 a1 a2 a3 a4)), 5)
    else none
  | _, _ => none

/-! ## The machine -/

/-- A segment register: the selector and what the CPU keeps of its descriptor.  `acc` is the
descriptor's access byte (P, DPL, S, type), `big` its D/B bit. -/
structure Seg where
  sel : Nat
  base : Nat
  limit : Nat
  acc : Nat
  big : Bool
  deriving DecidableEq, Repr

/-- GDTR, IDTR. -/
structure Tab where
  base : Nat
  limit : Nat
  deriving DecidableEq, Repr

structure S where
  eip : Nat
  reg : Nat → UInt32
  eflags : UInt32
  cr0 : UInt32
  cs : Seg
  /-- ES 0, SS 2, DS 3, FS 4, GS 5 -/
  seg : Nat → Seg
  gdtr : Tab
  idtr : Tab
  mem : Nat → UInt8

def updSeg (f : Nat → Seg) (r : Nat) (v : Seg) : Nat → Seg := fun q => if q = r then v else f q

/-- The ROM's bytes (the blob's hash, which no code here reads, as zeros). -/
def rom : List UInt8 := Rom.file (List.replicate 32 0)
def romAt (a : Nat) : Option UInt8 := if Rom.base ≤ a then rom[a - Rom.base]? else none

/-- Some of the ROM from `a`, as many bytes as the longest instruction here has. -/
def romFrom (a : Nat) : List UInt8 := if Rom.base ≤ a then (rom.drop (a - Rom.base)).take 8 else []

def rom16 (a : Nat) : Option Nat := do return le16 (← romAt a) (← romAt (a + 1))
def rom32 (a : Nat) : Option Nat := do return le32 (← romAt a) (← romAt (a + 1)) (← romAt (a + 2)) (← romAt (a + 3))

/-- RAM the code may use: not page 0 (see above), and not the ROM. -/
def ram (a n : Nat) : Prop := 0x1000 ≤ a ∧ a + n ≤ 0xFFFF0000
instance (a n : Nat) : Decidable (ram a n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The descriptor `sel` names: in the GDT, RPL 0, within the limit, not the null one. -/
def desc (g : Tab) (sel : Nat) : Option (Seg × Bool) :=
  if sel % 8 ≠ 0 ∨ sel = 0 ∨ g.limit < sel + 7 then none else do
    let lo ← rom32 (g.base + sel)
    let hi ← rom32 (g.base + sel + 4)
    let lim := lo % 65536 + 65536 * (hi / 65536 % 16)
    let gran := hi / 8388608 % 2 = 1
    return ({ sel := sel, base := lo / 65536 + 65536 * (hi % 256) + 16777216 * (hi / 16777216),
              limit := if gran then 4096 * lim + 4095 else lim,
              acc := hi / 256 % 256, big := hi / 4194304 % 2 = 1 }, hi / 2097152 % 2 = 1)

/-- A 32-bit code segment for CPL 0: present, DPL 0, not conforming, accessed, not a 64-bit one. -/
def codeSeg (g : Tab) (sel : Nat) : Option Seg :=
  (desc g sel).bind fun (d, l) =>
    if d.acc / 16 = 9 ∧ d.acc % 2 = 1 ∧ 8 ≤ d.acc % 16 ∧ d.acc % 8 < 4 ∧ d.big = true ∧ l = false then some d else none

/-- A data segment for CPL 0, any of them and the stack's: present, DPL 0, writable, accessed. -/
def dataSeg (g : Tab) (sel : Nat) : Option Seg :=
  (desc g sel).bind fun (d, _) => if d.acc = 0x93 ∧ d.big = true then some d else none

/-- A flat segment: 4 GB from 0. -/
def Seg.flat (s : Seg) : Prop := s.base = 0 ∧ s.limit = 0xFFFFFFFF ∧ s.big = true
instance (s : Seg) : Decidable s.flat := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def PE (s : S) : Prop := s.cr0 &&& 1 = 1
instance (s : S) : Decidable (PE s) := inferInstanceAs (Decidable (_ = _))

/-- EFLAGS after an arithmetic instruction: ZF is `z`; CF, PF, AF, SF, OF are whatever `o` says. -/
def arith (e o : UInt32) (z : Bool) : UInt32 :=
  (e &&& ~~~0x8D5) ||| (if z then 0x40 else 0) ||| (o &&& 0x895)

/-- What one instruction does; `next` is the offset after it. -/
def exec (o : UInt32) (next : Nat) (i : I) (s : S) : Option S :=
  let to (d : Int) : Nat := let t := ((next : Int) + d).toNat; if s.cs.big then t % 2 ^ 32 else t % 65536
  match i with
  | .jmp d => if to d ≤ s.cs.limit then some { s with eip := to d } else none
  | .jne d =>
    if s.eflags &&& 0x40 = 0 then (if to d ≤ s.cs.limit then some { s with eip := to d } else none)
    else some { s with eip := next }
  | .cli => some { s with eip := next, eflags := s.eflags &&& ~~~0x200 }
  | .cld => some { s with eip := next, eflags := s.eflags &&& ~~~0x400 }
  | .hlt => some { s with eip := next }
  | .lgdtCs a =>
    if a + 5 ≤ s.cs.limit then do
      let l ← rom16 (s.cs.base + a); let b ← rom32 (s.cs.base + a + 2)
      some { s with eip := next, gdtr := ⟨b, l⟩ }
    else none
  | .lidt a =>
    if (s.seg 3).flat then do
      let l ← rom16 a; let b ← rom32 (a + 2)
      some { s with eip := next, idtr := ⟨b, l⟩ }
    else none
  | .getCr0 => some { s with eip := next, reg := upd32 s.reg 0 s.cr0 }
  | .setCr0 =>
    -- only protected mode turned on: the other bits as they were
    if s.reg 0 = s.cr0 ||| 1 then some { s with eip := next, cr0 := s.reg 0 } else none
  | .orEax v => some { s with eip := next, reg := upd32 s.reg 0 (s.reg 0 ||| v), eflags := arith s.eflags o (s.reg 0 ||| v == 0) }
  | .ljmp sel off =>
    if PE s then (codeSeg s.gdtr sel).bind fun d =>
      if off ≤ d.limit then some { s with eip := off, cs := d } else none
    else none
  | .movAx v => some { s with eip := next, reg := upd32 s.reg 0 ((s.reg 0 &&& 0xFFFF0000) ||| v) }
  | .movSeg r =>
    if PE s ∧ (r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) then
      (dataSeg s.gdtr ((s.reg 0).toNat % 65536)).map fun d => { s with eip := next, seg := updSeg s.seg r d }
    else none
  | .movI r v => some { s with eip := next, reg := upd32 s.reg r v }
  | .cmpSp d v =>
    if (s.seg 2).flat ∧ ram ((s.reg 4).toNat + d) 4 then
      some { s with eip := next, eflags := arith s.eflags o (read32 s.mem ((s.reg 4).toNat + d) == v) }
    else none
  | .addSp v => some { s with eip := next, reg := upd32 s.reg 4 (s.reg 4 + v), eflags := arith s.eflags o (s.reg 4 + v == 0) }
  | .addM v =>
    if (s.seg 2).flat ∧ ram (s.reg 4).toNat 4 then
      let r := read32 s.mem (s.reg 4).toNat + v
      some { s with eip := next, mem := write32 s.mem (s.reg 4).toNat r, eflags := arith s.eflags o (r == 0) }
    else none
  | .zero r => some { s with eip := next, reg := upd32 s.reg r 0, eflags := arith s.eflags o true }
  | .iret =>
    -- within the same privilege and mode: not from a nested task (NT), not to virtual-8086 mode (VM)
    let p := (s.reg 4).toNat
    let f := read32 s.mem (p + 8)
    if PE s ∧ (s.seg 2).flat ∧ ram p 12 ∧ s.eflags &&& 0x4000 = 0 ∧ f &&& 0x20000 = 0 then
      (codeSeg s.gdtr ((read32 s.mem (p + 4)).toNat % 65536)).bind fun d =>
        if (read32 s.mem p).toNat ≤ d.limit then
          some { s with eip := (read32 s.mem p).toNat, cs := d, eflags := f, reg := upd32 s.reg 4 (s.reg 4 + 12) }
        else none
    else none

/-- One step: the bytes at CS:EIP, decoded and done. -/
def step (o : S → UInt32) (s : S) : Option S :=
  if s.eip ≤ s.cs.limit then
    (decode s.cs.big (romFrom (s.cs.base + s.eip))).bind fun (i, k) => exec (o s) (s.eip + k) i s
  else none

def run (o : S → UInt32) : Nat → S → Option S
  | 0, s => some s
  | n + 1, s => (step o s).bind (run o n)

/-! ## The start -/

/-- The CPU out of reset (APM vol. 2, "Processor Initialization"), as far as the code depends on it:
real mode, at the reset vector.  CR0 is 0x60000010 at a power-on reset, and 0x10 in the state an SEV-SNP launch
gives the boot CPU (its VMSA, which the launch measures): either. -/
structure Reset (s : S) : Prop where
  eip : s.eip = 0xFFF0
  cs : s.cs = ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩
  cr0 : s.cr0 = 0x10 ∨ s.cr0 = 0x60000010
  eflags : s.eflags = 2
  gdtr : s.gdtr = ⟨0, 0xFFFF⟩
  idtr : s.idtr = ⟨0, 0xFFFF⟩

/-- As `Fwl/M32.lean`'s machine sees it; CR3, CR4 and EFER are not this one's. -/
def S.m32 (s : S) (cr3 cr4 : UInt32) (efer : UInt64) : S32 :=
  { eip := s.eip, reg := s.reg, zf := s.eflags &&& 0x40 != 0, cf := s.eflags &&& 1 != 0, mem := s.mem,
    cr0 := s.cr0, cr3 := cr3, cr4 := cr4, efer := efer }

end Snpfw.Fwl.Start
