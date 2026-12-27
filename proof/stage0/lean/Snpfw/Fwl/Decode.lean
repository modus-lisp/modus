import Snpfw.Fwl.Encode

/-!
# Bytes to instructions: the decoder, as the manual says

The specification side of the encoder: a decoder for the x86-64 instruction forms the compiler
uses, written from the AMD64 manual's opcode tables (volume 3) by opcode byte and ModRM
fields, not from the encoder.  `MInstr` names the machine instructions as the manual does;
displacements and 32-bit immediates are sign-extended, and a branch's 32-bit offset is turned
into its target's byte address.

`enc_decode` (in `Fwl/EncodeOk.lean`): each instruction's bytes decode to `Instr.mach` of it,
the machine instructions it stands for, with every branch target the byte address of the
instruction the compiler meant.  objdump agrees on the ROM's program (`test/encoding.sh`).
-/

namespace Snpfw.Fwl

inductive Jcc where
  | z | nz | ae
  deriving DecidableEq, Repr

/-- The machine instructions, register operands by number (RAX 0 ... R15 15). -/
inductive MInstr where
  /-- `REX.W B8+r io`: `movabs r, imm64` -/
  | movabs (r : Nat) (imm : UInt64)
  /-- `REX.W 89 /r`, mod 11: `mov rm, reg` -/
  | movRR (d s : Nat)
  /-- `REX.W 8B /r`, mod 10, rm 101: `mov reg, [rbp + disp32]` -/
  | movLoad (r : Nat) (disp : UInt64)
  /-- `REX.W 89 /r`, mod 10, rm 101: `mov [rbp + disp32], reg` -/
  | movStore (disp : UInt64) (r : Nat)
  /-- `50+r` (`41 50+r` for R8-R15) -/
  | push (r : Nat)
  /-- `58+r` (`41 58+r`) -/
  | pop (r : Nat)
  /-- `add`/`sub`/`and`/`or`/`xor rax, rcx` (`REX.W 01/29/21/09/31 C8`), `imul rax, rcx`
  (`REX.W 0F AF C1`), `shl`/`shr rax, cl` (`REX.W D3 E0/E8`) -/
  | alu (op : BinOp)
  /-- `REX.W 81 /5 id`, `REX.W 81 /0 id` on RSP -/
  | subRsp (imm : UInt64)
  | addRsp (imm : UInt64)
  /-- `E8 cd`: call the byte address -/
  | call (target : Int)
  /-- `E8` with the offset to a symbol outside the image (filled by the assembler) -/
  | callSym (s : String)
  /-- `REX.W 39 C8`: `cmp rax, rcx` -/
  | cmpRC
  /-- `0F 9x C0`: `set<cc> al` -/
  | setcc (cc : CmpOp)
  /-- `0F B6 C0`: `movzx eax, al` -/
  | movzx
  /-- `83 F0 01`: `xor eax, 1` -/
  | xorEax1
  /-- `85 C0`: `test eax, eax` -/
  | testEax
  /-- `0F 84/85/83 cd` -/
  | jcc (cc : Jcc) (target : Int)
  /-- `E9 cd` -/
  | jmp (target : Int)
  /-- `REX.W 3B 85 disp32`: `cmp rax, [rbp + disp32]` -/
  | cmpMem (disp : UInt64)
  /-- `REX.W 83 85 disp32 01`: `add qword [rbp + disp32], 1` -/
  | addMem1 (disp : UInt64)
  /-- `C3` -/
  | ret
  /-- `REX.W 3D id`: `cmp rax, imm32` -/
  | cmpImm (imm : UInt64)
  /-- `REX.W 8D 0D disp32`: `lea rcx, [rip + disp32]`, the address it computes -/
  | leaRip (target : Int)
  /-- `REX.W 8B 04 C1`: `mov rax, [rcx + rax*8]` -/
  | loadIdx
  /-- `89 /r`, mod 11, no REX: `mov r32, r32` (the upper half of the 64-bit register cleared) -/
  | movR32 (d s : Nat)
  /-- `31 C0`: `xor eax, eax` -/
  | xorEaxEax
  /-- `REX.W 83 /7 ib`: `cmp r64, imm8` (sign-extended) -/
  | cmpImm8 (r : Nat) (imm : UInt64)
  /-- `EE` / `66 EF` / `EF`: `out dx, al/ax/eax` (`w` bytes) -/
  | outP (w : Nat)
  /-- `EC` / `66 ED` / `ED`: `in al/ax/eax, dx` -/
  | inP (w : Nat)
  /-- `REX.W 0F B6 07`: `movzx rax, byte [rdi]` -/
  | loadZx8
  /-- `REX.W 8B 07`: `mov rax, [rdi]` -/
  | loadRdi
  /-- `40 88 37`: `mov [rdi], sil` -/
  | store8Rdi
  /-- `REX.W 89 37`: `mov [rdi], rsi` -/
  | storeRdi
  /-- `B8+r id`, no REX: `mov r32, imm32` (the upper half cleared) -/
  | movR32Imm (r : Nat) (imm : UInt64)
  /-- `B0 ib`: `mov al, imm8` -/
  | movAlImm (imm : Nat)
  /-- `REX.W C1 /5 ib`, mod 11: `shr r64, imm8` -/
  | shrImm (r : Nat) (n : Nat)
  /-- `83 E0 ib`: `and eax, imm8` (sign-extended; the upper half cleared) -/
  | andEaxImm8 (imm : UInt64)
  /-- `3C ib`: `cmp al, imm8` -/
  | cmpAlImm (imm : Nat)
  /-- `72 cb`: `jb rel8` -/
  | jb (target : Int)
  /-- `04 ib`: `add al, imm8` -/
  | addAlImm (imm : Nat)
  /-- `FA` -/
  | cli
  /-- `F4` -/
  | hlt
  /-- `FF /4`, mod 11, no REX: `jmp r64` -/
  | jmpR (r : Nat)
  deriving DecidableEq, Repr

/-- A little-endian 32-bit field. -/
def rd32 : List Piece → Option Nat
  | .byte a :: .byte b :: .byte c :: .byte d :: _ =>
    some (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)
  | _ => none

/-- A little-endian 64-bit field. -/
def rd64 (l : List Piece) : Option Nat := do
  let lo ← rd32 l
  let hi ← rd32 (l.drop 4)
  pure (lo + 4294967296 * hi)

/-- A 32-bit field, sign-extended to 64 bits. -/
def sext (v : Nat) : UInt64 := if v < 2 ^ 31 then UInt64.ofNat v else UInt64.ofNat (v + (2 ^ 64 - 2 ^ 32))

/-- An 8-bit immediate, sign-extended to 64 bits. -/
def sext8 (v : Nat) : UInt64 := if v < 128 then UInt64.ofNat v else UInt64.ofNat (v + (2 ^ 64 - 256))

/-- A 32-bit field as a signed offset. -/
def sextI (v : Nat) : Int := if v < 2 ^ 31 then v else (v : Int) - 2 ^ 32

def isByte (l : List Piece) (b : Nat) : Bool :=
  match l with
  | .byte x :: _ => x.toNat == b
  | _ => false

/-- After `0F`. -/
def decode0F (here : Nat) : List Piece → Option (MInstr × Nat)
  | .byte o :: r =>
    let op := o.toNat
    let jcc (cc : Jcc) := (rd32 r).map fun v => (MInstr.jcc cc (here + 6 + sextI v), 6)
    if op = 0x84 then jcc .z
    else if op = 0x85 then jcc .nz
    else if op = 0x83 then jcc .ae
    else if !isByte r 0xC0 then none
    else if op = 0xB6 then some (.movzx, 3)
    else if op = 0x94 then some (.setcc .eq, 3)
    else if op = 0x95 then some (.setcc .ne, 3)
    else if op = 0x92 then some (.setcc .lt, 3)
    else if op = 0x96 then some (.setcc .le, 3)
    else if op = 0x97 then some (.setcc .gt, 3)
    else if op = 0x93 then some (.setcc .ge, 3)
    else none
  | _ => none

/-- After a REX prefix with W set; `x` is its low three bits (R, X, B). -/
def decodeRexW (here x : Nat) : List Piece → Option (MInstr × Nat)
  | .byte o :: r =>
    let op := o.toNat
    if 0xB8 ≤ op ∧ op < 0xC0 then (rd64 r).map fun v => (.movabs (op - 0xB8 + 8 * (x % 2)) (UInt64.ofNat v), 10)
    else if x = 0 ∧ op = 0x3D then (rd32 r).map fun v => (.cmpImm (sext v), 6)
    else match r with
    | .byte m :: r' =>
      let mm := m.toNat
      let md := mm / 64
      let reg := mm / 8 % 8 + 8 * (x / 4 % 2)
      let rm := mm % 8 + 8 * (x % 2)
      if op = 0x89 ∧ md = 3 then some (.movRR rm reg, 3)
      else if op = 0x89 ∧ md = 2 ∧ mm % 8 = 5 ∧ x % 2 = 0 then (rd32 r').map fun v => (.movStore (sext v) reg, 7)
      else if op = 0x8B ∧ md = 2 ∧ mm % 8 = 5 ∧ x % 2 = 0 then (rd32 r').map fun v => (.movLoad reg (sext v), 7)
      else if x ≠ 0 then none
      else if op = 0x89 ∧ mm = 0x37 then some (.storeRdi, 3)
      else if op = 0x8B ∧ mm = 0x07 then some (.loadRdi, 3)
      else if op = 0x0F ∧ mm = 0xB6 ∧ isByte r' 0x07 then some (.loadZx8, 4)
      else if op = 0xC1 ∧ mm / 8 = 0x1D then
        match r' with
        | .byte i :: _ => some (.shrImm (mm % 8) i.toNat, 4)
        | _ => none
      else if op = 0x83 ∧ mm / 8 = 0x1F then
        match r' with
        | .byte i :: _ => some (.cmpImm8 (mm % 8) (sext8 i.toNat), 4)
        | _ => none
      else if op = 0x01 ∧ mm = 0xC8 then some (.alu .add, 3)
      else if op = 0x29 ∧ mm = 0xC8 then some (.alu .sub, 3)
      else if op = 0x21 ∧ mm = 0xC8 then some (.alu .and, 3)
      else if op = 0x09 ∧ mm = 0xC8 then some (.alu .or, 3)
      else if op = 0x31 ∧ mm = 0xC8 then some (.alu .xor, 3)
      else if op = 0x39 ∧ mm = 0xC8 then some (.cmpRC, 3)
      else if op = 0x0F ∧ mm = 0xAF ∧ isByte r' 0xC1 then some (.alu .mul, 4)
      else if op = 0xD3 ∧ mm = 0xE0 then some (.alu .shl, 3)
      else if op = 0xD3 ∧ mm = 0xE8 then some (.alu .shr, 3)
      else if op = 0x81 ∧ mm = 0xEC then (rd32 r').map fun v => (.subRsp (sext v), 7)
      else if op = 0x81 ∧ mm = 0xC4 then (rd32 r').map fun v => (.addRsp (sext v), 7)
      else if op = 0x3B ∧ mm = 0x85 then (rd32 r').map fun v => (.cmpMem (sext v), 7)
      else if op = 0x83 ∧ mm = 0x85 ∧ isByte (r'.drop 4) 0x01 then (rd32 r').map fun v => (.addMem1 (sext v), 8)
      else if op = 0x8D ∧ mm = 0x0D then (rd32 r').map fun v => (.leaRip (here + 7 + sextI v), 7)
      else if op = 0x8B ∧ mm = 0x04 ∧ isByte r' 0xC1 then some (.loadIdx, 4)
      else none
    | _ => none
  | _ => none

/-- The instruction at byte `here`, and its length. -/
def decode (here : Nat) : List Piece → Option (MInstr × Nat)
  | .byte b0 :: r =>
    let b := b0.toNat
    if b = 0xC3 then some (.ret, 1)
    else if b = 0xE8 then
      match r with
      | .rel s 0 :: .rel s1 1 :: .rel s2 2 :: .rel s3 3 :: _ =>
        if s1 = s ∧ s2 = s ∧ s3 = s then some (.callSym s, 5) else none
      | _ => (rd32 r).map fun v => (.call (here + 5 + sextI v), 5)
    else if b = 0xE9 then (rd32 r).map fun v => (.jmp (here + 5 + sextI v), 5)
    else if b = 0x0F then decode0F here r
    else if b = 0x83 then
      (if isByte r 0xF0 ∧ isByte (r.drop 1) 0x01 then some (.xorEax1, 3)
       else match r with
         | .byte m :: .byte i :: _ => if m.toNat = 0xE0 then some (.andEaxImm8 (sext8 i.toNat), 3) else none
         | _ => none)
    else if b = 0x85 then (if isByte r 0xC0 then some (.testEax, 2) else none)
    else if 0x50 ≤ b ∧ b < 0x58 then some (.push (b - 0x50), 1)
    else if 0x58 ≤ b ∧ b < 0x60 then some (.pop (b - 0x58), 1)
    else if b = 0x41 then
      match r with
      | .byte c :: _ =>
        if 0x50 ≤ c.toNat ∧ c.toNat < 0x58 then some (.push (c.toNat - 0x50 + 8), 2)
        else if 0x58 ≤ c.toNat ∧ c.toNat < 0x60 then some (.pop (c.toNat - 0x58 + 8), 2)
        else none
      | _ => none
    else if 0x48 ≤ b ∧ b < 0x50 then decodeRexW here (b - 0x48) r
    else if b = 0x89 then
      match r with
      | .byte m :: _ => if m.toNat / 64 = 3 then some (.movR32 (m.toNat % 8) (m.toNat / 8 % 8), 2) else none
      | _ => none
    else if b = 0x31 then (if isByte r 0xC0 then some (.xorEaxEax, 2) else none)
    else if b = 0xEE then some (.outP 1, 1)
    else if b = 0xEF then some (.outP 4, 1)
    else if b = 0xEC then some (.inP 1, 1)
    else if b = 0xED then some (.inP 4, 1)
    else if b = 0x66 then
      (if isByte r 0xEF then some (.outP 2, 2) else if isByte r 0xED then some (.inP 2, 2) else none)
    else if b = 0x40 then
      (if isByte r 0x88 ∧ isByte (r.drop 1) 0x37 then some (.store8Rdi, 3) else none)
    else if 0xB8 ≤ b ∧ b < 0xC0 then (rd32 r).map fun v => (.movR32Imm (b - 0xB8) (UInt64.ofNat v), 5)
    else if b = 0xFA then some (.cli, 1)
    else if b = 0xF4 then some (.hlt, 1)
    else if b = 0xFF then
      match r with
      | .byte m :: _ => if m.toNat / 8 = 0x1C then some (.jmpR (m.toNat % 8), 2) else none
      | _ => none
    else
      match r with
      | .byte i :: _ =>
        if b = 0xB0 then some (.movAlImm i.toNat, 2)
        else if b = 0x3C then some (.cmpAlImm i.toNat, 2)
        else if b = 0x04 then some (.addAlImm i.toNat, 2)
        else if b = 0x72 then some (.jb (here + 2 + (if i.toNat < 128 then (i.toNat : Int) else (i.toNat : Int) - 256)), 2)
        else none
      | _ => none
  | _ => none

/-- `n` instructions from byte `here`. -/
def decodeN (here : Nat) (l : List Piece) : Nat → Option (List MInstr)
  | 0 => some []
  | n + 1 => do
    let (m, len) ← decode here l
    let ms ← decodeN (here + len) (l.drop len) n
    pure (m :: ms)

/-- The machine instructions a compiler instruction stands for, its targets as byte addresses:
`at_ t` is instruction `t`'s, `tab nm` table `nm`'s; `k` is its index. -/
def Instr.mach (k : Nat) (at_ : Nat → Nat) (tab : String → Nat) : Instr → List MInstr
  | .movImm d n => [.movabs d.num n]
  | .mov d s => [.movRR d.num s.num]
  | .load d disp => [.movLoad d.num disp]
  | .store disp s => [.movStore disp s.num]
  | .push s => [.push s.num]
  | .pop d => [.pop d.num]
  | .alu op => [.alu op]
  | .subRsp n => [.subRsp n]
  | .addRsp n => [.addRsp n]
  | .callPrim p => if p.routine.isSome then [.call (tab p.sym)] else [.callSym p.sym]
  | .cmp => [.cmpRC]
  | .setcc cc => [.setcc cc, .movzx]
  | .xor1 => [.xorEax1]
  | .test => [.testEax]
  | .jz off => [.jcc .z (at_ (jumpTo k off))]
  | .jnz off => [.jcc .nz (at_ (jumpTo k off))]
  | .jmp off => [.jmp (at_ (jumpTo k off))]
  | .jae off => [.jcc .ae (at_ (jumpTo k off))]
  | .cmpMem disp => [.cmpMem disp]
  | .incMem disp => [.addMem1 disp]
  | .callProc t => [.call (at_ t)]
  | .ret => [.ret]
  | .callFail => [.call (tab "fw_prim_fail")]
  | .cmpImm n => [.cmpImm n]
  | .loadTab nm _ => [.leaRip (tab nm), .loadIdx]

end Snpfw.Fwl
