import Mvmproof.Ieee
import Mvmproof.Xmm

/-!
# A general x86-64 model for the translator's templates

The byte decoder and one-step semantics for the 64-bit instruction forms
`mvm/translate-x64.lisp` emits for the heap-free MVM opcodes, written from the AMD64 manual's
opcode tables (volume 3), not from modus's encoder (`mvm/x64-asm.lisp`).  It is in the style
of snpfw's machines (`Snpfw/Fwl/M32.lean`, `Machine.lean`): `decode` gives an instruction and
its length, `Exec` says what it does (a relation: flags the manual leaves undefined may be
anything), `Step` decodes at RIP, `Reaches` is "every run gets to `P`".

Unlike snpfw's, it covers the general forms: any of the 16 registers through REX, reg-reg and
reg-imm ALU operations, `[base + disp8/disp32]` loads and stores (SIB for RSP/R12 bases), and
ZF, SF, CF and OF, so that signed compares and overflow branches have a meaning.

Registers by number: RAX 0, RCX 1, RDX 2, RBX 3, RSP 4, RBP 5, RSI 6, RDI 7, R8-R15 8-15.
Memory is bytes at 64-bit addresses (as `Nat`).  The code is not in `mem`: it is fetched from a
byte list `code` at address `base` (the templates never write their own code).

Not modelled: PF and AF (no template reads them; `jp`/`jnp` do not decode), segment
overrides, operand-size and address-size prefixes, page faults (memory is total: a load from
an unmapped address, which is how `car` of a non-list traps, reads whatever `mem` says), faults (no instruction here faults but
`idiv`, whose #DE is the absence of a step: `Exec` has no case for a zero divisor or a quotient
past 64 bits, so nothing reaches past one).
-/

namespace Mvmproof

/-- Where the garbage collector's code starts.  It is not in the model: a `call` of it is no instruction of the machine's
(`Exec` has no case for it) but an event outside (`StepK`'s kernel calls are the like), and any other `call` goes elsewhere. -/
class Gca where
  gcA : Nat
  /-- the build: `false` the hosted CLI's, `true` the bare kernel's (no FS window, one CPU, one thread) -/
  bareM : Bool
export Gca (gcA bareM)

/-- What is proved of the hosted build only. -/
class Hosted [Gca] : Prop where
  no : bareM = false

variable [Gca]

/-! ## Words -/

/-- Bit 63. -/
def sgn (x : UInt64) : Bool := x >>> 63 == 1

/-- `imul`'s CF and OF: the signed product does not fit the word. -/
def mulOv (a b : UInt64) : Bool :=
  let p := a.toInt64.toInt * b.toInt64.toInt
  decide (p < -2^63 ∨ 2^63 ≤ p)

/-- Signed less-than on 64-bit words. -/
def slt (a b : UInt64) : Bool := decide (a.toBitVec.slt b.toBitVec)

/-- An integer as a 64-bit word (mod 2^64). -/
def wOfInt (i : Int) : UInt64 := UInt64.ofNat (i % 2 ^ 64).toNat

/-- An 8-bit field sign-extended to 64 bits. -/
def sx8 (v : UInt8) : UInt64 := if v.toNat < 128 then v.toUInt64 else v.toUInt64 + 0xFFFFFFFFFFFFFF00

/-- A 32-bit field sign-extended to 64 bits. -/
def sx32 (v : UInt32) : UInt64 := if v.toNat < 2 ^ 31 then v.toUInt64 else v.toUInt64 + 0xFFFFFFFF00000000

/-- An 8-bit field as a signed offset. -/
def sxI8 (v : UInt8) : Int := if v.toNat < 128 then v.toNat else (v.toNat : Int) - 256

/-- A 32-bit field as a signed offset. -/
def sxI32 (v : UInt32) : Int := if v.toNat < 2 ^ 31 then v.toNat else (v.toNat : Int) - 2 ^ 32

/-- Little-endian 32 bits. -/
def rd32 : List UInt8 → Option UInt32
  | a :: b :: c :: d :: _ =>
    some (UInt32.ofNat (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat))
  | _ => none

/-- Little-endian 64 bits. -/
def rd64 (l : List UInt8) : Option UInt64 := do
  let lo ← rd32 l
  let hi ← rd32 (l.drop 4)
  pure (UInt64.ofNat (lo.toNat + 4294967296 * hi.toNat))

/-! ## Instructions -/

/-- The two-operand ALU group (opcode `/r` forms `01 09 21 29 31 39`, and `/n` in `81`/`83`). -/
inductive Alu where
  | add | or | and | sub | xor | cmp
  deriving DecidableEq, Repr

/-- Shifts (`C1`/`D1`/`D3` with `/4`, `/5`, `/7`). -/
inductive Sh where
  | shl | shr | sar
  deriving DecidableEq, Repr

/-- Condition codes, by their `cc` nibble (`p`/`np`, 10 and 11, are not in the model). -/
inductive Cc where
  | o | no | b | ae | e | ne | be | a | s | ns | l | ge | le | g
  deriving DecidableEq, Repr

def Cc.ofNibble (n : Nat) : Option Cc :=
  match n with
  | 0 => some .o | 1 => some .no | 2 => some .b | 3 => some .ae | 4 => some .e | 5 => some .ne
  | 6 => some .be | 7 => some .a | 8 => some .s | 9 => some .ns | 12 => some .l | 13 => some .ge
  | 14 => some .le | 15 => some .g | _ => none

/-- Scalar double arithmetic. -/
inductive FAr where
  | add | sub | mul | div
  deriving DecidableEq, Repr

/-- The vector instructions of two registers. -/
inductive VOp where
  | pxor | por | aesenc | aesenclast | pshufb
  /-- `pclmulqdq` with its immediate -/
  | clmul (n : UInt8)
  deriving DecidableEq, Repr
/-- The shifts by an immediate: 32-bit lanes, the 16 bytes. -/
inductive VSh where
  | slld | srld | slldq | srldq
  deriving DecidableEq, Repr

/-- The instructions only the float templates use, XMM registers by number (0-15) too. -/
inductive FI where
  /-- `0F 28 /r`, mod 11: `movaps d, s` -/
  | movaps (d s : Nat)
  /-- `66 REX.W 0F 6E /r`, mod 11: `movq xmm d, r` -/
  | movqX (d r : Nat)
  /-- `66 REX.W 0F 7E /r`, mod 11: `movq r, xmm s` -/
  | movqR (r s : Nat)
  /-- `F2 0F 58/5C/59/5E /r`, mod 11: `addsd`, `subsd`, `mulsd`, `divsd` `d, s` -/
  | ar (o : FAr) (d s : Nat)
  /-- `F2 REX.W 0F 2A /r`, mod 11: `cvtsi2sd xmm d, r` -/
  | cvtsi2sd (d r : Nat)
  /-- `66 0F 2E /r`, mod 11: `ucomisd a, b` -/
  | ucomisd (a b : Nat)
  /-- `0F 93` (`setae`), `0F 97` (`seta`), mod 11: the low byte of `r` -/
  | setcc (cc : Cc) (r : Nat)
  /-- `0F B6 /r`, mod 11: `movzx d32, s8` (the upper half of `d` is zeroed) -/
  | movzx8 (d s : Nat)
  /-- `F2 REX.W 0F 2C /r`, mod 11: `cvttsd2si r, xmm s` -/
  | cvttsd2si (r s : Nat)
  /-- `REX.W 0F BA /6 ib`, mod 11: `btr r, n` (no float instruction, but the FP templates' own) -/
  | btr (r : Nat) (n : UInt8)
  /-- `66 0F 6E /r`, mod 11: `movd xmm d, r32`; `66 0F 7E /r`: `movd r32, xmm s` -/
  | movdX (d r : Nat)
  | movdR (r s : Nat)
  /-- `F2 0F 5A /r`, mod 11: `cvtsd2ss d, s`; `F3 0F 5A /r`: `cvtss2sd d, s` -/
  | cvtsd2ss (d s : Nat)
  | cvtss2sd (d s : Nat)
  /-- `F2 0F 51 /r`, mod 11: `sqrtsd d, s` -/
  | sqrtsd (d s : Nat)
  /-- `F2 0F 10 /r`, mod 01: `movsd xmm d, [b + d8]` -/
  | loadSd (d b : Nat) (off : UInt64)
  /-- `F2 0F 11 /r` (`F3`), mod 01: `movsd [b + d8], xmm s` (`movss`): `w` bytes, 8 or 4 -/
  | storeS (w b : Nat) (off : UInt64) (s : Nat)
  /-- `F3 0F 6F /r`: `movdqu xmm d, [b + off]`; `F3 0F 7F /r`: `movdqu [b + off], xmm s` -/
  | loadV (d b : Nat) (off : UInt64)
  | storeV (b : Nat) (off : UInt64) (s : Nat)
  /-- `66 0F .. /r`, mod 11: `d := d op s` -/
  | vv (o : VOp) (d s : Nat)
  /-- `66 0F 72` (`73`) `/6` (`/2`, `/7`, `/3`) `ib`: `d` shifted -/
  | vsh (o : VSh) (d : Nat) (n : UInt8)
  /-- `66 0F 3A 22 /r 03`: `pinsrd xmm d, r32, 3` -/
  | pinsrd (d r : Nat)
  /-- The AES kernel's own: `0F C8+r`: `bswap r32`; `FF /0`: `inc r32`; `0F B6 /r`: `movzx r32, byte [b + i]`;
  `32 /r`: `xor r8, byte [b + i + off]`; `88 /r`: `mov byte [b + i], r8` (`d` and `s` from 8 on) -/
  | bswap (r : Nat)
  | inc32 (r : Nat)
  | loadBX (d b i : Nat)
  | xorBX (d b i : Nat) (off : UInt64)
  | storeBX (b i s : Nat)
  deriving DecidableEq, Repr

/-- A memory operand: base, index and scale, displacement; `fs`: from the FS base. -/
structure Mo where
  b : Option Nat
  i : Option (Nat × Nat) := none
  d : UInt64 := 0
  fs : Bool := false
  deriving DecidableEq, Repr

/-- The forms that only the collector's own code uses (`Proofs/Cx.lean` runs it).  A `lock` prefix is dropped: one thread's accesses are in order. -/
inductive GI where
  /-- `REX.W 0F A3 /r`, memory: CF is the bit `s` of the bit string at the operand -/
  | bt (a : Mo) (s : Nat)
  /-- `REX.W 2B/3B /r`, memory: `sub`, `cmp` of a register with a word of memory -/
  | aluR (op : Alu) (d : Nat) (a : Mo)
  /-- `fs: REX.W 83 /7 ib`, absolute -/
  | cmpI (a : Mo) (imm : UInt64)
  /-- `lock REX.W 01/29 /r`: `add`, `sub` to memory -/
  | rmw (op : Alu) (a : Mo) (s : Nat)
  /-- `[lock] REX.W FF /0, /1`: `inc`, `dec` of a word of memory -/
  | incM (a : Mo)
  | decM (a : Mo)
  /-- `lock REX.W 0F B1 /r` -/
  | cmpxchg (a : Mo) (s : Nat)
  /-- moves of `w` bytes, zero-extended to the register -/
  | load (w d : Nat) (a : Mo)
  | store (w : Nat) (a : Mo) (s : Nat)
  | storeI (w : Nat) (a : Mo) (imm : UInt64)
  /-- `41 F7 /0 id`, mod 11: `test r32, imm32` -/
  | testI32 (d : Nat) (imm : UInt32)
  /-- `FC`; the direction flag is clear in all of the model but `std ; rep movsb ; cld` -/
  | cld
  /-- `68 id`, `6A ib` -/
  | pushI (imm : UInt64)
  /-- `F3 48 A5`: `rep movsq` -/
  | movsq
  deriving DecidableEq, Repr

/-- The instructions, registers by number. -/
inductive Instr where
  /-- `REX.W 89 /r` or `REX.W 8B /r`, mod 11: `mov d, s` -/
  | movRR (d s : Nat)
  /-- `REX.W B8+r io`: `movabs d, imm64` -/
  | movImm (d : Nat) (imm : UInt64)
  /-- `REX.W C7 /0 id`, mod 11: `mov d, simm32` -/
  | movImm32 (d : Nat) (imm : UInt64)
  /-- `REX.W 8B /r`, memory: `mov d, [base + disp]` -/
  | load (d base : Nat) (disp : UInt64)
  /-- `REX.W 89 /r`, memory: `mov [base + disp], s` -/
  | store (base : Nat) (disp : UInt64) (s : Nat)
  /-- `REX.W 0F B6 /r` (`w` 1), `REX.W 0F B7 /r` (`w` 2), `8B /r` without REX.W (`w` 4), memory:
  `d` := the `w` bytes at `[base + disp]`, zero-extended -/
  | loadZ (w : Nat) (d base : Nat) (disp : UInt64)
  /-- `REX 88 /r` (`w` 1), `66 [REX] 89 /r` (`w` 2), `[REX] 89 /r` without REX.W (`w` 4), memory:
  the low `w` bytes of `s` to `[base + disp]` -/
  | storeN (w : Nat) (base : Nat) (disp : UInt64) (s : Nat)
  /-- `REX.W 8D /r`, memory: `lea d, [base + disp]` -/
  | lea (d base : Nat) (disp : UInt64)
  /-- `31 /r` without REX, mod 11: `xor d32, s32` (the upper half of `d` is zeroed) -/
  | xor32 (d s : Nat)
  /-- `REX.W 01/09/21/29/31/39 /r`, mod 11: `op d, s` -/
  | alu (op : Alu) (d s : Nat)
  /-- `REX.W 83 /n ib` (sign-extended) or `REX.W 81 /n id`, mod 11: `op d, imm` -/
  | aluImm (op : Alu) (d : Nat) (imm : UInt64)
  /-- `REX.W 85 /r`, mod 11: `test d, s` -/
  | test (d s : Nat)
  /-- `REX.W F7 /0 id`, mod 11: `test d, simm32` -/
  | testImm (d : Nat) (imm : UInt64)
  /-- `A8 ib`: `test al, imm8` (an 8-bit test: the flags are of `al &&& imm`) -/
  | testAl (imm : UInt8)
  /-- `REX.W F7 /3`, mod 11: `neg d` -/
  | neg (d : Nat)
  /-- `REX.W C1 /n ib` or `REX.W D1 /n` (count 1), mod 11 -/
  | shImm (k : Sh) (d : Nat) (n : UInt8)
  /-- `REX.W D3 /n`, mod 11: shift by CL -/
  | shCl (k : Sh) (d : Nat)
  /-- `50+r`, `41 50+r` -/
  | push (r : Nat)
  /-- `FF /6`, mod 00, no REX, no SIB or disp32: `push qword [b]` -/
  | pushM (b : Nat)
  /-- `58+r`, `41 58+r` -/
  | pop (r : Nat)
  /-- `imul d, s` (REX.W 0F AF, two-operand: low 64 bits of the product) -/
  | imul (d s : Nat)
  /-- `cqo`: RDX := the sign of RAX, everywhere -/
  | cqo
  /-- `idiv s`: RDX:RAX ÷ s, signed, quotient to RAX, remainder to RDX -/
  | idiv (s : Nat)
  /-- `0F 80+cc cd` or `70+cc cb` -/
  | jcc (cc : Cc) (target : Int)
  /-- `E9 cd` or `EB cb` -/
  | jmp (target : Int)
  /-- `REX.W 8B /r`, `[disp32]` (SIB 25, no base): `mov d, [a]` -/
  | loadAbs (d : Nat) (a : UInt64)
  /-- `REX.W 03/2B/3B /r`, `[disp32]`: `op d, [a]` -/
  | aluAbs (op : Alu) (d : Nat) (a : UInt64)
  /-- `REX.W 0F AB /r`, mod 11: `bts d, s` (the bit index is mod 64) -/
  | bts (d s : Nat)
  /-- `C6 /0 ib`, memory: `mov byte [base + disp], imm8` -/
  | storeImm8 (base : Nat) (disp : UInt64) (imm : UInt8)
  /-- `83 /7 ib`, `[disp32]`, no REX: `cmp dword [a], imm8` -/
  | cmpAbs32 (a : UInt64) (imm : UInt8)
  /-- `E8 cd` -/
  | call (target : Int)
  /-- `C3` -/
  | ret
  /-- `FF /2`, `41 FF /2`, mod 11: `call r` -/
  | callReg (r : Nat)
  /-- `0F 1F 84 00 disp32`: the 8-byte no-op of the call pad -/
  | nop8
  /-- `90`: the one-byte no-op -/
  | nop1
  /-- `64 C7 04 25 disp32 imm32` (`w` 4) or `64 48 C7 04 25 disp32 imm32` (`w` 8, the imm
  sign-extended): `mov [fs:a], imm`, `a` the sign-extended disp32 -/
  | storeFs (w : Nat) (a : UInt64) (imm : UInt64)
  /-- `64 A1 moffs64`: `mov eax, fs:[a]`, zero-extended -/
  | loadEaxFs (a : UInt64)
  /-- `64` before a memory `load`/`loadZ`/`store`/`storeN`: the address is FS-relative -/
  | loadFs (d base : Nat) (disp : UInt64)
  | loadZFs (w : Nat) (d base : Nat) (disp : UInt64)
  | storeRFs (base : Nat) (disp : UInt64) (s : Nat)
  | storeNFs (w : Nat) (base : Nat) (disp : UInt64) (s : Nat)
  /-- `REX.W 8D /r`, mod 00 r/m 101: `lea d, [rip + disp32]`, `t` the address -/
  | leaRip (d : Nat) (t : Int)
  /-- `REX.W 83 /7 ib`, `[disp32]`: `cmp qword [a], imm8` -/
  | cmpAbs64 (a : UInt64) (imm : UInt8)
  /-- `83 /n ib`, mod 11, no REX: the 32-bit `op r32, imm8`; a result zero-extended -/
  | alu32Imm (op : Alu) (d : Nat) (imm : UInt8)
  /-- `85 /r`, mod 11, no REX: `test r32, r32` -/
  | test32 (d s : Nat)
  /-- `FF /1`, mod 11, no REX: `dec r32`, zero-extended -/
  | dec32 (d : Nat)
  /-- `B8+r id`, no REX: `mov r32, imm32`, zero-extended -/
  | movImmZ (d : Nat) (imm : UInt32)
  /-- `64 REX.W 8B /r`, `[disp32]`: `mov d, fs:[a]` -/
  | loadFsAbs (d : Nat) (a : UInt64)
  /-- `64 REX.W 2B/3B /r`, `[disp32]`: `sub d, fs:[a]`, `cmp d, fs:[a]` -/
  | subFsAbs (d : Nat) (a : UInt64)
  | cmpFsAbs (d : Nat) (a : UInt64)
  /-- `64 REX.W 89 /r`, `[disp32]`: `mov fs:[a], s` -/
  | storeFsAbs (a : UInt64) (s : Nat)
  /-- `REX.W 6B /r ib`, mod 11: `imul d, s, simm8` -/
  | imulImm (d s : Nat) (imm : UInt64)
  /-- `REX.W FF /0`, mod 11: `inc d` -/
  | inc (d : Nat)
  /-- `REX.W FF /1`, mod 11: `dec d` -/
  | dec (d : Nat)
  /-- `FF /4`, mod 11, no REX: `jmp r` -/
  | jmpReg (r : Nat)
  /-- `REX.W 87 /r`, mod 11: `xchg d, s` -/
  | xchg (d s : Nat)
  /-- `REX.W 87 /r`, a memory operand: `xchg [base+disp], s`, locked -/
  | xchgM (base : Nat) (disp : UInt64) (s : Nat)
  /-- `65 REX.W 8B /r`, `[disp32]`: `mov d, gs:[a]` -/
  | loadGsAbs (d : Nat) (a : UInt64)
  /-- `65 REX.W 89 /r`, `[disp32]`: `mov gs:[a], s` -/
  | storeGsAbs (a : UInt64) (s : Nat)
  /-- `0F AE F0`: `mfence` -/
  | mfence
  /-- `REX.W 8D /r` with a SIB byte: `lea d, [base + index * 2^s + disp]` -/
  | leaX (d base index s : Nat) (disp : UInt64)
  /-- `REX.W 8D /r`, mod 00, SIB base 101: `lea d, [index * 2^s + disp32]` -/
  | leaI (d index s : Nat) (disp : UInt64)
  /-- `F3 A4`: `rep movsb` with DF clear.  The model has no DF: it is clear at every entry (the
  ABI's rule) and the only instructions that set it are `std` and `popf`, which do not decode,
  but for the `std` of the next form -/
  | repMovsb
  /-- `FD F3 A4 FC`: `std ; rep movsb ; cld`, taken as one -/
  | repMovsbD
  /-- `F3 AA` (`w` 1), `F3 48 AB` (`w` 8): `rep stosb`, `rep stosq`, DF clear -/
  | repStos (w : Nat)
  /-- `25 id`, `41 81 /4 id`: `and r32, imm32`, zero-extended -/
  | and32 (d : Nat) (imm : UInt32)
  /-- `C1 /5 ib`, mod 11, no REX: `shr r32, imm8`, zero-extended -/
  | shr32 (d : Nat) (n : UInt8)
  /-- `39 /r` with a SIB byte, no REX: `cmp dword [base + index * 2^s], r32` -/
  | cmpMX (base index s r : Nat)
  /-- `C6 /0 ib` with a SIB byte: `mov byte [base + index * 2^s], imm8` -/
  | storeImm8X (base index s : Nat) (imm : UInt8)
  /-- `REX.W F7 /6`, mod 11: `div s`, RDX:RAX ÷ s unsigned, quotient to RAX, remainder to RDX -/
  | div (s : Nat)
  /-- `REX.W 0F 4C /r`, mod 11: `cmovl d, s` -/
  | cmovl (d s : Nat)
  /-- `0F 05`.  No `Exec` rule: what it does is the kernel's (`Kernel.lean`) -/
  | syscall
  /-- `0F 01 F9`: `rdtscp`.  Its values come from outside too (`Kernel.lean`) -/
  | rdtscp
  /-- `0F 31`: `rdtsc`, the same without the CPU's number -/
  | rdtsc
  /-- `F0 REX.W 0F C1 /r`, `[disp32]`: `lock xadd [a], s` -/
  | xaddAbs (a : UInt64) (s : Nat)
  /-- `mov qword [disp32], imm32` (sign-extended) -/
  | storeAbsI (a : UInt64) (imm : UInt64)
  /-- `REX.W 89 /r`, `[disp32]`: `mov [a], s` -/
  | storeAbs (a : UInt64) (s : Nat)
  /-- `C7 04 25 disp32 imm32`, no REX: `mov dword [disp32], imm32` -/
  | storeAbsW (a : UInt64) (imm : UInt64)
  /-- `A1 moffs64`, no REX: `mov eax, [a]`, zero-extended -/
  | loadEaxA (a : UInt64)
  /-- `REX.W 83 /7 ib`, memory: `cmp qword [base + disp], imm8` -/
  | cmpMI (base : Nat) (disp : UInt64) (imm : UInt8)
  /-- A float instruction.  No `Exec` rule either: it has its own step (`StepK`), so that what
  `Exec` runs is seen to leave the XMM registers alone -/
  | sse (i : FI)
  /-- `F4`, `FA`, `FB`, `CD ib`.  No `Exec` rule: a program's CPU (ring 3, IOPL 0, no gate for `n`) refuses them -/
  | hlt
  | cli
  | sti
  | int (n : UInt8)
  /-- `0F A2`.  Its answers come from outside (`Kernel.lean`) -/
  | cpuid
  /-- `[REX] 89 /r` without REX.W, mod 11: `mov d32, s32`, zero-extended -/
  | mov32 (d s : Nat)
  /-- `0D id`, `81 /1 id`, mod 11, no REX: `or r32, imm32`, zero-extended -/
  | or32 (d : Nat) (imm : UInt32)
  /-- `A9 id`: `test eax, imm32` -/
  | test32I (imm : UInt32)
  /-- `[REX] 0F 44 /r` without REX.W, mod 11: `cmove d32, s32`; the upper half of `d` is zeroed either way -/
  | cmove32 (d s : Nat)
  /-- `REX.W C7 /0 id`, memory: `mov qword [base + disp], simm32` -/
  | storeI (base : Nat) (disp : UInt64) (imm : UInt64)
  /-- a form of the collector's -/
  | gc (i : GI)
  deriving DecidableEq, Repr

def aluOfExt (n : Nat) : Option Alu :=
  match n with
  | 0 => some .add | 1 => some .or | 4 => some .and | 5 => some .sub | 6 => some .xor | 7 => some .cmp
  | _ => none

def aluOfOpc (b : Nat) : Option Alu :=
  match b with
  | 0x01 => some .add | 0x09 => some .or | 0x21 => some .and | 0x29 => some .sub | 0x31 => some .xor
  | 0x39 => some .cmp | _ => none

/-- The RAX short forms `REX.W 05/0D/25/2D/35/3D id`. -/
def aluOfRax (b : Nat) : Option Alu :=
  match b with
  | 0x05 => some .add | 0x0D => some .or | 0x25 => some .and | 0x2D => some .sub | 0x35 => some .xor
  | 0x3D => some .cmp | _ => none

def shOfExt (n : Nat) : Option Sh :=
  match n with
  | 4 => some .shl | 5 => some .shr | 7 => some .sar | _ => none

/-- A ModRM memory operand: mod 01 or 10 (`[base + disp8]`, `[base + disp32]`), or mod 00
(`[base]`, not for RBP/R13: that encoding is RIP-relative); a SIB byte `24` when the base is
RSP or R12.  `rexB` extends the base.  Gives the base, the
sign-extended displacement and the bytes it took after the ModRM byte. -/
def memOperand (md rm rexB : Nat) (r : List UInt8) : Option (Nat × UInt64 × Nat) :=
  let base := rm + 8 * rexB
  if rm = 4 then
    match r with
    | sib :: r' =>
      if sib.toNat = 0x24 then
        if md = 1 then (match r' with | d :: _ => some (base, sx8 d, 2) | _ => none)
        else if md = 2 then (rd32 r').map fun d => (base, sx32 d, 5)
        else if md = 0 then some (base, 0, 1)
        else none
      else none
    | _ => none
  else if md = 1 then (match r with | d :: _ => some (base, sx8 d, 1) | _ => none)
  else if md = 2 then (rd32 r).map fun d => (base, sx32 d, 4)
  else if md = 0 ∧ rm ≠ 5 then some (base, 0, 0)
  else none

/-- `8B /r` without REX.W, memory: a 32-bit load (the upper half of the register is zeroed).
The bytes after the opcode; gives the instruction and its length from the opcode on. -/
def decode32 (rexR rexB : Nat) : List UInt8 → Option (Instr × Nat)
  | m :: r' =>
    if m.toNat / 64 = 3 then none
    else (memOperand (m.toNat / 64) (m.toNat % 8) rexB r').map fun (bs, d, n) =>
      (.loadZ 4 (m.toNat / 8 % 8 + 8 * rexR) bs d, 2 + n)
  | [] => none

/-- `88 /r` / `89 /r` without REX.W, memory: a `w`-byte store.  The bytes after the opcode. -/
def decodeSt (w rexR rexB : Nat) : List UInt8 → Option (Instr × Nat)
  | m :: r' =>
    if m.toNat / 64 = 3 then none
    else (memOperand (m.toNat / 64) (m.toNat % 8) rexB r').map fun (bs, d, n) =>
      (.storeN w bs d (m.toNat / 8 % 8 + 8 * rexR), 2 + n)
  | [] => none

/-- After a REX.W prefix (`w`: the R and B bits): the opcode byte `b`, the rest `r`.
Gives the instruction and its length after the prefix. -/
def decodeW (rexR rexB : Nat) (b : Nat) (r : List UInt8) : Option (Instr × Nat) :=
  if b = 0x99 then some (.cqo, 1)
  else if b = 0x0F then
    match r with
    | c :: m :: _ =>
      if c.toNat = 0xAF ∧ m.toNat / 64 = 3 then
        some (.imul (m.toNat / 8 % 8 + 8 * rexR) (m.toNat % 8 + 8 * rexB), 3)
      else if (c.toNat = 0xB6 ∨ c.toNat = 0xB7) ∧ m.toNat / 64 ≠ 3 then
        match r with
        | _ :: _ :: r' =>
          (memOperand (m.toNat / 64) (m.toNat % 8) rexB r').map fun (bs, d, n) =>
            (.loadZ (if c.toNat = 0xB6 then 1 else 2) (m.toNat / 8 % 8 + 8 * rexR) bs d, 3 + n)
        | _ => none
      else none
    | _ => none
  else if 0xB8 ≤ b ∧ b < 0xC0 then (rd64 r).map fun v => (.movImm (b - 0xB8 + 8 * rexB) v, 9)
  else if (aluOfRax b).isSome then
    (aluOfRax b).bind fun op => (rd32 r).map fun i => (.aluImm op 0 (sx32 i), 5)
  else match r with
  | m :: r' =>
    let md := m.toNat / 64
    let rg := m.toNat / 8 % 8
    let rm := m.toNat % 8
    let R := rg + 8 * rexR
    let B := rm + 8 * rexB
    if b = 0x89 then
      if md = 3 then some (.movRR B R, 2)
      else (memOperand md rm rexB r').map fun (bs, d, n) => (.store bs d R, 2 + n)
    else if b = 0x8B then
      if md = 3 then some (.movRR R B, 2)
      else (memOperand md rm rexB r').map fun (bs, d, n) => (.load R bs d, 2 + n)
    else if b = 0x8D then
      if md = 3 then none
      else (memOperand md rm rexB r').map fun (bs, d, n) => (.lea R bs d, 2 + n)
    else if md ≠ 3 then none
    else if b = 0x85 then some (.test B R, 2)
    else if b = 0x83 then
      (aluOfExt rg).bind fun op => match r' with
        | i :: _ => some (.aluImm op B (sx8 i), 3)
        | _ => none
    else if b = 0x81 then
      (aluOfExt rg).bind fun op => (rd32 r').map fun i => (.aluImm op B (sx32 i), 6)
    else if b = 0xC7 then
      if rg = 0 then (rd32 r').map fun i => (.movImm32 B (sx32 i), 6) else none
    else if b = 0xF7 then
      if rg = 3 then some (.neg B, 2)
      else if rg = 7 then some (.idiv B, 2)
      else if rg = 0 then (rd32 r').map fun i => (.testImm B (sx32 i), 6)
      else none
    else if b = 0xC1 then
      (shOfExt rg).bind fun k => match r' with
        | i :: _ => some (.shImm k B i, 3)
        | _ => none
    else if b = 0xD1 then (shOfExt rg).map fun k => (.shImm k B 1, 2)
    else if b = 0xD3 then (shOfExt rg).map fun k => (.shCl k B, 2)
    else (aluOfOpc b).map fun op => (.alu op B R, 2)
  | [] => none

/-- The instruction at byte address `here`, whose bytes start the list, and its length. -/
def decode (here : Nat) : List UInt8 → Option (Instr × Nat)
  | [] => none
  | o :: r =>
    let b := o.toNat
    if 0x48 ≤ b ∧ b < 0x50 then
      match r with
      | c :: r' => (decodeW (b / 4 % 2) (b % 2) c.toNat r').map fun (i, n) => (i, n + 1)
      | [] => none
    else if b = 0x41 then
      match r with
      | c :: r' =>
        if 0x50 ≤ c.toNat ∧ c.toNat < 0x58 then some (.push (c.toNat - 0x50 + 8), 2)
        else if 0x58 ≤ c.toNat ∧ c.toNat < 0x60 then some (.pop (c.toNat - 0x58 + 8), 2)
        else if c.toNat = 0x8B then (decode32 0 1 r').map fun (i, n) => (i, n + 1)
        else if c.toNat = 0x88 then (decodeSt 1 0 1 r').map fun (i, n) => (i, n + 1)
        else if c.toNat = 0x89 then (decodeSt 4 0 1 r').map fun (i, n) => (i, n + 1)
        else none
      | [] => none
    else if 0x40 ≤ b ∧ b < 0x48 then
      match r with
      | c :: r' =>
        if c.toNat = 0x8B then (decode32 (b / 4 % 2) (b % 2) r').map fun (i, n) => (i, n + 1)
        else if c.toNat = 0x88 then (decodeSt 1 (b / 4 % 2) (b % 2) r').map fun (i, n) => (i, n + 1)
        else if c.toNat = 0x89 then (decodeSt 4 (b / 4 % 2) (b % 2) r').map fun (i, n) => (i, n + 1)
        else none
      | [] => none
    else if b = 0x8B then decode32 0 0 r
    else if 0x50 ≤ b ∧ b < 0x58 then some (.push (b - 0x50), 1)
    else if 0x58 ≤ b ∧ b < 0x60 then some (.pop (b - 0x58), 1)
    else if b = 0xA8 then
      match r with
      | i :: _ => some (.testAl i, 2)
      | [] => none
    else if b = 0x0F then
      match r with
      | c :: r' =>
        if 0x80 ≤ c.toNat ∧ c.toNat < 0x90 then
          (Cc.ofNibble (c.toNat - 0x80)).bind fun cc =>
            (rd32 r').map fun d => (.jcc cc (here + 6 + sxI32 d), 6)
        else none
      | [] => none
    else if 0x70 ≤ b ∧ b < 0x80 then
      (Cc.ofNibble (b - 0x70)).bind fun cc => match r with
        | d :: _ => some (.jcc cc (here + 2 + sxI8 d), 2)
        | [] => none
    else if b = 0xE9 then (rd32 r).map fun d => (.jmp (here + 5 + sxI32 d), 5)
    else if b = 0xEB then
      match r with
      | d :: _ => some (.jmp (here + 2 + sxI8 d), 2)
      | [] => none
    else if b = 0x89 then decodeSt 4 0 0 r
    else if b = 0x31 then
      match r with
      | m :: _ => if m.toNat / 64 = 3 then some (.xor32 (m.toNat % 8) (m.toNat / 8 % 8), 2) else none
      | [] => none
    else if b = 0x66 then
      match r with
      | c :: r' =>
        if c.toNat = 0x89 then (decodeSt 2 0 0 r').map fun (i, n) => (i, n + 1)
        else if 0x40 ≤ c.toNat ∧ c.toNat < 0x48 then
          match r' with
          | c2 :: r'' =>
            if c2.toNat = 0x89 then (decodeSt 2 (c.toNat / 4 % 2) (c.toNat % 2) r'').map fun (i, n) => (i, n + 2)
            else none
          | [] => none
        else none
      | [] => none
    else none

/-- `[disp32]` with no base or index: ModRM mod 00 rm 100, SIB `25`.  Gives the `reg` field
(with REX.R) and the sign-extended address.  The bytes from the ModRM byte on. -/
def absOperand (rexR : Nat) : List UInt8 → Option (Nat × UInt64)
  | m :: sib :: r =>
    if m.toNat / 64 = 0 ∧ m.toNat % 8 = 4 ∧ sib.toNat = 0x25 then
      (rd32 r).map fun d => (m.toNat / 8 % 8 + 8 * rexR, sx32 d)
    else none
  | _ => none

/-- `0F B6 /r` without a prefix, memory: `movzx r32, byte [m]` (the upper half zeroed).  The
bytes after the `0F`; the length from the `0F` on. -/
def movzx8 : List UInt8 → Option (Instr × Nat)
  | c :: m :: r' =>
    if c.toNat = 0xB6 ∧ m.toNat / 64 ≠ 3 then
      (memOperand (m.toNat / 64) (m.toNat % 8) 0 r').map fun (bs, d, n) => (.loadZ 1 (m.toNat / 8 % 8) bs d, 3 + n)
    else none
  | _ => none

/-- After an FS override (`64`): the forms of the window words. -/
def decodeWin : List UInt8 → Option (Instr × Nat)
  | c :: m :: sib :: r =>
    if c.toNat = 0xC7 ∧ m.toNat = 0x04 ∧ sib.toNat = 0x25 then
      (rd32 r).bind fun d => (rd32 (r.drop 4)).map fun i => (.storeFs 4 (sx32 d) i.toUInt64, 12)
    else if c.toNat = 0xA1 then (rd64 (m :: sib :: r)).map fun a => (.loadEaxFs a, 10)
    else if 0x48 ≤ c.toNat ∧ c.toNat < 0x50 ∧ c.toNat / 2 % 2 = 0 ∧ m.toNat = 0x8B then
      (absOperand (c.toNat / 4 % 2) (sib :: r)).map fun (d, a) => (.loadFsAbs d a, 9)
    else if 0x48 ≤ c.toNat ∧ c.toNat < 0x50 ∧ c.toNat / 2 % 2 = 0 ∧ m.toNat = 0x2B then
      (absOperand (c.toNat / 4 % 2) (sib :: r)).map fun (d, a) => (.subFsAbs d a, 9)
    else if 0x48 ≤ c.toNat ∧ c.toNat < 0x50 ∧ c.toNat / 2 % 2 = 0 ∧ m.toNat = 0x3B then
      (absOperand (c.toNat / 4 % 2) (sib :: r)).map fun (d, a) => (.cmpFsAbs d a, 9)
    else if 0x48 ≤ c.toNat ∧ c.toNat < 0x50 ∧ c.toNat / 2 % 2 = 0 ∧ m.toNat = 0x89 then
      (absOperand (c.toNat / 4 % 2) (sib :: r)).map fun (d, a) => (.storeFsAbs a d, 9)
    else if c.toNat = 0x48 then
      match m, sib, r with
      | m', s', sib' :: r' =>
        if m'.toNat = 0xC7 ∧ s'.toNat = 0x04 ∧ sib'.toNat = 0x25 then
          (rd32 r').bind fun d => (rd32 (r'.drop 4)).map fun i => (.storeFs 8 (sx32 d) (sx32 i), 13)
        else none
      | _, _, [] => none
    else none
  | _ => none

/-- A memory load or store, FS-relative. -/
def segOf : Option (Instr × Nat) → Option (Instr × Nat)
  | some (.load d b x, n) => some (.loadFs d b x, n + 1)
  | some (.loadZ w d b x, n) => some (.loadZFs w d b x, n + 1)
  | some (.store b x v, n) => some (.storeRFs b x v, n + 1)
  | some (.storeN w b x v, n) => some (.storeNFs w b x v, n + 1)
  | _ => none

/-- After an FS override: a memory load or store, or a window word's form. -/
def decodeFs (l : List UInt8) : Option (Instr × Nat) :=
  match segOf (decode 0 l) with
  | some r => some r
  | none => decodeWin l

/-- After a GS override: `mov r, [disp32]` and back. -/
def decodeGs : List UInt8 → Option (Instr × Nat)
  | c :: m :: r =>
    if 0x48 ≤ c.toNat ∧ c.toNat < 0x50 ∧ c.toNat / 2 % 2 = 0 ∧ m.toNat = 0x8B then
      (absOperand (c.toNat / 4 % 2) r).map fun (d, a) => (.loadGsAbs d a, 9)
    else if 0x48 ≤ c.toNat ∧ c.toNat < 0x50 ∧ c.toNat / 2 % 2 = 0 ∧ m.toNat = 0x89 then
      (absOperand (c.toNat / 4 % 2) r).map fun (d, a) => (.storeGsAbs a d, 9)
    else none
  | _ => none

/-- The forms only the GC-enabled build's templates use: absolute operands, `bts`, a byte
store of an immediate, `call rel32`, `ret`; and `call r`, the 8-byte no-op and the 1-byte one;
and COPY-OVERFLOW-ARGS's 32-bit ones (`op r32, imm8`, `test r32, r32`, `dec r32`, `mov r32, imm32`);
and the handler stack's (`imul r, r, imm8`, `inc r`, `dec r`, `jmp r`); and the system calls'
(`syscall`, `xchg`, `xor r32, r32` and `mov r32, imm32` with a REX prefix, `mov [m], r8`, not for
the registers that are AH-BH without one).  With REX.X set a SIB
index of 100 is R12, not none: such a REX.W form is not decoded. -/
def decodeX (here : Nat) : List UInt8 → Option (Instr × Nat)
  | [] => none
  | o :: r =>
    if o.toNat = 0xC3 then some (.ret, 1)
    else if o.toNat = 0xE8 then (rd32 r).map fun d => (.call (here + 5 + sxI32 d), 5)
    else if o.toNat = 0xC6 then
      match r with
      | m :: r' =>
        if m.toNat / 64 = 3 ∨ m.toNat / 8 % 8 ≠ 0 then none
        else (memOperand (m.toNat / 64) (m.toNat % 8) 0 r').bind fun (bs, d, n) =>
          match r'.drop n with
          | i :: _ => some (.storeImm8 bs d i, 3 + n)
          | [] => none
      | [] => none
    else if o.toNat = 0x83 then
      match r with
      | m :: i :: _ =>
        if m.toNat / 64 = 3 then (aluOfExt (m.toNat / 8 % 8)).map fun op => (.alu32Imm op (m.toNat % 8) i, 3)
        else (absOperand 0 r).bind fun (d, a) =>
          if d = 7 then
            match r.drop 6 with
            | i :: _ => some (.cmpAbs32 a i, 8)
            | [] => none
          else none
      | _ => none
    else if o.toNat = 0xFF then
      match r with
      | m :: _ =>
        if m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 2 then some (.callReg (m.toNat % 8), 2)
        else if m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 1 then some (.dec32 (m.toNat % 8), 2)
        else if m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 4 then some (.jmpReg (m.toNat % 8), 2)
        else if m.toNat / 64 = 0 ∧ m.toNat / 8 % 8 = 6 ∧ m.toNat % 8 ≠ 4 ∧ m.toNat % 8 ≠ 5 then some (.pushM (m.toNat % 8), 2)
        else none
      | [] => none
    else if o.toNat = 0x0F then
      match r with
      | c :: m :: r' =>
        if c.toNat = 0x1F then
          match r' with
          | sib :: _ :: _ :: _ :: _ :: _ => if m.toNat = 0x84 ∧ sib.toNat = 0x00 then some (.nop8, 8) else none
          | _ => none
        else if c.toNat = 0x05 then some (.syscall, 2)
        else if c.toNat = 0xAE ∧ m.toNat = 0xF0 then some (.mfence, 3)
        else if c.toNat = 0x01 ∧ m.toNat = 0xF9 then some (.rdtscp, 3)
        else if c.toNat = 0x31 then some (.rdtsc, 2)
        else movzx8 (c :: m :: r')
      | [c] => if c.toNat = 0x05 then some (.syscall, 2) else none
      | [] => none
    else if o.toNat = 0x41 then
      match r with
      | c :: m :: _ =>
        if c.toNat = 0xFF ∧ m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 2 then some (.callReg (m.toNat % 8 + 8), 3)
        else if 0xB8 ≤ c.toNat ∧ c.toNat < 0xC0 then (rd32 (r.drop 1)).map fun v => (.movImmZ (c.toNat - 0xB8 + 8) v, 6)
        else none
      | _ => none
    else if 0x48 ≤ o.toNat ∧ o.toNat < 0x50 then
      match r with
      | c :: r' =>
        if o.toNat / 2 % 2 = 1 then none
        else if c.toNat = 0x8B then (absOperand (o.toNat / 4 % 2) r').map fun (d, a) => (.loadAbs d a, 8)
        else if c.toNat = 0x03 then (absOperand (o.toNat / 4 % 2) r').map fun (d, a) => (.aluAbs .add d a, 8)
        else if c.toNat = 0x2B then (absOperand (o.toNat / 4 % 2) r').map fun (d, a) => (.aluAbs .sub d a, 8)
        else if c.toNat = 0x3B then (absOperand (o.toNat / 4 % 2) r').map fun (d, a) => (.aluAbs .cmp d a, 8)
        else if c.toNat = 0x8D then
          match r' with
          | m :: r'' =>
            if m.toNat / 64 = 0 ∧ m.toNat % 8 = 5 then
              (rd32 r'').map fun k => (.leaRip (m.toNat / 8 % 8 + 8 * (o.toNat / 4 % 2)) (here + 7 + sxI32 k), 7)
            else none
          | [] => none
        else if c.toNat = 0x0F then
          match r' with
          | c2 :: m :: _ =>
            if c2.toNat = 0xAB ∧ m.toNat / 64 = 3 then
              some (.bts (m.toNat % 8 + 8 * (o.toNat % 2)) (m.toNat / 8 % 8 + 8 * (o.toNat / 4 % 2)), 4)
            else none
          | _ => none
        else if c.toNat = 0x6B then
          match r' with
          | m :: i :: _ =>
            if m.toNat / 64 = 3 then
              some (.imulImm (m.toNat / 8 % 8 + 8 * (o.toNat / 4 % 2)) (m.toNat % 8 + 8 * (o.toNat % 2)) (sx8 i), 4)
            else none
          | _ => none
        else if c.toNat = 0xFF then
          match r' with
          | m :: _ =>
            if m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 0 then some (.inc (m.toNat % 8 + 8 * (o.toNat % 2)), 3)
            else if m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 1 then some (.dec (m.toNat % 8 + 8 * (o.toNat % 2)), 3)
            else none
          | [] => none
        else if c.toNat = 0x83 then
          match absOperand (o.toNat / 4 % 2) r' with
          | some (d, a) =>
            if d = 7 then
              match r'.drop 6 with
              | i :: _ => some (.cmpAbs64 a i, 9)
              | [] => none
            else none
          | none =>
            match r' with
            | m :: r'' =>
              if m.toNat / 64 ≠ 3 ∧ m.toNat / 8 % 8 = 7 then
                (memOperand (m.toNat / 64) (m.toNat % 8) (o.toNat % 2) r'').bind fun (bs, d, n) =>
                  match r''.drop n with
                  | i :: _ => some (.cmpMI bs d i, 4 + n)
                  | [] => none
              else none
            | [] => none
        else if c.toNat = 0xC7 then
          (absOperand 0 r').bind fun (d, a) =>
            if d = 0 then (rd32 (r'.drop 6)).map fun i => (.storeAbsI a (sx32 i), 12) else none
        else if c.toNat = 0x87 then
          match r' with
          | m :: _ =>
            if m.toNat / 64 = 3 then
              some (.xchg (m.toNat % 8 + 8 * (o.toNat % 2)) (m.toNat / 8 % 8 + 8 * (o.toNat / 4 % 2)), 3)
            else (memOperand (m.toNat / 64) (m.toNat % 8) (o.toNat % 2) (r'.drop 1)).map fun (bs, d, n) =>
              (.xchgM bs d (m.toNat / 8 % 8 + 8 * (o.toNat / 4 % 2)), 3 + n)
          | [] => none
        else if c.toNat = 0x89 then (absOperand (o.toNat / 4 % 2) r').map fun (d, a) => (.storeAbs a d, 8)
        else none
      | [] => none
    else if o.toNat = 0x90 then some (.nop1, 1)
    else if o.toNat = 0x64 then decodeFs r
    else if o.toNat = 0x85 then
      match r with
      | m :: _ => if m.toNat / 64 = 3 then some (.test32 (m.toNat % 8) (m.toNat / 8 % 8), 2) else none
      | [] => none
    else if 0xB8 ≤ o.toNat ∧ o.toNat < 0xC0 then (rd32 r).map fun v => (.movImmZ (o.toNat - 0xB8) v, 5)
    else if o.toNat = 0x88 then
      match r with
      | m :: _ => if m.toNat / 8 % 8 < 4 then decodeSt 1 0 0 r else none
      | [] => none
    else if 0x40 ≤ o.toNat ∧ o.toNat < 0x48 then
      match r with
      | c :: m :: _ =>
        if c.toNat = 0x31 ∧ m.toNat / 64 = 3 then
          some (.xor32 (m.toNat % 8 + 8 * (o.toNat % 2)) (m.toNat / 8 % 8 + 8 * (o.toNat / 4 % 2)), 3)
        else none
      | _ => none
    else if o.toNat = 0x65 then decodeGs r
    else if o.toNat = 0xF0 then
      match r with
      | x :: z :: c :: r' =>
        if x.toNat = 0x48 ∧ z.toNat = 0x0F ∧ c.toNat = 0xC1 then
          (absOperand 0 r').map fun (d, a) => (.xaddAbs a d, 10)
        else none
      | _ => none
    else if o.toNat = 0xA1 then (rd64 r).map fun a => (.loadEaxA a, 9)
    else if o.toNat = 0xC7 then
      (absOperand 0 r).bind fun (d, a) => if d = 0 then (rd32 (r.drop 6)).map fun i => (.storeAbsW a i.toUInt64, 11) else none
    else none

/-- The float instructions, register forms, after a prefix `p` (0: none), and a REX one if
`rex`: its W, R and B bits.  From the `0F` on. -/
def decodeSseR (p : Nat) (rex : Bool) (w rexR rexB : Nat) : List UInt8 → Option (FI × Nat)
  | z :: c :: m :: t =>
    let R := m.toNat / 8 % 8 + 8 * rexR
    let B := m.toNat % 8 + 8 * rexB
    -- without a REX prefix, byte registers 4-7 are AH-BH
    let lo8 := rex = true ∨ m.toNat % 8 < 4
    if z.toNat = 0x0F ∧ m.toNat / 64 = 3 then
      if p = 0 ∧ w = 0 then
        if c.toNat = 0x28 then some (.movaps R B, 3)
        else if c.toNat = 0x93 ∧ lo8 then some (.setcc .ae B, 3)
        else if c.toNat = 0x97 ∧ lo8 then some (.setcc .a B, 3)
        else if c.toNat = 0xB6 ∧ lo8 then some (.movzx8 R B, 3)
        else none
      else if p = 0x66 ∧ w = 0 then
        if c.toNat = 0x2E then some (.ucomisd R B, 3)
        else if c.toNat = 0x6E then some (.movdX R B, 3)
        else if c.toNat = 0x7E then some (.movdR B R, 3)
        else none
      else if p = 0x66 ∧ w = 1 then
        if c.toNat = 0x6E then some (.movqX R B, 3)
        else if c.toNat = 0x7E then some (.movqR B R, 3)
        else none
      else if p = 0xF2 ∧ w = 0 then
        if c.toNat = 0x58 then some (.ar .add R B, 3)
        else if c.toNat = 0x59 then some (.ar .mul R B, 3)
        else if c.toNat = 0x5C then some (.ar .sub R B, 3)
        else if c.toNat = 0x5E then some (.ar .div R B, 3)
        else if c.toNat = 0x5A then some (.cvtsd2ss R B, 3)
        else if c.toNat = 0x51 then some (.sqrtsd R B, 3)
        else none
      else if p = 0xF3 ∧ w = 0 then
        if c.toNat = 0x5A then some (.cvtss2sd R B, 3) else none
      else if p = 0xF2 ∧ w = 1 then
        if c.toNat = 0x2A then some (.cvtsi2sd R B, 3)
        else if c.toNat = 0x2C then some (.cvttsd2si R B, 3) else none
      else if p = 0 ∧ w = 1 then
        if c.toNat = 0xBA ∧ m.toNat / 8 % 8 = 6 then
          match t with
          | n :: _ => some (.btr B n, 4)
          | [] => none
        else none
      else none
    -- `[b + d8]`, no SIB byte
    else if z.toNat = 0x0F ∧ m.toNat / 64 = 1 ∧ m.toNat % 8 ≠ 4 ∧ w = 0 then
      match t with
      | n :: _ =>
        if p = 0xF2 ∧ c.toNat = 0x10 then some (.loadSd R B (sx8 n), 4)
        else if p = 0xF2 ∧ c.toNat = 0x11 then some (.storeS 8 B (sx8 n) R, 4)
        else if p = 0xF3 ∧ c.toNat = 0x11 then some (.storeS 4 B (sx8 n) R, 4)
        else none
      | [] => none
    else none
  | _ => none

/-- A REX prefix (REX.X clear) or none, then `decodeSseR`. -/
def decodeSseP (p : Nat) : List UInt8 → Option (FI × Nat)
  | [] => none
  | o :: r =>
    if 0x40 ≤ o.toNat ∧ o.toNat < 0x50 then
      if o.toNat / 2 % 2 = 1 then none
      else (decodeSseR p true (o.toNat / 8 % 2) (o.toNat / 4 % 2) (o.toNat % 2) r).map fun (i, n) => (i, n + 1)
    else decodeSseR p false 0 0 0 (o :: r)

/-- After `F3`: a `0F`, or a REX prefix that only extends the FP register (`44`).  The block
operations' `rep` forms are not here. -/
def decodeSseF3 : List UInt8 → Option (FI × Nat)
  | [] => none
  | o :: r =>
    if o.toNat = 0x0F then decodeSseR 0xF3 false 0 0 0 (o :: r)
    else if o.toNat = 0x44 then (decodeSseR 0xF3 true 0 1 0 r).map fun (i, n) => (i, n + 1)
    else none

def decodeSse : List UInt8 → Option (Instr × Nat)
  | [] => none
  | o :: r =>
    if o.toNat = 0x66 ∨ o.toNat = 0xF2 then (decodeSseP o.toNat r).map fun (i, n) => (.sse i, n + 1)
    else if o.toNat = 0xF3 then (decodeSseF3 r).map fun (i, n) => (.sse i, n + 1)
    else (decodeSseP 0 (o :: r)).map fun (i, n) => (.sse i, n)

/-- A SIB byte with an index (REX.X clear, so not RSP) and a base, no RBP/R13 base under mod 00. -/
def sibOk (md : Nat) (sib : UInt8) : Prop := sib.toNat / 8 % 8 ≠ 4 ∧ (sib.toNat % 8 ≠ 5 ∨ md = 1)
instance (md : Nat) (sib : UInt8) : Decidable (sibOk md sib) := by unfold sibOk; infer_instance

/-- The forms only the block operations (`:bulk-move`, `:bulk-fill`, `:kernel`) use. -/
def decodeBlk : List UInt8 → Option (Instr × Nat)
  | [] => none
  | o :: r =>
    if o.toNat = 0xF3 then
      match r with
      | b :: r' =>
        if b.toNat = 0xA4 then some (.repMovsb, 2)
        else if b.toNat = 0xAA then some (.repStos 1, 2)
        else if b.toNat = 0x48 then
          match r' with
          | c :: _ => if c.toNat = 0xAB then some (.repStos 8, 3) else none
          | [] => none
        else none
      | [] => none
    else if o.toNat = 0xFD then
      match r with
      | a :: b :: c :: _ => if a.toNat = 0xF3 ∧ b.toNat = 0xA4 ∧ c.toNat = 0xFC then some (.repMovsbD, 4) else none
      | _ => none
    else if o.toNat = 0x25 then (rd32 r).map fun i => (.and32 0 i, 5)
    else if o.toNat = 0xC1 then
      match r with
      | m :: n :: _ => if m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 5 then some (.shr32 (m.toNat % 8) n, 3) else none
      | _ => none
    else if o.toNat = 0x39 then
      match r with
      | m :: sib :: _ =>
        if m.toNat / 64 = 0 ∧ m.toNat % 8 = 4 ∧ sibOk 0 sib then
          some (.cmpMX (sib.toNat % 8) (sib.toNat / 8 % 8) (sib.toNat / 64) (m.toNat / 8 % 8), 3)
        else none
      | _ => none
    else if o.toNat = 0xC6 then
      match r with
      | m :: sib :: i :: _ =>
        if m.toNat = 0x04 ∧ sibOk 0 sib then
          some (.storeImm8X (sib.toNat % 8) (sib.toNat / 8 % 8) (sib.toNat / 64) i, 4)
        else none
      | _ => none
    else if o.toNat = 0x41 then
      match r with
      | c :: m :: r' =>
        if c.toNat = 0x81 ∧ m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 4 then
          (rd32 r').map fun i => (.and32 (m.toNat % 8 + 8) i, 7)
        else none
      | _ => none
    else if 0x48 ≤ o.toNat ∧ o.toNat < 0x50 ∧ o.toNat / 2 % 2 = 0 then
      let R := 8 * (o.toNat / 4 % 2)
      let B := 8 * (o.toNat % 2)
      match r with
      | c :: m :: r' =>
        if c.toNat = 0x8D ∧ m.toNat % 8 = 4 then
          match r' with
          | sib :: t =>
            if m.toNat / 64 = 1 ∧ sibOk 1 sib then
              match t with
              | d :: _ => some (.leaX (m.toNat / 8 % 8 + R) (sib.toNat % 8 + B) (sib.toNat / 8 % 8) (sib.toNat / 64) (sx8 d), 5)
              | [] => none
            else if m.toNat / 64 = 0 ∧ sibOk 0 sib then
              some (.leaX (m.toNat / 8 % 8 + R) (sib.toNat % 8 + B) (sib.toNat / 8 % 8) (sib.toNat / 64) 0, 4)
            else if m.toNat / 64 = 0 ∧ sib.toNat % 8 = 5 ∧ sib.toNat / 8 % 8 ≠ 4 then
              (rd32 t).map fun d => (.leaI (m.toNat / 8 % 8 + R) (sib.toNat / 8 % 8) (sib.toNat / 64) (sx32 d), 8)
            else none
          | [] => none
        else if c.toNat = 0xF7 ∧ m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 6 then some (.div (m.toNat % 8 + B), 3)
        else if c.toNat = 0x0F ∧ m.toNat = 0x4C then
          match r' with
          | n :: _ => if n.toNat / 64 = 3 then some (.cmovl (n.toNat / 8 % 8 + R) (n.toNat % 8 + B), 4) else none
          | [] => none
        else none
      | _ => none
    else none

/-- `mov`, `cmove` of 32-bit registers, the REX bits given. -/
def decodeRR32 (rexR rexB : Nat) : List UInt8 → Option (Instr × Nat)
  | c :: m :: r =>
    if c.toNat = 0x89 ∧ m.toNat / 64 = 3 then some (.mov32 (m.toNat % 8 + 8 * rexB) (m.toNat / 8 % 8 + 8 * rexR), 2)
    else if c.toNat = 0x0F ∧ m.toNat = 0x44 then
      match r with
      | n :: _ => if n.toNat / 64 = 3 then some (.cmove32 (n.toNat / 8 % 8 + 8 * rexR) (n.toNat % 8 + 8 * rexB), 3) else none
      | [] => none
    else none
  | _ => none

/-- The forms only the traps for threads and signals, the CPUID kernels and the refused instructions have. -/
def decodeSys : List UInt8 → Option (Instr × Nat)
  | [] => none
  | o :: r =>
    if o.toNat = 0xF4 then some (.hlt, 1)
    else if o.toNat = 0xFA then some (.cli, 1)
    else if o.toNat = 0xFB then some (.sti, 1)
    else if o.toNat = 0xCD then
      match r with
      | n :: _ => some (.int n, 2)
      | [] => none
    else if o.toNat = 0x0D then (rd32 r).map fun i => (.or32 0 i, 5)
    else if o.toNat = 0xA9 then (rd32 r).map fun i => (.test32I i, 5)
    else if o.toNat = 0x81 then
      match r with
      | m :: r' => if m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 1 then (rd32 r').map fun i => (.or32 (m.toNat % 8) i, 6) else none
      | [] => none
    else if o.toNat = 0x0F ∧ (r.head?.map UInt8.toNat) = some 0xA2 then some (.cpuid, 2)
    else if 0x40 ≤ o.toNat ∧ o.toNat < 0x48 then
      if o.toNat / 2 % 2 = 1 then none
      else (decodeRR32 (o.toNat / 4 % 2) (o.toNat % 2) r).map fun (i, n) => (i, n + 1)
    else if o.toNat = 0x48 ∨ o.toNat = 0x49 then
      match r with
      | c :: m :: r' =>
        if c.toNat = 0xC7 ∧ m.toNat / 64 ≠ 3 ∧ m.toNat / 8 % 8 = 0 then
          (memOperand (m.toNat / 64) (m.toNat % 8) (o.toNat % 2) r').bind fun (bs, d, n) =>
            (rd32 (r'.drop n)).map fun i => (.storeI bs d (sx32 i), 7 + n)
        else none
      | _ => none
    else if o.toNat = 0x89 ∨ o.toNat = 0x0F then decodeRR32 0 0 (o :: r)
    else none

/-- `66`, a REX prefix or none (`rexR`, `rexB`), `0F`: from the byte after. -/
def decodeV66 (rexR rexB : Nat) : List UInt8 → Option (FI × Nat)
  | c :: m :: r =>
    let R := m.toNat / 8 % 8 + 8 * rexR
    let B := m.toNat % 8 + 8 * rexB
    if c.toNat = 0x38 ∨ c.toNat = 0x3A then
      match r with
      | n :: r' =>
        if n.toNat / 64 ≠ 3 then none
        else
          let R := n.toNat / 8 % 8 + 8 * rexR
          let B := n.toNat % 8 + 8 * rexB
          if c.toNat = 0x38 then
            if m.toNat = 0x00 then some (.vv .pshufb R B, 3)
            else if m.toNat = 0xDC then some (.vv .aesenc R B, 3)
            else if m.toNat = 0xDD then some (.vv .aesenclast R B, 3)
            else none
          else
            match r' with
            | i :: _ =>
              if m.toNat = 0x44 then some (.vv (.clmul i) R B, 4)
              else if m.toNat = 0x22 ∧ i.toNat = 3 then some (.pinsrd R B, 4)
              else none
            | [] => none
      | [] => none
    else if m.toNat / 64 ≠ 3 then none
    else if c.toNat = 0x6F then some (.movaps R B, 2)
    else if c.toNat = 0xEF then some (.vv .pxor R B, 2)
    else if c.toNat = 0xEB then some (.vv .por R B, 2)
    else if c.toNat = 0x72 ∨ c.toNat = 0x73 then
      match r with
      | n :: _ =>
        if c.toNat = 0x72 ∧ m.toNat / 8 % 8 = 6 then some (.vsh .slld B n, 3)
        else if c.toNat = 0x72 ∧ m.toNat / 8 % 8 = 2 then some (.vsh .srld B n, 3)
        else if c.toNat = 0x73 ∧ m.toNat / 8 % 8 = 7 then some (.vsh .slldq B n, 3)
        else if c.toNat = 0x73 ∧ m.toNat / 8 % 8 = 3 then some (.vsh .srldq B n, 3)
        else none
      | [] => none
    else none
  | _ => none

/-- `F3`, a REX prefix or none, `0F`: `movdqu` from and to memory. -/
def decodeVF3 (rexR rexB : Nat) : List UInt8 → Option (FI × Nat)
  | c :: m :: r =>
    if (c.toNat = 0x6F ∨ c.toNat = 0x7F) ∧ m.toNat / 64 ≠ 3 then
      (memOperand (m.toNat / 64) (m.toNat % 8) rexB r).map fun (b, d, n) =>
        (if c.toNat = 0x6F then .loadV (m.toNat / 8 % 8 + 8 * rexR) b d else .storeV b d (m.toNat / 8 % 8 + 8 * rexR), 2 + n)
    else none
  | _ => none

/-- The AES-CTR and GHASH kernels' forms. -/
def decodeVec : List UInt8 → Option (FI × Nat)
  | p :: o :: c :: r =>
    if p.toNat = 0x66 ∨ p.toNat = 0xF3 then
      let f := if p.toNat = 0x66 then decodeV66 else decodeVF3
      if o.toNat = 0x0F then (f 0 0 (c :: r)).map fun (i, n) => (i, n + 2)
      -- REX.W and REX.X clear
      else if 0x40 ≤ o.toNat ∧ o.toNat < 0x48 ∧ o.toNat / 2 % 2 = 0 ∧ c.toNat = 0x0F then
        (f (o.toNat / 4 % 2) (o.toNat % 2) r).map fun (i, n) => (i, n + 3)
      else none
    else if p.toNat = 0x41 then
      if o.toNat = 0x0F ∧ 0xC8 ≤ c.toNat ∧ c.toNat < 0xD0 then some (.bswap (c.toNat - 0xC8 + 8), 3)
      else if o.toNat = 0xFF ∧ 0xC0 ≤ c.toNat ∧ c.toNat < 0xC8 then some (.inc32 (c.toNat - 0xC0 + 8), 3)
      else none
    -- REX.R and REX.X: the byte register and the index are R8 to R15
    else if p.toNat = 0x46 then
      match r with
      | s :: r' =>
        if o.toNat = 0x0F ∧ c.toNat = 0xB6 ∧ s.toNat / 64 = 0 ∧ s.toNat % 8 = 4 then
          match r' with
          | sib :: _ => if sib.toNat / 64 = 0 ∧ sib.toNat % 8 ≠ 5 then some (.loadBX (s.toNat / 8 % 8 + 8) (sib.toNat % 8) (sib.toNat / 8 % 8 + 8), 5) else none
          | [] => none
        else if o.toNat = 0x32 ∧ c.toNat / 64 = 1 ∧ c.toNat % 8 = 4 ∧ s.toNat / 64 = 0 then
          match r' with
          | d :: _ => some (.xorBX (c.toNat / 8 % 8 + 8) (s.toNat % 8) (s.toNat / 8 % 8 + 8) (sx8 d), 5)
          | [] => none
        else if o.toNat = 0x88 ∧ c.toNat / 64 = 0 ∧ c.toNat % 8 = 4 ∧ s.toNat / 64 = 0 ∧ s.toNat % 8 ≠ 5 then
          some (.storeBX (s.toNat % 8) (s.toNat / 8 % 8 + 8) (c.toNat / 8 % 8 + 8), 4)
        else none
      | [] => none
    else none
  | _ => none

/-- Any memory operand but a RIP-relative one.  After the ModRM byte; gives the operand and how many bytes it took. -/
def moOf (rexX rexB md rm : Nat) (r : List UInt8) : Option (Mo × Nat) :=
  let fin (b : Option Nat) (i : Option (Nat × Nat)) (n : Nat) (r : List UInt8) : Option (Mo × Nat) :=
    if md = 0 then some (⟨b, i, 0, false⟩, n)
    else if md = 1 then (match r with | d :: _ => some (⟨b, i, sx8 d, false⟩, n + 1) | [] => none)
    else if md = 2 then (rd32 r).map fun d => (⟨b, i, sx32 d, false⟩, n + 4)
    else none
  if rm = 4 then
    match r with
    | sib :: r' =>
      let ix := sib.toNat / 8 % 8 + 8 * rexX
      let i := if ix = 4 then none else some (ix, sib.toNat / 64)
      if sib.toNat % 8 = 5 ∧ md = 0 then (rd32 r').map fun d => (⟨none, i, sx32 d, false⟩, 5)
      else fin (some (sib.toNat % 8 + 8 * rexB)) i 1 r'
    | [] => none
  else if rm = 5 ∧ md = 0 then none
  else fin (some (rm + 8 * rexB)) none 0 r

/-- The bytes after a REX prefix (0: none), `lock` before it or not. -/
def decodeGcR (lock : Bool) (rex : Nat) : List UInt8 → Option (GI × Nat)
  | o :: m :: r =>
    let w := rex / 8 % 2
    let R := 8 * (rex / 4 % 2)
    let mem (m : UInt8) (r : List UInt8) (k : Nat) (f : Nat → Mo → List UInt8 → Option (GI × Nat)) : Option (GI × Nat) :=
      if m.toNat / 64 = 3 then none
      else (moOf (rex / 2 % 2) (rex % 2) (m.toNat / 64) (m.toNat % 8) r).bind fun (a, n) => (f (m.toNat / 8 % 8) a (r.drop n)).map fun (i, j) => (i, j + n + k)
    if o.toNat = 0x0F then
      match r with
      | m' :: r' =>
        if m.toNat = 0xA3 ∧ w = 1 ∧ lock = false then mem m' r' 3 fun g a _ => some (.bt a (g + R), 0)
        else if m.toNat = 0xB1 ∧ w = 1 ∧ lock = true then mem m' r' 3 fun g a _ => some (.cmpxchg a (g + R), 0)
        else if m.toNat = 0xB6 ∧ w = 0 ∧ lock = false then mem m' r' 3 fun g a _ => some (.load 1 (g + R) a, 0)
        else none
      | [] => none
    else if o.toNat = 0xFF then
      if w = 1 then mem m r 2 fun g a _ => if g = 0 then some (.incM a, 0) else if g = 1 then some (.decM a, 0) else none else none
    else if lock = true then
      if o.toNat = 0x01 ∧ w = 1 then mem m r 2 fun g a _ => some (.rmw .add a (g + R), 0)
      else if o.toNat = 0x29 ∧ w = 1 then mem m r 2 fun g a _ => some (.rmw .sub a (g + R), 0)
      else none
    else if o.toNat = 0x2B ∧ w = 1 then mem m r 2 fun g a _ => some (.aluR .sub (g + R) a, 0)
    else if o.toNat = 0x3B ∧ w = 1 then mem m r 2 fun g a _ => some (.aluR .cmp (g + R) a, 0)
    else if o.toNat = 0x8B then mem m r 2 fun g a _ => some (.load (4 + 4 * w) (g + R) a, 0)
    else if o.toNat = 0x89 then mem m r 2 fun g a _ => some (.store (4 + 4 * w) a (g + R), 0)
    else if o.toNat = 0xC6 then mem m r 2 fun g a t => if g = 0 then t.head?.map fun x => (.storeI 1 a x.toUInt64, 1) else none
    else if o.toNat = 0xF7 ∧ w = 0 ∧ m.toNat / 64 = 3 ∧ m.toNat / 8 % 8 = 0 then (rd32 r).map fun i => (.testI32 (m.toNat % 8 + 8 * (rex % 2)) i, 6)
    else none
  | _ => none

/-- The forms of `GI`. -/
def decodeGc : List UInt8 → Option (GI × Nat)
  | [] => none
  | o :: r =>
    let rex (lock : Bool) (k : Nat) : List UInt8 → Option (GI × Nat)
      | x :: r' => if 0x40 ≤ x.toNat ∧ x.toNat < 0x50 then (decodeGcR lock (x.toNat - 0x40) r').map fun (i, n) => (i, n + 1 + k) else none
      | [] => none
    if o.toNat = 0xF0 then rex true 1 r
    else if o.toNat = 0xFC then some (.cld, 1)
    else if o.toNat = 0x68 then (rd32 r).map fun i => (.pushI (sx32 i), 5)
    else if o.toNat = 0x6A then r.head?.map fun i => (.pushI (sx8 i), 2)
    else if o.toNat = 0x8B then decodeGcR false 0 (o :: r)
    else match r with
      | a :: b :: r' =>
        if o.toNat = 0xF3 then if a.toNat = 0x48 ∧ b.toNat = 0xA5 then some (.movsq, 3) else none
        else if o.toNat = 0x64 then
          match r' with
          | c :: d :: r'' =>
            if a.toNat = 0x48 ∧ b.toNat = 0x83 ∧ c.toNat = 0x3C ∧ d.toNat = 0x25 then
              (rd32 r'').bind fun x => (r''.drop 4).head?.map fun i => (.cmpI ⟨none, none, sx32 x, true⟩ (sx8 i), 10)
            else none
          | _ => none
        else rex false 0 (o :: r)
      | _ => none

/-- Decoding: `decode`, `decodeX` for what that does not know, then the float instructions, the
block operations' forms, `decodeSys`, the vector instructions and the collector's forms. -/
def fetch (here : Nat) (l : List UInt8) : Option (Instr × Nat) :=
  match decode here l with
  | some r => some r
  | none =>
    match decodeX here l with
    | some r => some r
    | none =>
      match decodeSse l with
      | some r => some r
      | none =>
        match decodeBlk l with
        | some r => some r
        | none =>
          match decodeSys l with
          | some r => some r
          | none =>
            match decodeVec l with
            | some (i, n) => some (.sse i, n)
            | none => (decodeGc l).map fun (i, n) => (.gc i, n)

theorem fetch_of_decode {here : Nat} {l : List UInt8} {r : Instr × Nat} (h : decode here l = some r) :
    fetch here l = some r := by unfold fetch; rw [h]

theorem fetch_of_decodeX {here : Nat} {l : List UInt8} {r : Instr × Nat} (h0 : decode here l = none)
    (h : decodeX here l = some r) : fetch here l = some r := by unfold fetch; rw [h0]; show (match decodeX here l with | some r => _ | none => _) = _; rw [h]

/-! ## The machine -/

structure X where
  rip : Nat
  reg : Nat → UInt64
  zf : Bool
  sf : Bool
  cf : Bool
  of : Bool
  mem : Nat → UInt8
  /-- The FS segment base: the thread's window.  No instruction here changes it. -/
  fs : UInt64 := 0
  /-- The GS segment base: the CPU's own words.  No instruction here changes it. -/
  gs : UInt64 := 0
  xmm : Nat → XV := fun _ => ⟨0, 0⟩

def upd (f : Nat → UInt64) (r : Nat) (v : UInt64) : Nat → UInt64 := fun q => if q = r then v else f q

/-- The little-endian word at `a`. -/
def read64 (m : Nat → UInt8) (a : UInt64) : UInt64 :=
  let b (i : UInt64) : Nat := (m (a + i).toNat).toNat
  UInt64.ofNat (b 0 + 256 * b 1 + 65536 * b 2 + 16777216 * b 3 + 4294967296 * b 4 +
    1099511627776 * b 5 + 281474976710656 * b 6 + 72057594037927936 * b 7)

/-- The word `v` at `a`, little-endian (addresses wrap at 2^64). -/
def write64 (m : Nat → UInt8) (a : UInt64) (v : UInt64) : Nat → UInt8 := fun x =>
  if (UInt64.ofNat x - a).toNat < 8 ∧ x < 2 ^ 64 then (v >>> (8 * (UInt64.ofNat x - a))).toUInt8 else m x

/-- The low `w` bytes of `v` at `a`, little-endian. -/
def writeN (m : Nat → UInt8) (a : UInt64) (v : UInt64) (w : Nat) : Nat → UInt8 := fun x =>
  if (UInt64.ofNat x - a).toNat < w ∧ x < 2 ^ 64 then (v >>> (8 * (UInt64.ofNat x - a))).toUInt8 else m x

/-- The `w` bytes at `a` (1, 2, 4 or 8), little-endian, zero-extended. -/
def readZ (m : Nat → UInt8) (a : UInt64) (w : Nat) : UInt64 :=
  UInt64.ofNat ((List.range w).foldr (fun i acc => (m (a + i.toUInt64).toNat).toNat + 256 * acc) 0)

def Alu.val : Alu → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b
  | .sub, a, b => a - b
  | .xor, a, b => a ^^^ b
  | .cmp, a, _ => a

/-- The flags an ALU operation on `a`, `b` leaves: ZF, SF, CF, OF. -/
def Alu.flags (op : Alu) (a b : UInt64) : Bool × Bool × Bool × Bool :=
  match op with
  | .add =>
    let r := a + b
    (r == 0, sgn r, decide (2 ^ 64 ≤ a.toNat + b.toNat), sgn a == sgn b && sgn r != sgn a)
  | .sub | .cmp =>
    let r := a - b
    (r == 0, sgn r, decide (a < b), sgn a != sgn b && sgn r != sgn a)
  | .or | .and | .xor =>
    let r := op.val a b
    (r == 0, sgn r, false, false)

/-- The sign bit of a 32-bit word. -/
def sgn32 (x : UInt32) : Bool := x >>> 31 == 1

def Alu.val32 : Alu → UInt32 → UInt32 → UInt32
  | .add, a, b => a + b
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b
  | .sub, a, b => a - b
  | .xor, a, b => a ^^^ b
  | .cmp, a, _ => a

/-- `Alu.flags` for the 32-bit forms. -/
def Alu.flags32 (op : Alu) (a b : UInt32) : Bool × Bool × Bool × Bool :=
  match op with
  | .add =>
    let r := a + b
    (r == 0, sgn32 r, decide (2 ^ 32 ≤ a.toNat + b.toNat), sgn32 a == sgn32 b && sgn32 r != sgn32 a)
  | .sub | .cmp =>
    let r := a - b
    (r == 0, sgn32 r, decide (a < b), sgn32 a != sgn32 b && sgn32 r != sgn32 a)
  | .or | .and | .xor =>
    let r := op.val32 a b
    (r == 0, sgn32 r, false, false)

def Sh.val : Sh → UInt64 → UInt64 → UInt64
  | .shl, a, n => a <<< (n &&& 63)
  | .shr, a, n => a >>> (n &&& 63)
  | .sar, a, n => (a.toInt64 >>> (n &&& 63).toInt64).toUInt64

def Cc.holds (c : Cc) (m : X) : Bool :=
  match c with
  | .o => m.of | .no => !m.of | .b => m.cf | .ae => !m.cf | .e => m.zf | .ne => !m.zf
  | .be => m.cf || m.zf | .a => !m.cf && !m.zf | .s => m.sf | .ns => !m.sf
  | .l => m.sf != m.of | .ge => m.sf == m.of | .le => m.zf || m.sf != m.of
  | .g => !m.zf && m.sf == m.of

/-- A word as a signed integer. -/
def ival (w : UInt64) : Int := w.toInt64.toInt

/-- `idiv`'s dividend RDX:RAX, signed. -/
def dividend (hi lo : UInt64) : Int := ival hi * 2 ^ 64 + lo.toNat

/-- `idiv` does not fault: the divisor is not 0 and the quotient fits 64 bits signed. -/
def idivOk (hi lo d : UInt64) : Prop :=
  ival d ≠ 0 ∧ -2 ^ 63 ≤ (dividend hi lo).tdiv (ival d) ∧ (dividend hi lo).tdiv (ival d) < 2 ^ 63

instance (hi lo d : UInt64) : Decidable (idivOk hi lo d) := by unfold idivOk; infer_instance

/-- `m` with the result flags of an ALU operation. -/
def X.setFlags (m : X) (f : Bool × Bool × Bool × Bool) : X :=
  { m with zf := f.1, sf := f.2.1, cf := f.2.2.1, of := f.2.2.2 }

/-! ### The string instructions -/

/-- `rep movsb`, DF clear: `n` times, the byte at `s` to `d`, both one up. -/
def movsUp (m : Nat → UInt8) (d s : UInt64) : Nat → (Nat → UInt8)
  | 0 => m
  | n + 1 => movsUp (writeN m d (m s.toNat).toUInt64 1) (d + 1) (s + 1) n

/-- DF set: both one down. -/
def movsDown (m : Nat → UInt8) (d s : UInt64) : Nat → (Nat → UInt8)
  | 0 => m
  | n + 1 => movsDown (writeN m d (m s.toNat).toUInt64 1) (d - 1) (s - 1) n

/-- `rep stos`, DF clear: `n` times the low `w` bytes of `v`, one after the other from `a`. -/
def stosUp (m : Nat → UInt8) (a v : UInt64) (w : Nat) : Nat → (Nat → UInt8)
  | 0 => m
  | n + 1 => stosUp (writeN m a v w) (a + UInt64.ofNat w) v w n

/-- `div`'s dividend RDX:RAX, unsigned. -/
def udividend (hi lo : UInt64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

/-- `div` does not fault: the divisor is not 0 and the quotient fits 64 bits. -/
def divOk (hi lo d : UInt64) : Prop := d.toNat ≠ 0 ∧ udividend hi lo / d.toNat < 2 ^ 64
instance (hi lo d : UInt64) : Decidable (divOk hi lo d) := by unfold divOk; infer_instance

/-- `rep movsq`, DF clear. -/
def movsqUp (m : Nat → UInt8) (d s : UInt64) : Nat → (Nat → UInt8)
  | 0 => m
  | n + 1 => movsqUp (write64 m d (read64 m s)) (d + 8) (s + 8) n

def Mo.ea (a : Mo) (m : X) : UInt64 :=
  (if a.fs then m.fs else 0) + ((match a.b with | some b => m.reg b | none => 0) + (match a.i with | some (i, s) => m.reg i <<< UInt64.ofNat s | none => 0) + a.d)

/-- What a form of the collector's does.  `z`, `s`, `o`: ZF, SF and OF where the manual leaves them undefined. -/
def GI.exec (next : Nat) (z s o : Bool) (m : X) : GI → X
  | .bt a r => { m with rip := next, cf := (read64 m.mem (a.ea m + Sh.val .sar (m.reg r) 6 <<< 3) >>> (m.reg r &&& 63)) &&& 1 == 1, sf := s, of := o }
  | .aluR op d a =>
    let v := read64 m.mem (a.ea m)
    { m with rip := next, reg := if op = Alu.cmp then m.reg else upd m.reg d (op.val (m.reg d) v) }.setFlags (op.flags (m.reg d) v)
  | .cmpI a imm => { m with rip := next }.setFlags (Alu.flags .cmp (read64 m.mem (a.ea m)) imm)
  | .rmw op a r =>
    let v := read64 m.mem (a.ea m)
    { m with rip := next, mem := write64 m.mem (a.ea m) (op.val v (m.reg r)) }.setFlags (op.flags v (m.reg r))
  | .incM a =>
    let v := read64 m.mem (a.ea m) + 1
    { m with rip := next, mem := write64 m.mem (a.ea m) v, zf := v == 0, sf := sgn v, of := v == 0x8000000000000000 }
  | .decM a =>
    let v := read64 m.mem (a.ea m) - 1
    { m with rip := next, mem := write64 m.mem (a.ea m) v, zf := v == 0, sf := sgn v, of := v == 0x7FFFFFFFFFFFFFFF }
  | .cmpxchg a r =>
    let v := read64 m.mem (a.ea m)
    let eq := m.reg 0 == v
    { m with rip := next, reg := if eq then m.reg else upd m.reg 0 v, mem := if eq then write64 m.mem (a.ea m) (m.reg r) else m.mem }.setFlags
      (Alu.flags .cmp (m.reg 0) v)
  | .load w d a => { m with rip := next, reg := upd m.reg d (readZ m.mem (a.ea m) w) }
  | .store w a r => { m with rip := next, mem := writeN m.mem (a.ea m) (m.reg r) w }
  | .storeI w a imm => { m with rip := next, mem := writeN m.mem (a.ea m) imm w }
  | .testI32 d imm => { m with rip := next }.setFlags (Alu.flags32 .and (m.reg d).toUInt32 imm)
  | .cld => { m with rip := next }
  | .pushI imm => { m with rip := next, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) imm }
  | .movsq => { m with
      rip := next, reg := upd (upd (upd m.reg 6 (m.reg 6 + 8 * m.reg 1)) 7 (m.reg 7 + 8 * m.reg 1)) 1 0,
      mem := movsqUp m.mem (m.reg 7) (m.reg 6) (m.reg 1).toNat }

theorem GI.same (next : Nat) (z s o : Bool) (m : X) (i : GI) : (i.exec next z s o m).fs = m.fs ∧ (i.exec next z s o m).xmm = m.xmm ∧ (i.exec next z s o m).gs = m.gs := by
  cases i <;> exact ⟨rfl, rfl, rfl⟩

/-- What one instruction does; `next` is the address after it.  Shifts leave the flags
anything (the manual defines them, but no template reads them). -/
inductive Exec (next : Nat) : Instr → X → X → Prop where
  | movRR {m d s} : Exec next (.movRR d s) m { m with rip := next, reg := upd m.reg d (m.reg s) }
  | movImm {m d imm} : Exec next (.movImm d imm) m { m with rip := next, reg := upd m.reg d imm }
  | movImm32 {m d imm} : Exec next (.movImm32 d imm) m { m with rip := next, reg := upd m.reg d imm }
  | load {m d base disp} : Exec next (.load d base disp) m
      { m with rip := next, reg := upd m.reg d (read64 m.mem (m.reg base + disp)) }
  | store {m base disp s} : Exec next (.store base disp s) m
      { m with rip := next, mem := write64 m.mem (m.reg base + disp) (m.reg s) }
  | storeN {m w base disp s} : Exec next (.storeN w base disp s) m
      { m with rip := next, mem := writeN m.mem (m.reg base + disp) (m.reg s) w }
  | loadZ {m w d base disp} : Exec next (.loadZ w d base disp) m
      { m with rip := next, reg := upd m.reg d (readZ m.mem (m.reg base + disp) w) }
  | lea {m d base disp} : Exec next (.lea d base disp) m
      { m with rip := next, reg := upd m.reg d (m.reg base + disp) }
  | xor32 {m d s} : Exec next (.xor32 d s) m
      ({ m with rip := next, reg := upd m.reg d ((m.reg d ^^^ m.reg s) &&& 0xFFFFFFFF) }.setFlags
        (let r := (m.reg d ^^^ m.reg s) &&& 0xFFFFFFFF
         (r == 0, r >>> 31 == 1, false, false)))
  | alu {m op d s} : op ≠ .cmp → Exec next (.alu op d s) m
      ({ m with rip := next, reg := upd m.reg d (op.val (m.reg d) (m.reg s)) }.setFlags
        (op.flags (m.reg d) (m.reg s)))
  | cmp {m d s} : Exec next (.alu .cmp d s) m
      ({ m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) (m.reg s)))
  | aluImm {m op d imm} : op ≠ .cmp → Exec next (.aluImm op d imm) m
      ({ m with rip := next, reg := upd m.reg d (op.val (m.reg d) imm) }.setFlags (op.flags (m.reg d) imm))
  | cmpImm {m d imm} : Exec next (.aluImm .cmp d imm) m
      ({ m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) imm))
  | test {m d s} : Exec next (.test d s) m
      ({ m with rip := next }.setFlags (Alu.flags .and (m.reg d) (m.reg s)))
  | testImm {m d imm} : Exec next (.testImm d imm) m
      ({ m with rip := next }.setFlags (Alu.flags .and (m.reg d) imm))
  | testAl {m imm} : Exec next (.testAl imm) m
      (let r := (m.reg 0).toUInt8 &&& imm
       { m with rip := next, zf := r == 0, sf := r >>> 7 == 1, cf := false, of := false })
  | neg {m d} : Exec next (.neg d) m
      ({ m with rip := next, reg := upd m.reg d (0 - m.reg d) }.setFlags
        (Alu.flags .sub 0 (m.reg d)))
  | shImm {m k d n zf sf cf of} : Exec next (.shImm k d n) m
      { m with rip := next, reg := upd m.reg d (k.val (m.reg d) n.toUInt64), zf, sf, cf, of }
  | shCl {m k d zf sf cf of} : Exec next (.shCl k d) m
      { m with rip := next, reg := upd m.reg d (k.val (m.reg d) (m.reg 1 &&& 0xFF)), zf, sf, cf, of }
  | push {m r} : Exec next (.push r) m
      { m with rip := next, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (m.reg r) }
  /-- `pop rsp` is not in the model -/
  | pop {m r} : r ≠ 4 → Exec next (.pop r) m
      { m with rip := next, reg := upd (upd m.reg 4 (m.reg 4 + 8)) r (read64 m.mem (m.reg 4)) }
  /-- CF and OF say the signed product was cut; ZF and SF are undefined -/
  | imul {m d s zf sf} : Exec next (.imul d s) m
      { m with rip := next, reg := upd m.reg d (m.reg d * m.reg s), zf, sf, cf := mulOv (m.reg d) (m.reg s),
               of := mulOv (m.reg d) (m.reg s) }
  | cqo {m} : Exec next .cqo m
      { m with rip := next, reg := upd m.reg 2 (if sgn (m.reg 0) then 0xFFFFFFFFFFFFFFFF else 0) }
  /-- no case when `idivOk` fails: #DE -/
  | idiv {m s zf sf cf of} : idivOk (m.reg 2) (m.reg 0) (m.reg s) → Exec next (.idiv s) m
      (let n := dividend (m.reg 2) (m.reg 0)
       let dv := ival (m.reg s)
       { m with rip := next, reg := upd (upd m.reg 0 (wOfInt (n.tdiv dv))) 2 (wOfInt (n.tmod dv)),
                zf, sf, cf, of })
  | gc {m i z s o} : Exec next (.gc i) m (GI.exec next z s o m i)
  | jcc {m cc t} : Exec next (.jcc cc t) m { m with rip := if cc.holds m then t.toNat else next }
  | jmp {m t} : Exec next (.jmp t) m { m with rip := t.toNat }
  | loadAbs {m d a} : Exec next (.loadAbs d a) m { m with rip := next, reg := upd m.reg d (read64 m.mem a) }
  | aluAbs {m op d a} : op ≠ .cmp → Exec next (.aluAbs op d a) m
      ({ m with rip := next, reg := upd m.reg d (op.val (m.reg d) (read64 m.mem a)) }.setFlags
        (op.flags (m.reg d) (read64 m.mem a)))
  | cmpAbs {m d a} : Exec next (.aluAbs .cmp d a) m
      ({ m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) (read64 m.mem a)))
  /-- CF is the old bit and ZF is kept, but no template reads them: anything -/
  | bts {m d s zf sf cf of} : Exec next (.bts d s) m
      { m with rip := next, reg := upd m.reg d (m.reg d ||| 1 <<< (m.reg s &&& 63)), zf, sf, cf, of }
  | storeImm8 {m base disp imm} : Exec next (.storeImm8 base disp imm) m
      { m with rip := next, mem := writeN m.mem (m.reg base + disp) imm.toUInt64 1 }
  /-- ZF only: no template reads the others, so they are anything -/
  | cmpAbs32 {m a imm sf cf of} : Exec next (.cmpAbs32 a imm) m
      { m with rip := next, zf := (read64 m.mem a).toUInt32 == (sx8 imm).toUInt32, sf, cf, of }
  | call {m t} : t.toNat ≠ gcA → Exec next (.call t) m
      { m with rip := t.toNat, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat next) }
  | ret {m} : Exec next .ret m
      { m with rip := (read64 m.mem (m.reg 4)).toNat, reg := upd m.reg 4 (m.reg 4 + 8) }
  /-- the target is read before the push (and `call rsp` is not in the model) -/
  | callReg {m r} : r ≠ 4 → Exec next (.callReg r) m
      { m with rip := (m.reg r).toNat, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat next) }
  | nop8 {m} : Exec next .nop8 m { m with rip := next }
  | nop1 {m} : Exec next .nop1 m { m with rip := next }
  | storeFs {m w a imm} : Exec next (.storeFs w a imm) m { m with rip := next, mem := writeN m.mem (m.fs + a) imm w }
  | loadEaxFs {m a} : Exec next (.loadEaxFs a) m
      { m with rip := next, reg := upd m.reg 0 (readZ m.mem (m.fs + a) 4) }
  | loadFs {m d base disp} : Exec next (.loadFs d base disp) m
      { m with rip := next, reg := upd m.reg d (read64 m.mem (m.fs + (m.reg base + disp))) }
  | loadZFs {m w d base disp} : Exec next (.loadZFs w d base disp) m
      { m with rip := next, reg := upd m.reg d (readZ m.mem (m.fs + (m.reg base + disp)) w) }
  | storeRFs {m base disp s} : Exec next (.storeRFs base disp s) m
      { m with rip := next, mem := write64 m.mem (m.fs + (m.reg base + disp)) (m.reg s) }
  | storeNFs {m w base disp s} : Exec next (.storeNFs w base disp s) m
      { m with rip := next, mem := writeN m.mem (m.fs + (m.reg base + disp)) (m.reg s) w }
  | leaRip {m d t} : Exec next (.leaRip d t) m { m with rip := next, reg := upd m.reg d (UInt64.ofNat t.toNat) }
  | cmpAbs64 {m a imm} : Exec next (.cmpAbs64 a imm) m
      ({ m with rip := next }.setFlags (Alu.flags .cmp (read64 m.mem a) (sx8 imm)))
  | alu32Imm {m op d imm} : op ≠ .cmp → Exec next (.alu32Imm op d imm) m
      ({ m with rip := next, reg := upd m.reg d (op.val32 (m.reg d).toUInt32 (sx8 imm).toUInt32).toUInt64 }.setFlags
        (op.flags32 (m.reg d).toUInt32 (sx8 imm).toUInt32))
  | cmp32Imm {m d imm} : Exec next (.alu32Imm .cmp d imm) m
      ({ m with rip := next }.setFlags (Alu.flags32 .cmp (m.reg d).toUInt32 (sx8 imm).toUInt32))
  | test32 {m d s} : Exec next (.test32 d s) m
      ({ m with rip := next }.setFlags (Alu.flags32 .and (m.reg d).toUInt32 (m.reg s).toUInt32))
  /-- CF is kept -/
  | dec32 {m d} : Exec next (.dec32 d) m
      (let r := (m.reg d).toUInt32 - 1
       { m with rip := next, reg := upd m.reg d r.toUInt64, zf := r == 0, sf := sgn32 r,
                of := (m.reg d).toUInt32 == 0x80000000 })
  | movImmZ {m d imm} : Exec next (.movImmZ d imm) m { m with rip := next, reg := upd m.reg d imm.toUInt64 }
  | loadFsAbs {m d a} : Exec next (.loadFsAbs d a) m
      { m with rip := next, reg := upd m.reg d (read64 m.mem (m.fs + a)) }
  | subFsAbs {m d a} : Exec next (.subFsAbs d a) m
      ({ m with rip := next, reg := upd m.reg d (m.reg d - read64 m.mem (m.fs + a)) }.setFlags
        (Alu.flags .sub (m.reg d) (read64 m.mem (m.fs + a))))
  | cmpFsAbs {m d a} : Exec next (.cmpFsAbs d a) m
      ({ m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) (read64 m.mem (m.fs + a))))
  | storeFsAbs {m a s} : Exec next (.storeFsAbs a s) m
      { m with rip := next, mem := write64 m.mem (m.fs + a) (m.reg s) }
  /-- CF and OF say the signed product was cut; ZF and SF are undefined -/
  | imulImm {m d s imm zf sf} : Exec next (.imulImm d s imm) m
      { m with rip := next, reg := upd m.reg d (m.reg s * imm), zf, sf, cf := mulOv (m.reg s) imm,
               of := mulOv (m.reg s) imm }
  /-- CF is kept -/
  | inc {m d} : Exec next (.inc d) m
      (let r := m.reg d + 1
       { m with rip := next, reg := upd m.reg d r, zf := r == 0, sf := sgn r, of := m.reg d == 0x7FFFFFFFFFFFFFFF })
  | dec {m d} : Exec next (.dec d) m
      (let r := m.reg d - 1
       { m with rip := next, reg := upd m.reg d r, zf := r == 0, sf := sgn r, of := m.reg d == 0x8000000000000000 })
  /-- `jmp rax` ends a context switch: it leaves the stack, and has no rule here (`Kernel.lean`) -/
  | pushM {m b} : Exec next (.pushM b) m
      { m with rip := next, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (read64 m.mem (m.reg b)) }
  | jmpReg {m r} : r ≠ 0 → Exec next (.jmpReg r) m { m with rip := (m.reg r).toNat }
  | xchg {m d s} : Exec next (.xchg d s) m { m with rip := next, reg := upd (upd m.reg d (m.reg s)) s (m.reg d) }
  | xchgM {m b x s} : Exec next (.xchgM b x s) m
      { m with rip := next, reg := upd m.reg s (read64 m.mem (m.reg b + x)), mem := write64 m.mem (m.reg b + x) (m.reg s) }
  | loadGsAbs {m d a} : Exec next (.loadGsAbs d a) m { m with rip := next, reg := upd m.reg d (read64 m.mem (m.gs + a)) }
  | storeGsAbs {m a s} : Exec next (.storeGsAbs a s) m { m with rip := next, mem := write64 m.mem (m.gs + a) (m.reg s) }
  -- one CPU's accesses are in order anyway
  | mfence {m} : Exec next .mfence m { m with rip := next }
  | leaX {m d b i s x} : Exec next (.leaX d b i s x) m
      { m with rip := next, reg := upd m.reg d (m.reg b + (m.reg i <<< UInt64.ofNat s) + x) }
  | leaI {m d i s x} : Exec next (.leaI d i s x) m
      { m with rip := next, reg := upd m.reg d ((m.reg i <<< UInt64.ofNat s) + x) }
  | repMovsb {m} : Exec next .repMovsb m
      { m with rip := next, reg := upd (upd (upd m.reg 6 (m.reg 6 + m.reg 1)) 7 (m.reg 7 + m.reg 1)) 1 0,
               mem := movsUp m.mem (m.reg 7) (m.reg 6) (m.reg 1).toNat }
  | repMovsbD {m} : Exec next .repMovsbD m
      { m with rip := next, reg := upd (upd (upd m.reg 6 (m.reg 6 - m.reg 1)) 7 (m.reg 7 - m.reg 1)) 1 0,
               mem := movsDown m.mem (m.reg 7) (m.reg 6) (m.reg 1).toNat }
  | repStos {m w} : Exec next (.repStos w) m
      { m with rip := next, reg := upd (upd m.reg 7 (m.reg 7 + UInt64.ofNat w * m.reg 1)) 1 0,
               mem := stosUp m.mem (m.reg 7) (m.reg 0) w (m.reg 1).toNat }
  | and32 {m d imm} : Exec next (.and32 d imm) m
      ({ m with rip := next, reg := upd m.reg d ((m.reg d).toUInt32 &&& imm).toUInt64 }.setFlags
        (Alu.flags32 .and (m.reg d).toUInt32 imm))
  | shr32 {m d n zf sf cf of} : Exec next (.shr32 d n) m
      { m with rip := next, reg := upd m.reg d ((m.reg d).toUInt32 >>> (n.toUInt32 &&& 31)).toUInt64, zf, sf, cf, of }
  | cmpMX {m b i s r} : Exec next (.cmpMX b i s r) m
      ({ m with rip := next }.setFlags
        (Alu.flags32 .cmp (readZ m.mem (m.reg b + (m.reg i <<< UInt64.ofNat s)) 4).toUInt32 (m.reg r).toUInt32))
  | storeImm8X {m b i s imm} : Exec next (.storeImm8X b i s imm) m
      { m with rip := next, mem := writeN m.mem (m.reg b + (m.reg i <<< UInt64.ofNat s)) imm.toUInt64 1 }
  /-- no case when `divOk` fails: #DE -/
  | div {m s zf sf cf of} : divOk (m.reg 2) (m.reg 0) (m.reg s) → Exec next (.div s) m
      (let n := udividend (m.reg 2) (m.reg 0)
       let dv := (m.reg s).toNat
       { m with rip := next, reg := upd (upd m.reg 0 (UInt64.ofNat (n / dv))) 2 (UInt64.ofNat (n % dv)), zf, sf, cf, of })
  | xaddAbs {m a s} : Exec next (.xaddAbs a s) m
      ({ m with rip := next, reg := upd m.reg s (read64 m.mem a), mem := write64 m.mem a (read64 m.mem a + m.reg s) }.setFlags
        (Alu.flags .add (read64 m.mem a) (m.reg s)))
  | storeAbsI {m a imm} : Exec next (.storeAbsI a imm) m { m with rip := next, mem := write64 m.mem a imm }
  | storeAbs {m a s} : Exec next (.storeAbs a s) m { m with rip := next, mem := write64 m.mem a (m.reg s) }
  | storeAbsW {m a imm} : Exec next (.storeAbsW a imm) m { m with rip := next, mem := writeN m.mem a imm 4 }
  | loadEaxA {m a} : Exec next (.loadEaxA a) m { m with rip := next, reg := upd m.reg 0 (readZ m.mem a 4) }
  | cmpMI {m b x imm} : Exec next (.cmpMI b x imm) m
      ({ m with rip := next }.setFlags (Alu.flags .cmp (read64 m.mem (m.reg b + x)) (sx8 imm)))
  | cmovl {m d s} : Exec next (.cmovl d s) m
      { m with rip := next, reg := upd m.reg d (if m.sf != m.of then m.reg s else m.reg d) }
  | mov32 {m d s} : Exec next (.mov32 d s) m { m with rip := next, reg := upd m.reg d (m.reg s &&& 0xFFFFFFFF) }
  | or32 {m d imm} : Exec next (.or32 d imm) m
      ({ m with rip := next, reg := upd m.reg d ((m.reg d).toUInt32 ||| imm).toUInt64 }.setFlags (Alu.flags32 .or (m.reg d).toUInt32 imm))
  | test32I {m imm} : Exec next (.test32I imm) m
      ({ m with rip := next }.setFlags (Alu.flags32 .and (m.reg 0).toUInt32 imm))
  | cmove32 {m d s} : Exec next (.cmove32 d s) m
      { m with rip := next, reg := upd m.reg d ((if m.zf then m.reg s else m.reg d) &&& 0xFFFFFFFF) }
  | storeI {m b x imm} : Exec next (.storeI b x imm) m { m with rip := next, mem := write64 m.mem (m.reg b + x) imm }

/-- `ucomisd`'s ZF and CF: both for a NaN; else equal, and less. -/
def ucomi (a b : UInt64) : Bool × Bool :=
  if Ieee.isNaN a || Ieee.isNaN b then (true, true) else (Ieee.key a == Ieee.key b, decide (Ieee.key a < Ieee.key b))

def FAr.val : FAr → UInt64 → UInt64 → UInt64
  | .add => Ieee.add | .sub => Ieee.sub | .mul => Ieee.mul | .div => Ieee.div

def X.setX (m : X) (d : Nat) (v : XV) : X := { m with xmm := fun q => if q = d then v else m.xmm q }

def VOp.val : VOp → XV → XV → XV
  | .pxor, a, b => a ^^^ b
  | .por, a, b => a ||| b
  | .aesenc, a, b => Mvmproof.aesenc a b
  | .aesenclast, a, b => Mvmproof.aesenclast a b
  | .pshufb, a, b => Mvmproof.pshufb a b
  | .clmul n, a, b => pclmul a b n
def VSh.val : VSh → XV → UInt8 → XV
  | .slld => pslld | .srld => psrld | .slldq => pslldq | .srldq => psrldq

/-- Sixteen bytes of memory. -/
def read128 (m : Nat → UInt8) (a : UInt64) : XV := ⟨read64 m a, read64 m (a + 8)⟩
def write128 (m : Nat → UInt8) (a : UInt64) (v : XV) : Nat → UInt8 := write64 (write64 m a v.lo) (a + 8) v.hi

/-- What a float instruction does; `next` is the address after it.  The scalar ones keep the
high half of their destination, `movq` clears it. -/
def FI.exec (next : Nat) (i : FI) (m : X) : X :=
  match i with
  | .movaps d s => { m.setX d (m.xmm s) with rip := next }
  | .movqX d r => { m.setX d ⟨m.reg r, 0⟩ with rip := next }
  | .movqR r s => { m with rip := next, reg := upd m.reg r (m.xmm s).lo }
  | .ar o d s => { m.setX d ⟨o.val (m.xmm d).lo (m.xmm s).lo, (m.xmm d).hi⟩ with rip := next }
  | .cvtsi2sd d r => { m.setX d ⟨Ieee.ofInt (ival (m.reg r)), (m.xmm d).hi⟩ with rip := next }
  | .ucomisd a b =>
    let f := ucomi (m.xmm a).lo (m.xmm b).lo
    { m with rip := next, zf := f.1, cf := f.2, sf := false, of := false }
  | .setcc cc r => { m with rip := next, reg := upd m.reg r (m.reg r &&& 0xFFFFFFFFFFFFFF00 ||| if cc.holds m then 1 else 0) }
  | .movzx8 d s => { m with rip := next, reg := upd m.reg d (m.reg s &&& 0xFF) }
  | .cvttsd2si r s => { m with rip := next, reg := upd m.reg r (Ieee.toInt (m.xmm s).lo) }
  -- SF and OF are undefined after it: the spec promises no flags there
  | .btr r n =>
    let b : UInt64 := 1 <<< (n.toUInt64 &&& 63)
    { m with rip := next, reg := upd m.reg r (m.reg r &&& ~~~b), cf := m.reg r &&& b != 0 }
  | .movdX d r => { m.setX d ⟨m.reg r &&& 0xFFFFFFFF, 0⟩ with rip := next }
  | .movdR r s => { m with rip := next, reg := upd m.reg r ((m.xmm s).lo &&& 0xFFFFFFFF) }
  -- a single is the low 32 bits; the rest of the destination stays
  | .cvtsd2ss d s => { m.setX d ⟨(m.xmm d).lo &&& 0xFFFFFFFF00000000 ||| (Ieee.toSingle (m.xmm s).lo).toUInt64, (m.xmm d).hi⟩ with rip := next }
  | .cvtss2sd d s => { m.setX d ⟨Ieee.ofSingle (m.xmm s).lo.toUInt32, (m.xmm d).hi⟩ with rip := next }
  | .sqrtsd d s => { m.setX d ⟨Ieee.sqrt (m.xmm s).lo, (m.xmm d).hi⟩ with rip := next }
  | .loadSd d b off => { m.setX d ⟨read64 m.mem (m.reg b + off), 0⟩ with rip := next }
  | .storeS w b off s => { m with rip := next, mem := writeN m.mem (m.reg b + off) (m.xmm s).lo w }
  | .loadV d b off => { m.setX d (read128 m.mem (m.reg b + off)) with rip := next }
  | .storeV b off s => { m with rip := next, mem := write128 m.mem (m.reg b + off) (m.xmm s) }
  | .vv o d s => { m.setX d (o.val (m.xmm d) (m.xmm s)) with rip := next }
  | .vsh o d n => { m.setX d (o.val (m.xmm d) n) with rip := next }
  | .pinsrd d r => { m.setX d (pinsrd3 (m.xmm d) (m.reg r)) with rip := next }
  | .bswap r => { m with rip := next, reg := upd m.reg r (bswap32 (m.reg r).toUInt32).toUInt64 }
  | .inc32 r =>
    let w := (m.reg r).toUInt32 + 1
    { m with rip := next, reg := upd m.reg r w.toUInt64, zf := w == 0, sf := sgn32 w, of := (m.reg r).toUInt32 == 0x7FFFFFFF }
  | .loadBX d b i => { m with rip := next, reg := upd m.reg d (m.mem (m.reg b + m.reg i).toNat).toUInt64 }
  | .xorBX d b i off =>
    let w := (m.reg d).toUInt8 ^^^ m.mem (m.reg b + m.reg i + off).toNat
    { m with rip := next, reg := upd m.reg d (m.reg d &&& 0xFFFFFFFFFFFFFF00 ||| w.toUInt64), zf := w == 0, sf := w >>> 7 == 1, cf := false, of := false }
  | .storeBX b i s => { m with rip := next, mem := writeN m.mem (m.reg b + m.reg i) (m.reg s) 1 }

theorem FI.fs_eq (next : Nat) (i : FI) (m : X) : (i.exec next m).fs = m.fs := by cases i <;> rfl

theorem FI.gs_eq (next : Nat) (i : FI) (m : X) : (i.exec next m).gs = m.gs := by cases i <;> rfl

/-- One step: decode at RIP in `code` (at address `base`) and do it. -/
def Step (code : List UInt8) (base : Nat) (m m' : X) : Prop :=
  ∃ i len, base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (i, len) ∧
    Exec (m.rip + len) i m m'

/-- Every run from `m` reaches `P`. -/
inductive Reaches (code : List UInt8) (base : Nat) (P : X → Prop) : X → Prop where
  | done {m} : P m → Reaches code base P m
  | step {m} : (∃ m', Step code base m m') → (∀ m', Step code base m m' → Reaches code base P m') →
      Reaches code base P m

theorem Reaches.trans {code : List UInt8} {base : Nat} {P Q : X → Prop} {m : X}
    (h : Reaches code base P m) (hq : ∀ m', P m' → Reaches code base Q m') : Reaches code base Q m := by
  induction h with
  | done hp => exact hq _ hp
  | step he _ ih => exact .step he ih

theorem Reaches.mono {code : List UInt8} {base : Nat} {P Q : X → Prop} {m : X}
    (h : Reaches code base P m) (hpq : ∀ m', P m' → Q m') : Reaches code base Q m :=
  h.trans fun m' hp => .done (hpq m' hp)

theorem Exec.fs_eq {next : Nat} {i : Instr} {m m' : X} (h : Exec next i m m') : m'.fs = m.fs := by
  cases h <;> first | rfl | exact (GI.same ..).1

theorem Step.fs_eq {code : List UInt8} {base : Nat} {m m' : X} (h : Step code base m m') : m'.fs = m.fs :=
  let ⟨_, _, _, _, hx⟩ := h; hx.fs_eq

/-- Every run keeps the FS base. -/
theorem Reaches.keepFs {code : List UInt8} {base : Nat} {P : X → Prop} {m : X}
    (h : Reaches code base P m) : Reaches code base (fun m' => P m' ∧ m'.fs = m.fs) m := by
  induction h with
  | done hp => exact .done ⟨hp, rfl⟩
  | step he _ ih => exact .step he fun m' hs => (ih m' hs).mono fun _ ⟨hp, e⟩ => ⟨hp, e.trans hs.fs_eq⟩

/-- What every instruction `Exec` has leaves alone. -/
def Same (m m' : X) : Prop := m'.fs = m.fs ∧ m'.xmm = m.xmm ∧ m'.gs = m.gs

theorem Same.rfl {m : X} : Same m m := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩
theorem Same.next {m m1 m2 : X} (h : Same m1 m2) (h' : Same m m1) : Same m m2 := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem Exec.same {next : Nat} {i : Instr} {m m' : X} (h : Exec next i m m') : Same m m' := by
  cases h <;> first | exact ⟨_root_.rfl, _root_.rfl, _root_.rfl⟩ | exact GI.same ..

theorem Reaches.keepX {code : List UInt8} {base : Nat} {P : X → Prop} {m : X}
    (h : Reaches code base P m) : Reaches code base (fun m' => P m' ∧ Same m m') m := by
  induction h with
  | done hp => exact .done ⟨hp, .rfl⟩
  | step he _ ih =>
    exact .step he fun m' hs => (ih m' hs).mono fun _ ⟨hp, e⟩ => ⟨hp, let ⟨_, _, _, _, hx⟩ := hs; e.next hx.same⟩

/-- One instruction at `r`, then `P` from wherever it leads. -/
theorem Reaches.atF {code : List UInt8} {base : Nat} {P : X → Prop} {m : X} {r : Nat}
    {i : Instr} {len : Nat} (hr : m.rip = r) (hb : base ≤ r)
    (hd : fetch r (code.drop (r - base)) = some (i, len))
    (hex : ∃ m', Exec (r + len) i m m')
    (h : ∀ m', Exec (r + len) i m m' → Reaches code base P m') : Reaches code base P m := by
  subst hr
  obtain ⟨m', hm⟩ := hex
  refine .step ⟨m', i, len, hb, hd, hm⟩ fun m'' ⟨i', len', _, hd', hm'⟩ => ?_
  rw [hd] at hd'; cases hd'
  exact h _ hm'

theorem Reaches.at {code : List UInt8} {base : Nat} {P : X → Prop} {m : X} {r : Nat}
    {i : Instr} {len : Nat} (hr : m.rip = r) (hb : base ≤ r)
    (hd : decode r (code.drop (r - base)) = some (i, len))
    (hex : ∃ m', Exec (r + len) i m m')
    (h : ∀ m', Exec (r + len) i m m' → Reaches code base P m') : Reaches code base P m :=
  .atF hr hb (fetch_of_decode hd) hex h

/-! ## Running it (for tests)

`run` executes deterministically, choosing for each undefined flag the value it had (any
choice is one of `Exec`'s runs; a float instruction's step is `StepK`'s). -/

def exec1 (next : Nat) : Instr → X → Option X
  | .movRR d s, m => some { m with rip := next, reg := upd m.reg d (m.reg s) }
  | .movImm d imm, m => some { m with rip := next, reg := upd m.reg d imm }
  | .movImm32 d imm, m => some { m with rip := next, reg := upd m.reg d imm }
  | .load d base disp, m => some { m with rip := next, reg := upd m.reg d (read64 m.mem (m.reg base + disp)) }
  | .store base disp s, m => some { m with rip := next, mem := write64 m.mem (m.reg base + disp) (m.reg s) }
  | .storeN w base disp s, m => some { m with rip := next, mem := writeN m.mem (m.reg base + disp) (m.reg s) w }
  | .loadZ w d base disp, m => some { m with rip := next, reg := upd m.reg d (readZ m.mem (m.reg base + disp) w) }
  | .lea d base disp, m => some { m with rip := next, reg := upd m.reg d (m.reg base + disp) }
  | .xor32 d s, m =>
    some ({ m with rip := next, reg := upd m.reg d ((m.reg d ^^^ m.reg s) &&& 0xFFFFFFFF) }.setFlags
      (let r := (m.reg d ^^^ m.reg s) &&& 0xFFFFFFFF
       (r == 0, r >>> 31 == 1, false, false)))
  | .alu op d s, m =>
    if op = .cmp then some ({ m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) (m.reg s)))
    else some ({ m with rip := next, reg := upd m.reg d (op.val (m.reg d) (m.reg s)) }.setFlags
      (op.flags (m.reg d) (m.reg s)))
  | .aluImm op d imm, m =>
    if op = .cmp then some ({ m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) imm))
    else some ({ m with rip := next, reg := upd m.reg d (op.val (m.reg d) imm) }.setFlags (op.flags (m.reg d) imm))
  | .test d s, m => some ({ m with rip := next }.setFlags (Alu.flags .and (m.reg d) (m.reg s)))
  | .testImm d imm, m => some ({ m with rip := next }.setFlags (Alu.flags .and (m.reg d) imm))
  | .testAl imm, m =>
    let r := (m.reg 0).toUInt8 &&& imm
    some { m with rip := next, zf := r == 0, sf := r >>> 7 == 1, cf := false, of := false }
  | .neg d, m => some ({ m with rip := next, reg := upd m.reg d (0 - m.reg d) }.setFlags (Alu.flags .sub 0 (m.reg d)))
  | .shImm k d n, m => some { m with rip := next, reg := upd m.reg d (k.val (m.reg d) n.toUInt64) }
  | .shCl k d, m => some { m with rip := next, reg := upd m.reg d (k.val (m.reg d) (m.reg 1 &&& 0xFF)) }
  | .push r, m => some { m with rip := next, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (m.reg r) }
  | .pop r, m => if r = 4 then none
    else some { m with rip := next, reg := upd (upd m.reg 4 (m.reg 4 + 8)) r (read64 m.mem (m.reg 4)) }
  | .imul d s, m => some { m with rip := next, reg := upd m.reg d (m.reg d * m.reg s),
                                  cf := mulOv (m.reg d) (m.reg s), of := mulOv (m.reg d) (m.reg s) }
  | .cqo, m => some { m with rip := next, reg := upd m.reg 2 (if sgn (m.reg 0) then 0xFFFFFFFFFFFFFFFF else 0) }
  | .idiv s, m =>
    if idivOk (m.reg 2) (m.reg 0) (m.reg s) then
      let n := dividend (m.reg 2) (m.reg 0)
      let dv := ival (m.reg s)
      some { m with rip := next, reg := upd (upd m.reg 0 (wOfInt (n.tdiv dv))) 2 (wOfInt (n.tmod dv)) }
    else none
  | .jcc cc t, m => some { m with rip := if cc.holds m then t.toNat else next }
  | .jmp t, m => some { m with rip := t.toNat }
  | .loadAbs d a, m => some { m with rip := next, reg := upd m.reg d (read64 m.mem a) }
  | .aluAbs op d a, m =>
    if op = .cmp then some ({ m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) (read64 m.mem a)))
    else some ({ m with rip := next, reg := upd m.reg d (op.val (m.reg d) (read64 m.mem a)) }.setFlags
      (op.flags (m.reg d) (read64 m.mem a)))
  | .bts d s, m => some { m with rip := next, reg := upd m.reg d (m.reg d ||| 1 <<< (m.reg s &&& 63)) }
  | .storeImm8 base disp imm, m =>
    some { m with rip := next, mem := writeN m.mem (m.reg base + disp) imm.toUInt64 1 }
  | .cmpAbs32 a imm, m =>
    some { m with rip := next, zf := (read64 m.mem a).toUInt32 == (sx8 imm).toUInt32 }
  | .call t, m => if t.toNat = gcA then none else some { m with rip := t.toNat, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat next) }
  | .ret, m => some { m with rip := (read64 m.mem (m.reg 4)).toNat, reg := upd m.reg 4 (m.reg 4 + 8) }
  | .callReg r, m => if r = 4 then none
    else some { m with rip := (m.reg r).toNat, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat next) }
  | .nop8, m => some { m with rip := next }
  | .nop1, m => some { m with rip := next }
  | .storeFs w a imm, m => some { m with rip := next, mem := writeN m.mem (m.fs + a) imm w }
  | .loadEaxFs a, m => some { m with rip := next, reg := upd m.reg 0 (readZ m.mem (m.fs + a) 4) }
  | .loadFs d base disp, m => some { m with rip := next, reg := upd m.reg d (read64 m.mem (m.fs + (m.reg base + disp))) }
  | .loadZFs w d base disp, m => some { m with rip := next, reg := upd m.reg d (readZ m.mem (m.fs + (m.reg base + disp)) w) }
  | .storeRFs base disp s, m => some { m with rip := next, mem := write64 m.mem (m.fs + (m.reg base + disp)) (m.reg s) }
  | .storeNFs w base disp s, m => some { m with rip := next, mem := writeN m.mem (m.fs + (m.reg base + disp)) (m.reg s) w }
  | .leaRip d t, m => some { m with rip := next, reg := upd m.reg d (UInt64.ofNat t.toNat) }
  | .cmpAbs64 a imm, m => some ({ m with rip := next }.setFlags (Alu.flags .cmp (read64 m.mem a) (sx8 imm)))
  | .alu32Imm op d imm, m =>
    if op = .cmp then some ({ m with rip := next }.setFlags (Alu.flags32 .cmp (m.reg d).toUInt32 (sx8 imm).toUInt32))
    else some ({ m with rip := next, reg := upd m.reg d (op.val32 (m.reg d).toUInt32 (sx8 imm).toUInt32).toUInt64 }.setFlags
      (op.flags32 (m.reg d).toUInt32 (sx8 imm).toUInt32))
  | .test32 d s, m => some ({ m with rip := next }.setFlags (Alu.flags32 .and (m.reg d).toUInt32 (m.reg s).toUInt32))
  | .dec32 d, m =>
    let r := (m.reg d).toUInt32 - 1
    some { m with rip := next, reg := upd m.reg d r.toUInt64, zf := r == 0, sf := sgn32 r,
                  of := (m.reg d).toUInt32 == 0x80000000 }
  | .movImmZ d imm, m => some { m with rip := next, reg := upd m.reg d imm.toUInt64 }
  | .loadFsAbs d a, m => some { m with rip := next, reg := upd m.reg d (read64 m.mem (m.fs + a)) }
  | .subFsAbs d a, m =>
    some ({ m with rip := next, reg := upd m.reg d (m.reg d - read64 m.mem (m.fs + a)) }.setFlags
      (Alu.flags .sub (m.reg d) (read64 m.mem (m.fs + a))))
  | .cmpFsAbs d a, m => some ({ m with rip := next }.setFlags (Alu.flags .cmp (m.reg d) (read64 m.mem (m.fs + a))))
  | .storeFsAbs a s, m => some { m with rip := next, mem := write64 m.mem (m.fs + a) (m.reg s) }
  | .imulImm d s imm, m => some { m with rip := next, reg := upd m.reg d (m.reg s * imm), cf := mulOv (m.reg s) imm,
                                         of := mulOv (m.reg s) imm }
  | .inc d, m =>
    let r := m.reg d + 1
    some { m with rip := next, reg := upd m.reg d r, zf := r == 0, sf := sgn r, of := m.reg d == 0x7FFFFFFFFFFFFFFF }
  | .dec d, m =>
    let r := m.reg d - 1
    some { m with rip := next, reg := upd m.reg d r, zf := r == 0, sf := sgn r, of := m.reg d == 0x8000000000000000 }
  | .pushM b, m =>
    some { m with rip := next, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (read64 m.mem (m.reg b)) }
  | .jmpReg r, m => if r = 0 then none else some { m with rip := (m.reg r).toNat }
  | .xchg d s, m => some { m with rip := next, reg := upd (upd m.reg d (m.reg s)) s (m.reg d) }
  | .xchgM b x s, m => some { m with rip := next, reg := upd m.reg s (read64 m.mem (m.reg b + x)), mem := write64 m.mem (m.reg b + x) (m.reg s) }
  | .loadGsAbs d a, m => some { m with rip := next, reg := upd m.reg d (read64 m.mem (m.gs + a)) }
  | .storeGsAbs a s, m => some { m with rip := next, mem := write64 m.mem (m.gs + a) (m.reg s) }
  | .mfence, m => some { m with rip := next }
  | .leaX d b i s x, m => some { m with rip := next, reg := upd m.reg d (m.reg b + (m.reg i <<< UInt64.ofNat s) + x) }
  | .leaI d i s x, m => some { m with rip := next, reg := upd m.reg d ((m.reg i <<< UInt64.ofNat s) + x) }
  | .repMovsb, m => some { m with
      rip := next, reg := upd (upd (upd m.reg 6 (m.reg 6 + m.reg 1)) 7 (m.reg 7 + m.reg 1)) 1 0,
      mem := movsUp m.mem (m.reg 7) (m.reg 6) (m.reg 1).toNat }
  | .repMovsbD, m => some { m with
      rip := next, reg := upd (upd (upd m.reg 6 (m.reg 6 - m.reg 1)) 7 (m.reg 7 - m.reg 1)) 1 0,
      mem := movsDown m.mem (m.reg 7) (m.reg 6) (m.reg 1).toNat }
  | .repStos w, m => some { m with
      rip := next, reg := upd (upd m.reg 7 (m.reg 7 + UInt64.ofNat w * m.reg 1)) 1 0,
      mem := stosUp m.mem (m.reg 7) (m.reg 0) w (m.reg 1).toNat }
  | .and32 d imm, m =>
    some ({ m with rip := next, reg := upd m.reg d ((m.reg d).toUInt32 &&& imm).toUInt64 }.setFlags
      (Alu.flags32 .and (m.reg d).toUInt32 imm))
  | .shr32 d n, m =>
    some { m with rip := next, reg := upd m.reg d ((m.reg d).toUInt32 >>> (n.toUInt32 &&& 31)).toUInt64 }
  | .cmpMX b i s r, m =>
    some ({ m with rip := next }.setFlags
      (Alu.flags32 .cmp (readZ m.mem (m.reg b + (m.reg i <<< UInt64.ofNat s)) 4).toUInt32 (m.reg r).toUInt32))
  | .storeImm8X b i s imm, m =>
    some { m with rip := next, mem := writeN m.mem (m.reg b + (m.reg i <<< UInt64.ofNat s)) imm.toUInt64 1 }
  | .div s, m =>
    if divOk (m.reg 2) (m.reg 0) (m.reg s) then
      let n := udividend (m.reg 2) (m.reg 0)
      let dv := (m.reg s).toNat
      some { m with rip := next, reg := upd (upd m.reg 0 (UInt64.ofNat (n / dv))) 2 (UInt64.ofNat (n % dv)) }
    else none
  | .cmovl d s, m => some { m with rip := next, reg := upd m.reg d (if m.sf != m.of then m.reg s else m.reg d) }
  | .storeAbsI a imm, m => some { m with rip := next, mem := write64 m.mem a imm }
  | .storeAbs a s, m => some { m with rip := next, mem := write64 m.mem a (m.reg s) }
  | .storeAbsW a imm, m => some { m with rip := next, mem := writeN m.mem a imm 4 }
  | .loadEaxA a, m => some { m with rip := next, reg := upd m.reg 0 (readZ m.mem a 4) }
  | .xaddAbs a s, m =>
    some ({ m with rip := next, reg := upd m.reg s (read64 m.mem a), mem := write64 m.mem a (read64 m.mem a + m.reg s) }.setFlags
      (Alu.flags .add (read64 m.mem a) (m.reg s)))
  | .cmpMI b x imm, m => some ({ m with rip := next }.setFlags (Alu.flags .cmp (read64 m.mem (m.reg b + x)) (sx8 imm)))
  | .syscall, _ => none
  | .rdtscp, _ | .rdtsc, _ => none
  | .hlt, _ | .cli, _ | .sti, _ | .int _, _ | .cpuid, _ => none
  | .mov32 d s, m => some { m with rip := next, reg := upd m.reg d (m.reg s &&& 0xFFFFFFFF) }
  | .or32 d imm, m =>
    some ({ m with rip := next, reg := upd m.reg d ((m.reg d).toUInt32 ||| imm).toUInt64 }.setFlags (Alu.flags32 .or (m.reg d).toUInt32 imm))
  | .test32I imm, m => some ({ m with rip := next }.setFlags (Alu.flags32 .and (m.reg 0).toUInt32 imm))
  | .cmove32 d s, m => some { m with rip := next, reg := upd m.reg d ((if m.zf then m.reg s else m.reg d) &&& 0xFFFFFFFF) }
  | .storeI b x imm, m => some { m with rip := next, mem := write64 m.mem (m.reg b + x) imm }
  | .sse i, m => some (i.exec next m)
  | .gc i, m => some (GI.exec next m.zf m.sf m.of m i)

theorem exec1_exec {next : Nat} {i : Instr} {m m' : X} (h : exec1 next i m = some m') (hi : ∀ j, i ≠ .sse j) :
    Exec next i m m' := by
  cases i <;> simp only [exec1] at h
  all_goals first
    | (cases h; done)
    | (cases h; constructor)
    | skip
  case alu op d s =>
    split at h <;> cases h
    · subst_vars; exact .cmp
    · exact .alu (by assumption)
  case aluImm op d imm =>
    split at h <;> cases h
    · subst_vars; exact .cmpImm
    · exact .aluImm (by assumption)
  case aluAbs op d a =>
    split at h <;> cases h
    · subst_vars; exact .cmpAbs
    · exact .aluAbs (by assumption)
  case alu32Imm op d imm =>
    split at h <;> cases h
    · subst_vars; exact .cmp32Imm
    · exact .alu32Imm (by assumption)
  case pop r =>
    split at h
    · cases h
    · cases h; exact .pop (by assumption)
  case call t =>
    split at h
    · cases h
    · cases h; exact .call (by assumption)
  case callReg r =>
    split at h
    · cases h
    · cases h; exact .callReg (by assumption)
  case jmpReg r =>
    split at h
    · cases h
    · cases h; exact .jmpReg (by assumption)
  case sse i => exact absurd rfl (hi i)
  case idiv s =>
    split at h
    · cases h; exact .idiv (by assumption)
    · cases h
  case div s =>
    split at h
    · cases h; exact .div (by assumption)
    · cases h

/-- Run from `m` until RIP leaves `[base, base + code.length)`, at most `fuel` steps.  `none`
when an instruction does not decode or fuel runs out. -/
def run (code : List UInt8) (base : Nat) : Nat → X → Option X
  | 0, _ => none
  | fuel + 1, m =>
    if m.rip < base ∨ base + code.length ≤ m.rip then some m
    else match fetch m.rip (code.drop (m.rip - base)) with
      | some (i, len) => (exec1 (m.rip + len) i m).bind (run code base fuel)
      | none => none

end Mvmproof
