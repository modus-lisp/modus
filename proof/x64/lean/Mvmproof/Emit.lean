import Mvmproof.Spec

/-!
# The translator's templates, written in Lean

`emit op` is the byte sequence `translate-single-instruction` (`mvm/translate-x64.lisp`)
emits for a slice opcode, transcribed from the Lisp: `emit-alu-rrr`, `emit-load-vreg`,
`emit-store-vreg`, `emit-vreg-to-vreg`, `dest-phys-or-scratch`, `maybe-store-scratch` and
the per-opcode arms, over the encoders of `mvm/x64-asm.lisp`.

It is not trusted: `TmplTest` checks that it gives exactly the bytes the real translator gives
(`gen/templates.txt`, every register pattern), and the proofs are about `emit`.  A branch's
32-bit offset is a label the translator fixes up later; `emit` leaves it 0, as
`translate-single-instruction` does, and the proofs take the target as a parameter.

Registers: x86 numbers (RAX 0 ... R15 15).  The vreg map is `*vreg-to-x64*`; V9-V15 live in
spill slots at `[rbp - 40]` ... `[rbp - 88]` (`spill-offset`).
-/

namespace Mvmproof

/-- `*vreg-to-x64*`: a vreg's register, or `none` for V9-V15 (spilled). -/
def phys : Nat → Option Nat
  | 0 => some 6 | 1 => some 7 | 2 => some 8 | 3 => some 9 | 4 => some 3 | 5 => some 1
  | 6 => some 2 | 7 => some 10 | 8 => some 11
  | 16 => some 0 | 17 => some 12 | 18 => some 14 | 19 => some 15
  | _ => none

def spilled (v : Nat) : Bool := 9 ≤ v && v ≤ 15

/-- `spill-offset`: V9 at -40 ... V15 at -88, as the disp8 byte. -/
def spillDisp (v : Nat) : UInt8 := UInt8.ofNat (256 - (8 * (v - 8) + 32))

/-! ## Encoders (`mvm/x64-asm.lisp`) -/

def rexW (r b : Nat) : UInt8 := UInt8.ofNat (0x48 + 4 * (r / 8) + b / 8)
def modrm (md r b : Nat) : UInt8 := UInt8.ofNat (64 * md + 8 * (r % 8) + b % 8)

/-- `emit-mov-reg-reg d s` -/
def eMovRR (d s : Nat) : List UInt8 := [rexW s d, 0x89, modrm 3 s d]
/-- `emit-mov-reg-mem d 'rbp disp` -/
def eLoad (d : Nat) (disp : UInt8) : List UInt8 := [rexW d 5, 0x8B, modrm 1 d 5, disp]
/-- `emit-mov-mem-reg 'rbp s disp` -/
def eStore (disp : UInt8) (s : Nat) : List UInt8 := [rexW s 5, 0x89, modrm 1 s 5, disp]
/-- `define-alu-reg-reg`: `op d, s` -/
def eAlu (opc : UInt8) (d s : Nat) : List UInt8 := [rexW s d, opc, modrm 3 s d]

def le32 (v : Int) : List UInt8 :=
  let n := (v % 2 ^ 32).toNat
  [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216)]

def le64 (v : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (v >>> (8 * i).toUInt64).toUInt8

/-- `define-alu-reg-imm`: `op r, imm` with `/ext`, the RAX short opcode `rax` -/
def eAluImm (ext : Nat) (rax : UInt8) (r : Nat) (imm : Int) : List UInt8 :=
  if -128 ≤ imm ∧ imm ≤ 127 then [rexW 0 r, 0x83, modrm 3 ext r, UInt8.ofNat (imm % 256).toNat]
  else if r = 0 then [rexW 0 r, rax] ++ le32 imm
  else [rexW 0 r, 0x81, modrm 3 ext r] ++ le32 imm

/-- `emit-test-reg-imm` -/
def eTestImm (r : Nat) (imm : Int) : List UInt8 :=
  if r = 0 ∧ 0 ≤ imm ∧ imm ≤ 127 then [0xA8, UInt8.ofNat imm.toNat]
  else [rexW 0 r, 0xF7, modrm 3 0 r] ++ le32 imm

/-- `emit-push` / `emit-pop` -/
def ePush (r : Nat) : List UInt8 := if r < 8 then [UInt8.ofNat (0x50 + r)] else [0x41, UInt8.ofNat (0x50 + r - 8)]
def ePop (r : Nat) : List UInt8 := if r < 8 then [UInt8.ofNat (0x58 + r)] else [0x41, UInt8.ofNat (0x58 + r - 8)]

/-- `emit-mov-reg-imm` (64-bit: always `movabs`) -/
def eMovImm (r : Nat) (imm : UInt64) : List UInt8 := [rexW 0 r, UInt8.ofNat (0xB8 + r % 8)] ++ le64 imm

/-- `emit-neg-reg` -/
def eNeg (r : Nat) : List UInt8 := [rexW 0 r, 0xF7, modrm 3 3 r]

/-- `emit-shl/shr/sar-reg-imm` (`/ext` 4, 5, 7) -/
def eShImm (ext : Nat) (r : Nat) (n : Nat) : List UInt8 :=
  if n = 1 then [rexW 0 r, 0xD1, modrm 3 ext r] else [rexW 0 r, 0xC1, modrm 3 ext r, UInt8.ofNat n]

/-- `emit-imul-reg-reg d s` -/
def eImul (d s : Nat) : List UInt8 := [rexW d s, 0x0F, 0xAF, modrm 3 d s]

/-- `emit-jcc` / `emit-jmp` to a label (offset left 0) -/
def eJcc (cc : Nat) : List UInt8 := [0x0F, UInt8.ofNat (0x80 + cc), 0, 0, 0, 0]
def eJmp : List UInt8 := [0xE9, 0, 0, 0, 0]

/-! ## The translator's helpers (`mvm/translate-x64.lisp`) -/

/-- `emit-load-vreg v p` -/
def loadV (v p : Nat) : List UInt8 :=
  match phys v with
  | some q => if q = p then [] else eMovRR p q
  | none => eLoad p (spillDisp v)

/-- `emit-store-vreg v p` -/
def storeV (v p : Nat) : List UInt8 :=
  match phys v with
  | some q => if q = p then [] else eMovRR q p
  | none => eStore (spillDisp v) p

/-- `dest-phys-or-scratch` -/
def dest (v : Nat) : Nat := (phys v).getD 0

/-- `maybe-store-scratch` -/
def storeScratch (v : Nat) : List UInt8 := if spilled v then storeV v 0 else []

/-- `emit-vreg-to-vreg d s` -/
def movV (d s : Nat) : List UInt8 :=
  match phys d, phys s with
  | some pd, some ps => if pd = ps then [] else eMovRR pd ps
  | none, some ps => storeV d ps
  | some pd, none => loadV s pd
  | none, none => loadV s 0 ++ storeV d 0

/-- `emit-alu-rrr` with the reg-reg opcode `opc`: when Vb lives in Vd's working register and Va
does not, Vb is saved in R13 first (getting Va there would destroy it). -/
def aluRRR (opc : UInt8) (d a b : Nat) : List UInt8 :=
  let dd := dest d
  let s1 := match phys a with
    | some q => if q = dd then [] else eMovRR dd q
    | none => loadV a dd
  let s2 := match phys b with
    | some q => eAlu opc dd q
    | none =>
      let tmp := if dd = 0 then 13 else 0
      ePush tmp ++ loadV b tmp ++ eAlu opc dd tmp ++ ePop tmp
  (if phys b = some dd ∧ phys a ≠ some dd then
    ePush 13 ++ eMovRR 13 dd ++ s1 ++ eAlu opc dd 13 ++ ePop 13
  else s1 ++ s2) ++ storeScratch d

/-- A register-register compare, one spilled operand loaded into the temporary `t` (pushed and
popped around it) -/
def cmpRRt (t : Nat) (opc : UInt8) (a b : Nat) : List UInt8 :=
  match phys a, phys b with
  | some pa, some pb => eAlu opc pa pb
  | some pa, none => ePush t ++ loadV b t ++ eAlu opc pa t ++ ePop t
  | none, some pb => ePush t ++ loadV a t ++ eAlu opc t pb ++ ePop t
  | none, none => ePush 0 ++ ePush 13 ++ loadV a 0 ++ loadV b 13 ++ eAlu opc 0 13 ++ ePop 13 ++ ePop 0

/-- `:cmp` / `:test` (both keep RAX; a spilled operand goes through R13) -/
def cmpRR (opc : UInt8) (a b : Nat) : List UInt8 := cmpRRt 13 opc a b

/-- `%imm32-signed` -/
def imm32s (u : UInt32) : Int := sxI32 u

/-- `:cmp-imm` / `:test-imm` -/
def cmpImmT (test : Bool) (a : Nat) (u : UInt32) : List UInt8 :=
  let r := (phys a).getD 0
  let body := if test then eTestImm r (imm32s u) else eAluImm 7 0x3D r (imm32s u)
  match phys a with
  | some _ => body
  | none => ePush 0 ++ loadV a 0 ++ body ++ ePop 0

/-- `:bnull` / `:bnnull`: compare with R15 (VN), then the branch -/
def nullT (cc : Nat) (s : Nat) : List UInt8 :=
  (match phys s with
   | some ps => eAlu 0x39 ps 15
   | none => ePush 0 ++ loadV s 0 ++ eAlu 0x39 0 15 ++ ePop 0) ++ eJcc cc

/-- `:inc` / `:dec` -/
def incDec (ext : Nat) (rax : UInt8) (d : Nat) : List UInt8 :=
  match phys d with
  | some p => eAluImm ext rax p 2
  | none => loadV d 0 ++ eAluImm ext rax 0 2 ++ storeV d 0

/-- `:mul`: Va into the destination register, untag it, `imul` by Vb (tagged); Vb in R13 first
when it lives in the destination register -/
def mulT (d a b : Nat) : List UInt8 :=
  let dd := dest d
  (if phys b = some dd then
    ePush 13 ++ eMovRR 13 dd ++ loadV a dd ++ eShImm 7 dd 1 ++ eImul dd 13 ++ ePop 13
  else
    loadV a dd ++ eShImm 7 dd 1 ++
    (match phys b with
     | some q => eImul dd q
     | none =>
       let tmp := if dd = 0 then 13 else 0
       ePush tmp ++ loadV b tmp ++ eImul dd tmp ++ ePop tmp)) ++
  storeScratch d

/-- `:div` / `:mod`: both operands through the stack into RAX and RCX, untag, `cqo; idiv rcx`,
retag the quotient (RAX) or remainder (RDX) and store it.  RAX, RCX and RDX are clobbered. -/
def divT (rem : Bool) (d a b : Nat) : List UInt8 :=
  let r := if rem then 2 else 0
  (if phys b = some 0 ∧ phys a ≠ some 0 then ePush 0 ++ loadV a 0 ++ ePop 1
   else loadV a 0 ++ ePush 0 ++ loadV b 0 ++ ePush 0 ++ ePop 1 ++ ePop 0) ++
  eShImm 7 1 1 ++ eShImm 7 0 1 ++ [0x48, 0x99] ++ [0x48, 0xF7, 0xF9] ++ eShImm 4 r 1 ++ storeV d r

/-- What `translate-single-instruction` emits for a slice opcode. -/
def emit : Op → List UInt8
  | .mov d s => movV d s
  | .li d imm => eMovImm (dest d) imm ++ storeScratch d
  | .add d a b => aluRRR 0x01 d a b
  | .sub d a b => aluRRR 0x29 d a b
  | .adds d a b => aluRRR 0x01 d a b
  | .subs d a b => aluRRR 0x29 d a b
  | .band d a b => aluRRR 0x21 d a b
  | .bor d a b => aluRRR 0x09 d a b
  | .bxor d a b => aluRRR 0x31 d a b
  | .mul d a b => mulT d a b
  | .div d a b => divT false d a b
  | .mod d a b => divT true d a b
  | .neg d s => loadV s (dest d) ++ eNeg (dest d) ++ storeScratch d
  | .inc d => incDec 0 0x05 d
  | .dec d => incDec 5 0x2D d
  | .shl d s n =>
    loadV s (dest d) ++ (if 64 ≤ n then eMovImm (dest d) 0 else eShImm 4 (dest d) n) ++ storeScratch d
  | .shr d s n =>
    loadV s (dest d) ++ (if 64 ≤ n then eMovImm (dest d) 0 else eShImm 5 (dest d) n) ++ storeScratch d
  | .sar d s n => loadV s (dest d) ++ eShImm 7 (dest d) (min n 63) ++ storeScratch d
  | .cmp a b => cmpRR 0x39 a b
  | .test a b => cmpRR 0x85 a b
  | .cmpImm a u => cmpImmT false a u
  | .testImm a u => cmpImmT true a u
  | .br => eJmp
  | .beq => eJcc 4
  | .bne => eJcc 5
  | .blt => eJcc 12
  | .bge => eJcc 13
  | .ble => eJcc 14
  | .bgt => eJcc 15
  | .bvs => eJcc 0
  | .bnull s => nullT 4 s
  | .bnnull s => nullT 5 s

end Mvmproof
