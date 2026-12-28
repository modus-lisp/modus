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

/-- `emit-li-short`: the shortest `mov r, imm` that keeps the flags -/
def eLi (r : Nat) (imm : UInt64) : List UInt8 :=
  if imm.toNat < 2 ^ 32 then (if r < 8 then [] else [0x41]) ++ [UInt8.ofNat (0xB8 + r % 8)] ++ le32 imm.toNat
  else if 0xFFFFFFFF80000000 ≤ imm.toNat then [rexW 0 r, 0xC7, modrm 3 0 r] ++ le32 imm.toNat
  else eMovImm r imm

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

/-- A branch whose offset field holds `off` (the label fixup's value). -/
def eJccTo (cc : Nat) (off : Int) : List UInt8 := [0x0F, UInt8.ofNat (0x80 + cc)] ++ le32 off
def eJmpTo (off : Int) : List UInt8 := [0xE9] ++ le32 off

/-- The ModRM (and SIB, displacement) bytes of `[base + off]` with register field `r`, as
`emit-mov-reg-mem` chooses them: no displacement for 0 (but RBP/R13, which need a disp8), disp8,
or disp32; a SIB byte for RSP/R12. -/
def memEnc (r base : Nat) (off : Int) : List UInt8 :=
  let sib : List UInt8 := if base % 8 = 4 then [0x24] else []
  if off = 0 then
    if base % 8 = 5 then [modrm 1 r base, 0] else [modrm 0 r base] ++ sib
  else if -128 ≤ off ∧ off ≤ 127 then [modrm 1 r base] ++ sib ++ [UInt8.ofNat (off % 256).toNat]
  else [modrm 2 r base] ++ sib ++ le32 off

/-- `emit-mov-reg-mem d base off` -/
def eLoadM (d base : Nat) (off : Int) : List UInt8 := [rexW d base, 0x8B] ++ memEnc d base off
/-- `emit-movzx-byte` / `emit-movzx-word d base` -/
def eMovzx (opc : UInt8) (d base : Nat) : List UInt8 := [rexW d base, 0x0F, opc] ++ memEnc d base 0
/-- `emit-mov-reg32-mem d base`: a REX prefix only for R8-R15 -/
def eLoad32 (d base : Nat) : List UInt8 :=
  (if d < 8 ∧ base < 8 then [] else [UInt8.ofNat (0x40 + 4 * (d / 8) + base / 8)]) ++ [0x8B] ++
    memEnc d base 0

/-- `emit-mov-mem-reg base s off` -/
def eStoreM (base s : Nat) (off : Int) : List UInt8 := [rexW s base, 0x89] ++ memEnc s base off
/-- `emit-mov-mem-byte` (always a REX prefix), `-word` (`66`), `-dword`: `[base]` := the low bytes of `s` -/
def eStoreN (w base s : Nat) : List UInt8 :=
  let rex : List UInt8 := [UInt8.ofNat (0x40 + 4 * (s / 8) + base / 8)]
  let orex : List UInt8 := if s < 8 ∧ base < 8 then [] else rex
  match w with
  | 0 => rex ++ [0x88] ++ memEnc s base 0
  | 1 => [0x66] ++ orex ++ [0x89] ++ memEnc s base 0
  | 2 => orex ++ [0x89] ++ memEnc s base 0
  | _ => eStoreM base s 0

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

/-- `:shlv` / `:sarv` (`/ext` 4, 7): Vs into R13 and the count into RCX, both saved; untag the count, shift by CL -/
def shvT (ext : Nat) (d s c : Nat) : List UInt8 :=
  ePush 13 ++ ePush 1 ++ loadV s 13 ++ loadV c 1 ++ eShImm 7 1 1 ++ [rexW 0 13, 0xD3, modrm 3 ext 13] ++ ePop 1 ++ storeV d 13 ++ ePop 13

/-! ## Slice 2: heap reads and type tests -/

/-- The temporary a spilled source goes through: RAX, or R13 when the destination is RAX. -/
def tmpFor (dd : Nat) : Nat := if dd = 0 then 13 else 0

/-- `:car` / `:cdr` / `:obj-ref`: the word at `[Vs + off]` -/
def readAt (d s : Nat) (off : Int) : List UInt8 :=
  let dd := dest d
  (match phys s with
   | some ps => eLoadM dd ps off
   | none => ePush (tmpFor dd) ++ loadV s (tmpFor dd) ++ eLoadM dd (tmpFor dd) off ++ ePop (tmpFor dd)) ++
  storeScratch d

/-- `:aref`: the index times 4 in RAX, plus the object, then `[rax + 7]`.  When the object is
in RAX (VR), R13 carries the address instead (the index would overwrite the object). -/
def arefT (d o i : Nat) : List UInt8 :=
  (if phys o = some 0 then
    ePush 13 ++ loadV i 13 ++ eShImm 4 13 2 ++ eAlu 0x01 13 0 ++ eLoadM (dest d) 13 7 ++ ePop 13
   else
    (match phys i with
     | some q => eMovRR 0 q
     | none => loadV i 0) ++
    eShImm 4 0 2 ++
    (match phys o with
     | some po => eAlu 0x01 0 po
     | none => ePush 13 ++ loadV o 13 ++ eAlu 0x01 0 13 ++ ePop 13) ++
    eLoadM (dest d) 0 7) ++ storeScratch d

/-- `:u8-ref`/`:u8-set`'s address less 7 into RAX: the index halved, plus the object.  When the
object is in RAX (VR), R13 carries the halved index (`emit-x64-index-vr-array`). -/
def u8AddrT (o i : Nat) : List UInt8 :=
  if phys o = some 0 then
    ePush 13 ++ loadV i 13 ++ eShImm 7 13 1 ++ eAlu 0x01 0 13 ++ ePop 13
  else
    (match phys i with
     | some q => eMovRR 0 q
     | none => loadV i 0) ++
    eShImm 7 0 1 ++
    (match phys o with
     | some po => eAlu 0x01 0 po
     | none => ePush 13 ++ loadV o 13 ++ eAlu 0x01 0 13 ++ ePop 13)

/-- `:u8-ref`: `movzx Vd, byte [rax + 7]`, `add Vd, Vd` (the tag) -/
def u8refT (d o i : Nat) : List UInt8 :=
  u8AddrT o i ++ [rexW (dest d) 0, 0x0F, 0xB6, modrm 1 (dest d) 0, 0x07] ++ eAlu 0x01 (dest d) (dest d) ++ storeScratch d

/-- `:u8-set`: the value halved in R13 (saved), `mov [rax + 7], r13b`.  A value in RAX (VR) is taken
into R13 before the address is built. -/
def u8setT (o i v : Nat) : List UInt8 :=
  (if phys v = some 0 then ePush 13 ++ eMovRR 13 0 ++ eShImm 7 13 1 else []) ++
  u8AddrT o i ++
  (if phys v = some 0 then [] else
    ePush 13 ++ (match phys v with
     | some pv => eMovRR 13 pv
     | none => loadV v 13) ++ eShImm 7 13 1) ++
  [0x44, 0x88, 0x68, 0x07] ++ ePop 13

/-- `:load`: a spilled address through RAX (not saved) -/
def loadT (d a w : Nat) : List UInt8 :=
  let dd := dest d
  let pa := (phys a).getD 0
  (match phys a with
   | some _ => []
   | none => loadV a 0) ++
  (match w with
   | 0 => eMovzx 0xB6 dd pa
   | 1 => eMovzx 0xB7 dd pa
   | 2 => eLoad32 dd pa
   | _ => eLoadM dd pa 0) ++
  storeScratch d

/-- `:consp` (`atom` false) / `:atom`: NIL first, then the tag -/
def conspT (atom : Bool) (d s : Nat) : List UInt8 :=
  let dd := dest d
  let andc := eAluImm 4 0x25 dd 15 ++ eAluImm 7 0x3D dd 1
  let nilc := eMovRR dd 15 ++ eJmpTo ((eLi dd tWord).length : Nat)
  loadV s dd ++ eAlu 0x39 dd 15 ++
  (if atom then
    eJccTo 4 (andc.length + 6 + nilc.length) ++ andc ++ eJccTo 5 nilc.length
   else
    eJccTo 4 (andc.length + 6) ++ andc ++ eJccTo 4 nilc.length) ++
  nilc ++ eLi dd tWord ++ storeScratch d

/-- `emit-lea d base off` -/
def eLea (d base : Nat) (off : Int) : List UInt8 := [rexW d base, 0x8D] ++ memEnc d base off

/-- What the code before a header read has settled about the word, which the translator then does not ask again:
nothing; its tag is 9; it is an object pointer. -/
inductive Known where
  | none | tagged | object
  deriving DecidableEq, Repr

def Known.holds (w nil : UInt64) : Known → Prop
  | .none => True
  | .tagged => (w &&& 0xF == 9) = true
  | .object => isObj w nil = true

/-- The field of the header at `[base + off]` as a fixnum: the element count (`len`) or the subtag byte. -/
def hdrPart (len : Bool) (dd base : Nat) (off : Int) : List UInt8 :=
  (if len then eLoadM dd base off ++ eShImm 5 dd 8
   else if -128 ≤ off ∧ off ≤ 127 then [rexW dd base, 0x0F, 0xB6, modrm 1 dd base, UInt8.ofNat (off % 256).toNat]
   else eLoadM dd base off ++ eAluImm 4 0x25 dd 255) ++ eShImm 4 dd 1

/-- `dd` := the word in `src` less `0x1008`, compared with NIL (R15): is the word T? -/
def hdrTchk (dd src : Nat) (off : Int) : List UInt8 :=
  (if src = dd then eAluImm 5 0x2D dd off else eLea dd src (-0x1008)) ++ eAlu 0x39 dd 15

/-- Not T, by the flags: the field, else 0. -/
def hdrRest (len : Bool) (dd src : Nat) : List UInt8 :=
  let rd := hdrPart len dd src (if src = dd then 0xFFF else -9)
  eJccTo 4 ((rd.length + 5 : Nat) : Int) ++ rd ++ eJmpTo ((eLi dd 0).length : Nat) ++ eLi dd 0

/-- The header read, the word in `src`, which may be `dd`. -/
def hdrBody (k : Known) (len : Bool) (dd src : Nat) : List UInt8 :=
  match k with
  | .object => hdrPart len dd src (-9)
  | .tagged =>
    if src = dd then hdrTchk dd src 0x1008 ++ hdrRest len dd src
    else eLea dd src (-0x1008) ++ eAlu 0x29 dd 15 ++ eJccTo 4 ((hdrPart len dd src (-9)).length : Nat) ++ hdrPart len dd src (-9)
  | .none =>
    let tchk := hdrTchk dd src 0xFFF
    let rd := hdrPart len dd src (if src = dd then 0xFFF else -9)
    eLea dd src (-9) ++ eTestImm dd 15 ++ (eJccTo 5 ((tchk.length + 6 + rd.length + 5 : Nat) : Int) ++ tchk ++ hdrRest len dd src)

/-- `:obj-subtag` (`len` false) / `:array-len`: the header's low byte / the rest, as a fixnum, or 0 when the word is
not an object pointer (tag 9, not T).  A spilled source is loaded into the destination's register. -/
def hdrT (k : Known) (len : Bool) (d s : Nat) : List UInt8 :=
  let dd := dest d
  (match phys s with
   | some ps => hdrBody k len dd ps
   | none => loadV s dd ++ hdrBody k len dd dd) ++
  storeScratch d

/-- `li-const`: the ten-byte move, whose constant the loader may patch. -/
def liLongT (d : Nat) (w : UInt64) : List UInt8 := eMovImm (dest d) w ++ storeScratch d

/-- `:setcar` / `:setcdr` / `:obj-set`: `Vs` to `[Vd + off]`.  A spilled operand goes through
RAX, or through R13 when the other operand is in RAX (VR). -/
def setAt (d s : Nat) (off : Int) : List UInt8 :=
  match phys d, phys s with
  | some pd, some ps => eStoreM pd ps off
  | some pd, none => ePush (tmpFor pd) ++ loadV s (tmpFor pd) ++ eStoreM pd (tmpFor pd) off ++ ePop (tmpFor pd)
  | none, some ps => ePush (tmpFor ps) ++ loadV d (tmpFor ps) ++ eStoreM (tmpFor ps) ps off ++ ePop (tmpFor ps)
  | none, none => ePush 0 ++ ePush 13 ++ loadV d 0 ++ loadV s 13 ++ eStoreM 0 13 off ++ ePop 13 ++ ePop 0

/-- `:aset`: the address in RAX (not saved), as `:aref`.  When the object or the value is in
RAX (VR), R13 carries the address and a spilled operand goes through a saved RAX. -/
def asetT (o i v : Nat) : List UInt8 :=
  if phys o = some 0 ∨ phys v = some 0 then
    ePush 13 ++ loadV i 13 ++ eShImm 4 13 2 ++
    (match phys o with
     | some po => eAlu 0x01 13 po
     | none => ePush 0 ++ loadV o 0 ++ eAlu 0x01 13 0 ++ ePop 0) ++
    (match phys v with
     | some ps => eStoreM 13 ps 7
     | none => ePush 0 ++ loadV v 0 ++ eStoreM 13 0 7 ++ ePop 0) ++
    ePop 13
  else
  (match phys i with
   | some q => eMovRR 0 q
   | none => loadV i 0) ++
  eShImm 4 0 2 ++
  (match phys o with
   | some po => eAlu 0x01 0 po
   | none => ePush 13 ++ loadV o 13 ++ eAlu 0x01 0 13 ++ ePop 13) ++
  (match phys v with
   | some ps => eStoreM 0 ps 7
   | none => ePush 13 ++ loadV v 13 ++ eStoreM 0 13 7 ++ ePop 13)

/-- `:store`: a spilled address through RAX (R13 when the value is VR), a spilled value through R13 -/
def storeT (a v w : Nat) : List UInt8 :=
  let atmp : Nat := if phys v = some 0 then 13 else 0
  let pa := (phys a).getD atmp
  let ps := (phys v).getD 13
  (if phys a = none then ePush atmp ++ loadV a atmp else []) ++
  (if phys v = none then ePush 13 ++ loadV v 13 else []) ++
  eStoreN w pa ps ++
  (if phys v = none then ePop 13 else []) ++
  (if phys a = none then ePop atmp else [])

/-- RAX to Vd. -/
def fromRax (d : Nat) : List UInt8 := (if dest d = 0 then [] else eMovRR (dest d) 0) ++ storeScratch d

/-! ## Slice 4: allocation (no start / cons-kind bitmap) -/

/-- `Vd` := R12 + `tag`, R12 += `size` (`lea`, `add`) -/
def allocTail (d : Nat) (tag size : Int) : List UInt8 :=
  eLea (dest d) 12 tag ++ eAluImm 0 0x05 12 size ++ storeScratch d

/-- A vreg to `[r12 + off]`, a spilled one through RAX (not saved). -/
def stAlloc (v : Nat) (off : Int) : List UInt8 :=
  match phys v with
  | some p => eStoreM 12 p off
  | none => loadV v 0 ++ eStoreM 12 0 off

/-- `:cons`: the car, then the cdr; the cdr first when it is in RAX (VR) and the car is
spilled (loading the car would overwrite it). -/
def consT (d a b : Nat) : List UInt8 :=
  (if phys a = none ∧ phys b = some 0 then stAlloc b 8 ++ stAlloc a 0 else stAlloc a 0 ++ stAlloc b 8) ++
  allocTail d 1 16

/-- `k` stores of RAX from `[r12 + 8]` up -/
def zerosT : Nat → List UInt8
  | 0 => []
  | k + 1 => zerosT k ++ eStoreM 12 0 (8 * (k + 1 : Nat))

/-- `:alloc-obj`: the header, RAX := 0, the zeros -/
def allocObjT (d n st : Nat) : List UInt8 :=
  eMovImm 0 (objHeader n st) ++ eStoreM 12 0 0 ++ [0x31, 0xC0] ++ zerosT (objWords n) ++
  allocTail d 9 (8 * objWords n + 8 : Nat)

/-- `:sap-new`: the header and the word, the word first when it is in RAX (VR); then the two words of padding. -/
def sapHeadT (a : Nat) : List UInt8 :=
  let hdr := eMovImm 0 sapHeader ++ eStoreM 12 0 0
  if phys a = some 0 then stAlloc a 8 ++ hdr else hdr ++ stAlloc a 8
def sapBodyT (a : Nat) : List UInt8 := sapHeadT a ++ (eMovImm 0 0 ++ eStoreM 12 0 16 ++ eStoreM 12 0 24)

def sapNewT (d a : Nat) : List UInt8 := sapBodyT a ++ allocTail d 9 32

/-- A vreg to RAX, always with a `mov` (`mov rax, rax` for VR) -/
def movRax (v : Nat) : List UInt8 :=
  match phys v with
  | some p => eMovRR 0 p
  | none => eLoad 0 (spillDisp v)

/-- The object's size from the count in RAX: `esize * n + 16`, rounded up to 16 -/
def vecSizeT : Vec → List UInt8
  | .array | .string => eAluImm 0 0x05 0 2 ++ eShImm 4 0 3 ++ eAluImm 0 0x05 0 15 ++ eAluImm 4 0x25 0 (-16)
  | .u8 => eAluImm 0 0x05 0 16 ++ eAluImm 0 0x05 0 15 ++ eAluImm 4 0x25 0 (-16)
  | .f32 => eShImm 4 0 2 ++ eAluImm 0 0x05 0 16 ++ eAluImm 0 0x05 0 15 ++ eAluImm 4 0x25 0 (-16)

/-- The header, and R12 moved past the object; RAX := its base -/
def vecHeadT (k : Vec) (n : Nat) : List UInt8 :=
  ePush 12 ++ movRax n ++ (if k.tagged then eShImm 7 0 1 else []) ++ ePush 0 ++
  eShImm 4 0 8 ++ eAluImm 1 0x0D 0 k.subtag ++ eStoreM 12 0 0 ++ ePop 0 ++
  vecSizeT k ++ eAlu 0x01 12 0 ++ ePop 0

/-- `emit-zero-word-range rcx r12 rdx` -/
def zeroLoopT : List UInt8 :=
  eAlu 0x39 1 12 ++ eJccTo 3 12 ++ eStoreM 1 2 0 ++ eAluImm 0 0x05 1 8 ++ eJmpTo (-21)

/-- Zeros from RAX + 8 to R12 -/
def vecZeroT : List UInt8 :=
  ePush 1 ++ ePush 2 ++ eLea 1 0 8 ++ eAlu 0x31 2 2 ++ zeroLoopT ++ ePop 2 ++ ePop 1

/-- `:alloc-array`, `:alloc-string`, `:alloc-u8`, `:alloc-f32` -/
def allocVecT (k : Vec) (d n : Nat) : List UInt8 :=
  vecHeadT k n ++ (if k = .string then [] else vecZeroT) ++ eLea (dest d) 0 9 ++ storeScratch d

/-! ### GC checks

`g`, `e` are the 5-byte calls to the collector and to the heap-exhausted routine. -/

/-- `emit-call` to a label `off` bytes after the call -/
def eCallTo (off : Int) : List UInt8 := [0xE8] ++ le32 off

/-- `cmp r, r14`, `jl` over the call -/
def checkT (pre : List UInt8) (r : Nat) (skip : Nat) (g : List UInt8) : List UInt8 :=
  pre ++ eAlu 0x39 r 14 ++ eJccTo 12 skip ++ g

/-- One check, or two with the second call to the exhausted routine. -/
def checksT (pre : List UInt8) (g : List UInt8) : Option (List UInt8) → List UInt8
  | none => checkT pre 0 5 g
  | some e => checkT pre 0 (5 + (pre.length + 9) + 5) g ++ checkT pre 0 5 e

/-- RAX := where R12 will be after the allocation, from the count in `r`; a count in VR is on
the stack. -/
def checkEndT (r kind : Nat) : List UInt8 :=
  (if phys r = some 0 then eLoadM 0 4 0 else movRax r) ++
  (if kind = 0 then eShImm 4 0 3 else eShImm 7 0 1) ++ eAluImm 0 0x05 0 32 ++ eAlu 0x01 0 12

def gcCheckT (g : List UInt8) : List UInt8 := checkT [] 12 5 g
def gcCheckNT (n : Nat) (g : List UInt8) (e : Option (List UInt8)) : List UInt8 := checksT (eLea 0 12 n) g e
def gcCheckRT (r kind : Nat) (g : List UInt8) (e : Option (List UInt8)) : List UInt8 :=
  (if phys r = some 0 then ePush 0 else []) ++ checksT (checkEndT r kind) g e ++
  (if phys r = some 0 then ePop 0 else [])

/-- What `translate-single-instruction` emits for a slice opcode. -/
def emit : Op → List UInt8
  | .mov d s => movV d s
  | .li d imm => eLi (dest d) imm ++ storeScratch d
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
  | .shlv d s c => shvT 4 d s c
  | .sarv d s c => shvT 7 d s c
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
  | .car d s => readAt d s (-1)
  | .cdr d s => readAt d s 7
  | .objRef d o idx => readAt d o (8 * idx + 7)
  | .aref d o i => arefT d o i
  | .u8ref d o i => u8refT d o i
  | .u8set o i v => u8setT o i v
  | .load d a w => loadT d a w
  | .objTag d s => loadV s (dest d) ++ eAluImm 4 0x25 (dest d) 15 ++ eShImm 4 (dest d) 1 ++ storeScratch d
  | .consp d s => conspT false d s
  | .atom d s => conspT true d s
  | .objSubtag d s => hdrT .none false d s
  | .arrayLen d s => hdrT .none true d s
  | .setcar d s => setAt d s (-1)
  | .setcdr d s => setAt d s 7
  | .objSet o idx s => setAt o s (8 * idx + 7)
  | .aset o i s => asetT o i s
  | .store a s w => storeT a s w
  | .cons d a b => consT d a b
  | .allocCons d =>
    eMovRR (dest d) 12 ++ eAluImm 1 0x0D (dest d) 1 ++ eAluImm 0 0x05 12 16 ++ storeScratch d
  | .allocObj d n st => allocObjT d n st
  | .sapNew d a => sapNewT d a
  | .allocVec k d n => allocVecT k d n
  -- the two routines' labels 0x100 and 0x200 bytes after the template (`gen/templates.lisp`)
  | .gcCheck => gcCheckT (eCallTo 0x100)
  | .gcCheckN n ex =>
    let p := (eLea 0 12 n).length + 9
    if ex then gcCheckNT n (eCallTo (p + 5 + 0x100)) (some (eCallTo 0x200)) else gcCheckNT n (eCallTo 0x100) none
  | .gcCheckR r kind ex =>
    let p := (checkEndT r kind).length + 9
    let q := if phys r = some 0 then 1 else 0   -- the `pop` after the skip label
    if ex then gcCheckRT r kind (eCallTo (p + 5 + q + 0x100)) (some (eCallTo (q + 0x200)))
    else gcCheckRT r kind (eCallTo (q + 0x100)) none

end Mvmproof
