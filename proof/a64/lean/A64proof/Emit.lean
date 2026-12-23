import A64proof.A64

/-!
# The template emitter, in Lean

A copy of `translate-mvm-insn`'s arms for the slice-1 opcodes (`mvm/translate-aarch64.lisp`),
with the hosted CLI's settings and a cold slot cache.  `tmpltest` checks that `emit` produces
the translator's words for every line of `gen/templates.txt`.

Encoders write their fields as sums of disjoint multiples (the Lisp `logior` of shifted
fields, for fields in range), so that `decode (enc ...)` can be computed by `omega`.
-/

namespace A64proof
open Mvmproof

/-! ## The register map (`*a64-vreg-to-phys*`) -/

def phys : Nat → Option Nat
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3
  | 4 => some 19 | 5 => some 20 | 6 => some 21 | 7 => some 22 | 8 => some 23
  | 9 => some 6 | 10 => some 7 | 11 => some 4 | 12 => some 5 | 13 => some 8
  | 16 => some 0 | 17 => some 24 | 18 => some 25 | 19 => some 26
  | _ => none

/-- `*a64-locals-bytes*` at its default, `+a64-locals-frame-size+`. -/
def localsBytes : Nat := 1024

/-- `a64-spill-slot-offset`: V14 at x29+976, V15 at x29+968. -/
def slotOff (v : Nat) : Nat := localsBytes - 8 - 8 * (v - 9)

/-! ## Encoders (`a64-add-reg` ...) -/

def enc (w : Nat) : UInt32 := UInt32.ofNat w

def eAddReg (d n m : Nat) : UInt32 := enc (0x8B000000 + m * 65536 + n * 32 + d)
def eAddsReg (d n m : Nat) : UInt32 := enc (0xAB000000 + m * 65536 + n * 32 + d)
def eSubReg (d n m : Nat) : UInt32 := enc (0xCB000000 + m * 65536 + n * 32 + d)
def eSubsReg (d n m : Nat) : UInt32 := enc (0xEB000000 + m * 65536 + n * 32 + d)
def eAndReg (d n m : Nat) : UInt32 := enc (0x8A000000 + m * 65536 + n * 32 + d)
def eOrrReg (d n m : Nat) : UInt32 := enc (0xAA000000 + m * 65536 + n * 32 + d)
def eEorReg (d n m : Nat) : UInt32 := enc (0xCA000000 + m * 65536 + n * 32 + d)
def eAndsReg (d n m : Nat) : UInt32 := enc (0xEA000000 + m * 65536 + n * 32 + d)
def eAddImm (d n i : Nat) : UInt32 := enc (0x91000000 + i * 1024 + n * 32 + d)
def eAddsImm (d n i : Nat) : UInt32 := enc (0xB1000000 + i * 1024 + n * 32 + d)
def eSubImm (d n i : Nat) : UInt32 := enc (0xD1000000 + i * 1024 + n * 32 + d)
def eSubsImm (d n i : Nat) : UInt32 := enc (0xF1000000 + i * 1024 + n * 32 + d)
def eUbfm (d n immr imms : Nat) : UInt32 := enc (0xD3400000 + immr * 65536 + imms * 1024 + n * 32 + d)
def eSbfm (d n immr imms : Nat) : UInt32 := enc (0x93400000 + immr * 65536 + imms * 1024 + n * 32 + d)
def eMovn (d imm hw : Nat) : UInt32 := enc (0x92800000 + hw * 2097152 + imm * 32 + d)
def eMovz (d imm hw : Nat) : UInt32 := enc (0xD2800000 + hw * 2097152 + imm * 32 + d)
def eMovk (d imm hw : Nat) : UInt32 := enc (0xF2800000 + hw * 2097152 + imm * 32 + d)
def eLdr (t n off : Nat) : UInt32 := enc (0xF9400000 + off / 8 * 1024 + n * 32 + t)
def eStr (t n off : Nat) : UInt32 := enc (0xF9000000 + off / 8 * 1024 + n * 32 + t)
/-- `TST Xn, #mask` as ANDS XZR with N = 1. -/
def eTstImm (n immr imms : Nat) : UInt32 :=
  enc (0xF2000000 + 4194304 + immr * 65536 + imms * 1024 + n * 32 + 31)
/-- B / B.cond with an unresolved (zero) offset. -/
def eB : UInt32 := enc 0x14000000
def eBcond (c : Nat) : UInt32 := enc (0x54000000 + c)
/-- B / B.cond over `k` words from here: the jumps inside a template. -/
def eBTo (k : Nat) : UInt32 := enc (0x14000000 + k)
def eBcondTo (c k : Nat) : UInt32 := enc (0x54000000 + k * 32 + c)
/-- UBFIZ Xd, Xn, #1, #w: the low `w` bits, as a fixnum. -/
def eTagBits (d n w : Nat) : UInt32 := eUbfm d n 63 (w - 1)
def eAddLsl (d n m k : Nat) : UInt32 := enc (0x8B000000 + m * 65536 + k * 1024 + n * 32 + d)
def eCsel (d n m c : Nat) : UInt32 := enc (0x9A800000 + m * 65536 + c * 4096 + n * 32 + d)
/-- LDUR of `2 ^ sz` bytes; `off9` is the offset's 9-bit field. -/
def eLdur (sz t n off9 : Nat) : UInt32 :=
  enc (0x38400000 + sz * 1073741824 + off9 * 4096 + n * 32 + t)
/-- STUR of `2 ^ sz` bytes. -/
def eStur (sz t n off9 : Nat) : UInt32 :=
  enc (0x38000000 + sz * 1073741824 + off9 * 4096 + n * 32 + t)

def eMovReg (d m : Nat) : UInt32 := eOrrReg d 31 m
def eLsl (d n k : Nat) : UInt32 :=
  eUbfm d n ((64 - (k : Int)) % 64).toNat ((63 - (k : Int)) % 64).toNat
def eLsr (d n k : Nat) : UInt32 := eUbfm d n (k % 64) 63
def eAsr (d n k : Nat) : UInt32 := eSbfm d n (k % 64) 63

/-! ## `a64-load-imm64` (its general path, which the fast path matches word for word) -/

def chunks (v : Nat) : List (Nat × Nat) :=
  [(0, v % 65536), (1, v / 65536 % 65536), (2, v / 2 ^ 32 % 65536), (3, v / 2 ^ 48 % 65536)]

def loadImm (rd v : Nat) : List UInt32 :=
  let nz := (chunks v).filter (·.2 ≠ 0)
  let inz := (chunks (2 ^ 64 - 1 - v)).filter (·.2 ≠ 0)
  if v = 0 then [eMovz rd 0 0]
  else match nz, inz with
    | [c], _ => [eMovz rd c.2 c.1]
    | _, [c] => [eMovn rd c.2 c.1]
    | c :: cs, _ => eMovz rd c.2 c.1 :: cs.map fun c => eMovk rd c.2 c.1
    | [], _ => []

/-! ## Operand helpers (`ensure-src`, `store-dst`) -/

/-- The words that put `v` in a register, and the register: its own, or `scratch` loaded from
the spill slot. -/
def ensureSrc (v scratch : Nat) : List UInt32 × Nat :=
  match phys v with
  | some p => ([], p)
  | none => ([eLdr scratch 29 (slotOff v)], scratch)

def storeDst (p v : Nat) : List UInt32 :=
  match phys v with
  | some q => if q = p then [] else [eMovReg q p]
  | none => [eStr p 29 (slotOff v)]

/-- Vd's register, or x16. -/
def dreg (v : Nat) : Nat := (phys v).getD 16

/-- The spill store, for a spilled destination. -/
def storeIfSpilled (v : Nat) : List UInt32 := if (phys v).isNone then storeDst 16 v else []

/-- A three-operand ALU arm: Va into x16 if spilled, Vb into x17, `op pd, pa, pb`, store. -/
def rrr (e : Nat → Nat → Nat → UInt32) (d a b : Nat) : List UInt32 :=
  let (ca, pa) := ensureSrc a 16
  let (cb, pb) := ensureSrc b 17
  ca ++ cb ++ [e (dreg d) pa pb] ++ storeIfSpilled d

/-- A two-operand arm: Vs into x16 if spilled, `op pd, ps`, store. -/
def rr (e : Nat → Nat → UInt32) (d r : Nat) : List UInt32 :=
  let (c, p) := ensureSrc r 16
  c ++ [e (dreg d) p] ++ storeIfSpilled d

/-- `%imm32-signed` -/
def imm32s (u : UInt32) : Int := if u.toNat < 2 ^ 31 then u.toNat else (u.toNat : Int) - 2 ^ 32

/-- `a64-tst-mask-fields` for the positive immediates of `:test-imm`. -/
def tstMask (i : Nat) : Option (Nat × Nat) :=
  if 0 < i ∧ i &&& (i - 1) = 0 then
    let k := Nat.log2 i
    if k < 63 then some ((64 - k) % 64, 0) else none
  else if 0 < i ∧ i &&& (i + 1) = 0 then
    let m := Nat.log2 i + 1
    if m < 64 then some (0, m - 1) else none
  else none

/-- Vd's register, or `sc`. -/
def dregS (sc v : Nat) : Nat := (phys v).getD sc

/-- Vs into x16 if spilled, then `body pd ps`, then the store; a spilled Vd is computed in `sc`. -/
def rrB (sc : Nat) (body : Nat → Nat → List UInt32) (d r : Nat) : List UInt32 :=
  (ensureSrc r 16).1 ++ body (dregS sc d) (ensureSrc r 16).2 ++
    (if (phys d).isNone then storeDst sc d else [])

/-- `consp` (`c` = 0, EQ) and `atom` (`c` = 1, NE). -/
def typeBody (c pd p : Nat) : List UInt32 :=
  [eMovz 10 15 0, eAndReg 9 p 10, eSubsReg 31 p 26, eCsel 9 31 9 0, eSubsImm 31 9 1,
   eMovz 14 0x1009 0, eMovk 14 0xDEAD 1, eCsel pd 14 26 c]

/-- The tag guard of `obj-subtag` and `array-len`: `rd` when `p` is an object, else 0. -/
def objBody (rd : Nat → List UInt32) (pd p : Nat) : List UInt32 :=
  let r := rd pd
  [eTagBits 17 p 4, eSubsImm 31 17 18, eBcondTo 1 (r.length + 7), eMovz 17 0x1009 0, eMovk 17 0xDEAD 1,
   eSubsReg 31 p 17, eBcondTo 0 (r.length + 3), eLdur 3 17 p 503] ++ r ++ [eBTo 2, eMovz pd 0 0]

def objRefBody (idx pd p : Nat) : List UInt32 :=
  if 8 * idx + 7 ≤ 255 then [eLdur 3 pd p (8 * idx + 7)]
  else loadImm 17 (8 * idx + 7) ++ [eAddReg 17 p 17, eLdur 3 pd 17 0]

def objSetTail (idx ps po : Nat) : List UInt32 :=
  if 8 * idx + 7 ≤ 255 then [eStur 3 ps po (8 * idx + 7)]
  else loadImm 9 (8 * idx + 7) ++ [eAddReg 9 po 9, eStur 3 ps 9 0]

def emit : Op → List UInt32
  | .mov d r => let (c, p) := ensureSrc r 16; c ++ storeDst p d
  | .li d imm =>
    match phys d with
    | some p => loadImm p imm.toNat
    | none => loadImm 16 imm.toNat ++ storeDst 16 d
  | .add d a b => rrr eAddReg d a b
  | .sub d a b => rrr eSubReg d a b
  | .adds d a b => rrr eAddsReg d a b
  | .subs d a b => rrr eSubsReg d a b
  | .band d a b => rrr eAndReg d a b
  | .bor d a b => rrr eOrrReg d a b
  | .bxor d a b => rrr eEorReg d a b
  | .neg d r => rr (fun pd p => eSubReg pd 31 p) d r
  | .inc d => let (c, p) := ensureSrc d 16; c ++ [eAddImm p p 2] ++ storeIfSpilled d
  | .dec d => let (c, p) := ensureSrc d 16; c ++ [eSubImm p p 2] ++ storeIfSpilled d
  -- from 64 up: 0, and the sign everywhere (modus branch a64-shift-counts)
  | .shl d r n => rr (fun pd p => if 64 ≤ n then eMovz pd 0 0 else eLsl pd p n) d r
  | .shr d r n => rr (fun pd p => if 64 ≤ n then eMovz pd 0 0 else eLsr pd p n) d r
  | .sar d r n => rr (fun pd p => eAsr pd p (min n 63)) d r
  | .cmp a b =>
    let (ca, pa) := ensureSrc a 16
    let (cb, pb) := ensureSrc b 17
    ca ++ cb ++ [eSubsReg 31 pa pb]
  | .test a b =>
    let (ca, pa) := ensureSrc a 16
    let (cb, pb) := ensureSrc b 17
    ca ++ cb ++ [eAndsReg 31 pa pb]
  | .cmpImm a imm =>
    let (c, p) := ensureSrc a 16
    let i := imm32s imm
    if 0 ≤ i ∧ i ≤ 4095 then c ++ [eSubsImm 31 p i.toNat]
    else if -4095 ≤ i ∧ i ≤ -1 then c ++ [eAddsImm 31 p (-i).toNat]
    else c ++ loadImm 17 (i % 2 ^ 64).toNat ++ [eSubsReg 31 p 17]
  | .testImm a imm =>
    let (c, p) := ensureSrc a 16
    let i := imm32s imm
    match (if 0 < i then tstMask i.toNat else none) with
    | some (r, s) => c ++ [eTstImm p r s]
    | none => c ++ loadImm 17 (i % 2 ^ 64).toNat ++ [eAndsReg 31 p 17]
  | .br => [eB]
  | .beq => [eBcond 0]
  | .bne => [eBcond 1]
  | .blt => [eBcond 11]
  | .bge => [eBcond 10]
  | .ble => [eBcond 13]
  | .bgt => [eBcond 12]
  | .bvs => [eBcond 6]
  | .bnull r => let (c, p) := ensureSrc r 16; c ++ [eSubsReg 31 p 26, eBcond 0]
  | .bnnull r => let (c, p) := ensureSrc r 16; c ++ [eSubsReg 31 p 26, eBcond 1]
  | .car d r => rrB 16 (fun pd p => [eLdur 3 pd p 511]) d r
  | .cdr d r => rrB 16 (fun pd p => [eLdur 3 pd p 7]) d r
  | .objTag d r => rrB 16 (fun pd p => [eTagBits pd p 4]) d r
  | .load d a w => rrB 17 (fun pd p => [eLdur w pd p 0]) d a
  | .objRef d o idx => rrB 17 (objRefBody idx) d o
  | .consp d r => rrB 17 (typeBody 0) d r
  | .atom d r => rrB 17 (typeBody 1) d r
  | .objSubtag d r => rrB 16 (objBody fun pd => [eTagBits pd 17 8]) d r
  -- the tag guard: modus branch a64-array-len-guard
  | .arrayLen d r => rrB 16 (objBody fun pd => [eLsr 17 17 8, eLsl pd 17 1]) d r
  | .aref d o i =>
    (ensureSrc i 17).1 ++ rrB 16 (fun pd p => [eAddLsl 16 p (ensureSrc i 17).2 2, eLdur 3 pd 16 7]) d o
  -- the stores, without the card mark and the shared-store guard (`docs/plan.md` 3)
  | .setcar d r => (ensureSrc d 16).1 ++ (ensureSrc r 17).1 ++ [eStur 3 (ensureSrc r 17).2 (ensureSrc d 16).2 511]
  | .setcdr d r => (ensureSrc d 16).1 ++ (ensureSrc r 17).1 ++ [eStur 3 (ensureSrc r 17).2 (ensureSrc d 16).2 7]
  | .store a r w => (ensureSrc a 16).1 ++ (ensureSrc r 17).1 ++ [eStur w (ensureSrc r 17).2 (ensureSrc a 16).2 0]
  | .objSet o idx r => (ensureSrc r 17).1 ++ (ensureSrc o 16).1 ++ objSetTail idx (ensureSrc r 17).2 (ensureSrc o 16).2
  | .aset o i r => (ensureSrc o 16).1 ++ (ensureSrc i 17).1 ++
      ([eAddImm 16 (ensureSrc o 16).2 7, eAddLsl 16 16 (ensureSrc i 17).2 2] ++
        ((ensureSrc r 17).1 ++ [eStur 3 (ensureSrc r 17).2 16 0]))
  | _ => []

end A64proof
