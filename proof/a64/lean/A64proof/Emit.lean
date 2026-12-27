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

/-- `*a64-locals-bytes*` of the function being translated: the bytes from x29 up to the saved
registers.  Its FRAME-ENTER sets it (`Frame.lean`); 1024 before any. -/
class Loc where
  L : Nat
  lo : 80 ≤ L
  hi : L ≤ 2128
  al : L % 8 = 0

variable [Loc]

/-- `a64-spill-slot-offset`: V14 and V15. -/
def slotOff (v : Nat) : Nat := Loc.L - 8 - 8 * (v - 9)

omit [Loc] in
theorem Loc.off [Loc] {v : Nat} (h : v = 14 ∨ v = 15) : slotOff v < 32768 ∧ slotOff v % 8 = 0 := by
  have := Loc.lo; have := Loc.hi; have := Loc.al
  unfold slotOff; rcases h with rfl | rfl <;> omega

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
/-- CBZ over `k` words, BL by `off` words (its 26-bit field), RET. -/
def eCbzTo (t k : Nat) : UInt32 := enc (0xB4000000 + k * 32 + t)
def eBl (off : Int) : UInt32 := enc (0x94000000 + (off % 2 ^ 26).toNat)
def eRet : UInt32 := enc 0xD65F03C0
def eLdp0 (t t2 n : Nat) : UInt32 := enc (0xA9400000 + t2 * 1024 + n * 32 + t)
def eLdrw0 (t n : Nat) : UInt32 := enc (0xB9400000 + n * 32 + t)
def eStrb0 (t n : Nat) : UInt32 := enc (0x39000000 + n * 32 + t)
/-- B.cond back over `k` words. -/
def eBcondBack (c k : Nat) : UInt32 := enc (0x54000000 + (2 ^ 19 - k) * 32 + c)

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

/-! ## The write barriers (`a64-emit-card-mark`, `a64-emit-shared-store-guard`)

What a build with threads puts around a tagged store.  Each asks its gate at the site and calls
its routine only when the gate is open.  `g` and `c` are the BL offsets of the two calls. -/

/-- The gate at offset `o` of the convention block (x18): load it, CBZ past the call. -/
def gateT (wide : Bool) (o : Nat) (off : Int) : List UInt32 :=
  [eAddImm 12 18 o, if wide then eLdr 12 12 0 else eLdrw0 12 12, eCbzTo 12 2, eBl off]

def guardT (pv pt : Nat) (g : Int) : List UInt32 :=
  [eMovReg 10 pv, eMovReg 11 pt] ++ gateT false 0xDB8 g

def markT (c : Int) : List UInt32 := gateT true 0xCE0 c

/-- The guard with its operands: the value (vreg `r`), the target (vreg `t`). -/
def guardV (r t : Nat) (g : Int) : List UInt32 :=
  (ensureSrc r 17).1 ++ (ensureSrc t 16).1 ++ guardT (ensureSrc r 17).2 (ensureSrc t 16).2 g

/-- The tagged stores as a build with threads has them. -/
def emitG (g c : Int) : Op → List UInt32
  | .setcar d r => guardV r d g ++ (emit (.setcar d r) ++ markT c)
  | .setcdr d r => guardV r d g ++ (emit (.setcdr d r) ++ markT c)
  | .aset o i r => guardV r o g ++ (emit (.aset o i r) ++ markT c)
  | .objSet o idx r => (ensureSrc r 17).1 ++ (guardV r o g ++
      ((ensureSrc o 16).1 ++ (objSetTail idx (ensureSrc r 17).2 (ensureSrc o 16).2 ++
        ((if 8 * idx + 7 ≤ 255 then [] else [eMovReg 10 9]) ++ markT c))))
  | _ => []

/-! ## The card-marking routine (`a64-emit-card-mark-sub`) -/

/-- The registers with entries of their own. -/
def cardRegs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

def cardLoop : List UInt32 :=
  [eAddReg 12 13 10, eStrb0 31 12, eAddImm 10 10 1, eSubsReg 31 10 11, eBcondBack 9 4]
def cardT2 : List UInt32 :=
  [eSubReg 11 11 14, eLsr 11 11 9, eSubsReg 31 11 15, eBcondTo 3 2, eSubImm 11 15 1] ++ cardLoop
def cardT1 : List UInt32 :=
  [eLdr 15 12 16, eSubReg 10 10 14, eLsr 10 10 9, eSubsReg 31 10 15, eBcondTo 2 11] ++ cardT2
def cardBody : List UInt32 :=
  [eAddImm 12 18 0xCE0, eLdp0 13 14 12, eSubsImm 31 13 0, eBcondTo 0 16] ++ cardT1

/-- Entry `n`, for register `r`: x10 := r; or x10 := r, x11 := r + 263. -/
def cardEntry (n r : Nat) : List UInt32 :=
  [eMovReg 10 r, eBTo (114 - 5 * n), eAddImm 11 r 263, eMovReg 10 r, eBTo (112 - 5 * n)]

def cardSub : List UInt32 :=
  (cardRegs.zipIdx.map fun p => cardEntry p.2 p.1).flatten ++ (eMovReg 11 10 :: (cardBody ++ [eRet]))

/-- Where the entries for register `r` are. -/
def cardIdx (r : Nat) : Nat := if r < 9 then r else if r < 18 then r - 7 else r - 8

/-- The word of `cardSub` an op's mark calls. -/
def cardTarget : Op → Nat
  | .setcar d _ | .setcdr d _ => 5 * cardIdx (ensureSrc d 16).2
  | .aset .. => 5 * cardIdx 16
  | .objSet o idx _ => if 8 * idx + 7 ≤ 255 then 5 * cardIdx (ensureSrc o 16).2 + 2 else 115
  | _ => 0

/-! ## Allocation (`:cons` and friends, with the collector's bitmaps on)

Every allocation sets a bit for its 16-byte granule in the object-start bitmap, a cons one in the
cons-kind bitmap too, through two routines at the end of the unit.  The site is `ADR x15` (the way
back) and a `B`.  `ms` and `mc` are the B offsets of the two sites, in words. -/

def eB26 (off : Int) : UInt32 := enc (0x14000000 + (off % 2 ^ 26).toNat)
/-- ADR over one instruction. -/
def eAdr8 (d : Nat) : UInt32 := enc (0x10000040 + d)
def eStp0 (t t2 n : Nat) : UInt32 := enc (0xA9000000 + t2 * 1024 + n * 32 + t)
def eLdrb0 (t n : Nat) : UInt32 := enc (0x39400000 + n * 32 + t)
def eLslv (d n m : Nat) : UInt32 := enc (0x9AC02000 + m * 65536 + n * 32 + d)
def eAsrv (d n m : Nat) : UInt32 := enc (0x9AC02800 + m * 65536 + n * 32 + d)
def eBr (n : Nat) : UInt32 := enc (0xD61F0000 + n * 32)
def eBlr (n : Nat) : UInt32 := enc (0xD63F0000 + n * 32)
/-- AND Xd, Xn, #7 -/
def eAnd7 (d n : Nat) : UInt32 := enc (0x92400800 + n * 32 + d)

/-- The routine for the bitmap whose address is at `#x10000000 + cfg` (`emit-aarch64-gc-set-bit`). -/
def bitSub (cfg : Nat) : List UInt32 :=
  [eAddImm 10 18 cfg, eLdr 11 10 0, eAsr 11 11 1, eSubsImm 31 11 0, eBcondTo 0 14] ++
  [eAddImm 10 18 0xE00, eLdr 9 10 0, eAsr 9 9 1, eSubReg 9 24 9, eLsr 10 9 7, eAddReg 11 11 10, eLsr 9 9 4,
   eAnd7 9 9, eMovz 12 1 0, eLslv 12 12 9, eLdrb0 13 11, eOrrReg 13 13 12, eStrb0 13 11] ++ [eBr 15]

def siteT (off : Int) : List UInt32 := [eAdr8 15, eB26 off]

/-- `Vd` := VA + `tag`, VA moves `mv`, the spill store. -/
def allocEnd (d tag : Nat) (mv : List UInt32) : List UInt32 :=
  eAddImm (dreg d) 24 tag :: (mv ++ storeIfSpilled d)

/-- `k` zero words from [x16]. -/
def zeroWalk : Nat → List UInt32
  | 0 => []
  | 1 => [eStur 3 31 16 0]
  | k + 2 => eStur 3 31 16 0 :: eAddImm 16 16 8 :: zeroWalk (k + 1)

/-- The zeros of `:alloc-obj`: the padding word and the `n` slots. -/
def objZeros (n : Nat) : List UInt32 :=
  if 8 + 8 * n ≤ 255 then (List.range (n + 1)).map fun i => eStur 3 31 24 (8 + 8 * i)
  else eAddImm 16 24 8 :: zeroWalk (n + 1)

/-- The object's size in bytes. -/
def objSize (n : Nat) : Nat := 16 * ((n + 3) / 2)

def objMove (n : Nat) : List UInt32 :=
  if objSize n ≤ 0xFFF then [eAddImm 24 24 (objSize n)] else loadImm 17 (objSize n) ++ [eAddReg 24 24 17]

/-- The zero loop: words from [x`cur`] up to x`lim`. -/
def zeroLoop (cur lim : Nat) : List UInt32 :=
  [eStur 3 31 cur 0, eAddImm cur cur 8, eSubsReg 31 cur lim, eBcondBack 3 3]

/-- `:alloc-array`, `:alloc-string` after the mark. -/
def wordVecT (st pn d : Nat) : List UInt32 :=
  [eLsl 16 pn 8, eMovz 9 st 0, eOrrReg 16 16 9, eStur 3 16 24 0,
   eAddImm 16 24 8, eAddImm 9 pn 1, eLsl 9 9 3, eAddReg 9 16 9] ++ (zeroLoop 16 9 ++
  ([eAddImm 17 pn 3, eLsr 17 17 1, eLsl 17 17 4] ++ allocEnd d 9 [eAddReg 24 24 17]))

/-- `:alloc-u8`, `:alloc-f32` after the mark. -/
def packVecT (f32 : Bool) (pn d : Nat) : List UInt32 :=
  [eAsr 9 pn 1, eLsl 16 9 8, eMovz 10 (if f32 then 0x12 else 0x11) 0, eOrrReg 16 16 10, eStur 3 16 24 0] ++
  ((if f32 then [eLsl 9 9 2] else []) ++
  ([eAddImm 16 9 7, eLsr 16 16 3, eLsl 16 16 3, eAddReg 16 24 16, eAddImm 16 16 16, eAddImm 10 24 8] ++ (zeroLoop 10 16 ++
  (eAddImm (dreg d) 24 9 :: ([eAddImm 17 9 31, eLsr 17 17 4, eLsl 17 17 4, eAddReg 24 24 17] ++ storeIfSpilled d)))))

/-- The allocators. -/
def emitA (ms mc : Int) : Op → List UInt32
  | .cons d a b => (ensureSrc a 16).1 ++ ((ensureSrc b 17).1 ++ (siteT ms ++ (siteT mc ++
      (eStp0 (ensureSrc a 16).2 (ensureSrc b 17).2 24 :: allocEnd d 1 [eAddImm 24 24 16]))))
  | .allocCons d => siteT ms ++ (siteT mc ++ (eStur 3 31 24 0 :: eStur 3 31 24 8 :: allocEnd d 1 [eAddImm 24 24 16]))
  | .allocObj d n st => siteT ms ++ (loadImm 16 (256 * n + st) ++ (eStur 3 16 24 0 :: (objZeros n ++ allocEnd d 9 (objMove n))))
  | .allocVec k d n => (ensureSrc n 17).1 ++ (siteT ms ++ (match k with
      | .array => wordVecT 0x32 (ensureSrc n 17).2 d
      | .string => wordVecT 0x31 (ensureSrc n 17).2 d
      | .u8 => packVecT false (ensureSrc n 17).2 d
      | .f32 => packVecT true (ensureSrc n 17).2 d))
  | _ => []

/-- The word of `emitA` where the first site is; the second, if there is one, follows it. -/
def siteAt : Op → Nat
  | .cons _ a b => (ensureSrc a 16).1.length + (ensureSrc b 17).1.length
  | .allocVec _ _ n => (ensureSrc n 17).1.length
  | _ => 0

/-! ## The GC checks: on when the end is below the limit (x25), else `BLR x28`, the collector -/

def checkT (p : Nat) : List UInt32 := [eSubsReg 31 p 25, eBcondTo 3 2, eBlr 28]

def emitC : Op → List UInt32
  | .gcCheck => eMovReg 16 24 :: checkT 24
  | .gcCheckN n _ => (if n ≤ 4095 then [eAddImm 16 24 n] else loadImm 16 n ++ [eAddReg 16 24 16]) ++ checkT 16
  | .gcCheckR r kind _ => (ensureSrc r 16).1 ++ ([if kind = 0 then eLsl 16 (ensureSrc r 16).2 3 else eLsr 16 (ensureSrc r 16).2 1,
      eAddImm 16 16 32, eAddReg 16 16 24] ++ checkT 16)
  | _ => []

end A64proof
