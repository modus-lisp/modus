import Mvmproof.Check
import Mvmproof.Emit
import Mvmproof.Proofs.Gc
import Mvmproof.Proofs.Stack
import Std.Data.HashMap

/-!
# `tmpltest TEMPLATES [SEEDS]`

For every line of `gen/templates.txt` (`name operands : hex bytes`, from the real translator):

1. **bytes**: `emit op` must be exactly the translator's bytes;
2. **behaviour**: the bytes run on the x64 model (`Mvmproof.run`) from `SEEDS` random states
   that represent a random MVM state, and the end state must represent the spec's result:
   every vreg V0-V15, VR, VA, VL, VN (registers and spill slots), the other registers
   (R13, RSP, RBP) and memory outside the stack below RSP unchanged but for spill slots, the
   flags the spec defines, and RIP at the end or at the branch target.

A difference in step 2 is reported by kind; "VR clobbered" (the template uses RAX as scratch
and the spec keeps VR) is counted separately from wrong values.

Lines `gc-name ...` (`GC=1 templates.lisp`) are the hosted CLI's templates, with the collector
on: the bytes against `emitG`, and the run with the config words in memory, the marks checked
at the end (the flags are not: these templates lose them).

Lines `f-name ...` are the stack and frame templates (`Mvmproof/Frame.lean`) and, `f-fp...`, the
float ones (`Mvmproof/Fp.lean`), and `f-xchg`, `f-cpu...`, `f-fence` (`Mvmproof/Tls.lean`), and `f-move`,
`f-fill`, `f-kern` (`Mvmproof/Block.lean`), `f-crypt` (`Mvmproof/Crypt.lean`): the bytes only.
`tools/fptmpl.c` runs these last ones on the CPU.
-/

open Mvmproof hiding vget

/-- No call here is of the collector. -/
local instance : Gca := ⟨2 ^ 64, false⟩

def parseOp (name : String) (a : List Nat) : Option Op :=
  match name, a with
  | "mov", [d, s] => some (.mov d s)
  | "li", [d, i] => some (.li d (UInt64.ofNat i))
  | "add", [d, x, y] => some (.add d x y)
  | "sub", [d, x, y] => some (.sub d x y)
  | "adds", [d, x, y] => some (.adds d x y)
  | "subs", [d, x, y] => some (.subs d x y)
  | "band", [d, x, y] => some (.band d x y)
  | "bor", [d, x, y] => some (.bor d x y)
  | "bxor", [d, x, y] => some (.bxor d x y)
  | "mul", [d, x, y] => some (.mul d x y)
  | "div", [d, x, y] => some (.div d x y)
  | "mod", [d, x, y] => some (.mod d x y)
  | "neg", [d, s] => some (.neg d s)
  | "inc", [d] => some (.inc d)
  | "dec", [d] => some (.dec d)
  | "shl", [d, s, n] => some (.shl d s n)
  | "shr", [d, s, n] => some (.shr d s n)
  | "sar", [d, s, n] => some (.sar d s n)
  | "shlv", [d, s, c] => some (.shlv d s c)
  | "sarv", [d, s, c] => some (.sarv d s c)
  | "cmp", [x, y] => some (.cmp x y)
  | "test", [x, y] => some (.test x y)
  | "cmpimm", [x, i] => some (.cmpImm x (UInt32.ofNat i))
  | "testimm", [x, i] => some (.testImm x (UInt32.ofNat i))
  | "br", [] => some .br
  | "beq", [] => some .beq
  | "bne", [] => some .bne
  | "blt", [] => some .blt
  | "bge", [] => some .bge
  | "ble", [] => some .ble
  | "bgt", [] => some .bgt
  | "bvs", [] => some .bvs
  | "bnull", [s] => some (.bnull s)
  | "bnnull", [s] => some (.bnnull s)
  | "car", [d, s] => some (.car d s)
  | "cdr", [d, s] => some (.cdr d s)
  | "objref", [d, o, i] => some (.objRef d o i)
  | "aref", [d, o, i] => some (.aref d o i)
  | "load", [d, a, w] => some (.load d a w)
  | "objtag", [d, s] => some (.objTag d s)
  | "consp", [d, s] => some (.consp d s)
  | "atom", [d, s] => some (.atom d s)
  | "objsubtag", [d, s] => some (.objSubtag d s)
  | "arraylen", [d, s] => some (.arrayLen d s)
  | "setcar", [d, s] => some (.setcar d s)
  | "setcdr", [d, s] => some (.setcdr d s)
  | "objset", [o, i, s] => some (.objSet o i s)
  | "aset", [o, i, s] => some (.aset o i s)
  | "u8ref", [d, o, i] => some (.u8ref d o i)
  | "u8set", [o, i, s] => some (.u8set o i s)
  | "store", [a, s, w] => some (.store a s w)
  | "cons", [d, a, b] => some (.cons d a b)
  | "alloccons", [d] => some (.allocCons d)
  | "allocobj", [d, n, st] => some (.allocObj d n st)
  | "sapnew", [d, a] => some (.sapNew d a)
  | "allocarray", [d, n] => some (.allocVec .array d n)
  | "allocstring", [d, n] => some (.allocVec .string d n)
  | "allocu8", [d, n] => some (.allocVec .u8 d n)
  | "allocf32", [d, n] => some (.allocVec .f32 d n)
  | "gccheck", [] => some .gcCheck
  | "gcchecksz", [n, ex] => some (.gcCheckN n (ex == 1))
  | "gccheckr", [r, kind, ex] => some (.gcCheckR r kind (ex == 1))
  | _, _ => none

/-- `name operands`, and whether it is a collector-on template. -/
def parseLhs (lhs : String) : Option (Bool × Op) := do
  let (n :: args) := lhs.splitOn " " | none
  let a ← args.mapM String.toNat?
  if n.startsWith "gc-" then pure (true, ← parseOp (n.drop 3).toString a) else pure (false, ← parseOp n a)

def hexByte (s : String) : Option UInt8 :=
  let d (c : Char) : Option Nat :=
    if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
  match s.toList with
  | [h, l] => do pure (UInt8.ofNat (16 * (← d h) + (← d l)))
  | _ => none

def parseLine (l : String) : Option (String × Bool × Op × List UInt8) := do
  let [lhs, rhs] := l.splitOn " : " | (match l.splitOn " :" with
    | [lhs, ""] => (parseLhs lhs).map fun (gc, op) => (lhs, gc, op, [])
    | _ => none)
  let (gc, op) ← parseLhs lhs
  pure (lhs, gc, op, ← (rhs.splitOn " ").mapM hexByte)

/-- The collector-on template, its labels where `templates.lisp` puts them: the guard's routine
0x100 bytes past the end, the cons-kind routine 0x200. -/
def emitGC (op : Op) : List UInt8 :=
  let n := ((emitG 0 0 op).getD []).length
  let callEnd := match op with
    | .setcar d s | .setcdr d s | .objSet d _ s | .aset d _ s => guardEnd d s
    | .cons _ a b => (consPreG a b).length + 5
    | .allocCons _ => (markT false 12).length + 5
    | _ => 0
  (emitG (n + 0x100 - callEnd : Nat) (n + 0x200 - callEnd : Nat) op).getD []

/-! ## Random states -/

def mix (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  x ^^^ (x >>> 31)

/-- The word VN (NIL) holds in seed `seed`. -/
def nilW (seed : Nat) : UInt64 := mix (UInt64.ofNat (seed * 7907 + 5)) ||| 1

/-- A word for slot `k` of seed `seed`: often an edge case, often a small fixnum. -/
def word (seed k : Nat) : UInt64 :=
  let h := mix (UInt64.ofNat (seed * 1000003 + k * 7919 + 17))
  match (h % 8).toNat with
  | 0 => (#[0, 1, 2, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFE,
          0x4000000000000000, 0xC000000000000000, 0x80, 0xFF, 0x7F] : Array UInt64)[((h >>> 8) % 12).toNat]!
  | 1 | 2 => ((h >>> 8) % 64) * 2
  | 3 => ((0 : UInt64) - ((h >>> 8) % 64) * 2)
  -- pointers: a cons, an object, T, and the word VN holds in this seed (NIL)
  | 4 => match ((h >>> 8) % 4).toNat with
    | 0 => (mix h &&& 0xFFFFFFFFF0) ||| 1
    | 1 => (mix h &&& 0xFFFFFFFFF0) ||| 9
    | 2 => tWord
    | _ => nilW seed
  | _ => mix h

def RBP : UInt64 := 0x7FFF0000
def RSP : UInt64 := 0x7FFEFF00
def CODE : Nat := 0x400000
/-- the branch target the test patches into a branch's rel32: 0x100 past the instruction -/
def JUMP : Int := 0x100

def vregs : List Nat := List.range 20

/-- The x64 state representing MVM registers `r` with flags `f`, other registers from `seed`. -/
def mkX (seed : Nat) (r : Nat → UInt64) (zf sf cf of : Bool) : X :=
  let reg0 : Nat → UInt64 := fun q => if q = 4 then RSP else if q = 5 then RBP else word seed (100 + q)
  let reg := vregs.foldl (fun g v => match phys v with | some p => upd g p (r v) | none => g) reg0
  let mem0 : Nat → UInt8 := fun a => (mix (UInt64.ofNat (a + seed * 31))).toUInt8
  let mem := vregs.foldl (fun m v => if spilled v then write64 m (RBP - (256 - (spillDisp v).toNat).toUInt64) (r v) else m) mem0
  { rip := CODE, reg, zf, sf, cf, of, mem }

/-- What vreg `v` holds in `m`. -/
def vget (m : X) (v : Nat) : UInt64 :=
  match phys v with
  | some p => m.reg p
  | none => read64 m.mem (RBP - (256 - (spillDisp v).toNat).toUInt64)

/-- Patch a branch's trailing rel32 to `JUMP`. -/
def patch (op : Op) (b : List UInt8) : List UInt8 :=
  match op with
  | .br | .beq | .bne | .blt | .bge | .ble | .bgt | .bvs | .bnull _ | .bnnull _ =>
    b.take (b.length - 4) ++ le32 JUMP
  -- the model has no `call`: a jump to a far address stands for each
  | .gcCheck => gcCheckT (eJmpTo 0x10000)
  | .gcCheckN n ex => gcCheckNT n (eJmpTo 0x10000) (if ex then some (eJmpTo 0x20000) else none)
  | .gcCheckR r kind ex => gcCheckRT r kind (eJmpTo 0x10000) (if ex then some (eJmpTo 0x20000) else none)
  | _ => b

/-- The vreg an op writes. -/
def opDest : Op → Option Nat
  | .mov d _ | .li d _ | .add d _ _ | .sub d _ _ | .adds d _ _ | .subs d _ _ | .band d _ _
  | .bor d _ _ | .bxor d _ _ | .mul d _ _ | .div d _ _ | .mod d _ _ | .neg d _ | .inc d | .dec d
  | .shl d _ _ | .shr d _ _ | .sar d _ _ | .shlv d _ _ | .sarv d _ _ | .car d _ | .cdr d _ | .objRef d _ _ | .aref d _ _
  | .cons d _ _ | .allocCons d | .allocObj d _ _ | .sapNew d _ | .allocVec _ d _
  | .load d _ _ | .objTag d _ | .consp d _ | .atom d _ | .objSubtag d _ | .arrayLen d _
  | .u8ref d _ _ => some d
  | _ => none

/-- Vregs a template is known to clobber beyond the spec (div/mod: RAX, RCX, RDX). -/
def clobbers : Op → Nat → Bool
  | .div d _ _, v | .mod d _ _, v => (v == 5 || v == 6 || v == 16) && v != d
  | .aset _ _ _, v | .u8set _ _ _, v => v == 16
  | .u8ref d _ _, v => v == 16 && v != d
  | _, _ => false

/-- Operands outside `Op.ok`: the bytes are still checked, the behaviour is not claimed
(`:consp`/`:atom` writing VN: the template reads VN after writing Vd). -/
def excluded : Op → Bool
  | .objSubtag d s | .arrayLen d s => d == 19 || d == 17 || s == 17
  | .consp d _ | .atom d _ => d == 19
  | .cons d _ _ | .allocCons d | .allocObj d _ _ | .sapNew d _ | .allocVec _ d _ => d == 17
  | _ => false

def gcBlk (o : BOp) : List UInt8 :=
  let l := (emitB true 0 0 o).length
  emitB true (l + 0x100 - (guardAt o + 4 : Nat)) (l + 0x200 - ((o.pre true 0).length + 5 : Nat)) o

/-- The stack and frame templates. -/
def frameBytesOf (lhs : String) : Option (List UInt8) := do
  let (n :: args) := lhs.splitOn " " | none
  match n, ← args.mapM String.toNat? with
  | "f-hdr", [k, len, d, s] => some (hdrT (if k == 1 then .tagged else .object) (len == 1) d s)
  | "f-push", [r] => some (emitF (.push r))
  | "f-pop", [r] => some (emitF (.pop r))
  | "f-slotref", [d, i] => some (emitF (.slotRef d i))
  | "f-slotset", [i, r] => some (emitF (.slotSet i r))
  | "f-slotaref", [d, i] => some (emitF (.slotAref d i))
  | "f-enter", [np] => some (emitF (.enter np))
  | "f-prologue", [n] => some (prologueT n)
  | "f-ret", [] => some retT
  | "f-callind", [r] => some (callIndT false r)
  | "f-jitcall", [] => some (callIndT true 0)
  | "f-frameaddr", [d] => if spilled d then none else some (emitF (.frameAddr d))
  | "f-hz", [] => some (emitTr .hz)
  | "f-page", [] => some (emitTr .page)
  | "f-gcenter", [] => some (emitTr (.safe false))
  | "f-gcleave", [] => some (emitTr (.safe true))
  | "f-savectx", [q] => some (ctxSaveT q)
  | "f-restorectx", [q] => some (ctxLoadT q)
  | "f-clock", [] => some (clockT true)
  | "f-cpuid", [d, s, i, v, n, k] => some (emitCpu (.id (k == 5) d s i v n))
  | "f-clone", [] => some cloneT
  | "f-signals", [] => some (sigT [0xEE, 0x08, 0, 0])
  | "f-hlt", [] => some (stopT [] .hlt)
  | "f-cli", [] => some (stopT [] .cli)
  | "f-sti", [] => some (stopT [] .sti)
  | "f-badtrap", [c] => some (stopT [] (.trap (UInt64.ofNat c)))
  | "f-collect", [] => some (stopT [0x03, 0x01, 0, 0] .collect)
  | "f-sapaddr", [d, s] => some (emitT (.sapAddr d s))
  | "f-call", [] => some (eCallTo 0)
  | "f-tailcall", [] => some (teardownT ++ eJmpTo 0)
  | "f-xchg", [d, a, v] => some (emitT (.xchg d a v))
  | "f-cpuref", [d, off] => some (emitT (.cpuRef d off))
  | "f-cpuset", [off, v] => some (emitT (.cpuSet off v))
  | "f-fence", [] => some (emitT .fence)
  -- the block operations; with the collector on, the guard 0x100 past the end, the card-range routine 0x200
  | "f-move", [d, di, s, si, n, k] => some (emitB false 0 0 (.move d di s si n k))
  | "f-fill", [a, i, n, v, k] => some (emitB false 0 0 (.fill a i n v k))
  | "f-crypt", [d, s, i, v, n, 3] => some (emitC ⟨false, d, s, i, v, n⟩)
  | "f-crypt", [d, s, i, v, n, 4] => some (emitC ⟨true, d, s, i, v, n⟩)
  | "f-kern", [d, s, i, v, n, k] => some (emitB false 0 0 (.kern d s i v n k))
  | "f-gmove", [d, di, s, si, n, k] => some (gcBlk (.move d di s si n k))
  | "f-gfill", [a, i, n, v, k] => some (gcBlk (.fill a i n v k))
  | "f-cardrange", [] => some cardRangeT
  | "f-guardrt", [] => some guardRtT
  | "f-fpmov", [d, s] => some (emitFp false (.mov d s))
  | "f-fpdli", [d, hi, lo] => some (emitFp false (.li d (UInt64.ofNat (hi * 2 ^ 32 + lo))))
  | "f-fpditof", [d, v] => some (emitFp false (.itof d v))
  | "f-fpdunbox", [d, v] => some (emitFp false (.unbox d v))
  | "f-fpdadd", [d, a, b] => some (emitFp false (.ar .add d a b))
  | "f-fpdsub", [d, a, b] => some (emitFp false (.ar .sub d a b))
  | "f-fpdmul", [d, a, b] => some (emitFp false (.ar .mul d a b))
  | "f-fpddiv", [d, a, b] => some (emitFp false (.ar .div d a b))
  | "f-fpdlt", [v, a, b] => some (emitFp false (.cmp false v a b))
  | "f-fpdle", [v, a, b] => some (emitFp false (.cmp true v a b))
  | "f-box", [v, f] => some (emitFp false (.box v f))
  | "f-itof", [d, v] => some (emitFp false (.itofB d v))
  | "f-fadd", [d, a, b] => some (emitFp false (.arB .add d a b))
  | "f-fsub", [d, a, b] => some (emitFp false (.arB .sub d a b))
  | "f-fmul", [d, a, b] => some (emitFp false (.arB .mul d a b))
  | "f-fdiv", [d, a, b] => some (emitFp false (.arB .div d a b))
  -- with the collector on
  | "f-gbox", [v, f] => some (emitFp true (.box v f))
  | "f-gitof", [d, v] => some (emitFp true (.itofB d v))
  | "f-gfadd", [d, a, b] => some (emitFp true (.arB .add d a b))
  | "f-gfsub", [d, a, b] => some (emitFp true (.arB .sub d a b))
  | "f-gfmul", [d, a, b] => some (emitFp true (.arB .mul d a b))
  | "f-gfdiv", [d, a, b] => some (emitFp true (.arB .div d a b))
  | "f-ftoi", [d, v] => some (emitFp false (.ftoi d v))
  | "f-fptoi", [v, f] => some (emitFp false (.toi v f))
  | "f-fpabs", [d, s] => some (emitFp false (.abs d s))
  | "f-fpscale", [d, v] => some (emitFp false (.scale d v))
  | "f-f32load", [d, o, i] => some (emitFp false (.loadS d o i))
  | "f-fround32", [d, v] => some (emitFp false (.roundS d v))
  | "f-fsqrt", [d, v] => some (emitFp false (.sqrt d v))
  | "f-gf32load", [d, o, i] => some (emitFp true (.loadS d o i))
  | "f-gfround32", [d, v] => some (emitFp true (.roundS d v))
  | "f-gfsqrt", [d, v] => some (emitFp true (.sqrt d v))
  | "f-f32ref", [d, o, i] => some (emitFp false (.refS d o i))
  | "f-f32set", [o, i, v] => some (emitFp false (.setS o i v))
  | "f-f32store", [o, i, v] => some (emitFp false (.storeS o i v))
  | "f-fpunbox", [d, v] => some (emitFp false (.unboxS d v))
  | "f-fplanest", [o, i, f] => some (emitFp false (.laneSt true o i f))
  | "f-fpdlaneld", [d, o, i] => some (emitFp false (.laneLd d o i))
  | "f-fpdlanest", [o, i, f] => some (emitFp false (.laneSt false o i f))
  | _, _ => none

structure Tally where
  n : Nat := 0
  byteBad : Nat := 0
  runBad : Nat := 0
  vrOnly : Nat := 0
  ex : Array String := #[]

/-- The config words: the bases random, every other seed's card count large enough for any
slot (and the threads word 0). -/
def cfgMem (seed : Nat) (m : Nat → UInt8) : Nat → UInt8 :=
  let w (k : Nat) := mix (UInt64.ofNat (seed * 611953 + k))
  write64 (write64 (write64 (write64 (write64 (write64 (write64 m pageBaseA (w 1)) bitmapA (w 2))
    kindDeltaA (w 3)) cardsA (w 4)) areaA (w 5)) ncardsA (if seed % 2 = 0 then 0x1000000000000000 else w 6 >>> 12)) livesA 0

/-- The collector's side of a run from `x0` to `x`: what `o` had to mark. -/
def checkMarks (op : Op) (s0 : S) (x0 x : X) : List String :=
  let card (a : UInt64) : List String :=
    let c := (cardIx x0.mem a + read64 x0.mem cardsA).toNat
    if cardIx x0.mem a < read64 x0.mem ncardsA then (if x.mem c = 0 then [] else ["card not marked"])
    else if x.mem c = x0.mem c then [] else ["card marked outside the area"]
  let bit (kind : Bool) : List String :=
    let b := bitWord kind x0.mem (s0.reg 17)
    if read64 x.mem b = (read64 x0.mem b ||| 1 <<< (granule x0.mem (s0.reg 17) &&& 63)) then []
    else [s!"bit (kind {kind}) not set"]
  match op with
  | .setcar d _ => card (s0.reg d - 1) | .setcdr d _ => card (s0.reg d + 7)
  | .objSet o idx _ => card (s0.reg o + UInt64.ofNat (8 * idx + 7))
  | .aset o i _ => card (s0.reg o + (s0.reg i <<< 2) + 7)
  | .cons .. | .allocCons _ => bit false ++ bit true
  | .allocObj .. | .sapNew .. | .allocVec .. => bit false
  | _ => []

def check1 (op : Op) (gc : Bool) (code0 : List UInt8) (seed : Nat) : List String :=
  -- the cons-kind routine where the template's call goes, and a jump out after the template
  let code := if gc then code0 ++ eJmpTo 0x10000 ++ List.replicate (0x200 - 5) 0x90 ++ consBitT else code0
  let r : Nat → UInt64 := fun v => if v = 19 then nilW seed else word seed v
  let fl (k : Nat) : Bool := word seed (200 + k) % 2 == 1
  let x0 := mkX seed r (fl 0) (fl 1) (fl 2) (fl 3)
  let x0 := if gc then { x0 with mem := cfgMem seed x0.mem } else x0
  let s0 : S := { reg := r, cc := some ⟨fl 0, fl 1 != fl 3⟩, v := some (fl 3), mem := x0.mem }
  -- a vector of more than 8,000 bytes: too long to run here (the theorem covers every count)
  let big : Bool := match op with
    | .allocVec k _ n => k.bytes (k.count (r n)) > 8000
    | _ => false
  if big then [] else
  match run code CODE (match op with | .allocVec .. => 6000 | _ => if gc then 200 else 64) x0 with
  | none => if (step s0 op) matches .undef then [] else ["no run (decode failure, fault or fuel)"]
  | some x =>
    let endA := if gc then CODE + code0.length + 5 + 0x10000 else CODE + code.length
    let (want, rip) := match step s0 op with
      | .next s => (some s, endA)
      | .jump s => (some s, ((endA : Int) + JUMP).toNat)
      | .gc s => (some s, CODE + 0x10000 + (match op with
          | .gcCheck => 14
          | .gcCheckN n _ => (eLea 0 12 n).length + 14
          | .gcCheckR r kind _ => (if phys r = some 0 then 1 else 0) + (checkEndT r kind).length + 14
          | _ => 0))
      | .undef => (none, 0)
    -- `:gc-check-r` on VR calls with the count pushed
    let pushed : UInt64 := match op, step s0 op with | .gcCheckR 16 _ _, .gc _ => 8 | _, _ => 0
    match want with
    | none => []  -- the spec promises nothing (e.g. a zero divisor: the x64 code faults)
    | some s =>
      let e1 := if x.rip = rip then [] else [s!"rip {x.rip - CODE} want {rip - CODE}"]
      let e2 := vregs.filterMap fun v =>
        if vget x v = s.reg v || clobbers op v then none else some s!"V{v} = {vget x v} want {s.reg v}"
      let e3 := [13, 4, 5].filterMap fun q =>
        if x.reg q = x0.reg q - (if q = 4 then pushed else 0) then none else some s!"x86 reg {q} changed"
      -- memory: the spill area and 256 bytes above it, but not below RSP
      let e4 := ((List.range 48).filterMap fun i =>
        let a := (RBP - 128).toNat + 4 * i
        let inSpill := (RBP - 88).toNat ≤ a ∧ a < (RBP - 32).toNat
        if inSpill ∨ x.mem a = x0.mem a then none else some s!"mem {a} changed").take 1
      let e5 := if gc then [] else match s.cc with
        | some c => (if x.zf = c.eq then [] else ["ZF"]) ++ (if (x.sf != x.of) = c.lt then [] else ["SF!=OF"])
        | none => []
      let e6 := if gc then checkMarks op s0 x0 x else match s.v with
        | some b => if x.of = b then [] else ["OF"]
        | none => []
      -- a store: the spec's memory around the written address (and the machine's untouched elsewhere: e4)
      let wr : Option UInt64 := match op with
        | .setcar d _ => some (s0.reg d - 1) | .setcdr d _ => some (s0.reg d + 7)
        | .objSet o idx _ => some (s0.reg o + UInt64.ofNat (8 * idx + 7))
        | .aset o i _ => some (s0.reg o + (s0.reg i <<< 2) + 7)
        | .u8set o i _ => some (u8a s0 o i)
        | .store a _ _ => some (s0.reg a)
        | .cons .. | .allocCons _ | .allocObj .. | .sapNew .. | .allocVec .. => some (s0.reg 17)
        | _ => none
      let e7 := match wr with
        | none => []
        | some a => ((List.range (match op with | .allocObj _ n _ => 8 * n + 48 | .allocVec .. => 1200 | _ => 32)).filterMap fun i =>
            let x' := (a - 8 + UInt64.ofNat i).toNat
            let scratch := (RSP - (if gc then 40 else 16)).toNat ≤ x' ∧ x' < RSP.toNat
            if scratch ∨ x.mem x' = s.mem x' then none else some s!"mem at write address {i}-8: {x.mem x'} want {s.mem x'}").take 1
      e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7

def main (args : List String) : IO UInt32 := do
  let path := args.headD "../gen/templates.txt"
  let seeds := (args.drop 1).head?.bind String.toNat? |>.getD 50
  let shard := (args.drop 2).head?.bind String.toNat? |>.getD 0
  let nshards := (args.drop 3).head?.bind String.toNat? |>.getD 1
  let lines := ((← IO.FS.lines path).filter (· ≠ "")).toList.zipIdx.filterMap fun (l, i) =>
    if i % nshards = shard then some l else none
  -- TMPLTEST_ALL=1: list every difference, not the first six per op
  let cap := if (← IO.getEnv "TMPLTEST_ALL").isSome then 1000000 else 6
  let mut tallies : Std.HashMap String Tally := {}
  let mut bad := 0
  for l in lines do
    if l.startsWith "gc-consbit :" then
      if ((l.drop 13).toString.splitOn " ").mapM hexByte ≠ some consBitT then
        IO.println s!"BYTES {l}"; bad := bad + 1
      continue
    if l.startsWith "f-" then
      let (lhs, rhs) := match l.splitOn " :" with
        | [a, b] => (a, b.trimAscii.toString)
        | _ => (l, "?")
      let got := if rhs = "" then some [] else (rhs.splitOn " ").mapM hexByte
      let name := (l.splitOn " ").headD "?"
      let t := tallies.getD name {}
      let ok := got.isSome && got == frameBytesOf lhs
      tallies := tallies.insert name { t with
        n := t.n + 1, byteBad := t.byteBad + (if ok then 0 else 1),
        ex := if ok || t.ex.size ≥ cap then t.ex else t.ex.push s!"BYTES {lhs}: lean {frameBytesOf lhs}" }
      continue
    match parseLine l with
    | none => IO.println s!"unparsed: {l}"; bad := bad + 1
    | some (txt, gc, op, bytes) =>
      let want := if gc then emitGC op else emit op
      let name := (txt.splitOn " ").headD "?"
      let mut t := tallies.getD name {}
      t := { t with n := t.n + 1 }
      if want ≠ bytes then
        t := { t with byteBad := t.byteBad + 1 }
        if t.ex.size < cap then t := { t with ex := t.ex.push s!"BYTES {txt}: lean {want}" }
      else if excluded op then pure ()
      else
        let code := patch op bytes
        -- a VR-only difference is a clobber unless the op writes VR; keep looking past such
        -- seeds for a real difference (one seed's operands can hide it: an untagged 0)
        let vrClob (e : List String) := opDest op != some 16 && e.all (·.startsWith "V16 ")
        let mut errs : List String := []
        for seed in List.range seeds do
          let e := check1 op gc code seed
          if !e.isEmpty then
            if errs.isEmpty || !vrClob e then errs := e
            if !vrClob e then break
        if !errs.isEmpty then
          let onlyVR := vrClob errs
          if onlyVR then t := { t with vrOnly := t.vrOnly + 1 }
          else
            t := { t with runBad := t.runBad + 1 }
            if t.ex.size < cap then t := { t with ex := t.ex.push s!"RUN {txt}: {errs.take 3}" }
      tallies := tallies.insert name t
  IO.println "op              templates  bytes-differ  wrong  VR-clobbered-only"
  for (name, t) in tallies.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"{name.pushn ' ' (16 - name.length)}{t.n}\t{t.byteBad}\t{t.runBad}\t{t.vrOnly}"
  for (_, t) in tallies.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    for e in t.ex do IO.println s!"  {e}"
  let total : Nat := tallies.fold (fun acc _ (t : Tally) => acc + t.byteBad) bad
  return if total = 0 then 0 else 1
