import A64proof.Lane
import A64proof.Block
import A64proof.Frame
import A64proof.Ext
import A64proof.Kernel
import A64proof.Homes
import A64proof.Slow

/-!
# `tmpltest TEMPLATES [SEEDS]`

For every line of `gen/templates.txt` (`name operands : hex words`, from the real translator):

1. **words**: `emit op` must be exactly the translator's words;
2. **behaviour**: the words run on the AArch64 model (`A64proof.run`) from `SEEDS` random
   states, against `Mvmproof.step` on the MVM state they represent (V0 and VR both x0, so
   equal).  The end state must represent the spec's result: every vreg V0-V15, VR, VA, VL, VN
   (registers and spill slots), except the alias of a V0/VR destination; the registers that are
   not vregs or scratch (x9-x15, x18, x27-x30, SP) unchanged; memory unchanged but for the
   spill slots; the flags the spec defines; the PC at the end or at the branch target.

Differences in step 2 are counted by kind, with the first few printed.
-/

open A64proof
open Mvmproof hiding phys emit emitF prologueT retT teardownT enterT

/-- The templates outside a function: `*a64-locals-bytes*` at its default. -/
instance : Loc := ⟨1024, by decide, by decide, by decide⟩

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
  | "neg", [d, s] => some (.neg d s)
  | "inc", [d] => some (.inc d)
  | "dec", [d] => some (.dec d)
  | "shl", [d, s, n] => some (.shl d s n)
  | "shr", [d, s, n] => some (.shr d s n)
  | "sar", [d, s, n] => some (.sar d s n)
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
  | "bnull", [r] => some (.bnull r)
  | "bnnull", [r] => some (.bnnull r)
  | "car", [d, r] => some (.car d r)
  | "cdr", [d, r] => some (.cdr d r)
  | "objtag", [d, r] => some (.objTag d r)
  | "consp", [d, r] => some (.consp d r)
  | "atom", [d, r] => some (.atom d r)
  | "objsubtag", [d, r] => some (.objSubtag d r)
  | "arraylen", [d, r] => some (.arrayLen d r)
  | "objref", [d, o, i] => some (.objRef d o i)
  | "load", [d, a, w] => some (.load d a w)
  | "aref", [d, o, i] => some (.aref d o i)
  | "setcar", [d, r] => some (.setcar d r)
  | "setcdr", [d, r] => some (.setcdr d r)
  | "objset", [o, i, r] => some (.objSet o i r)
  | "store", [a, r, w] => some (.store a r w)
  | "aset", [o, i, r] => some (.aset o i r)
  | _, _ => none

def hexVal (s : String) : Nat :=
  s.foldl (fun acc ch =>
    let d := if ch.isDigit then ch.toNat - '0'.toNat
      else if 'a' ≤ ch ∧ ch ≤ 'f' then ch.toNat - 'a'.toNat + 10 else ch.toNat - 'A'.toNat + 10
    acc * 16 + d) 0

/-! ## Random states -/

def lcg (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

/-- A stream of 64-bit words from a seed (splitmix-style finish). -/
def rnd (seed : UInt64) (i : Nat) : UInt64 :=
  let x := lcg (seed + UInt64.ofNat i * 0x9E3779B97F4A7C15)
  let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  x ^^^ (x >>> 31)

/-- Interesting words: small fixnums, edges, NIL-like values, random. -/
def pick (seed : UInt64) (i : Nat) : UInt64 :=
  let r := rnd seed i
  match (rnd seed (i + 1000)).toNat % 8 with
  | 0 => 0
  | 1 => r % 8
  | 2 => 0x8000000000000000 + r % 4
  | 3 => 0x7FFFFFFFFFFFFFFF - r % 4
  | 4 => 0 - r % 8
  | 5 => 0xDEAD1009
  | 6 => (r / 16) * 16 + (if r % 2 = 0 then 9 else 1)
  | _ => r

def randA (seed : UInt64) (base : Nat) : A :=
  { pc := UInt64.ofNat base
    reg := fun r => if r = 29 then 0x7F0000001000 + (rnd seed 77 % 0x1000) * 16 else pick seed r
    sp := 0x7F0000100000
    n := rnd seed 90 % 2 = 0, z := rnd seed 91 % 2 = 0, c := rnd seed 92 % 2 = 0
    v := rnd seed 93 % 2 = 0
    tp := rnd seed 94 % 0x1000000000000
    mem := fun x => (rnd seed (x + 5000)).toUInt8 }

/-- What vreg `v` holds in `m`. -/
def vregOf (m : A) (v : Nat) : UInt64 :=
  match phys v with
  | some p => m.reg p
  | none => read64 m.mem (m.reg 29 + UInt64.ofNat (slotOff v))

def toS (m : A) : S :=
  { reg := fun v => vregOf m v
    cc := some ⟨m.z, m.n != m.v⟩
    v := some m.v
    mem := m.mem }

/-- The vreg a write to `d` kills: V0 and VR share x0. -/
def alias (d : Nat) : Option Nat := if d = 0 then some 16 else if d = 16 then some 0 else none

def dests : Op → List Nat
  | .mov d _ | .li d _ | .add d _ _ | .sub d _ _ | .adds d _ _ | .subs d _ _ | .band d _ _
  | .bor d _ _ | .bxor d _ _ | .neg d _ | .inc d | .dec d | .shl d _ _ | .shr d _ _
  | .sar d _ _ | .car d _ | .cdr d _ | .objTag d _ | .consp d _ | .atom d _ | .objSubtag d _
  | .arrayLen d _ | .objRef d _ _ | .load d _ _ | .aref d _ _ => [d]
  | _ => []

/-- Run until the PC is at `stop` (a template may jump over some of its words). -/
def runTo (code : List UInt32) (base stop : Nat) : Nat → A → Option A
  | 0, m => if m.pc.toNat = stop then some m else none
  | k + 1, m => if m.pc.toNat = stop then some m else (mstep code base m).bind (runTo code base stop k)

/-- `consp` and `atom` also compute in x9, x10 and x14. -/
def temps : Op → List Nat
  | .consp .. | .atom .. => [9, 10, 14]
  | .objSet .. => [9]
  | _ => []

/-- Where a store writes. -/
def target (s : S) : Op → Option UInt64
  | .setcar d _ => some (s.reg d - 1)
  | .setcdr d _ => some (s.reg d + 7)
  | .objSet o i _ => some (s.reg o + UInt64.ofNat (8 * i + 7))
  | .aset o i _ => some (s.reg o + (s.reg i <<< 2) + 7)
  | .store a _ _ => some (s.reg a)
  | _ => none

def internal : Op → Bool
  | .objSubtag .. | .arrayLen .. => true
  | _ => false

def check (o : Op) (code : List UInt32) (seed : UInt64) : List String := Id.run do
  let base := 0x400000
  let m := randA seed base
  -- a source equal to NIL now and then (VN is x26)
  let m := match o with
    | .consp _ r | .atom _ r => if seed % 4 = 0 then
        (match phys r with | some p => { m with reg := fun q => if q = p then m.reg 26 else m.reg q } | none => m) else m
    | _ => m
  let s := toS m
  let (s', jumped) := match step s o with
    | .next s' => (s', false)
    | .jump s' => (s', true)
    | _ => (s, false)
  if (match step s o with | .next _ | .jump _ => false | _ => true) then return []
  let some m' := (if internal o then runTo code base (base + 4 * code.length) code.length m
    else run code base code.length m) | return ["no run"]
  -- NIL's own register is not a destination (`Op.ok`)
  match o with
  | .consp 19 _ | .atom 19 _ => return []
  | _ => pure ()
  let mut errs : List String := []
  let killed := (dests o).filterMap alias
  for v in (List.range 20) do
    if killed.contains v then continue
    if vregOf m' v != s'.reg v then errs := s!"V{v} {vregOf m' v} want {s'.reg v}" :: errs
  for r in [9, 10, 11, 12, 13, 14, 15, 18, 27, 28, 29, 30] do
    if (temps o).contains r then continue
    if m'.reg r != m.reg r then errs := s!"x{r} changed" :: errs
  if m'.sp != m.sp then errs := "sp changed" :: errs
  match s'.cc with
  | some c => if m'.z != c.eq || (m'.n != m'.v) != c.lt then errs := "cc" :: errs
  | none => pure ()
  match s'.v with
  | some b => if m'.v != b then errs := "v" :: errs
  | none => pure ()
  let want := if jumped then base + 4 * (code.length - 1) else base + 4 * code.length
  if m'.pc.toNat != want then errs := s!"pc {m'.pc.toNat - base} want {want - base}" :: errs
  -- memory: 64 bytes around each spill slot's neighbourhood and some far addresses
  let slots := [slotOff 14, slotOff 15]
  for k in (List.range 160) do
    let a := (m.reg 29).toNat + 900 + k
    if slots.any fun o => (m.reg 29).toNat + o ≤ a ∧ a < (m.reg 29).toNat + o + 8 then continue
    if m'.mem a != s'.mem a then errs := s!"mem {a}" :: errs
  if let some t := target s o then
    for k in (List.range 24) do
      let a := (t - 8 + UInt64.ofNat k).toNat
      if m'.mem a != s'.mem a then errs := s!"stored mem +{k}-8" :: errs
  return errs

/-! ## Barriers

`gsetcar gsetcdr gobjset gaset`: the store with its guard and card mark.  The last operand is
the word of the card-marking routine that the mark calls.  The words are checked with both
calls unresolved.  The behaviour is checked with the guard's gate closed (one thread), and the
card gate closed (even seeds) or open (odd seeds) with the routine behind the template. -/

def cardsAt : UInt64 := 0x300000000

def checkG (o : Op) (seed : UInt64) : List String := Id.run do
  let base := 0x400000
  let opn := seed % 2 = 1
  let len := (A64proof.emitG 0 0 o).length
  -- the mark's BL is the template's last word; the routine starts two words after it
  let code := A64proof.emitG 0 ((cardTarget o : Int) + 3) o ++ [0, 0] ++ cardSub
  let m := randA seed base
  let area : UInt64 := 0x200000000
  let n : UInt64 := if opn then 64 else 0
  -- a tagged pointer (16-byte aligned; cons 1, object 9): in the area, past its end, or well below it
  let tag := match o with | .setcar .. | .setcdr .. => 1 | _ => 9
  let r40 := rnd seed 40
  let near := (if r40 % 8 = 0 then area - 0x10000 else area) + (r40 / 8 % 0x900) * 16 + tag
  let tgt := match o with | .setcar d _ | .setcdr d _ | .objSet d .. | .aset d .. => d | _ => 0
  let hdr := 0x10000CE0
  let mem0 := m.mem
  let put8 (f : Nat → UInt8) (a : Nat) (v : UInt64) := write64 f (UInt64.ofNat a) v
  let mem1 := put8 (put8 (put8 mem0 hdr (if opn then cardsAt else 0)) (hdr + 8) area) (hdr + 16) n
  let mem2 := put8 mem1 0x10000DB8 0
  let mem3 := fun a => if cardsAt.toNat - 8 ≤ a ∧ a < cardsAt.toNat + 80 then 0xFF else mem2 a
  let m := { m with reg := upd (match phys tgt with | some p => upd m.reg p near | none => m.reg) 18 0x10000000, mem := mem3 }
  let m := if (phys tgt).isNone then { m with mem := write64 m.mem (m.reg 29 + UInt64.ofNat (slotOff tgt)) near } else m
  let s := toS m
  let .next s' := step s o | return []
  let some t := target s o | return ["no target"]
  let some m' := runTo code base (base + 4 * len) 600 m | return ["no run"]
  let mut errs : List String := []
  for v in List.range 20 do
    if vregOf m' v != s'.reg v then errs := s!"V{v}" :: errs
  for r in [18, 27, 28, 29] ++ (if opn then [] else [13, 14, 15, 30]) do
    if m'.reg r != m.reg r then errs := s!"x{r} changed" :: errs
  if m'.sp != m.sp then errs := "sp changed" :: errs
  if !opn && (m'.n != m.n || m'.z != m.z || m'.c != m.c || m'.v != m.v) then errs := "flags" :: errs
  for k in List.range 24 do
    let a := (t - 8 + UInt64.ofNat k).toNat
    if m'.mem a != s'.mem a then errs := s!"stored mem +{k}-8" :: errs
  for a in (List.range 24).map (hdr + ·) do
    if m'.mem a != m.mem a then errs := "header" :: errs
  -- the slot's card is marked when the slot is in the area; only 0xFF or 0 bytes, none outside
  if opn then
    let sc := (t - area) >>> 9
    if sc < n && m'.mem (cardsAt + sc).toNat != 0 then errs := s!"card {sc} not marked" :: errs
    for k in List.range 64 do
      let b := m'.mem (cardsAt.toNat + k)
      if b != 0xFF && (b != 0 || k + 1 < sc.toNat || k > sc.toNat + 1) then errs := s!"card {k} is {b}" :: errs
    for a in (List.range 8).map (cardsAt.toNat - 8 + ·) ++ (List.range 16).map (cardsAt.toNat + 64 + ·) do
      if m'.mem a != 0xFF then errs := "past the table" :: errs
  return errs

def gOp (name : String) (a : List Nat) : Option Op :=
  match name, a with
  | "gsetcar", [d, r, _] => some (.setcar d r)
  | "gsetcdr", [d, r, _] => some (.setcdr d r)
  | "gobjset", [o, i, r, _] => some (.objSet o i r)
  | "gaset", [o, i, r, _] => some (.aset o i r)
  | _, _ => none

/-! ## Allocation and the GC checks -/

def aOp (name : String) (a : List Nat) : Option Op :=
  match name, a with
  | "cons", [d, x, y] => some (.cons d x y)
  | "alloccons", [d] => some (.allocCons d)
  | "allocobj", [d, n, st] => some (.allocObj d n st)
  | "allocvec", [k, d, n] => some (.allocVec ([.array, .string, .u8, .f32].getD k .array) d n)
  | "gccheck", [] => some .gcCheck
  | "gccheckn", [n] => some (.gcCheckN n false)
  | "gccheckr", [r, k] => some (.gcCheckR r k false)
  | _, _ => none

def isCheck : Op → Bool
  | .gcCheck | .gcCheckN .. | .gcCheckR .. => true
  | _ => false

/-- Bytes of a new object that the spec and the template may leave different: words that are
not written before the program writes them. -/
def looseB : Op → S → Nat → Bool
  | .allocCons _, _, i => i < 16
  | .allocObj _ n _, _, i => 8 * n + 16 ≤ i
  | .allocVec k _ r, s, i => if k = .string then 8 ≤ i else 16 + (k.esize * k.count (s.reg r) + 7) / 8 * 8 ≤ i
  | _, _, _ => false

def setReg (m : A) (v : Nat) (w : UInt64) : A := match phys v with
  | some p => { m with reg := upd m.reg p w }
  | none => { m with mem := write64 m.mem (m.reg 29 + UInt64.ofNat (slotOff v)) w }

def checkA (o : Op) (seed : UInt64) : List String := Id.run do
  let base := 0x400000
  let m := randA seed base
  let va : UInt64 := 0x200000000 + (rnd seed 40 % 0x8000) * 16
  let len := (if isCheck o then emitC o else emitA 0 0 o).length
  -- the routines behind the template, start bit then cons bit
  let p := siteAt o + 1
  let code := if isCheck o then emitC o else
    emitA ((len + 2 : Nat) - (p : Int)) ((len + 2 + 19 : Nat) - ((p : Int) + 2)) o ++ [0, 0] ++ bitSub 0xE18 ++ bitSub 0xE40
  let on := seed % 4 != 0
  let bm : UInt64 := 0x300000000; let cm : UInt64 := 0x310000000; let pb : UInt64 := 0x200000000
  let w (f : Nat → UInt8) (a : Nat) (v : UInt64) := write64 f (UInt64.ofNat a) v
  let mem := w (w (w m.mem 0x10000E00 (pb * 2)) 0x10000E18 (if on then bm * 2 else 0)) 0x10000E40 (if on then cm * 2 else 0)
  let m := { m with mem := mem, reg := upd (upd (upd m.reg 18 0x10000000) 24 va) 28 0x123456780 }
  -- a count, and a limit around the end
  let c := rnd seed 41 % 40
  let m := match o with
    | .allocVec k _ r => if r ≠ 17 then setReg m r (if k.tagged then c * 2 else c) else m
    | .gcCheckR r k _ => if r ≠ 17 ∧ r ≠ 18 then setReg m r (if k = 0 then c else c * 2) else m
    | _ => m
  let m := match o with
    | .gcCheckN n _ => { m with reg := upd m.reg 25 (va + UInt64.ofNat n + rnd seed 42 % 3 - 1) }
    | .gcCheckR r k _ => { m with reg := upd m.reg 25 (checkEnd va (vregOf m r) k + rnd seed 42 % 3 - 1) }
    | .gcCheck => { m with reg := upd m.reg 25 (va + rnd seed 42 % 3 - 1) }
    | _ => m
  if isCheck o then
    if (match o with | .gcCheckR 18 _ _ => true | _ => false) then return []
    let (s', gc) := match step (toS m) o with
      | .next s' => (s', false) | .gc s' => (s', true) | _ => (toS m, false)
    let stop := if gc then 0x123456780 else base + 4 * len
    let some m' := runTo code base stop (len + 1) m | return [s!"no run gc={gc}"]
    let mut errs : List String := []
    for v in List.range 20 do
      if vregOf m' v != s'.reg v then errs := s!"V{v}" :: errs
    for r in [9, 10, 11, 12, 13, 14, 15, 17, 18, 27, 28, 29] ++ (if gc then [] else [30]) do
      if m'.reg r != m.reg r then errs := s!"x{r}" :: errs
    if gc && m'.reg 30 != UInt64.ofNat (base + 4 * len) then errs := "x30" :: errs
    if m'.sp != m.sp then errs := "sp" :: errs
    return errs
  let s := toS m
  -- the pointer itself as a count asks for too much to run here
  if (match o with | .allocVec _ _ r => r == 17 | _ => false) then return []
  let .next s' := step s o | return []
  let some m' := runTo code base (base + 4 * len) 20000 m | return ["no run"]
  let d := match o with | .cons d _ _ | .allocCons d | .allocObj d _ _ | .allocVec _ d _ => d | _ => 0
  let mut errs : List String := []
  for v in List.range 20 do
    if some v == alias d then continue
    if vregOf m' v != s'.reg v then errs := s!"V{v} {vregOf m' v} want {s'.reg v}" :: errs
  for r in [14, 18, 27, 28, 29, 30] do
    if m'.reg r != m.reg r then errs := s!"x{r} changed" :: errs
  if m'.sp != m.sp then errs := "sp" :: errs
  let size := (s'.reg 17 - va).toNat
  for i in List.range (min size 700 + 24) do
    let a := va.toNat + i
    if i < size && looseB o s i then continue
    if m'.mem a != s'.mem a then errs := s!"mem +{i}" :: errs
  let g := (va - pb).toNat / 16
  let isC := match o with | .cons .. | .allocCons _ => true | _ => false
  for (t, k) in [(bm, true), (cm, isC)] do
    for i in List.range 5 do
      let a := t.toNat + g / 8 + i - 2
      let want := if on && k && i = 2 then m.mem a ||| (1 <<< (g % 8)).toUInt8 else m.mem a
      if m'.mem a != want then errs := s!"bit byte {i}" :: errs
  return errs

/-! ## The opcodes of `XOp`

The branch to the slow way is left unresolved, so the runs are the ones that do not take it. -/

def xOp (name : String) (a : List Nat) : Option XOp :=
  match name, a with
  | "xskip", [_, b] => some (.skip (b = 1))
  | "xfence", [] => some (.tls .fence)
  | "xsetnargs", [n] => some (.tls (.setNargs n))
  | "xsetmv", [n] => some (.tls (.setMv n))
  | "xgetnargs", [d] => some (.tls (.getNargs d))
  | "xload", [d, r, w] => some (.tls (.load d r w))
  | "xstore", [r, v, w] => some (.tls (.store r v w))
  | "xlic", [d, w, four] => some (.lic d (UInt64.ofNat w) (four = 1))
  | "xlogi", [k, d, r, w] => some (.logi ([.and, .or, .xor].getD k .and) d r (UInt64.ofNat w))
  | "xpoll", [] => some (.poll 0 false)
  | "xsafepoint", [] => some (.poll 0 true)
  | "xshv", [k, d, r, c] => some (.shv (k = 1) d r c)
  | "xchk", [sub, d, x, y] => some (.chk (sub = 1) d x y 0)
  | "xu8ref", [d, r, i] => some (.u8ref d r i)
  | "xu8set", [r, i, v] => some (.u8set r i v)
  | "xconstv", [d, r, i] => some (.constV d (UInt64.ofNat r) i)
  | "xcpuref", [d, k] => some (.tls (.cpuRef d k))
  | "xcpuset", [k, v] => some (.tls (.cpuSet k v))
  | "xxchg", [d, r, v] => some (.tls (.xchg d r v))
  | "xsapaddr", [d, r] => some (.sapAddr d r)
  | "xf32ref", [d, r, i] => some (.f32ref d r i)
  | "xf32set", [r, i, v] => some (.f32set r i v)
  | "xarith", [k, d, x, y] => some (.arith ([.mul, .div, .mod].getD k .mul) d x y)
  | "xmulc", [d, x, y] => some (.mulc d x y 0)
  | "xaddi", [d, x, k] => some (.addi d x (if k < 2 ^ 63 then Int.ofNat k else Int.ofNat k - 2 ^ 64))
  | _, _ => none

def xpre (s : S) (o : XOp) : Bool := match o with
  | .chk sub _ a b _ => !(if sub then subOv (s.reg a) (s.reg b) else addOv (s.reg a) (s.reg b))
  | .mulc _ a b _ => !mulOv (sarW (s.reg a) 1) (s.reg b)
  | .arith .mul .. => true
  | .shv _ _ _ c => decide (shC (s.reg c) < 64)
  | .arith _ _ a b => decide (isFix (s.reg a) ∧ isFix (s.reg b) ∧ untag (s.reg b) ≠ 0)
  | _ => true

/-- Every vreg's word changed. -/
def mapV (f : UInt64 → UInt64) (m : A) : A :=
  [14, 15].foldl (fun m v => { m with mem := write64 m.mem (m.reg 29 + UInt64.ofNat (slotOff v)) (f (read64 m.mem (m.reg 29 + UInt64.ofNat (slotOff v)))) })
    { m with reg := fun r => if (List.range 20).any fun v => phys v == some r then f (m.reg r) else m.reg r }

def checkX (o : XOp) (code : List UInt32) (seed : UInt64) : List String := Id.run do
  let base := 0x400000
  let m := randA seed base
  let m := { m with reg := upd m.reg 18 0x10000000 }
  let m := match o with
    | .poll .. => { m with mem := writeN m.mem stopFlag 0 4 }
    -- operands the fast way is for: words that divide with a remainder now and then, products that fit
    | .arith .mul .. | .addi .. => m
    | .arith .. => mapV (fun w => let w := w &&& ~~~1; if w >>> 60 &&& 1 = 0 then w else sarW w 50 <<< 1) m
    | .shv _ _ a c => if a = c then m else
        let w := (seed % 64) <<< 1
        match phys c with
        | some p => { m with reg := upd m.reg p w }
        | none => { m with mem := write64 m.mem (m.reg 29 + UInt64.ofNat (slotOff c)) w }
    | .mulc .. => mapV (fun w => sarW w (33 - (seed % 3).toNat)) m
    | _ => m
  let s := toS m
  unless xpre s o do return []
  let s' := stepX m.tp s o
  let some m' := run code base code.length m | return ["no run"]
  let mut errs : List String := []
  for v in List.range 20 do
    if o.dst.bind alias == some v then continue
    if vregOf m' v != s'.reg v then errs := s!"V{v} {vregOf m' v} want {s'.reg v}" :: errs
  for r in [12, 13, 15, 18, 27, 28, 29, 30] do
    if m'.reg r != m.reg r then errs := s!"x{r} changed" :: errs
  if m'.sp != m.sp || m'.tp != m.tp then errs := "sp or tp changed" :: errs
  if let some c := s'.cc then
    if m'.z != c.eq || (m'.n != m'.v) != c.lt then errs := "cc" :: errs
  if m'.pc.toNat != base + 4 * code.length then errs := "pc" :: errs
  -- around what it touches, and the thread's window and the shared one
  let slot (a : Nat) := [slotOff 14, slotOff 15].any fun k => (m.reg 29).toNat + k ≤ a ∧ a < (m.reg 29).toNat + k + 8
  for t in [(o.span m.tp s).1, nargsA, nargsA + m.tp, mvA, mvA + m.tp] do
    for k in List.range 24 do
      let a := (t - 8 + UInt64.ofNat k).toNat
      if !slot a && m'.mem a != s'.mem a then errs := s!"mem {a}" :: errs
  return errs

/-! ## Doubles -/

def fOp (name : String) (a : List Nat) : Option Mvmproof.FpOp :=
  match name, a with
  | "fpmov", [d, s] => some (.mov d s)
  | "fpli", [d, w] => some (.li d (UInt64.ofNat w))
  | "fpitof", [d, v] => some (.itof d v)
  | "fpar", [k, d, x, y] => some (.ar ([.add, .sub, .mul, .div].getD k .add) d x y)
  | "fpcmp", [k, v, x, y] => some (.cmp (k = 1) v x y)
  | "fpunbox", [d, v] => some (.unbox d v)
  | "fpftoi", [d, v] => some (.ftoi d v)
  | "fptoi", [d, f] => some (.toi d f)
  | "fpabs", [d, s] => some (.abs d s)
  | "fpscale", [d, v] => some (.scale d v)
  | _, _ => none

/-- Doubles of every kind: zeros, infinities, NaNs of both sorts, small integers, the ends of the fixnums, near 1, any bits. -/
def pickF (seed : UInt64) (i : Nat) : UInt64 :=
  let r := rnd seed (i + 300)
  match (rnd seed (i + 1300)).toNat % 10 with
  | 0 => r <<< 63
  | 1 => (0x7FF0000000000000 : UInt64) ||| (r <<< 63)
  | 2 => (0x7FF0000000000000 : UInt64) ||| (r % 0x20) <<< 47 ||| (r % 7) ||| (r >>> 63 <<< 63)
  | 3 => Ieee.ofInt (Int.ofNat (r.toNat % 2000) - 1000)
  | 4 => Ieee.ofInt (Int.ofNat r.toNat - 2 ^ 63)
  | 5 => 0x43D0000000000000 + r % 0x40000000000000
  | 6 => r % 0x10000000000000
  | 7 | 8 => 0x3FE0000000000000 + r % 0x40000000000000
  | _ => r

def checkF (o : Mvmproof.FpOp) (code : List UInt32) (seed : UInt64) : List String := Id.run do
  let base := 0x400000
  let m := { randA seed base with q := fun f => ⟨pickF seed f, rnd seed (f + 400)⟩ }
  let m := match o with | .scale _ v => setReg m v (UInt64.ofInt ((Int.ofNat (rnd seed 50).toNat % 2046 - 1022) * 2)) | _ => m
  -- a box where one is read
  let m := match o with
    | .unbox _ v | .ftoi _ v =>
      let a : UInt64 := 0x200000000
      setReg { m with mem := boxMem m.mem a (pickF seed 99) } v (a + 9)
    | _ => m
  let s := toS m
  let B : Mvmproof.Act := ⟨s, [], fun _ => none, [], none, 0, 0, [], fun f => some (m.q (vf f)).lo⟩
  let some B' := stepFpA B o | return ["no step"]
  let some (m', l) := runK (fun _ => { ret := 0, wr := fun _ => none }) code base code.length (m, []) | return ["no run"]
  let mut errs : List String := if l.isEmpty then [] else ["the kernel was called"]
  for v in List.range 20 do
    if (dstF o).bind alias == some v then continue
    if vregOf m' v != B'.s.reg v then errs := s!"V{v} {vregOf m' v} want {B'.s.reg v}" :: errs
  for f in List.range 12 do
    if some (m'.q (vf f)).lo != B'.fp f then errs := s!"F{f} {(m'.q (vf f)).lo} want {B'.fp f}" :: errs
  for f in List.range 24 do
    if f + 8 < 16 ∨ 22 ≤ f + 8 then
      if (m'.q (f + 8)).lo != (m.q (f + 8)).lo then errs := s!"v{f + 8} changed" :: errs
  for r in [11, 12, 13, 14, 15, 17, 18, 27, 28, 29, 30] do
    if m'.reg r != m.reg r then errs := s!"x{r} changed" :: errs
  if m'.sp != m.sp || m'.tp != m.tp then errs := "sp or tp changed" :: errs
  if let some c := B'.s.cc then
    if m'.z != c.eq || (m'.n != m'.v) != c.lt then errs := "cc" :: errs
  if m'.pc.toNat != base + 4 * code.length then errs := "pc" :: errs
  return errs

def bOp (name : String) (a : List Nat) : Option A64proof.BOp :=
  match name, a with
  | "bbox", [d, f] => some (.box d f)
  | "bar", [k, d, x, y] => some (.ar ([.add, .sub, .mul, .div].getD k .add) d x y)
  | "bitof", [d, v] => some (.itof d v)
  | "bsap", [d, v] => some (.sap d v)
  | "bsqrt", [d, v] => some (.sqrt d v)
  | "bfround", [d, v] => some (.fround d v)
  | "bf32load", [d, a, i] => some (.f32load d a i)
  | _, _ => none

/-- A new box: the start bitmap on or off, the operands' boxes in place. -/
def checkB (o : A64proof.BOp) (seed : UInt64) : List String := Id.run do
  let base := 0x400000
  let len := (A64proof.emitB 0 o).length
  let p := (A64proof.preB o).length + 1
  let code := A64proof.emitB ((len + 2 : Nat) - (p : Int)) o ++ [0, 0] ++ bitSub 0xE18
  let va : UInt64 := 0x200000000 + (rnd seed 40 % 0x8000) * 16
  let on := seed % 4 != 0
  let bm : UInt64 := 0x300000000; let pb : UInt64 := 0x200000000
  let m := { randA seed base with q := fun f => ⟨pickF seed f, rnd seed (f + 400)⟩ }
  let w (f : Nat → UInt8) (a : Nat) (v : UInt64) := write64 f (UInt64.ofNat a) v
  let mem := w (w (w m.mem 0x10000E00 (pb * 2)) 0x10000E18 (if on then bm * 2 else 0)) 0x10000E40 (0x310000000 * 2)
  let m := { m with mem := mem, reg := upd (upd m.reg 18 0x10000000) 24 va }
  let ba : UInt64 := 0x210000000; let bb : UInt64 := 0x210000100
  let m := match o with
    | .ar _ _ a b =>
      -- VA as an operand reads the 48 bytes at it, as they are
      let m := { m with mem := boxMem (boxMem m.mem ba (pickF seed 99)) bb (pickF seed 98) }
      let m := if a ≠ 17 then setReg m a (ba + 9) else m
      if b ≠ 17 ∧ b ≠ a then setReg m b (bb + 9) else m
    | .sqrt _ a | .fround _ a =>
      let m := { m with mem := boxMem m.mem ba (pickF seed 99) }
      if a ≠ 17 then setReg m a (ba + 9) else m
    | .f32load _ a i =>
      let k := rnd seed 43 % 9
      let m := { m with mem := writeN m.mem (ba + 16 + 4 * k) (dToS (pickF seed 99)) 4 }
      let m := if a ≠ 17 then setReg m a (ba + 9) else m
      if i ≠ 17 ∧ i ≠ a then setReg m i (2 * k) else m
    | _ => m
  let B : Mvmproof.Act := ⟨toS m, [], fun _ => none, [], none, 0, 0, [], fun f => some (m.q (vf f)).lo⟩
  let some B' := A64proof.stepB B o | return ["no step"]
  let stop := base + 4 * len
  let mut st : Option (A × List KEv) := some (m, [])
  for _ in List.range 400 do
    match st with
    | some (x, _) => if x.pc.toNat = stop then break
    | none => break
    st := st.bind fun x => runK (fun _ => { ret := 0, wr := fun _ => none }) code base 1 x
  let some (m', l) := st | return ["no run"]
  let mut errs : List String := if l.isEmpty then [] else ["the kernel was called"]
  if m'.pc.toNat != stop then errs := "pc" :: errs
  for v in List.range 20 do
    if alias o.dst == some v then continue
    if vregOf m' v != B'.s.reg v then errs := s!"V{v} {vregOf m' v} want {B'.s.reg v}" :: errs
  for f in List.range 32 do
    if f ≥ 2 && ((m'.q f).lo != (m.q f).lo || (m'.q f).hi != (m.q f).hi) then errs := s!"v{f} changed" :: errs
  for r in [14, 18, 27, 28, 29, 30] do
    if m'.reg r != m.reg r then errs := s!"x{r} changed" :: errs
  if m'.sp != m.sp || m'.tp != m.tp then errs := "sp or tp changed" :: errs
  for i in List.range 80 do
    let a := va.toNat + i - 16
    if m'.mem a != B'.s.mem a then errs := s!"mem {i} - 16" :: errs
  let g := (va - pb).toNat / 16
  for (t, k) in [(bm, true), ((0x310000000 : UInt64), false)] do
    for i in List.range 5 do
      let a := t.toNat + g / 8 + i - 2
      let want := if on && k && i = 2 then m.mem a ||| (1 <<< (g % 8)).toUInt8 else m.mem a
      if m'.mem a != want then errs := s!"bit byte {i}" :: errs
  return errs

def laneOp (name : String) (a : List Nat) : Option LaneOp :=
  match name, a with
  | "lunboxs", [d, v] => some (.unboxS d v)
  | "lloadd", [d, a, i] => some (.loadD d a i)
  | "lstored", [a, i, s] => some (.storeD a i s)
  | "lstores", [a, i, s] => some (.storeS a i s)
  | "lf32store", [a, i, v] => some (.f32store a i v)
  | _, _ => none

def checkLane (o : LaneOp) (code : List UInt32) (seed : UInt64) : List String := Id.run do
  let base := 0x400000
  let m := { randA seed base with q := fun f => ⟨pickF seed f, rnd seed (f + 400)⟩ }
  let ba : UInt64 := 0x210000000; let bb : UInt64 := 0x210000100
  let k := rnd seed 43 % 9
  let m := match o with
    | .unboxS _ v => setReg { m with mem := boxMem m.mem bb (pickF seed 99) } v (bb + 9)
    | .loadD _ a i | .storeD a i _ | .storeS a i _ => let m := setReg m a (ba + 9); if i ≠ a then setReg m i (2 * k) else m
    | .f32store a i v =>
      let m := setReg { m with mem := boxMem m.mem bb (pickF seed 99) } a (ba + 9)
      let m := if i ≠ a then setReg m i (2 * k) else m
      if v ≠ a ∧ v ≠ i then setReg m v (bb + 9) else m
  let B : Mvmproof.Act := ⟨toS m, [], fun _ => none, [], none, 0, 0, [], fun f => some (m.q (vf f)).lo⟩
  let some B' := stepLane B o | return ["no step"]
  let some (m', l) := runK (fun _ => { ret := 0, wr := fun _ => none }) code base code.length (m, []) | return ["no run"]
  let mut errs : List String := if l.isEmpty then [] else ["the kernel was called"]
  for v in List.range 20 do
    if vregOf m' v != B'.s.reg v then errs := s!"V{v} {vregOf m' v} want {B'.s.reg v}" :: errs
  for f in List.range 12 do
    if some (m'.q (vf f)).lo != B'.fp f then errs := s!"F{f} {(m'.q (vf f)).lo} want {B'.fp f}" :: errs
  for r in [12, 13, 14, 15, 18, 27, 28, 29, 30] do
    if m'.reg r != m.reg r then errs := s!"x{r} changed" :: errs
  if m'.sp != m.sp || m'.tp != m.tp then errs := "sp or tp changed" :: errs
  -- the bytes about where it reads or writes, wherever that is, and the array
  for (a, w) in (ba, 120) :: o.spans B.s do
    for j in List.range (w + 24) do
      let x := (a + UInt64.ofNat j - 12).toNat
      if m'.mem x != B'.s.mem x then errs := s!"mem {x}" :: errs
  if m'.pc.toNat != base + 4 * code.length then errs := "pc" :: errs
  return errs

def blkOp (name : String) (a : List Nat) : Option Mvmproof.BOp :=
  let o? : Option Mvmproof.BOp := match name, a with
    | "kmove", d :: di :: s :: si :: n :: k :: _ => some (.move d di s si n k)
    | "kfill", a :: i :: n :: v :: k :: _ => some (.fill a i n v k)
    | _, _ => none
  o?.filter fun o => decide (okBlk o)

/-- One thread, so the guard is passed over; the card routine two words after the template.  Both
objects are in the area with cards and may overlap either way.  Operands that share a register can
make a span that is none of ours: then nothing is run.  `none`: that; with 16 seeds or more, a template that never ran is printed (`NORUN`). -/
def checkBlk (o : Mvmproof.BOp) (seed : UInt64) : Option (List String) := Id.run do
  let base := 0x400000
  let len := (emitBlk 0 0 o).length
  let code := emitBlk 0 119 o ++ [0, 0] ++ cardSub
  let m := randA seed base
  let area : UInt64 := 0x200000000
  let d := area + 0x400 + (rnd seed 40 % 0x40) * 16 + 9
  let s := match rnd seed 41 % 4 with | 0 => d | 1 => d + 16 * (rnd seed 42 % 8) | 2 => d - 16 * (rnd seed 42 % 8) | _ => area + 0x2009
  let cnt := 2 * (rnd seed 43 % (if rnd seed 44 % 2 = 0 then 70 else 6))
  let ix (k : Nat) := 2 * (rnd seed k % 24)
  let f := write64 (write64 (write64 m.mem 0x10000CE0 cardsAt) 0x10000CE8 area) 0x10000CF0 64
  let f := write64 f 0x10000DB8 0
  let f := fun a => if cardsAt.toNat - 8 ≤ a ∧ a < cardsAt.toNat + 80 then 0xFF else f a
  let m := { m with reg := upd m.reg 18 0x10000000, mem := f }
  let m := match o with
    | .move vd di vs si n _ => setReg (setReg (setReg (setReg (setReg m n cnt) si (ix 46)) di (ix 45)) vs s) vd d
    | .fill a i n _ _ => setReg (setReg (setReg m n cnt) i (ix 45)) a d
    | .kern .. => m
  let S0 := toS m
  let (wa, wn) := o.wr S0.reg
  let (ra, rn) := o.rd S0.reg
  let inside (a : UInt64) (n : Nat) := n = 0 || (area ≤ a && a < area + 0x3000 && n < 0x400)
  if !(inside wa wn && inside ra rn) || wn > 0x400 then return none
  let S1 := Mvmproof.stepB S0 o
  let some m' := runTo code base (base + 4 * len) 9000 m | return some ["no run"]
  let mut errs : List String := []
  for v in List.range 20 do
    if vregOf m' v != S1.reg v then errs := s!"V{v} {vregOf m' v} want {S1.reg v}" :: errs
  for r in [18, 27, 28, 29] ++ (if o.barrier then [] else [30]) do
    if m'.reg r != m.reg r then errs := s!"x{r} changed" :: errs
  if m'.sp != m.sp || m'.tp != m.tp then errs := "sp or tp changed" :: errs
  for (a, n) in [(wa, wn), (ra, rn)] do
    if n > 0 then for j in List.range (n + 48) do
      let x := (a + UInt64.ofNat j - 24).toNat
      if m'.mem x != S1.mem x then errs := s!"mem {j} - 24" :: errs
  let lo := ((wa - area) >>> 9).toNat
  let hi := ((wa + UInt64.ofNat wn - 1 - area) >>> 9).toNat
  for k in List.range 80 do
    let b := m'.mem (cardsAt.toNat + k)
    let mine := o.barrier && wn > 0
    if mine && lo ≤ k && k ≤ hi && b != 0 then errs := s!"card {k} not marked" :: errs
    if b != 0xFF && !(mine && b = 0 && lo ≤ k + 1 && k ≤ hi + 1 && k < 64) then errs := s!"card {k} is {b}" :: errs
  if m'.pc.toNat != base + 4 * len then errs := "pc" :: errs
  return some errs

/-- `set-cenv` and `get-cenv`: x27 gets Vr, or Vr gets x27, and nothing else but x16 changes. -/
def checkCenv (set : Bool) (r : Nat) (code : List UInt32) (seed : UInt64) : List String := Id.run do
  let base := 0x400000
  let m := randA seed base
  let some m' := run code base code.length m | return ["no run"]
  let mut errs : List String := []
  for v in List.range 20 do
    if !set && alias r == some v then continue
    let w := if !set && v = r then m.reg 27 else vregOf m v
    if vregOf m' v != w then errs := s!"V{v} {vregOf m' v} want {w}" :: errs
  for q in [9, 10, 11, 12, 13, 14, 15, 17, 18, 28, 29, 30] do
    if m'.reg q != m.reg q then errs := s!"x{q} changed" :: errs
  if m'.reg 27 != (if set then vregOf m r else m.reg 27) then errs := "x27" :: errs
  if m'.sp != m.sp || (m'.n, m'.z, m'.c, m'.v) != (m.n, m.z, m.c, m.v) then errs := "sp or flags" :: errs
  if m'.pc.toNat != base + 4 * code.length then errs := "pc" :: errs
  return errs

/-! ## Frames

`fNAME N operands`: a template in a function of `N` slots.  Words only: what these do is proved
(`Proofs/Stack.lean`), and there is no one-instruction meaning in `Mvmproof.step` to compare with. -/

def pairs : List Nat → List (Nat × Nat)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []

def fWords (name : String) (a : List Nat) : Option (List UInt32) :=
  match a with
  | [] => none
  | n :: a => if h : n ≤ 256 then
      letI := Loc.of n h
      match name, a with
      | "fenter", [np] => some (prologueT ++ emitF (.enter np))
      | "fret", [] => some retT
      | "ftail", [] => some (tailT ++ [eB26 0])
      | "fcall", [] => some [eBl 0]
      | "fpush", [r] => some (emitF (.push r))
      | "fpop", [d] => some (emitF (.pop d))
      | "fcallind", [r] => some (callIndT r)
      | "fcallc", [pc, a] => some (callCT (((a / 4096 : Nat) : Int) - (pc / 4096 : Nat)) a)
      | "fgenabs", [x, y, e] => some (genT x y (loadImm 16 e) 0)
      | "fsetjmpv", [] => some (setjmpT (viaT 0xF90))
      | "flongjmpv", [] => some (longjmpT (viaT 0xF98))
      | "fclearv", [] => some (clearT (viaT 0xF98))
      | "fhmov", [d, s] => some (movHT d s)
      | "fhenter", np :: l => some (prologueT ++ enterHT (pairs l) (np - 4))
      | "fslotref", [d, i] => some (emitF (.slotRef d i))
      | "fslotset", [i, r] => some (emitF (.slotSet i r))
      | "fslotaref", [d, i] => some (emitF (.slotAref d i))
      | "fmov", [d, r] => some (emit (.mov d r))
      | "fadd", [d, x, y] => some (emit (.add d x y))
      | _, _ => none
    else none

def hex (e : List UInt32) : String :=
  toString ((e.take 30).map fun w => String.ofList (Nat.toDigits 16 w.toNat))

/-- One template: its words, then `seeds` random runs, until one differs.  (word mismatches,
behaviour failures) -/
def one (l : String) (words : List Nat) (e : List UInt32) (seeds : Nat) (run : Nat → List String) :
    IO (Nat × Nat) := do
  if e.map (·.toNat) != words then
    IO.println s!"WORDS {l.take 200}\n   lean: {hex e}"
    return (1, 0)
  for k in List.range seeds do
    let errs := run k
    if !errs.isEmpty then
      IO.println s!"BEHAVIOUR {l.take 80} seed {k}: {errs.take 4}"
      return (0, 1)
  return (0, 0)

def line (seeds n : Nat) (l : String) : IO (Nat × Nat) := do
  let parts := l.splitOn " : "
  let lhs := (parts.headD "").splitOn " "
  let words := ((parts.drop 1).headD "").splitOn " " |>.filter (· ≠ "") |>.map hexVal
  let name := lhs.headD ""
  let args := (lhs.drop 1).filterMap String.toNat?
  let sd (k : Nat) := UInt64.ofNat (k * 7919 + n)
  if name = "cardsub" then return ← one l words cardSub 0 fun _ => []
  if name = "bitsub" then return ← one l words (bitSub (args.headD 0)) 0 fun _ => []
  if let some e := fWords name args then return ← one l words e 0 fun _ => []
  if let some o := aOp name args then
    return ← one l words (if isCheck o then emitC o else emitA 0 0 o) seeds fun k => checkA o (sd k)
  if let some o := xOp name args then
    return ← one l words (emitX o) seeds fun k => checkX o (emitX o) (sd k)
  if let some o := fOp name args then
    return ← one l words (emitFp o) seeds fun k => checkF o (emitFp o) (sd k)
  if let some o := laneOp name args then
    return ← one l words (emitLane o) seeds fun k => checkLane o (emitLane o) (sd k)
  if let some o := blkOp name args then
    if o.barrier && args.getLast? != some 116 then
      IO.println s!"WORDS {l.take 200}\n   card target 116"
      return (1, 0)
    if seeds ≥ 16 && ((List.range seeds).filterMap fun k => checkBlk o (sd k)).isEmpty then IO.println s!"NORUN {l.take 40}"
    return ← one l words (emitBlk 0 0 o) seeds fun k => (checkBlk o (sd k)).getD []
  if let some o := bOp name args then
    return ← one l words (A64proof.emitB 0 o) seeds fun k => checkB o (sd k)
  if let ("xsetcenv", [r]) := (name, args) then return ← one l words (setCenvT r) seeds fun k => checkCenv true r (setCenvT r) (sd k)
  if let ("xgetcenv", [r]) := (name, args) then return ← one l words (getCenvT r) seeds fun k => checkCenv false r (getCenvT r) (sd k)
  if let some o := gOp name args then
    if args.getLast? != some (cardTarget o) then
      IO.println s!"WORDS {l.take 200}\n   card target {cardTarget o}"
      return (1, 0)
    return ← one l words (A64proof.emitG 0 0 o) seeds fun k => checkG o (sd k)
  if let some o := parseOp name args then
    return ← one l words (emit o) seeds fun k => check o (emit o) (sd k)
  IO.println s!"unparsed: {l.take 200}"
  return (1, 0)

def main (args : List String) : IO UInt32 := do
  let ls ← IO.FS.lines (args.headD "../gen/templates.txt")
  let seeds := (args.drop 1).head?.bind String.toNat? |>.getD 20
  let mut n := 0
  let mut bad := 0
  let mut beh := 0
  for l in ls do
    n := n + 1
    let (b, h) ← line seeds n l
    bad := bad + b
    beh := beh + h
  IO.println s!"{n} templates, {bad} word mismatches, {beh} behaviour failures"
  return if bad = 0 ∧ beh = 0 then 0 else 1
