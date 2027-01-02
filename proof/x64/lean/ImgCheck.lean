import Mvmproof.Check
import Mvmproof.Opt
import Mvmproof.Proofs.OptImg
import Mvmproof.CoBody
import Mvmproof.CoRowsIns
import Mvmproof.CoCatchBody
import Mvmproof.CoSymBody
import Mvmproof.CollEntry
import Mvmproof.CollLoop
import Mvmproof.CollRoots
import Mvmproof.CollSwap
import Mvmproof.CollBare
import Mvmproof.Park
import Mvmproof.Raise
import Std.Data.HashMap

/-!
# `imgcheck DUMP`   (also writes `DUMP.flow`)

Reads `DUMP.txt` and `DUMP.bin` (`bin/dump-image`: every instruction of a CLI build's
translation and its native code), makes the `Img`, and runs `Img.placedB`: exit 0 when it is
true, so `Placed` holds for the image (`Img.placedB_sound`).  An opcode the spec does not have
becomes `.other`; the counts of those are printed.  When the check fails, the functions and
instructions at fault are listed.
The bodies in `CoBody.lean`, `CoEntryBody.lean`, `CoBindBody.lean`, `CoProgvBody.lean`, `CoCatchBody.lean` and `CoSymBody.lean`, which the proofs about coroutines are about, and the parts of `%co-entry` in `CoEntryBody.lean` and `CoRowsIns.lean`
are compared with the image's, and so are the pieces of the collector, `park` and the heap-exhausted routine, which are bytes (of a kernel for bare metal the whole collector, `colB`, which is all that is compared there); and that every check's second call goes to that routine.
-/
open Mvmproof

deriving instance DecidableEq for Ins

/-- One `i` line: opcode, operands, the bytecode position after it, its native start and end. -/
structure Raw where
  opc : Nat
  args : List Int
  next : Nat
  a : Nat
  b : Nat
  deriving Inhabited

/-- One `f` line. -/
structure FRaw where
  off : Nat
  len : Nat
  n : Nat
  ent : Nat
  obj : Nat
  name : String
  deriving Inhabited

deriving instance Inhabited for Ins

instance (o : FpOp) : Decidable o.ok := by
  cases o <;> (simp only [FpOp.ok, okReg]; infer_instance)
instance (o : CpuOp) : Decidable o.ok := by
  cases o <;> (simp only [CpuOp.ok, okReg]; infer_instance)
instance (o : BOp) : Decidable o.ok := by
  cases o <;> (simp only [BOp.ok, okReg]; infer_instance)
instance (o : COp) : Decidable o.ok := by unfold COp.ok okReg; infer_instance
deriving instance Inhabited for FnI

def w64 (i : Int) : UInt64 := UInt64.ofNat (i % 2^64).toNat
def w32 (i : Int) : UInt32 := UInt32.ofNat (i % 2^32).toNat

/-- The instruction; `tgt` takes a branch's bytecode target to an instruction, `fn` a call's to
a function, `lit` an instruction's start to the word the image put in its `movabs` (a
`:li-const`'s constant, `DUMP.pat`). -/
def insOf0 (tgt fn : Int → Option Nat) (lit : Nat → Option UInt64) (ex : Bool) (r : Raw) : Ins :=
  let other := Ins.other r.opc
  let fp (o : FpOp) : Ins := if o.ok then .fp o else other
  let blk (o : BOp) : Ins := if o.ok then .blk o else other
  let cpu (o : CpuOp) : Ins := if o.ok then .cpu o else other
  let br (o : Op) (d : Int) : Ins := match tgt (r.next + d) with | some t => .br o t | none => other
  if r.args.isEmpty || r.args.all (0 ≤ ·) then
    match r.opc, r.args.map Int.toNat with
    | 0x02, [0x302] => .tls .fence
    | 0x02, [c] => if c < 0x100 then .fr (.enter c) else if 0x8000 ≤ c then .fr (.enter (c % 0x100))
                   else if c < 0x300 then .skip false else if c = 0x530 then .copyArgs
                   else if c = 0x510 then .setjmp else if c = 0x511 then .longjmp else if c = 0x512 then .clearH
                   else if c = 0x300 then .serial else if c = 0x500 then .exit
                   else if c = 0x502 then .sys .three else if c = 0x50B then .sys .six
                   else if c = 0x504 then .sys .mapS else if c = 0x503 then .sys .raw
                   -- the instruction-cache flush and the page free of the JIT: nothing to do on x64
                   else if c = 0x533 || c = 0x534 then .skip true
                   else if c = 0x532 then .callInd true 0
                   else if c = 0x311 then .trap .hz else if c = 0x531 then .trap .page
                   else if c = 0x542 then .trap (.safe false) else if c = 0x543 then .trap (.safe true)
                   else if c = 0x310 then .cpu (.clock true) else if c = 0x520 then .signals else if c = 0x540 then .clone
                   -- the collector's entry; `int 0x30`, for bare metal
                   else if c = 0x544 then .stop .collect else if c = 0x400 then .stop (.trap 0x400) else other
    | 0x00, [] => .skip true
    | 0xA2, [] => .stop .hlt
    | 0xA3, [] => .stop .cli
    | 0xA4, [] => .stop .sti
    | 0xBC, [n] => if n < 256 then .tls (.setNargs n) else other
    | 0xB8, [n] => if n < 256 then .tls (.setMv n) else other
    | 0xBD, [d] => if d < 20 then .tls (.getNargs d) else other
    | 0xA5, [d, off] => if d < 20 && off < 65536 then .tls (.cpuRef d off) else other
    | 0xA6, [off, v] => if v < 20 && off < 65536 then .tls (.cpuSet off v) else other
    | 0x93, [d, a, v] => if d < 20 && a < 20 && v < 20 then .tls (.xchg d a v) else other
    | 0x72, [] => .tls .fence
    | 0xB7, [d, s] => if d < 20 && s < 20 then .tls (.sapAddr d s) else other
    | 0xB0, [d, a] => if d < 20 && a < 20 then .op (.sapNew d a) else other
    | 0x94, [d, di, s, si, n, k] => blk (.move d di s si n k)
    | 0x95, [a, i, n, v, k] => blk (.fill a i n v k)
    | 0x96, [d, s, i, v, n, 5] => cpu (.id true d s i v n)
    | 0x96, [d, s, i, v, n, 6] => cpu (.id false d s i v n)
    | 0x96, [d, s, i, v, n, 3] => let o : COp := ⟨false, d, s, i, v, n⟩; if o.ok then .crypt o else other
    | 0x96, [d, s, i, v, n, 4] => let o : COp := ⟨true, d, s, i, v, n⟩; if o.ok then .crypt o else other
    | 0x96, [d, s, i, v, n, k] => blk (.kern d s i v n k)
    -- a spilled vreg is loaded into RAX first, over VR
    | 0x8A, [r] => if r < 9 || (16 ≤ r && r < 20) then .skip true else other
    | 0x10, [d, s] => if d < 20 && s < 20 then .op (.mov d s) else if d < 20 && s = 21 && !spilled d then .fr (.frameAddr d) else other
    | 0x11, [d, i] => if d < 20 then .op (.li d (UInt64.ofNat i)) else other
    | 0x14, [d, _] => match lit r.a with | some w => if d < 20 then .var .none (.li d w) else other | none => other
    | 0x12, [s] => if s < 20 then .fr (.push s) else other
    | 0x13, [d] => if d < 20 then .fr (.pop d) else other
    | 0x61, [d, o, i] => if d < 20 && o < 20 then .op (.objRef d o i) else if d < 20 && o = 21 then .fr (.slotRef d i) else other
    | 0x62, [o, i, s] => if s < 20 && o < 20 then .op (.objSet o i s) else if s < 20 && o = 21 then .fr (.slotSet i s) else other
    | 0x65, [d, o, i] => if d < 20 && o < 20 && i < 20 then .op (.aref d o i)
                         else if d < 20 && o = 21 && i < 20 then .fr (.slotAref d i) else other
    | 0x80, [t] => match fn t with | some g => .call g | none => other
    | 0x81, [r] => if r < 20 then .callInd false r else other
    | 0x92, [] => .yield
    | 0x90, [q] => if q < 20 then .saveCtx q else other
    | 0x91, [q] => if q < 20 then .restoreCtx q else other
    | 0xAE, [d, a, b] => if d < 20 && a < 20 && b < 20 then .chk .add d a b else other
    | 0xAF, [d, a, b] => if d < 20 && a < 20 && b < 20 then .chk .sub d a b else other
    | 0xAD, [d, a, b] => if d < 20 && a < 20 && b < 20 then .chk .mul d a b else other
    | 0xA7, [d, t] => match fn t with | some g => if d < 20 then .fnAddr d g else other | none => other
    | 0xBA, [q] => if q < 20 then .setCenv q else other
    | 0xBB, [d] => if d < 20 then .getCenv d else other
    | 0x82, [] => .ret
    | 0x83, [t] => match fn t with | some g => .tail g | none => other
    | 0x89, [] => .op .gcCheck
    | 0x8C, [n] => .op (.gcCheckN n ex)
    | 0x8D, [r, k] => if r < 20 then .op (.gcCheckR r k ex) else other
    | 0x60, [d, n, st] => if d < 20 then .op (.allocObj d n st) else other
    | 0x33, [a, i] => if a < 20 then .op (.cmpImm a (UInt32.ofNat i)) else other
    | 0x34, [a, i] => if a < 20 then .op (.testImm a (UInt32.ofNat i)) else other
    | 0x47, [s, d] => if s < 20 then br (.bnull s) d else other
    | 0x48, [s, d] => if s < 20 then br (.bnnull s) d else other
    | 0x40, [d] => br .br d | 0x41, [d] => br .beq d | 0x42, [d] => br .bne d | 0x43, [d] => br .blt d
    | 0x44, [d] => br .bge d | 0x45, [d] => br .ble d | 0x46, [d] => br .bgt d | 0xC7, [d] => br .bvs d
    | 0x2B, [d, s, n] => if d < 20 && s < 20 then .op (.shl d s n) else other
    | 0x2C, [d, s, n] => if d < 20 && s < 20 then .op (.shr d s n) else other
    | 0x2D, [d, s, n] => if d < 20 && s < 20 then .op (.sar d s n) else other
    | 0x2F, [d, s, c] => if d < 20 && s < 20 && c < 20 then .op (.shlv d s c) else other
    | 0x32, [d, s, c] => if d < 20 && s < 20 && c < 20 then .op (.sarv d s c) else other
    | 0x70, [d, a, w] =>
      if d < 20 && a < 20 && w < 4 then .op (.load d a w)
      else if d < 20 && a < 20 && w < 8 then .tls (.load d a (w - 4)) else other
    | 0x71, [a, s, w] =>
      if a < 20 && s < 20 && w < 4 then .op (.store a s w)
      else if a < 20 && s < 20 && w < 8 then .tls (.store a s (w - 4)) else other
    | 0x88, [d] => if d < 20 then .op (.allocCons d) else other
    | 0xE1, [d, s] => fp (.mov d s)
    | 0xFA, [d, hi, lo] => fp (.li d (UInt64.ofNat (hi % 2^32 * 2^32 + lo % 2^32)))
    | 0xF1, [d, v] => fp (.itof d v)
    | 0xEB, [d, v] => fp (.unbox d v)
    | 0xED, [d, a, b] => fp (.ar .add d a b) | 0xEE, [d, a, b] => fp (.ar .sub d a b)
    | 0xEF, [d, a, b] => fp (.ar .mul d a b) | 0xF0, [d, a, b] => fp (.ar .div d a b)
    | 0xEC, [v, f] => fp (.box v f)
    | 0xBE, [d, a, b] => fp (.arB .add d a b) | 0xBF, [d, a, b] => fp (.arB .sub d a b)
    | 0xC0, [d, a, b] => fp (.arB .mul d a b) | 0xC1, [d, a, b] => fp (.arB .div d a b)
    | 0xC2, [d, v] => fp (.itofB d v) | 0xC3, [d, v] => fp (.ftoi d v)
    | 0xF5, [d, s, 1] => fp (.abs d s) | 0xF8, [v, f, 5] => fp (.toi v f) | 0xF9, [d, v] => fp (.scale d v)
    | 0xCC, [d, o, i] => fp (.refS d o i) | 0xCD, [o, i, v] => fp (.setS o i v)
    | 0xCE, [d, o, i] => fp (.loadS d o i) | 0xCF, [o, i, v] => fp (.storeS o i v)
    | 0xD0, [d, v] => fp (.roundS d v) | 0xF4, [d, v] => fp (.sqrt d v) | 0xD1, [d, v] => fp (.unboxS d v)
    | 0xD4, [o, i, f] => fp (.laneSt true o i f)
    | 0x98, [d, o, i] => fp (.laneLd d o i) | 0x99, [o, i, f] => fp (.laneSt false o i f)
    | 0xF2, [v, a, b] => fp (.cmp false v a b) | 0xF3, [v, a, b] => fp (.cmp true v a b)
    | opc, args => if args.all (· < 20) then
        match opc, args with
        | 0x20, [d, a, b] => .op (.add d a b) | 0x21, [d, a, b] => .op (.sub d a b)
        | 0x22, [d, a, b] => .op (.mul d a b) | 0x23, [d, a, b] => .op (.div d a b)
        | 0x24, [d, a, b] => .op (.mod d a b) | 0x25, [d, s] => .op (.neg d s)
        | 0x26, [d] => .op (.inc d) | 0x27, [d] => .op (.dec d)
        | 0x28, [d, a, b] => .op (.band d a b) | 0x29, [d, a, b] => .op (.bor d a b)
        | 0x2A, [d, a, b] => .op (.bxor d a b)
        | 0x30, [a, b] => .op (.cmp a b) | 0x31, [a, b] => .op (.test a b)
        | 0x50, [d, s] => .op (.car d s) | 0x51, [d, s] => .op (.cdr d s)
        | 0x52, [d, a, b] => .op (.cons d a b) | 0x53, [d, s] => .op (.setcar d s) | 0x54, [d, s] => .op (.setcdr d s)
        | 0x55, [d, s] => .op (.consp d s) | 0x56, [d, s] => .op (.atom d s)
        | 0x63, [d, s] => .op (.objTag d s) | 0x64, [d, s] => .op (.objSubtag d s)
        | 0x66, [o, i, s] => .op (.aset o i s) | 0x67, [d, s] => .op (.arrayLen d s)
        | 0x68, [d, n] => .op (.allocVec .array d n) | 0xB9, [d, n] => .op (.allocVec .string d n)
        | 0xC8, [d, n] => .op (.allocVec .u8 d n) | 0xCB, [d, n] => .op (.allocVec .f32 d n)
        | 0xC5, [d, a, b] => .op (.adds d a b) | 0xC6, [d, a, b] => .op (.subs d a b)
        | 0xC9, [d, o, i] => .op (.u8ref d o i) | 0xCA, [o, i, v] => .op (.u8set o i v)
        | _, _ => other
      else other
  else match r.opc, r.args with
    | 0x11, [d, i] => .op (.li d.toNat (w64 i))
    | 0x33, [a, i] => .op (.cmpImm a.toNat (w32 i))
    | 0x34, [a, i] => .op (.testImm a.toNat (w32 i))
    | 0x47, [s, d] => br (.bnull s.toNat) d
    | 0x48, [s, d] => br (.bnnull s.toNat) d
    | 0x40, [d] => br .br d | 0x41, [d] => br .beq d | 0x42, [d] => br .bne d | 0x43, [d] => br .blt d
    | 0x44, [d] => br .bge d | 0x45, [d] => br .ble d | 0x46, [d] => br .bgt d | 0xC7, [d] => br .bvs d
    | 0xFA, [d, hi, lo] => fp (.li d.toNat (UInt64.ofNat ((hi % 2^32).toNat * 2^32 + (lo % 2^32).toNat)))
    | _, _ => other

/-- On bare metal: the system calls and what is made of them have no spec (the kernel's have other code, or none), `trap #x0311` is
0, the clock is `rdtsc`, the page allocator's region is in its code, a function that is nowhere in the image has NIL's word for its
address, and no write barrier has code (there are no cards). -/
def insOf (bare : Bool) (code : Array UInt8) (tgt fn : Int → Option Nat) (lit : Nat → Option UInt64) (ex : Bool) (r : Raw) : Ins :=
  let i := insOf0 tgt fn lit ex r
  if !bare then i else
  let w (o : Nat) : UInt32 := UInt32.ofNat ((List.range 4).foldr (fun k n => n * 256 + (code.getD (r.a + o + k) 0).toNat) 0)
  match i with
  | .sys _ | .serial | .exit | .signals | .clone => .other (0x1000 + ((r.args.headD 0).toNat))
  | .trap .hz => .trap .noHz
  | .trap .page => .trap (.pageB (w 25) (w 37))
  | .cpu (.clock _) => .cpu (.clock false)
  | .other 0xA7 => match r.args.map Int.toNat with
    | [d, 0xFFFFFFF0] => if d < 20 then .var .none (.li d nilWord) else i
    | _ => i
  | .other 0x8A => .skip true
  | i => i

def parseI (l : String) : Option Raw := do
  let w := l.splitOn " "
  let rec go : List String → List Int → Option (List Int × List String)
    | ">" :: r, acc => some (acc.reverse, r)
    | x :: r, acc => do go r ((← x.toInt?) :: acc)
    | [], _ => none
  let (nums, rest) ← go (w.drop 1) []
  let opc :: args := nums | none
  let [n, "@", a, b] := rest | none
  pure ⟨opc.toNat, args, ← n.toNat?, ← a.toNat?, ← b.toNat?⟩

def parseF (l : String) : Option FRaw := do
  let _ :: o :: len :: n :: e :: ob :: name := l.splitOn " " | none
  pure ⟨← o.toNat?, ← len.toNat?, ← n.toNat?, ← e.toNat?, ← ob.toNat?, " ".intercalate name⟩

/-- Function `F`, its instructions the ones in `rs` from index `i`. -/
def mkFn (rs : Array Raw) (fnAt : Std.HashMap Nat Nat) (lit : Std.HashMap Nat UInt64) (code : Array UInt8) (bare ex : Bool) (base : Nat) (F : FRaw) (i : Nat) : FnI := Id.run do
  let mut j := i
  let mut posOf : Std.HashMap Nat Nat := {}
  let mut pos := F.off
  while j < rs.size && pos < F.off + F.len do
    posOf := posOf.insert pos (j - i)
    pos := rs[j]!.next
    j := j + 1
  let body := (rs.extract i j).map (insOf bare code (fun p => posOf[p.toNat]?) (fun p => fnAt[p.toNat]?) (fun a => lit[a]?) ex)
  let adr := (rs.extract i j).map (base + ·.a)
  pure ⟨F.n, base + F.ent, base + F.obj, body, adr.push (base + (if j = i then F.obj else rs[j-1]!.b))⟩

def hex2 (n : Nat) : String := let d := Nat.toDigits 16 n; String.ofList (if d.length < 2 then '0' :: d else d)

/-! ## The rules of `Runs`, per function

A forward analysis: at each instruction, which vregs and frame slots may hold nothing the
program put there, and how deep the operand stack is.  It is a report, not a proof: it looks for
reads `Runs` gives no meaning.  A function in `noReturn` ends the path.  For opcodes without a spec, `roles` says what they read and
write; the ones not in it count as touching nothing. -/

instance (o : Op) : Decidable o.ok := by
  cases o <;> (simp only [Op.ok, okReg]; infer_instance)

structure Flow where
  /-- bit `v`: vreg `v` may be unknown -/
  k : UInt32
  /-- bit `i`: slot `i` may be unwritten -/
  slots : Nat
  /-- the operand stack, top first: whether each word may be unknown -/
  stk : List Bool
  /-- bit `f`: FP vreg `f` may hold no double the spec knows; bit `12 + f`: no single -/
  fp : UInt32
  deriving BEq, Inhabited

def fpAll : UInt32 := 0xFFFFFF
/-- FP vreg `d` holds a known double, or not; a known single, or not. -/
def fpSet (x : UInt32) (d : Nat) (dbl sgl : Bool) : UInt32 :=
  let put (x : UInt32) (n : Nat) (ok : Bool) : UInt32 := let b : UInt32 := 1 <<< n.toUInt32; if ok then x &&& ~~~b else x ||| b
  put (put x d dbl) (d + 12) sgl

def kOf (k : UInt32) : Nat → Bool := fun v => v < 32 && (k >>> v.toUInt32) &&& 1 == 1
def ofK (f : Nat → Bool) : UInt32 := (List.range 20).foldl (fun k v => if f v then k ||| (1 <<< v.toUInt32) else k) 0

/-- What an opcode without a spec reads and writes (vregs). -/
def roles (r : Raw) : List Nat × List Nat :=
  match r.opc, r.args.map Int.toNat with
  | 0x14, d :: _ | 0x15, d :: _ | 0x16, d :: _ | 0xA7, d :: _ | 0xBB, d :: _ | 0xBD, d :: _ | 0xA5, d :: _ | 0xA0, d :: _
  | 0xEC, d :: _ | 0xD2, d :: _ | 0xF2, d :: _ | 0xF3, d :: _ | 0xF7, d :: _ | 0xF8, d :: _ => ([], [d])
  | 0xBA, s :: _ | 0x8A, s :: _ | 0xEB, _ :: s :: _ | 0xF1, _ :: s :: _ | 0xD1, _ :: s :: _ | 0xA6, _ :: s :: _ => ([s], [])
  | 0xAD, [d, a, b] | 0xAE, [d, a, b] | 0xAF, [d, a, b] | 0xBE, [d, a, b] | 0xBF, [d, a, b] | 0xC0, [d, a, b] | 0xC1, [d, a, b]
  | 0xC9, [d, a, b] | 0xCC, [d, a, b] | 0xCE, [d, a, b] | 0x93, [d, a, b] | 0x2F, [d, a, b] | 0x32, [d, a, b]
  | 0xB1, [d, a, b] | 0xB2, [d, a, b] | 0xB3, [d, a, b] => ([a, b], [d])
  | 0xCA, [a, b, c] | 0xCD, [a, b, c] | 0xCF, [a, b, c] | 0xB4, [a, b, c] | 0xB5, [a, b, c] | 0xB6, [a, b, c] => ([a, b, c], [])
  | 0xC2, [d, s] | 0xC3, [d, s] | 0xF4, [d, s] | 0xD0, [d, s] | 0xB0, [d, s] | 0xB7, [d, s] => ([s], [d])
  | 0x10, [d, s] => ([s], [d])
  | 0x2E, d :: s :: _ | 0x35, d :: s :: _ | 0x36, d :: s :: _ | 0x37, d :: s :: _ | 0x38, d :: s :: _ => ([s], [d])
  | 0xC4, [a, b] => ([a, b], [])
  | 0x90, [r] => ([r], [r])
  | 0x91, [r] => ([r], [])
  | 0x02, [0x543] | 0x02, [0x544] => ([], [0])   -- the result is in V0
  | 0x02, _ => ([], [16])
  | 0x96, d :: a :: b :: c :: e :: _ => ([a, b, c, e], [d])
  | 0x94, a :: b :: c :: d :: e :: _ => ([a, b, c, d, e], [])
  | 0x95, a :: b :: c :: d :: _ => ([a, b, c, d], [])
  | _, _ => ([], [])

/-- The effect, and the rules broken. -/
def flowStep (n : Nat) (x : Flow) (i : Ins) (r : Raw) : Flow × List String :=
  let K := kOf x.k
  let rd (us : List Nat) := us.filterMap fun v => if v < 20 && K v then some s!"read V{v}" else none
  match i with
  | .op (.mov d s) =>
    ({ x with k := ofK fun v => kAfter (.mov d s) K v || (v == d && K s) }, if K s then ["mov of unknown"] else [])
  | .op o | .br o _ | .var _ o =>
    ({ x with k := ofK (kAfter o K) }, rd (uses o) ++ (if o.ok then [] else ["not ok"]))
  | .chk ck d a b =>
    ({ x with k := ofK (kAfter (chkOp ck d a b) K) }, rd [a, b] ++ (if (chkOp ck d a b).ok then [] else ["not ok"]))
  | .fr o =>
    let x' := { x with k := ofK (kF K ⟨⟨fun _ => 0, none, none, fun _ => 0⟩, [], fun _ => none, [], none, 0, 0, [], fun _ => none, ⟨0, 0⟩⟩ o) }
    let bad := rd (usesF o)
    match o with
    | .push r => ({ x' with stk := K r :: x.stk }, [])
    | .pop d => ({ x' with stk := x.stk.drop 1, k := x'.k ||| ofK fun v => (v == d && x.stk.headD false) },
        bad ++ if x.stk.isEmpty then ["pop of nothing"] else [])
    | .slotRef _ i => (x', bad ++ (if x.slots.testBit i then ["read slot"] else []) ++ if i < n then [] else ["slot outside"])
    | .slotSet i r =>
      let s := if x.slots.testBit i then x.slots - 2 ^ i else x.slots
      ({ x' with slots := if K r then s + 2 ^ i else s },
        if i < n then [] else ["slot outside"])
    | .slotAref _ _ | .frameAddr _ => (x', bad)
    | .enter np => ({ x' with slots := (List.range np).foldl (fun s i => if 4 ≤ i && s.testBit i then s - 2 ^ i else s) x.slots },
        if np ≤ n then bad else bad ++ ["enter outside"])
  | .call _ | .tail _ => ({ x with k := ofK (kBack K fun _ => false), fp := fpAll }, [])
  | .callInd _ q => ({ x with k := ofK (kBack (indK q K) fun _ => false), fp := fpAll }, rd [q])
  | .ret => (x, rd [16])
  | .skip _ => (x, [])
  | .tls o => ({ x with k := ofK (kT o K) }, rd o.uses)
  | .blk o => ({ x with k := ofK (kB o K) }, rd o.uses)
  | .crypt o => ({ x with k := ofK (kCr o K) }, rd o.uses)
  | .fnAddr d _ => ({ x with k := ofK (kFn d K) }, [])
  | .yield => (x, [])
  | .setCenv q => ({ x with k := ofK fun v => K v || spilled q && v == 16 }, rd [q])
  | .getCenv d => ({ x with k := ofK (kAfter (.li d 0) K) }, [])
  -- the caller's pushed arguments to the slots from 4 on (to slot 120)
  | .copyArgs => ({ x with k := ofK (fun v => K v || v == 2 || v == 5 || v == 6 || v == 16), slots := x.slots % 16 },
      if 121 ≤ n then [] else ["copy outside"])
  -- the way in (VR NIL); `flowFn` adds the landings
  | .setjmp => ({ x with k := ofK (fun v => K v && v != 16), fp := fpAll }, [])
  | .longjmp => (x, [])
  -- the way on (Vq 0); `flowFn` adds the way back in
  | .saveCtx q => ({ x with k := ofK (kSave q K) }, rd [q, 4])
  | .restoreCtx q => (x, rd [q])
  | .clearH => ({ x with fp := fpAll }, [])
  | .sys k => ({ x with k := ofK (fun v => K v && v != 0 && v != 16), fp := fpAll }, rd (List.range k.nargs))
  | .serial => ({ x with k := ofK (fun v => K v || v == 0 || v == 16), fp := fpAll }, rd [0])
  | .exit => (x, rd [0])
  | .trap o => ({ x with k := ofK (kTr o K) }, rd o.uses)
  | .cpu o => ({ x with k := ofK (kCpu o K), fp := fpAll }, rd o.uses)
  | .stop o => ({ x with k := ofK (kStop o K) }, [])
  | .clone => ({ x with k := ofK (kClone K), fp := fpAll }, rd [0, 1, 2])
  | .signals => ({ x with k := ofK (fun v => (K v || v == 16) && v != 0), fp := fpAll }, rd [19])
  | .fp o =>
    let bad f := (x.fp >>> f.toUInt32) &&& 1 == 1
    let fp := match o with
      | .mov d s => fpSet x.fp d (!bad s) (!bad (s + 12))
      | .li d _ | .itof d _ | .ar _ d _ _ | .unbox d _ | .abs d _ | .scale d _ | .laneLd d _ _ => fpSet x.fp d true false
      | .unboxS d _ => fpSet x.fp d false true
      | .cmp .. | .box .. | .arB .. | .itofB .. | .ftoi .. | .toi .. | .refS .. | .setS .. | .loadS .. | .storeS .. | .roundS .. | .sqrt ..
      | .laneSt .. => x.fp
    ({ x with k := ofK (kFp o K), fp := fp }, rd o.uses ++ (o.usesX.filterMap fun f => if bad f then some s!"read F{f}" else none) ++
      o.usesS.filterMap fun f => if bad (f + 12) then some s!"read F{f} (single)" else none)
  | .other _ =>
    let (us, ds) := roles r
    let ds' := ds.filter (· < 20)
    -- the FP opcodes without a spec: their first operand may be an FP register they set, to what the spec does not know
    let fp := match r.opc, r.args.map Int.toNat with
      | 0xD3, d :: _ | 0xD5, d :: _ | 0xD6, d :: _ | 0xD7, d :: _ | 0xD8, d :: _ | 0xD9, d :: _ | 0xDB, d :: _
      | 0xDC, d :: _ | 0xDD, d :: _ | 0xDE, d :: _ | 0xDF, d :: _ | 0xE0, d :: _ | 0xF5, d :: _ | 0xF6, d :: _ | 0xFB, d :: _
        => if d < 12 then fpSet x.fp d false false else x.fp
      -- these leave a double
      | 0xF9, d :: _ | 0xFD, d :: _ => if d < 12 then fpSet x.fp d true false else x.fp
      | _, _ => x.fp
    ({ x with k := ofK (fun v => (K v || (v == 16 && ds'.any spilled)) && !ds'.contains v), fp := fp }, rd us ++
      -- `fpd-box` and `fpd-scale` read a double
      match r.opc, r.args.map Int.toNat with
      | 0xEC, [_, f] | 0xF9, f :: _ => if (x.fp >>> f.toUInt32) &&& 1 == 1 then [s!"read F{f}"] else []
      | _, _ => [])

def succs (F : FnI) (pc : Nat) : List Nat :=
  match F.body[pc]? with
  | some (.br .br t) => [t]
  | some (.br _ t) => [pc + 1, t]
  | some .ret | some (.tail _) | some .longjmp | some (.restoreCtx _) | some .exit | some (.stop _) | none => []
  | _ => if pc + 1 < F.body.size then [pc + 1] else []

def joinF (z y : Flow) : Flow :=
  ⟨z.k ||| y.k, z.slots ||| y.slots, if z.stk.length = y.stk.length then z.stk.zipWith (· || ·) y.stk else z.stk, z.fp ||| y.fp⟩

/-- A longjmp's landing after the setjmp at state `x`, the owner having left it at state `t` (a
call or a longjmp of its own): V4 as at the setjmp, VR known (T), VA, VL and VN known (the
thrower's, taken as known as after a call), the spill slots, frame slots and the words up to the
setjmp's depth as at `t`, the other vregs unknown (`Act.land`, `kLand`). -/
def landF (x t : Flow) : Flow :=
  let K := kOf x.k
  let Kt := kOf t.k
  ⟨ofK fun v => if v = 4 then true else if v = 16 then false else if spilled v then Kt v else if 17 ≤ v then false else true,
    t.slots, if x.stk.length ≤ t.stk.length then t.stk.drop (t.stk.length - x.stk.length) else x.stk.map fun _ => true, fpAll⟩

/-- A switch back to the `save-ctx q` at state `x`, the activation having left at state `t` (a call or
a `restore-ctx` of its own): V4, VA, VL, VN and Vq known, the spill slots, frame slots and the words up
to the save's depth as at `t`, the other vregs unknown (`Act.back2`, `kBack2`). -/
def backF (q : Nat) (x t : Flow) : Flow :=
  let Kt := kOf t.k
  ⟨ofK fun v => (kBack2 Kt v || v == 16) && v != q, t.slots,
    if x.stk.length ≤ t.stk.length then t.stk.drop (t.stk.length - x.stk.length) else x.stk.map fun _ => true, fpAll⟩

/-- The calls and `restore-ctx`s that can be reached from `pc`: where the activation can have left when
it is switched back to there. -/
def leaves (stop : Nat → Bool) (F : FnI) (pc : Nat) : List Nat := Id.run do
  let mut seen : Array Bool := Array.replicate F.body.size false
  let mut work := [pc]
  let mut out : List Nat := []
  while true do
    let q :: rest := work | break
    work := rest
    if q < F.body.size && !seen[q]! then
      seen := seen.set! q true
      match F.body[q]! with
      | .call g => out := q :: out; unless stop g do work := (q + 1) :: work
      | .callInd .. | .restoreCtx _ => out := q :: out; work := succs F q ++ work
      | _ => work := succs F q ++ work
  return out

/-- The states at the calls and longjmps a longjmp to the handler that the setjmp at `pc` (at
state `x`) arms can come out of: a forward analysis from the way in, the handler depth counted,
to the clear-handlers that disarm it.  On the way in VR is NIL: the vregs known to be NIL (VR,
and the ones a `mov` copies it to, up to the next other instruction) take a `bnull`/`bnnull` on
them the NIL way only, so the catch code after a setjmp is not part of the way in.  The landings
of the setjmps inside are left out. -/
def regionThrows (stop : Nat → Bool) (F : FnI) (rs : Array Raw) (i0 pc : Nat) (x : Flow) : List Flow := Id.run do
  if F.body.size ≤ pc + 1 then return []
  let (y0, _) := flowStep F.n x F.body[pc]! rs[i0 + pc]!
  let mut st : Array (Option (Flow × Nat × List Nat)) := Array.replicate F.body.size none
  st := st.set! (pc + 1) (some (y0, 1, [16]))
  let mut work := [pc + 1]
  while true do
    let q :: rest := work | break
    work := rest
    let some (x, d, nl) := st[q]! | continue
    let (y, _) := flowStep F.n x F.body[q]! rs[i0 + q]!
    let d' := match F.body[q]! with | .setjmp => min (d + 1) 600 | .clearH => d - 1 | _ => d
    let nl' := match F.body[q]! with
      | .setjmp => [16]
      | .op (.mov a b) => if nl.contains b then a :: nl.erase a else nl.erase a
      | .br (.bnull _) _ | .br (.bnnull _) _ => nl
      | _ => []
    let dead := match F.body[q]! with | .call g => stop g | _ => false
    let ts : List Nat := if dead || d' = 0 then [] else match F.body[q]! with
      | .br (.bnull a) t => if nl.contains a then [t] else succs F q
      | .br (.bnnull a) _ => if nl.contains a then [q + 1] else succs F q
      | _ => succs F q
    for t in ts do
      if t < F.body.size then
        match st[t]! with
        | none => st := st.set! t (some (y, d', nl')); work := t :: work
        | some (z, e, nz) =>
          let w := joinF z y
          let nw := nz.filter nl'.contains
          if w != z || e < d' || nw.length != nz.length then
            st := st.set! t (some (w, max e d', nw)); work := t :: work
  let mut out : List Flow := []
  for q in [0:F.body.size] do
    if let some (t, d, _) := st[q]! then
      match F.body[q]! with
      | .call _ | .callInd .. => out := t :: out
      | .longjmp => if d = 1 then out := t :: out
      | _ => pure ()
  return out

/-- Vregs known on entry: the arguments the FRAME-ENTER names, and VA, VL, VN. -/
def flowFn (stop : Nat → Bool) (F : FnI) (rs : Array Raw) (i0 : Nat) : Array (Nat × String) := Id.run do
  let np := match F.body[0]? with | some (Ins.fr (FOp.enter np)) => np | _ => 0
  let start : Flow := ⟨ofK fun v => v ≤ 16 && !(v < 4 && v < np), 2 ^ F.n - 1, [], fpAll⟩
  let mut st : Array (Option Flow) := Array.replicate F.body.size none
  if F.body.size = 0 then return #[]
  st := st.set! 0 (some start)
  let mut work := [0]
  -- trap 0x530 is only in functions with a variable argument list
  let rest := (List.range F.body.size).any fun i => rs[i0 + i]!.opc = 2 && rs[i0 + i]!.args = [0x530]
  let mut bad : Array (Nat × String) := #[]
  let sets := (List.range F.body.size).filter fun q => (match F.body[q]! with | .setjmp => true | _ => false) && q + 1 < F.body.size
  let ctxs := (List.range F.body.size).filterMap fun q => match F.body[q]! with
    | .saveCtx v => if q + 1 < F.body.size then some (q, v, leaves stop F (q + 1)) else none | _ => none
  let mut more := true
  while more do
    while true do
      let pc :: rest := work | break
      work := rest
      let some x := st[pc]! | continue
      let (y, _) := flowStep F.n x F.body[pc]! rs[i0 + pc]!
      let dead := match F.body[pc]! with | .call g => stop g | _ => false
      let ts : List Nat := if dead then [] else succs F pc
      for t in ts do
        if t < F.body.size then
          match st[t]! with
          | none => st := st.set! t (some y); work := t :: work
          | some z =>
            let w := joinF z y
            if z.stk.length != y.stk.length then bad := bad.push (t, "depths differ")
            if w != z then st := st.set! t (some w); work := t :: work
    -- the landings, from the calls and longjmps in each setjmp's body, until nothing changes
    more := false
    for pc in sets do
      let some x := st[pc]! | continue
      for t in regionThrows stop F rs i0 pc x do
        let y := landF x t
        match st[pc + 1]! with
        | none => st := st.set! (pc + 1) (some y); work := (pc + 1) :: work; more := true
        | some z =>
          let w := joinF z y
          if w != z then st := st.set! (pc + 1) (some w); work := (pc + 1) :: work; more := true
    -- the switches back to each `save-ctx`
    for (pc, v, ls) in ctxs do
      let some x := st[pc]! | continue
      for l in ls do
        let some t := st[l]! | continue
        let some z := st[pc + 1]! | continue
        let w := joinF z (backF v x t)
        if w != z then st := st.set! (pc + 1) (some w); work := (pc + 1) :: work; more := true
  for pc in [0:F.body.size] do
    if let some x := st[pc]! then
      for s in (flowStep F.n x F.body[pc]! rs[i0 + pc]!).2 do
        bad := bad.push (pc, if rest && s == "read slot" then "read slot (in an &rest function: guarded by nargs)" else s)
  return bad

def flowReport (fs : Array FRaw) (fns : Array FnI) (rs : Array Raw) (out : IO.FS.Stream) : IO Unit := do
  let mut tally : Std.HashMap String Nat := {}
  let mut k := 0
  let mut nf := 0
  let noReturn := ["%SIGNAL-UNDEFINED-FUNCTION"]
  let stop : Array Bool := fs.map fun f => noReturn.contains f.name
  for f in [0:fns.size] do
    let bad := flowFn (fun g => stop.getD g false) fns[f]! rs k
    if bad.size > 0 then nf := nf + 1
    for (pc, s) in bad do
      let key := s!"{s} by {hex2 rs[k + pc]!.opc}"
      let c := tally.getD key 0
      tally := tally.insert key (c + 1)
      if c < 40 then out.putStrLn s!"{key}: {fs[f]!.name} ins {pc} args {rs[k + pc]!.args}"
    k := k + fns[f]!.body.size
  IO.println s!"FLOW: {nf} functions of {fns.size} with a read the rules do not allow"
  for (s, c) in tally.toArray.qsort (fun a b => a.2 > b.2) do IO.println s!"  {c}  {s}"

unsafe def main (args : List String) : IO UInt32 := do
  let dump :: opts := args | IO.eprintln "usage: imgcheck DUMP [bare BASE]"; return 2
  -- a kernel for bare metal, its native code at BASE
  let bare := opts.head? == some "bare"
  let base := ((opts.drop 1).head?.bind String.toNat?).getD 0x400000
  let mut code : Array UInt8 := (← IO.FS.readBinFile (dump ++ ".bin")).data
  -- the constant-pool words the image put in the `:li-const` placeholders
  let mut lit : Std.HashMap Nat UInt64 := {}
  if ← System.FilePath.pathExists (dump ++ ".pat") then
    let mut byIdx : Std.HashMap Nat UInt64 := {}
    let mut nz := 0
    let mut clash := 0
    let mut zero := 0
    for l in (← IO.FS.lines (dump ++ ".pat")) do
      let ["p", ps, is, ws] := l.splitOn " " | IO.eprintln s!"unparsed: {l}"
      let some pos := ps.toNat? | IO.eprintln s!"unparsed: {l}"
      let some idx := is.toNat? | IO.eprintln s!"unparsed: {l}"
      let some wn := ws.toNat? | IO.eprintln s!"unparsed: {l}"
      let w := UInt64.ofNat wn
      if (List.range 8).any (fun i => code[pos + i]?.getD 1 != 0) then nz := nz + 1
      for i in [0:8] do code := code.set! (pos + i) (UInt8.ofNat (wn / 256 ^ i % 256))
      if w == 0 then zero := zero + 1
      match byIdx[idx]? with
      | some w' => if w' != w then clash := clash + 1
      | none => byIdx := byIdx.insert idx w
      lit := lit.insert (pos - 2) w
    IO.println s!"{lit.size} li-const words patched in ({byIdx.size} pool entries); {nz} placeholders not 0, {clash} entries with two words, {zero} words 0"
  let mut rs : Array Raw := #[]
  let mut fs : Array FRaw := #[]
  let h ← IO.FS.Handle.mk (dump ++ ".txt") .read
  let mut bad := 0
  while true do
    let l ← h.getLine
    if l.isEmpty then break
    let l := (l.dropEnd 1).toString
    if l.startsWith "i " then
      match parseI l with
      | some r => rs := rs.push r
      | none => bad := bad + 1; if bad < 10 then IO.eprintln s!"unparsed: {l}"
    else if l.startsWith "f " then
      match parseF l with
      | some f => if f.len != 0 then fs := fs.push f
      | none => bad := bad + 1; if bad < 10 then IO.eprintln s!"unparsed: {l}"
  IO.println s!"{code.size} bytes, {fs.size} functions, {rs.size} instructions, {bad} lines not understood"
  -- where each function's instructions start: the translator takes the functions in table order
  let mut fnAt : Std.HashMap Nat Nat := {}
  for i in [0:fs.size] do fnAt := fnAt.insert fs[i]!.off i
  let mut fns : Array FnI := #[]
  let mut k := 0
  for F in fs do
    let f := mkFn rs fnAt lit code bare true base F k
    k := k + f.body.size
    fns := fns.push f
  IO.FS.withFile (dump ++ ".flow") .write fun h => flowReport fs fns rs (.ofHandle h)
  -- what the translator makes code of
  let img : Img := (⟨code, base, true, fns⟩ : Img).opt
  let mut idle := 0
  let mut asked := 0
  for f in [0:fns.size] do
    for i in [0:fns[f]!.body.size] do
      match fns[f]!.body[i]!, img.fns[f]!.body[i]! with
      | .fr (.push _), .skip _ => idle := idle + 1
      | .op _, .var _ _ => asked := asked + 1
      | _, _ => pure ()
  IO.println s!"{idle} pushes and their pops have no code; {asked} header reads leave out questions already asked"
  let mut others : Std.HashMap Nat Nat := {}
  let mut full := 0
  for f in fns do
    let mut ok := true
    for i in f.body do
      if let .other c := i then ok := false; others := others.insert c (others.getD c 0 + 1)
    if ok then full := full + 1
  let nOther := others.fold (fun n _ v => n + v) 0
  IO.println s!"{k} instructions used; {nOther} have no spec; {full} functions have none of those"
  for (c, v) in others.toArray.qsort (fun a b => a.2 > b.2) do IO.print s!" {hex2 c}:{v}"
  IO.println ""
  -- the collector: where the first check's call goes; `placedB` finds every other one's going there too, and no other call
  let mut col := 0
  for F in fns do
    if col != 0 then break
    for i in [0:F.body.size] do
      if F.body[i]! == .op .gcCheck then
        let h := F.adr.getD i 0 + 9
        if let some (.call t, 5) := fetch h (Img.peekN code base h 5) then col := t.toNat
        break
  let _ : Gca := ⟨col, bare⟩
  IO.println s!"the collector is at 0x{String.ofList (Nat.toDigits 16 col)}"
  let bodies := Co.all ++ Co.Entry.all ++ Co.Bind.all ++ Co.Progv.all ++ Co.Catch.all ++ Co.Symb.all
  let bodies := if bare then [] else bodies
  let odd := bodies.filter fun (g, F) => match fns[g]? with
    | some G => !(G.n == F.n && G.body.toList == F.body)
    | none => true
  unless bare do
   IO.println s!"{bodies.length - odd.length} bodies of CoBody, CoEntryBody, CoBindBody, CoProgvBody, CoCatchBody and CoSymBody are the image's{if odd.isEmpty then "" else s!", {odd.map (·.1)} NOT"}"
  let has (l : List (Nat × List Ins)) := match fns[Co.Entry.coEntry]? with
    | some G => G.n == Co.Entry.coEntryN && l.all fun (a, l) => a + l.length ≤ G.body.size && (G.body.extract a (a + l.length)).toList == l
    | none => false
  let entryB := bare || has Co.Entry.coEntryP
  let midB := bare || has Co.Entry.midParts
  if bare then IO.println "a kernel for bare metal: the coroutines' functions are not compared (they are the hosted build's)"
  else
   IO.println s!"%co-entry: its beginning and its end ({Co.Entry.coEntryP.map fun (a, l) => (a, l.length)}) {if entryB then "are" else "are NOT"} the image's"
   IO.println s!"%co-entry: {(Co.Entry.midParts.map (·.2.length)).sum} instructions of its middle, in {Co.Entry.midParts.length} stretches, {if midB then "are" else "are NOT"} the image's"
  -- the pieces of the collector that are proved, and `park`, by their distance from its entry (`tools/collbody.py`)
  let pcs : List (String × Nat × List UInt8) := [("enB", 0, enB), ("rtAB", 2017, rtAB), ("rtBB", 2538, rtBB), ("rtDB", 3912, rtDB), ("rtEB", 4427, rtEB), ("rtFB", 6091, rtFB), ("loopB", 6193, loopB), ("swAB", 6193, swAB), ("swBB", 7778, swBB),
    ("swCB", 9280, swCB), ("swXB", 9447, swXB), ("swDB", 9568, swDB), ("parkB", 9889, Thr.parkB), ("scanB", 10267, scanB), ("swEB", 11899, swEB), ("raB", 11942, raB)]
  let pcs := if bare then [("colB", 0, Gcp.colB.bytes)] else pcs
  let pcsN := pcs.filter fun (_, o, l) => Img.peekN code base (col + o) l.length != l
  if bare then IO.println s!"the whole collector, {Gcp.colB.bytes.length} bytes, {if pcsN.isEmpty then "is" else "is NOT"} the image's"
  else
   IO.println s!"{pcs.length - pcsN.length} pieces of the collector, `park` and the heap-exhausted routine, {(pcs.map (·.2.2.length)).sum} bytes, are the image's{if pcsN.isEmpty then "" else s!", {pcsN.map (·.1)} NOT"}"
  -- the second call of a check, where there is one: `insB` takes any five bytes for it
  let mut exh := if bare then 0 else col + 11942
  let mut ex2 := 0
  let mut exN := 0
  for F in fns do
    for i in [0:F.body.size] do
      let at2 := match F.body[i]! with
        | .op (.gcCheckN n true) => let p := (eLea 0 12 n).length + 9; some (p + 5 + p)
        | .op (.gcCheckR r kind true) => let p := (checkEndT r kind).length + 9; some ((if r = 16 then 1 else 0) + p + 5 + p)
        | _ => none
      if let some d := at2 then
        let h := F.adr.getD i 0 + d
        ex2 := ex2 + 1
        match fetch h (Img.peekN code base h 5) with
        | some (.call t, 5) =>
          if bare && exh == 0 then exh := t.toNat
          unless t.toNat == exh do exN := exN + 1
        | _ => exN := exN + 1
  -- on bare metal that is a stub: RSP to a multiple of 16, a flag cleared, the call of %HEAP-EXHAUSTED, `ud2`
  let exOk := !bare || (Img.peekN code base exh 15 == [0x48, 0x83, 0xE4, 0xF0, 0xC7, 0x04, 0x25, 0x50, 0x01, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00] &&
    Img.peekN code base (exh + 20) 2 == [0x0F, 0x0B] &&
    match fetch (exh + 15) (Img.peekN code base (exh + 15) 5), fs.find? (·.name == "%HEAP-EXHAUSTED") with
    | some (.call t, 5), some F => t.toNat == base + F.ent
    | _, _ => false)
  if bare then IO.println s!"the stub for it at 0x{String.ofList (Nat.toDigits 16 exh)} {if exOk then "calls" else "does NOT call"} %HEAP-EXHAUSTED"
  IO.println s!"{ex2} checks ask a second time; {if exN == 0 then "all" else s!"{exN} do NOT"} call {if bare then "the stub" else "the heap-exhausted routine"} then"
  if img.placedB && exN == 0 && exOk && exh != 0 && bad == 0 && k == rs.size && odd.isEmpty && entryB && midB && pcsN.isEmpty then
    IO.println "PLACED: every instruction's code is the proved template, every branch and call reaches its target"
    return 0
  let mut nb := 0
  let mut byOp : Std.HashMap String Nat := {}
  for f in [0:fns.size] do
    let F := img.fns[f]!
    unless img.fnB f F do
      nb := nb + 1
      let mut first := true
      for i in [0:F.body.size] do
        let a := F.adr.getD i 0
        let b := F.adr.getD (i + 1) 0
        unless Img.insB code base true img.ent img.obj (img.adr f) a b F.body[i]! do
          let key := match F.body[i]! with
            | .op o => ((toString (repr o)).splitOn " ").headD "" | .br .. => "br" | .fr _ => "fr"
            | .call _ => "call" | .callInd .. => "callind" | .trap _ => "trap" | .cpu _ => "cpu" | .stop _ => "stop" | .clone => "clone" | .signals => "signals" | .ret => "ret" | .tail _ => "tail" | .skip _ => "skip" | .tls _ => "tls" | .blk _ => "blk" | .crypt _ => "crypt" | .var .. => "var" | .fnAddr _ _ => "fnaddr" | .yield => "yield" | .setCenv _ => "setcenv" | .getCenv _ => "getcenv" | .copyArgs => "copyargs" | .setjmp => "setjmp" | .longjmp => "longjmp" | .clearH => "clearh" | .saveCtx _ => "savectx" | .restoreCtx _ => "restorectx" | .sys _ => "sys" | .serial => "serial" | .exit => "exit" | .fp _ => "fp" | .chk .add .. => "addchk" | .chk .sub .. => "subchk" | .chk .mul .. => "mulchk" | .other _ => "other"
          byOp := byOp.insert key (byOp.getD key 0 + 1)
          if first && nb ≤ 20 then
            first := false
            IO.println s!"{fs[f]!.name} ins {i}: {" ".intercalate ((Img.peekN code base a (b - a)).map fun x => hex2 x.toNat)}"
            if let .op o := F.body[i]! then
              IO.println s!"   {repr o}: {" ".intercalate (((emitG 0 0 o).getD (emit o)).map fun x => hex2 x.toNat)}"
      if first && nb ≤ 20 then IO.println s!"{fs[f]!.name}: prologue or pad, n {F.n}"
  IO.println s!"NOT PLACED: {nb} functions; instructions at fault: {byOp.toList.map fun (a, b) => s!"{a} {b}"}"
  return 1
