import A64proof.SymImg
import A64proof.SymAdd
import A64proof.SymLeast
import A64proof.SymTbl
import A64proof.SymTblSub
import A64proof.SymTblMul
import A64proof.SymTblLeast
import A64proof.HomeCheck
import A64proof.CollLoop
import A64proof.CollRoots
import A64proof.CollStop
import A64proof.CollStopR
import A64proof.CollStopF
import A64proof.Park
import A64proof.Take
import A64proof.Safs
import Std.Data.HashMap

/-!
# `imgcheck DUMP [--elf FILE] [--show OFF | --flow | --pages PAGES [--flips N]]`

Reads `DUMP.txt` and `DUMP.bin` (`bin/dump-image`: every instruction of a CLI build's translation
and its native words), makes the `Img`, and runs `Img.placedB`: exit 0 when it is true, so `Placed`
holds for the image (`Img.placedB_sound`).  An opcode the spec does not have becomes `.other`, and
the counts are printed.  When the check fails, the functions and
instructions at fault are listed.

`--flow`: instead, whether the program keeps the rules of `Runs` (below), to `DUMP.flow`.

`--pages`: the image and the pages of code that its own compiler made while it ran (`gen/pages.lisp` writes PAGES), as one `HImg`: `homesB` and `placedB`.
`--flips N`: then every bit of the thunks and N times one bit of the pages changed, and whether the check notices.

What it reads is not trusted: a wrong dump can only make the check fail, or be about other code
than the image's.  The dump's words are from before
`li-const`'s and `fn-addr`'s are filled in; with `--elf` the words are the finished file's.
-/
open A64proof
open Mvmproof (Op FOp)

/-- One `i` line: opcode, operands, the bytecode position after it, its native start and end. -/
structure Raw where
  opc : Nat
  args : List Int
  next : Nat
  /-- its words' start and end; none when the translator merged it with others -/
  at? : Option (Nat × Nat)
  deriving Inhabited

/-- One `f` line. -/
structure FRaw where
  off : Nat
  len : Nat
  n : Nat
  ent : Nat
  obj : Nat
  deriving Inhabited

/-- A shared cold call: its instructions, its words. -/
structure Cold where
  count : Nat
  a : Nat
  b : Nat
  deriving Inhabited

def w64 (i : Int) : UInt64 := UInt64.ofNat (i % 2^64).toNat
def w32 (i : Int) : UInt32 := UInt32.ofNat (i % 2^32).toNat

/-- The 16-bit half-words of `n` moves from word `a` on. -/
def halves (code : Code) (a n : Nat) : UInt64 :=
  (List.range n).foldl (fun v k => v ||| (UInt64.ofNat ((code.getD (a + k) 0).toNat / 32 % 65536) <<< UInt64.ofNat (16 * k))) 0

/-- The offset of the first `b.CC` in the instruction's words (its slow way is not in the dump's text). -/
def slowOff (code : Code) (cc : Nat) (r : Raw) : Int :=
  match r.at? with
  | none => 0
  | some (a, b) => match (List.range (b - a)).find? fun k => let w := (code.getD (a + k) 0).toNat; w / 2 ^ 24 = 0x54 ∧ w % 32 = cc with
    | some k => let o := (code.getD (a + k) 0).toNat / 32 % 524288; if o < 262144 then Int.ofNat o else Int.ofNat o - 524288
    | none => 0

/-- In a page made at run time: where the handler's two routines are; for a function's name in the bytecode the linkage cell, and the word its `fn-addr` is.
These come from the image's own tables (`k` lines) and the page's place, not from the page's words, so `placedB` compares the words with them. -/
structure Jit where
  push : UInt64
  pop : UInt64
  cell : Nat → UInt64
  word : Nat → UInt64

/-- The instructions of `XOp` (`load` and `store` of a slot in the thread's window: bit 2 of the
width, `+width-tls-bit+`; bit 3 changes nothing here).  What it takes from the words, a constant or an offset, is then checked by `placedB`. -/
def xOf (jit : Option Jit) (code : Code) (r : Raw) : Option XOp :=
  let a := (r.at?.map (·.1)).getD 0
  let o? : Option XOp := match r.opc, r.args.map (fun i => (i % 2^64).toNat) with
    | 0x00, [] => some (.skip false)
    | 0x02, [0x302] => some .dsb
    | 0x02, [0x533] => some .iflush
    | 0x02, [0x542] => some (.safe false)
    | 0x02, [0x543] => some (.safe true)
    | 0x02, [c] => if 0x100 ≤ c ∧ c < 0x300 then some (.skip false) else none
    | 0x8A, [_] => some (.skip true)
    | 0x72, [] => some (.tls .fence)
    | 0xBC, [n] => some (.tls (.setNargs n))
    | 0xB8, [n] => some (.tls (.setMv n))
    | 0xBD, [d] => some (.tls (.getNargs d))
    | 0x70, [d, a, w] => if w / 4 % 2 = 1 then some (.tls (.load d a (w % 4))) else none
    | 0x71, [a, v, w] => if w / 4 % 2 = 1 then some (.tls (.store a v (w % 4))) else none
    | 0x14, d :: i :: _ => some (if jit.isSome then .constV d 0x10000FD0 i else .lic d (halves code a 4) true)
    | 0xA7, d :: t :: _ => some (match jit with | some j => .lic d (j.word t) true | none => .lic d (halves code a 2) false)
    | 0x36, [d, a, w] => some (.logi .and d a (UInt64.ofNat w))
    | 0x37, [d, a, w] => some (.logi .or d a (UInt64.ofNat w))
    | 0x38, [d, a, w] => some (.logi .xor d a (UInt64.ofNat w))
    | 0x92, [] => some (.poll (slowOff code 1 r) false)
    | 0x97, [] => some (.poll (slowOff code 1 r) true)
    | 0x2F, [d, a, c] => some (.shv false d a c)
    | 0x32, [d, a, c] => some (.shv true d a c)
    | 0xAE, [d, a, b] => some (.chk false d a b (slowOff code 6 r))
    | 0xAF, [d, a, b] => some (.chk true d a b (slowOff code 6 r))
    | 0x22, [d, a, b] => some (.arith .mul d a b)
    | 0x23, [d, a, b] => some (.arith .div d a b)
    | 0x24, [d, a, b] => some (.arith .mod d a b)
    | 0xAD, [d, a, b] => some (.mulc d a b (slowOff code 1 r))
    | 0x35, [d, a, k] => some (.addi d a (let k := k % 2 ^ 32; if k < 2 ^ 31 then Int.ofNat k else Int.ofNat k - 2 ^ 32))
    | 0xC9, [d, a, i] => some (.u8ref d a i)
    | 0xCA, [a, i, v] => some (.u8set a i v)
    | 0xA5, [d, k] => some (.tls (.cpuRef d k))
    | 0xA6, [k, v] => some (.tls (.cpuSet k v))
    | 0x93, [d, a, v] => some (.tls (.xchg d a v))
    | 0xB7, [d, p] => some (.sapAddr d p)
    | 0xCC, [d, a, i] => some (.f32ref d a i)
    | 0xCD, [a, i, v] => some (.f32set a i v)
    | _, _ => none
  o?.filter fun o => decide o.ok

/-- The operations on doubles (`Fp.lean`). -/
def fOf (r : Raw) : Option Mvmproof.FpOp :=
  let o? : Option Mvmproof.FpOp := match r.opc, r.args.map (fun i => (i % 2^64).toNat) with
    | 0xE1, [d, s] => some (.mov d s)
    | 0xFA, [d, hi, lo] => some (.li d (UInt64.ofNat (hi % 2 ^ 32 * 2 ^ 32 + lo % 2 ^ 32)))
    | 0xF1, [d, v] => some (.itof d v)
    | 0xED, [d, a, b] => some (.ar .add d a b)
    | 0xEE, [d, a, b] => some (.ar .sub d a b)
    | 0xEF, [d, a, b] => some (.ar .mul d a b)
    | 0xF0, [d, a, b] => some (.ar .div d a b)
    | 0xF2, [v, a, b] => some (.cmp false v a b)
    | 0xF3, [v, a, b] => some (.cmp true v a b)
    | 0xEB, [d, v] => some (.unbox d v)
    | 0xC3, [d, v] => some (.ftoi d v)
    | 0xF8, [d, f, 5] => some (.toi d f)
    | 0xF5, [d, s, 1] => some (.abs d s)
    | 0xF9, [d, v] => some (.scale d v)
    | _, _ => none
  o?.filter fun o => decide (okF o)

/-- The new boxes (`Box.lean`). -/
def bOf (r : Raw) : Option A64proof.BOp :=
  let o? : Option A64proof.BOp := match r.opc, r.args.map (fun i => (i % 2^64).toNat) with
    | 0xEC, [d, f] => some (.box d f)
    | 0xBE, [d, a, b] => some (.ar .add d a b)
    | 0xBF, [d, a, b] => some (.ar .sub d a b)
    | 0xC0, [d, a, b] => some (.ar .mul d a b)
    | 0xC1, [d, a, b] => some (.ar .div d a b)
    | 0xC2, [d, v] => some (.itof d v)
    | 0xB0, [d, v] => some (.sap d v)
    | 0xF4, [d, v] => some (.sqrt d v)
    | 0xD0, [d, v] => some (.fround d v)
    | 0xCE, [d, a, i] => some (.f32load d a i)
    | _, _ => none
  o?.filter fun o => decide o.ok

/-- Singles and lanes (`Lane.lean`). -/
def laneOf (r : Raw) : Option LaneOp :=
  let o? : Option LaneOp := match r.opc, r.args.map (fun i => (i % 2^64).toNat) with
    | 0xD1, [d, v] => some (.unboxS d v)
    | 0x98, [d, a, i] => some (.loadD d a i)
    | 0x99, [a, i, s] => some (.storeD a i s)
    | 0xD4, [a, i, s] => some (.storeS a i s)
    | 0xCF, [a, i, v] => some (.f32store a i v)
    | _, _ => none
  o?.filter fun o => decide o.ok

/-- The block operations (`Block.lean`). -/
def blkOf (r : Raw) : Option Mvmproof.BOp :=
  let o? : Option Mvmproof.BOp := match r.opc, r.args.map (fun i => (i % 2^64).toNat) with
    | 0x94, [d, di, s, si, n, k] => some (.move d di s si n k)
    | 0x95, [a, i, n, v, k] => some (.fill a i n v k)
    | _, _ => none
  o?.filter fun o => decide (okBlk o)

/-- The instruction; `tgt` takes a branch's bytecode target to an instruction, `fn` a call's to
a function. -/
def insOf (jit : Option Jit) (base : Nat) (tgt fn : Int → Option Nat) (ex : Bool) (code : Code) (r : Raw) : Ins :=
  let other := Ins.other r.opc
  -- `fn-addr` of a name the build has no function for: NIL (`mov`), or in a build before that fix
  -- the constant 0, which no template here is
  if r.opc = 0xA7 ∧ r.args.drop 1 = [0xFFFFFFF0] then
    let d := (r.args.headD 20).toNat
    if d < 14 ∧ (code.getD ((r.at?.map (·.1)).getD 0) 0) >>> 24 = 0xAA then .op (.mov d 19) else other else
  if let some x := xOf jit code r then .x x else
  if let some x := fOf r then .f x else
  if let some x := bOf r then .b x else
  if let some x := laneOf r then .lane x else
  if let some x := blkOf r then .blk x else
  let br (o : Op) (d : Int) : Ins := match tgt (r.next + d) with | some t => .br o t | none => other
  if r.args.isEmpty || r.args.all (0 ≤ ·) then
    match r.opc, r.args.map Int.toNat with
    | 0x02, [0x510] => .setjmp (jit.map (·.push)) | 0x02, [0x511] => .longjmp (jit.map (·.pop)) | 0x02, [0x512] => .clearH (jit.map (·.pop)) | 0x02, [0x530] => .copyArgs
    | 0x02, [0x502] => .sys .three | 0x02, [0x50B] => .sys .six | 0x02, [0x300] => .serial | 0x02, [0x503] => .sysA .raw | 0x02, [0x504] => .sysA .map
    | 0x02, [0x506] => .sysA .openat | 0x02, [0x507] => .sysA .unlinkat | 0x02, [0x508] => .sysA .fstatat | 0x02, [0x509] => .sysA .mkdirat
    | 0x02, [0x50A] => .sysA .renameat | 0x02, [0x534] => .sysA .unmap | 0x02, [0x500] => .exit
    | 0x02, [0x310] => .clock false | 0x02, [0x311] => .clock true | 0x02, [0x531] => .page | 0x02, [0x532] => .jit
    | 0x02, [0x541] => .setTp | 0x02, [0x540] => .clone | 0x02, [0x520] => .signals | 0x02, [0x544] => .stop .collect | 0x02, [0x400] => .stop .idle
    | 0xA2, [] => .stop .hlt | 0xA3, [] => .stop .cli | 0xA4, [] => .stop .sti
    | 0x90, [q] => if okCtx q then .saveCtx q else other | 0x91, [q] => if okCtx q then .restoreCtx q else other
    | 0x02, [c] => if c < 0x100 then .fr (.enter c) else if 0x8000 ≤ c then .fr (.enter (c % 0x100)) else other
    | 0x10, [d, s] => if d < 20 && s < 20 then .op (.mov d s) else other
    | 0x11, [d, i] => if d < 20 then .op (.li d (UInt64.ofNat i)) else other
    | 0x12, [s] => if s < 20 then .fr (.push s) else other
    | 0x13, [d] => if d < 20 then .fr (.pop d) else other
    | 0x61, [d, o, i] => if d < 20 && o < 20 then .op (.objRef d o i) else if d < 20 && o = 21 then .fr (.slotRef d i) else other
    | 0x62, [o, i, s] => if s < 20 && o < 20 then .op (.objSet o i s) else if s < 20 && o = 21 then .fr (.slotSet i s) else other
    | 0x65, [d, o, i] => if d < 20 && o < 20 && i < 20 then .op (.aref d o i)
                         else if d < 20 && o = 21 && i < 20 then .fr (.slotAref d i) else other
    | 0x80, [t] => match fn t with
      | some g => .call g
      | none => match jit with | some j => if 0x40000000 ≤ t then .callC (j.cell t) else other | none => other
    | 0x81, [r] => if r < 20 then .callInd r else other
    | 0x82, [] => .ret
    | 0x83, [_] => other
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
    | 0x70, [d, a, w] => if d < 20 && a < 20 then .op (.load d a (w % 4)) else other
    | 0x71, [a, s, w] => if a < 20 && s < 20 then .op (.store a s (w % 4)) else other
    | 0x88, [d] => if d < 20 then .op (.allocCons d) else other
    | opc, args => if args.all (· < 20) then
        match opc, args with
        | 0x20, [d, a, b] => .op (.add d a b) | 0x21, [d, a, b] => .op (.sub d a b)
        | 0xBA, [s] => .setCenv s | 0xBB, [d] => .getCenv d
        | 0x25, [d, s] => .op (.neg d s)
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
    | _, _ => other

def parseI (l : String) : Option Raw := do
  let w := l.splitOn " "
  let rec go : List String → List Int → Option (List Int × List String)
    | ">" :: r, acc => some (acc.reverse, r)
    | x :: r, acc => do go r ((← x.toInt?) :: acc)
    | [], _ => none
  let (nums, rest) ← go (w.drop 1) []
  let opc :: args := nums | none
  let [n, "@", a, b] := rest | none
  let nx ← n.toNat?
  if a = "-" then return ⟨opc.toNat, args, nx, none⟩
  let a ← a.toNat?
  let b ← b.toNat?
  return ⟨opc.toNat, args, nx, some (a, b)⟩

def nats (l : String) : Option (List Nat) := ((l.splitOn " ").drop 1).mapM (·.toNat?)

/-- The opcodes put for what the translator does as one: a cold call. -/
def coldOp : Nat := 1000

/-- After an instruction without a spec no run goes on, so what the cache holds there is free: keep
all but its first operand. -/
def nextC (C : Cache) (i : Ins) (r : Raw) : Cache :=
  match i with
  | .other _ => match r.args with
    | d :: _ => if 0 ≤ d then C.kill d.toNat else C
    | [] => C
  | _ => C.next i

/-- A shared cold call's instructions: those before the call, the function, those after it, where it goes. -/
def coldOf (jit : Option Jit) (tgt fn : Int → Option Nat) (rs : List Raw) : Ins := Id.run do
  let sins (r : Raw) : Option SIns := match r.opc, r.args.map Int.toNat with
    | 0x12, [s] => some (.push s)
    | 0x13, [d] => some (.pop d)
    | 0x10, [d, s] => some (.mov d s)
    | 0xBC, [n] => some (.nargs n)
    | _, _ => none
  let (pre, rest) := rs.span (·.opc != 0x80)
  let (post, last) := (rest.drop 1).span (·.opc != 0x40)
  let callee : Option Callee := rest.head?.bind fun c => c.args.head?.bind fun t => match fn t with
    | some g => some (.fn g)
    | none => match jit with
      | some j => if 0x40000000 ≤ t then some (.cell (j.cell t.toNat)) else none
      | none => none
  match pre.mapM sins, callee, post.mapM sins, last with
  | some p, some g, some q, [b] => match tgt (b.next + b.args.headD 0) with
    | some t => return .cold p g q t
    | none => return .other coldOp
  | _, _, _, _ => return .other coldOp

/-- The slot cache: empty where a branch goes. -/
def caches (body : Array Ins) (raws : Array Raw) (few : Bool := false) : Array Cache := Id.run do
  let mut isT : Array Bool := Array.replicate (body.size + 1) false
  for x in body do
    match x with
    | .br _ t | .bchk _ _ _ t | .cold _ _ _ t => isT := isT.setIfInBounds t true
    | _ => pure ()
  let mut cch : Array Cache := #[[]]
  for k in [0:body.size] do
    let C := if isT[k + 1]! then [] else nextC cch[k]! body[k]! raws[k]!
    let C := if few then match body[k]! with
      | .x (.poll ..) | .x (.chk ..) | .x (.mulc ..) => C.filter fun e => e.2 ≤ 16
      | _ => C else C
    cch := cch.push C
  return cch

/-- Function `F`, its instructions the ones in `rs` from index `i`; and the index after it. -/
def mkFn (jit : Option Jit) (base : Nat) (code : Code) (rs : Array Raw) (fnAt : Std.HashMap Nat Nat) (cold : Std.HashMap Nat Cold) (F : FRaw) (i0 : Nat) : FnI × Array Raw × Nat := Id.run do
  -- group the instructions: (index of the first, how many)
  let mut i := i0
  let mut pos := F.off
  let mut groups : Array (Nat × Nat × Nat × Raw) := #[]   -- first, count, native start, the raw one
  let mut posOf : Std.HashMap Nat Nat := {}
  while i < rs.size && pos < F.off + F.len do
    let r := rs[i]!
    posOf := posOf.insert pos groups.size
    let cnt := match cold[pos]?, r.at? with
      | some c, _ => c.count
      | none, none => if r.opc = 0x33 then 5 else 1   -- 1: inside a cold call, taken apart
      | none, some _ => 1
    let a := match cold[pos]?, r.at? with
      | some c, _ => c.a
      | none, some (a, _) => a
      | none, none => (rs[i + 2]!.at?.map (·.1)).getD 0
    groups := groups.push (i, cnt, a, if cold.contains pos then { r with opc := coldOp, args := [] } else r)
    for k in [0:cnt] do pos := rs[i + k]!.next
    i := i + cnt
  let tgt := fun p : Int => if p < 0 then none else posOf[p.toNat]?
  let mut body : Array Ins := #[]
  let mut adr : Array Nat := #[]
  for (k, cnt, a, r) in groups do
    let ins := if r.opc = coldOp then coldOf jit tgt (fun p => fnAt[p.toNat]?) ((List.range cnt).map fun q => rs[k + q]!)
      else if cnt = 5 then
        match r.args, rs[k + 1]!.args, rs[k + 2]!.args with
        | [x, _], [o], [d, v] => match tgt (rs[k + 1]!.next + o) with
          | some t => .bchk x.toNat d.toNat v.toNat t
          | none => .other 1001
        | _, _, _ => .other 1001
      else insOf jit base tgt (fun p => fnAt[p.toNat]?) true code r
    body := body.push ins
    -- the first instruction is the FRAME-ENTER: the prologue's words come before its own
    adr := adr.push (if adr.isEmpty && F.n ≠ 100000 then a + 11 else a)
  let fin := if h : groups.size > 0 then
      let (k, cnt, _, r) := groups[groups.size - 1]
      if r.opc = coldOp then ((cold.toList.find? fun c => c.2.a = groups[groups.size - 1].2.2.1).map (·.2.b)).getD 0
      else (rs[k + cnt - 1]!.at?.map (·.2)).getD ((rs[k + cnt - 2]!.at?.map (·.2 + 1)).getD 0)
    else F.obj
  adr := adr.push fin
  let raws := groups.map (·.2.2.2)
  return (⟨F.n, F.ent, F.obj, body, adr, caches body raws⟩, raws, i)

/-- With the slots `hs` in registers: the bytecode's cache is `src`, and `via` is the register whose words are there. -/
def homed (code : Code) (hs : List (Nat × Nat)) (F : FnI) (raws : Array Raw) : HomeF :=
  if hs.isEmpty then { f := F } else if h : F.n ≤ 256 then
    letI := Loc.of F.n h
    -- a slow way calls a function: behind it the cache may hold only what a callee keeps
    let F := { F with cch := caches F.body raws true }
    let via := F.body.mapIdx fun pc i => match i with
      | .fr (.slotRef d s) => match hs.lookup s with
        | some r =>
          let a := F.adr.getD pc 0; let b := F.adr.getD (pc + 1) 0
          if Img.fitB code a (movHT d r) b then none else
            ((F.cch.getD pc []).find? fun e => e.1 == s && decide (Mvmproof.okReg e.2) && Img.fitB code a (movHT d e.2) b).map (·.2)
        | none => none
      | _ => none
    let body := F.body.mapIdx fun pc i => homeIns hs (via.getD pc none) i
    { f := { F with cch := caches body raws true }, hs, src := F.cch, via }
  else { f := F, hs }

/-- One instruction's part of `Img.fnB`, and the words expected. -/
def insOk (I : Img) (f : Nat) (F : FnI) (i : Nat) (x : Ins) : Bool :=
  if h : F.n ≤ 256 then
    letI := Loc.of F.n h
    let C := F.cch.getD i []
    I.slowB (F.adr.getD i 0) (F.cch.getD (i + 1) []) x && (!x.spec || (Img.insB I.code I.base I.ent (I.adr f) C (F.adr.getD i 0) (F.adr.getD (i + 1) 0) x && Img.tgtB (I.cch f) x &&
      (F.cch.getD (i + 1) []).all fun e => (C.next x).contains e))
  else false

/-- The function that the first tail of the kind `k` calls. -/
def genOf (code : Code) (base : Nat) (fns : Array FnI) (k : Gen) : Option Nat := do
  let s : Nat ← fns.findSome? fun (F : FnI) => if h : F.n ≤ 256 then
      letI := Loc.of F.n h
      (List.range F.body.size).findSome? fun (i : Nat) => match (F.body[i]? : Option Ins) with
        | some (.x o) => match o.gen with
          | some (k', _) => if k' = k then some (((F.adr.getD i 0 + o.site : Nat) : Int) + o.far).toNat else none
          | none => none
        | _ => none
    else none
  let w := (halves code (s + 11) 2).toNat
  fns.findIdx? fun F => base + 4 * F.obj + 3 = w

/-- An instruction with a trap into a safe region, or out of one, as one step (`Runs.trap`). -/
def trapI : Ins → Ins | .x (.safe b) => .trap b | x => x
/-- The first words of those of a function. -/
def trapWs (F : FnI) : List Nat := (List.range F.body.size).filterMap fun i => match F.body[i]! with | .x (.safe _) => some (F.adr.getD i 0) | _ => none

/-- And as a thread has them whose words others move: what is in the registers behind a safe region is old (`Runs.wake`), and the flag that a poll loads is others' to write (`Runs.look0`). -/
def lookI : Ins → Ins | .x (.safe false) => .trap false | .x (.safe true) => .wake | .x (.poll off false) => .look off | x => x
/-- The words of a function that are taken out for it: the traps' first, and the polls' loads. -/
def lookWs (F : FnI) : List Nat := trapWs F ++ (List.range F.body.size).filterMap fun i => match F.body[i]! with | .x (.poll _ false) => some (F.adr.getD i 0 + 1) | _ => none
/-- The slot caches that are left with those: of each what the instruction before it keeps. -/
def lookC (body : Array Ins) (old : Array Cache) : Array Cache := Id.run do
  let mut cs : Array Cache := #[[]]
  for k in [0:body.size] do
    let next := Cache.next cs[k]! body[k]!
    cs := cs.push ((old.getD (k + 1) []).filter next.contains)
  return cs

def want (n : Nat) (x : Ins) : List UInt32 :=
  if h : n ≤ 256 then
    letI := Loc.of n h
    match x with | .op o => opT 0 0 o | .fr o => emitF o | .x o => emitX o | .f o => emitFp o | .lane o => emitLane o | .blk o => emitBlk 0 0 o | .b o => A64proof.emitB 0 o | .setCenv r => setCenvT r | .getCenv d => getCenvT d | .sys k => sysT k | .sysA k => sysAT k | .clock q => clockT q | .page => pageT | .jit => jitT | .serial => serialT | .exit => exitT | .setTp => setTpT | .clone => cloneT | .signals => sigT | .saveCtx q => saveCtxT q | .restoreCtx q => restoreCtxT q | .stop o => stopT o | .trap o => trapT o | _ => []
  else []

def xName : XOp → String
  | .skip _ => "skip" | .tls _ => "tls" | .lic .. => "lic" | .logi .. => "logi" | .poll _ p => if p then "safepoint" else "poll" | .shv .. => "shv" | .chk .. => "chk"
  | .u8ref .. => "u8ref" | .u8set .. => "u8set" | .arith .. => "arith" | .mulc .. => "mulc" | .addi .. => "addi"
  | .sapAddr .. => "sapaddr" | .f32ref .. => "f32ref" | .f32set .. => "f32set" | .dsb => "dsb" | .iflush => "iflush" | .safe _ => "safe" | .constV .. => "constv"

def insName (x : Ins) : String :=
  match x with
  | .op o => ((toString (repr o)).splitOn " ").headD "" | .br .. => "br" | .bchk .. => "bchk"
  | .fr o => "fr " ++ ((toString (repr o)).splitOn " ").headD ""
  | .x o => "x " ++ xName o | .f _ => "f" | .lane _ => "lane" | .blk _ => "blk" | .b _ => "b" | .call _ => "call" | .callInd _ => "callind" | .callC _ => "callc" | .ret => "ret"
  | .setCenv _ => "setcenv" | .getCenv _ => "getcenv" | .cold .. => "cold" | .setjmp _ => "setjmp" | .longjmp _ => "longjmp" | .clearH _ => "clearh" | .copyArgs => "copyargs" | .sys _ => "sys" | .sysA _ => "sysA" | .clock _ => "clock" | .page => "page" | .jit => "jit" | .serial => "serial" | .exit => "exit" | .setTp => "settp" | .clone => "clone" | .signals => "signals" | .saveCtx _ => "savectx" | .restoreCtx _ => "restorectx" | .movH .. => "movh" | .enterH .. => "enterh" | .stop _ => "stop" | .trap _ => "trap" | .wake => "wake" | .look _ => "look" | .other _ => "other"

deriving instance Repr for Mvmproof.TOp
deriving instance Repr for A64proof.XOp

/-- An instruction with its operands. -/
def showIns (x : Ins) : String :=
  let r := match x with
    | .op o => toString (repr o) | .br o t => s!"{repr o} -> {t}" | .fr o => toString (repr o) | .x o => toString (repr o) | .f o => toString (repr o)
    | .b o => toString (repr o) | .bchk x d a t => s!"bchk {x} {d} {a} -> {t}" | .call g => s!"call {g}" | .callInd q => s!"callind {q}"
    | .cold pre c post t => s!"cold {repr pre} {match c with | .fn g => s!"call {g}" | .cell a => s!"cell {a}"} {repr post} -> {t}"
    | .setCenv r => s!"setcenv {r}" | .getCenv d => s!"getcenv {d}" | _ => insName x
  ((r.replace "\n" " ").replace "Mvmproof." "").replace "A64proof." ""

/-- `Sym.run`, saying where it stops, and which instructions it went by. -/
partial def symTrace (fns : Array FnI) (F : List (Sym.C × Bool)) (gs : Option Nat) (f pc : Nat) (s : Sym.Sy) (seen : IO.Ref (Array (Nat × Nat))) : IO (Option (Sym.Sy × List Sym.Ob)) := do
  let some G := fns[f]? | return none
  let some i := G.body[pc]? | return none
  seen.modify fun a => if a.contains (f, pc) then a else a.push (f, pc)
  let stuck := do
    IO.println s!"stuck at {f}:{pc} {showIns i}; cc {repr s.cc}; {repr s.reg}"
    return none
  match i with
  | .call g => match ← symTrace fns F gs g 0 s.goIn seen with
    | some (t, o) => match ← symTrace fns F gs f (pc + 1) (s.back t) seen with
      | some (r, o') => return some (r, o ++ o')
      | none => return none
    | none => return none
  | .ret => return some (s, [])
  | i =>
    let next : Option (Nat × Sym.Sy × List Sym.Ob) := match i with
      | .op o => (Sym.op F s o).map fun (s, b) => (pc + 1, s, b)
      | .br o t => (Sym.br F s o).map fun (j, s) => (if j then t else pc + 1, s, [])
      | .fr o => (Sym.frm G.n s o).map fun s => (pc + 1, s, [])
      | .x o => (Sym.ext F s o).map fun (s, b) => (pc + 1, s, b)
      | .bchk .. => (Sym.run [(f, G.n, [(pc + 1, [(pc, i), (pc + 1, .ret)])])] F none 2 f pc s).map fun (s, b, _) => (pc + 1, s, b)
      | _ => none
    match next with
    | some (q, s, b) => match ← symTrace fns F gs f q s seen with
      | some (r, o) => return some (r, b ++ o)
      | none => return none
    | none => match (match i with | .x o => Sym.over F gs s o | _ => none) with
      | some (d, g, s1) => match ← symTrace fns F gs g 0 s1 seen with
        | some (t, o) => match ← symTrace fns F gs f (pc + 1) (s.got t d) seen with
          | some (r, o') => return some (r, o ++ o')
          | none => return none
        | none => return none
      | none => stuck

/-- What `Sym` might ask at an instruction. -/
def symAsks (s : Sym.Sy) (i : Ins) : List Sym.C :=
  let g (r : Nat) (k : Sym.E → List Sym.C) : List Sym.C := match s.get r with | some e => k e | none => []
  let cc := match s.cc with | some (a, b) => [a, b] | none => []
  let pl (e : Sym.E) := [Sym.C.tz e (.k 1), .eq (Sym.E.mk2 (· &&& ·) .band e (.k 5)) (.k 1)]
  match i with
  | .br (.bnull r) _ | .br (.bnnull r) _ => g r fun e => g 19 fun n => [.eq e n]
  | .br .ble _ | .br .bgt _ => (match s.cc with | some (.eq a b, _) => [.le a b] | _ => []) ++ cc
  | .br .. => cc
  | .op (.consp _ a) => g a fun e => g 19 fun n => [.cons e n]
  | .op (.objSubtag _ a) | .op (.arrayLen _ a) | .bchk _ _ a _ => g a fun e => [.obj e]
  | .op (.gcCheckN n _) => g 17 fun a => g 18 fun l => [.lt (a.plus (UInt64.ofNat n)) l]
  | .op (.atom _ a) => g a fun e => g 19 fun n => [.cons e n]
  | .op .gcCheck => g 17 fun a => g 18 fun l => [.lt a l]
  | .op (.gcCheckR r k _) => g 17 fun a => g 18 fun l => g r fun c => match c with | .k c => [.lt (a.plus ((if k = 0 then c <<< 3 else Mvmproof.sarW c 1) + 32)) l] | _ => []
  | .x (.chk sub _ a b _) => g a fun x => g b fun y => [if sub then .sov x y else .aov x y]
  | .x (.mulc _ a b _) => g a fun x => g b fun y => [.mov x y]
  | .op (.aset _ _ r) | .op (.objSet _ _ r) => g r pl
  | _ => []

/-- `symTrace` with words for the unknowns: a fact that is not there yet is taken from them and written down. -/
partial def symConc (fns : Array FnI) (R : IO.Ref (Array UInt64)) (ρ0 : Nat → UInt64) (F : IO.Ref (List (Sym.C × Bool))) (gs : Option Nat) (f pc : Nat) (s : Sym.Sy) (seen : IO.Ref (Array (Nat × Nat))) : IO (Option (Sym.Sy × List Sym.Ob)) := do
  let some G := fns[f]? | return none
  let some i := G.body[pc]? | return none
  seen.modify fun a => if a.contains (f, pc) then a else a.push (f, pc)
  let ws ← R.get
  let ρ : Nat → UInt64 := fun i => if 200 ≤ i then ws.getD (i - 200) 0 else ρ0 i
  match i with
  | .call g => match ← symConc fns R ρ0 F gs g 0 s.goIn seen with
    | some (t, o) => match ← symConc fns R ρ0 F gs f (pc + 1) (s.back t) seen with
      | some (r, o') => return some (r, o ++ o')
      | none => return none
    | none => return none
  | .ret => return some (s, [])
  | i =>
    if let .x o := i then if let some (d, g, s1) := Sym.over (← F.get) gs s o then
      match ← symConc fns R ρ0 F gs g 0 s1 seen with
      | some (t, o) => match ← symConc fns R ρ0 F gs f (pc + 1) (s.got t d) seen with
        | some (r, o') => return some (r, o ++ o')
        | none => return none
      | none => return none
    let next (F : List (Sym.C × Bool)) : Option (Nat × Sym.Sy × List Sym.Ob) := match i with
      | .op o => (Sym.op F s o).map fun (s, b) => (pc + 1, s, b)
      | .br o t => (Sym.br F s o).map fun (j, s) => (if j then t else pc + 1, s, [])
      | .fr o => (Sym.frm G.n s o).map fun s => (pc + 1, s, [])
      | .x o => (Sym.ext F s o).map fun (s, b) => (pc + 1, s, b)
      | .bchk .. => (Sym.run [(f, G.n, [(pc + 1, [(pc, i), (pc + 1, .ret)])])] F none 2 f pc s).map fun (s, b, _) => (pc + 1, s, b)
      | _ => none
    let mut r := next (← F.get)
    if r.isNone then
      let F0 ← F.get
      let asks := (symAsks s i).filter fun c => (c.dec F0).isNone
      let with' := asks.map fun c => (c, c.ev ρ)
      for k in with' do
        if r.isNone then
          r := next (k :: (← F.get))
          if r.isSome then F.modify (· ++ [k])
      if r.isNone then
        r := next (with' ++ (← F.get))
        if r.isSome then F.modify (· ++ with')
    match r with
    | some (_, s1, _) =>
      -- a word worth a name gets one
      let new := s1.reg.findSome? fun e => match e with
        | some (.add (.x 17) (.k _)) | some (.k _) | some (.x _) | some (.tag _) | some (.bxor ..) | some (.bor ..) | some (.sar ..) | some (.band _ (.k 255)) => none
        | e => e
      if let some e := new then
        F.modify (· ++ [(.eq (.x (200 + ws.size)) e, true)])
        R.modify (·.push (e.ev ρ))
        r := next (← F.get)
    | none => pure ()
    match r with
    | some (q, s, b) => match ← symConc fns R ρ0 F gs f q s seen with
      | some (t, o) => return some (t, b ++ o)
      | none => return none
    | none =>
      IO.println s!"stuck at {f}:{pc} {showIns i}; cc {repr s.cc}; {repr s.reg}"
      return none

/-- An instruction as Lean reads it. -/
def leanIns (i : Ins) : String :=
  let r (s : String) := (((s.replace "Mvmproof.Op." ".").replace "Mvmproof.FOp." ".").replace "Mvmproof.TOp." ".").replace "A64proof.LogK." "." |>.replace "A64proof.XOp." "." |>.replace "\n" " "
  match i with
  | .op o => s!".op ({r (toString (repr o))})"
  | .br o t => s!".br ({r (toString (repr o))}) {t}"
  | .bchk x d a t => s!".bchk {x} {d} {a} {t}"
  | .fr o => s!".fr ({r (toString (repr o))})"
  | .x o => s!".x ({r (toString (repr o))})"
  | .call g => s!".call {g}"
  | _ => ".ret"

/-- The table of the instructions in `seen`. -/
def leanTbl (name : String) (fns : Array FnI) (seen : Array (Nat × Nat)) (each : Bool := false) : String := Id.run do
  let fs := (seen.map (·.1)).qsort (· < ·) |>.toList.eraseDups
  let mut t := s!"import A64proof.Sym\n\n/-! Made by `imgcheck --sym`: the instructions of the image that the theorems about its arithmetic go by. -/\nnamespace A64proof\nnamespace Sym\n"
  let one (f : Nat) : String :=
    let pcs := (seen.filter (·.1 = f)).map (·.2) |>.qsort (· < ·)
    s!"({f}, {fns[f]!.n}, [\n" ++ ",\n".intercalate ((List.range ((pcs.size + 15) / 16)).map fun k =>
      let p := (pcs.extract (16 * k) (16 * k + 16)).toList
      s!"    ({p.getLast!}, [\n" ++ ",\n".intercalate (p.map fun pc => s!"      ({pc}, {leanIns fns[f]!.body[pc]!})") ++ "])") ++ "])"
  -- a long table in one piece is too deep for Lean's reader
  if each then
    for f in fs do t := t ++ s!"\ndef {name}{f} : Nat × Nat × List (Nat × List (Nat × Ins)) := {one f}\n"
    t := t ++ s!"\ndef {name} : Tbl := [{", ".intercalate (fs.map fun f => s!"{name}{f}")}]\n"
  else t := t ++ s!"\ndef {name} : Tbl := [\n" ++ ",\n".intercalate (fs.map fun f => "  " ++ one f) ++ "]\n"
  return t ++ "\nend Sym\nend A64proof\n"

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-! ## The rules of `Runs`, per function

A forward analysis: at each instruction, which vregs and frame slots may hold nothing the
program put there, how deep the operand stack is, and how
many handlers the function has armed.  It is a report, not a proof: it looks for
reads `Runs` gives no meaning.  A function in `noReturn` ends the path.  For opcodes without a spec, `roles` says what they read and
write; the ones not in it count as touching nothing. -/

instance (o : Op) : Decidable o.ok := by
  cases o <;> (simp only [Mvmproof.Op.ok, Mvmproof.okReg]; infer_instance)

structure Flow where
  /-- bit `v`: vreg `v` may be unknown -/
  k : UInt32
  /-- bit `i`: slot `i` may be unwritten -/
  slots : Nat
  /-- the operand stack, top first: whether each word may be unknown -/
  stk : List Bool
  /-- the handlers this function has armed -/
  hd : Nat
  /-- after a `setjmp`, until it is tested: the vregs that hold its value, and the value, T (it was longjmped to) or NIL -/
  vr : Option (Bool × List Nat)
  deriving BEq, Inhabited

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
  | 0x02, [c] => if c < 0x300 then ([], []) else ([], [0, 16])   -- below 0x300 no words; the result is in x0, by both names
  | 0x70, [d, a, _] => ([a], [d])
  | 0x71, [a, s, _] => ([a, s], [])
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
    ({ x with k := ofK (if K s then kU K d else kAfter (.mov d s) K) }, [])   -- `Runs.movU`
  | .op o | .br o _ =>
    ({ x with k := ofK (kAfter o K) }, rd (Mvmproof.uses o) ++ (if o.ok then [] else ["not ok"]))
  | .bchk i d a _ =>
    let o := Op.arrayLen d a
    ({ x with k := ofK (kAfter o K) }, rd [i, a] ++ if i ≠ d && i ≠ other d then [] else ["index is the length"])
  | .fr o =>
    let x' := { x with k := ofK (kF K ⟨⟨fun _ => 0, none, none, fun _ => 0⟩, [], fun _ => none, [], none, 0, 0, [], fun _ => none⟩ o) }
    let bad := rd (Mvmproof.usesF o)
    match o with
    | .push r => ({ x' with stk := K r :: x.stk }, [])
    | .pop d => ({ x' with stk := x.stk.drop 1, k := x'.k ||| ofK fun v => (v == d && x.stk.headD false) },
        bad ++ if x.stk.isEmpty then ["pop of nothing"] else [])
    | .slotRef _ i => (x', bad ++ (if x.slots.testBit i then ["read slot"] else []) ++ if i < n then [] else ["slot outside"])
    | .slotSet i r =>
      let s := if x.slots.testBit i then x.slots - 2 ^ i else x.slots
      ({ x' with slots := if K r then s + 2 ^ i else s },
        if i < n then [] else ["slot outside"])
    | .slotAref _ _ => (x', bad)
    | .enter np => ({ x' with slots := (List.range np).foldl (fun s i => if 4 ≤ i && s.testBit i then s - 2 ^ i else s) x.slots },
        if np ≤ n then bad else bad ++ ["enter outside"])
  | .call _ => ({ x with k := ofK (kBack K fun _ => false) }, [])
  | .callC _ => ({ x with k := ofK (kBack K fun _ => false) }, [])
  | .callInd q => ({ x with k := ofK (kBack K fun _ => false) }, rd [q])
  | .ret => (x, rd [16] ++ if x.hd = 0 then [] else ["returns with a handler armed"])
  | .setjmp _ => ({ x with k := ofK (kill K 16), hd := x.hd + 1, vr := some (false, [16]) }, rd [19])   -- the way in (`arm`)
  | .clearH _ => ({ x with hd := x.hd - 1 }, if x.hd = 0 then ["clears no handler of its own"] else [])
  | .longjmp _ => (x, [])
  | .copyArgs => ({ x with slots := x.slots % 16 }, [])   -- the slots from 4 on, as if every argument came
  | .sys k => ({ x with k := ofK (kSys K) }, rd (List.range k.nargs))
  | .sysA k => ({ x with k := ofK (kSys K) }, rd k.uses)
  | .clock _ => ({ x with k := ofK (kill K 16) }, [])
  | .page => ({ x with k := ofK (kSys K) }, rd [0])
  | .jit => ({ x with k := ofK (kBack K fun _ => false) }, rd [0])
  | .serial => ({ x with k := ofK (kOut K) }, rd [0])
  | .exit => (x, rd [0])
  | .setTp => ({ x with k := ofK (kRes K) }, rd [0])
  | .clone => ({ x with k := ofK (kRes K) }, rd [0, 1, 2])
  | .signals => ({ x with k := ofK (kSig K) }, [])
  | .saveCtx q => ({ x with k := ofK (kCtx q K) }, rd [q, 4])   -- the way in; on the way back at least as much is known
  | .restoreCtx q => (x, rd [q])
  | .stop _ => (x, [])
  | .trap _ => ({ x with k := ofK (kill K 16) }, rd [19])
  | .wake => ({ x with k := ofK (kWake K) }, rd [19])
  | .look _ => (x, [])
  | .x o =>
    ({ x with k := ofK (kX o K) }, rd o.uses)
  | .f o => ({ x with k := ofK (kFp o K) }, rd o.uses)
  | .lane o => (x, rd o.uses)
  | .blk o => (x, rd o.uses)
  | .b o => ({ x with k := ofK (A64proof.kB o K) }, rd o.uses)
  | .setCenv q => (x, rd [q])
  | .getCenv d => ({ x with k := ofK (kill K d) }, [])
  | .movH .. | .enterH .. => (x, ["a slot in a register"])   -- only in code made at run time
  | .cold .. => (x, ["a cold call"])   -- `--flow` reads them taken apart
  | .other _ =>
    let (us, ds) := roles r
    let ds' := ds.filter (· < 20)
    ({ x with k := ofK fun v => (K v || (r.opc != coldOp && ds'.any (other · == v))) && !ds'.contains v }, rd us)

/-- Where a longjmp to a `setjmp` in state `x` lands (`kLand`).  The slots, V14 and V15 are taken to be as they are here. -/
def landed (x : Flow) : Flow := let K := kOf x.k
  { x with k := ofK fun v => v != 16 && (v < 9 || K v), vr := some (true, [16]) }

/-- What is left of the `setjmp`'s value after `i`. -/
def vrStep (i : Ins) (vr : Option (Bool × List Nat)) : Option (Bool × List Nat) :=
  match i, vr with
  | .setjmp _, vr => vr
  | .op (.mov d s), some (t, vs) => some (t, let vs' := vs.filter fun v => v != d && v != other d; if vs.contains s then d :: vs' else vs')
  | _, _ => none

def succs (F : FnI) (pc : Nat) : List Nat :=
  match F.body[pc]? with
  | some (.br .br t) => [t]
  | some (.other 0x83) => []   -- a tail call
  | some (.br _ t) => [pc + 1, t]
  | some (.bchk _ _ _ t) => [pc + 1, t]
  | some (.cold _ _ _ t) => [t]
  | some .ret | some (.longjmp _) | some .exit | some (.restoreCtx _) | some (.stop _) | none => []
  | _ => if pc + 1 < F.body.size then [pc + 1] else []

/-- Vregs known on entry: the arguments the FRAME-ENTER names, and VA, VL, VN. -/
def flowFn (stop : Nat → Bool) (F : FnI) (rs : Nat → Raw) : Array (Nat × String) := Id.run do
  let np := match F.body[0]? with | some (Ins.fr (FOp.enter np)) => np | _ => 0
  let start : Flow := ⟨ofK fun v => v ≤ 16 && !(v < 4 && v < np), 2 ^ F.n - 1, [], 0, none⟩
  -- one state for each number of handlers armed, and for a `setjmp`'s value not tested yet
  let mut st : Array (List Flow) := Array.replicate F.body.size []
  if F.body.size = 0 then return #[]
  st := st.set! 0 [start]
  let mut work := [(0, start)]
  -- trap 0x530 is only in functions with a variable argument list
  let rest := (List.range F.body.size).any fun i => (rs i).opc = 2 && (rs i).args = [0x530]
  let mut bad : Array (Nat × String) := #[]
  while true do
    let (pc, x) :: rest := work | break
    work := rest
    unless st[pc]!.contains x do continue   -- a later one took its place
    let (y, _) := flowStep F.n x F.body[pc]! (rs pc)
    let y := { y with vr := vrStep F.body[pc]! y.vr }
    let dead := match F.body[pc]! with | .call g => stop g | _ => false
    let ts : List Nat := if dead then [] else succs F pc
    -- the test of a `setjmp`'s value goes one way
    let ts := match F.body[pc]!, x.vr with
      | .br (.bnnull v) t, some (b, vs) => if vs.contains v then [if b then t else pc + 1] else ts
      | .br (.bnull v) t, some (b, vs) => if vs.contains v then [if b then pc + 1 else t] else ts
      | _, _ => ts
    let ys := match F.body[pc]! with | .setjmp _ => [y, landed x] | _ => [y]
    for (t, y) in ts.flatMap fun t => ys.map (t, ·) do
      -- to `bad` a merged check goes with the length register changed: nobody may read it there
      let y := match F.body[pc]! with
        | .bchk _ d _ t' => if t = t' then { y with k := y.k ||| (1 <<< d.toUInt32) } else y
        | _ => y
      if t < F.body.size then
        match st[t]!.find? fun z => z.hd == y.hd && z.vr == y.vr with
        | none => st := st.set! t (y :: st[t]!); work := (t, y) :: work
        | some z =>
          let w : Flow := ⟨z.k ||| y.k, z.slots ||| y.slots, if z.stk.length = y.stk.length then z.stk.zipWith (· || ·) y.stk else z.stk, z.hd, z.vr⟩
          if z.stk.length != y.stk.length then bad := bad.push (t, "depths differ")
          if w != z then st := st.set! t (w :: st[t]!.erase z); work := (t, w) :: work
  for pc in [0:F.body.size] do
    if st[pc]!.any fun z => st[pc]!.any fun y => z.hd != y.hd && z.vr.isNone && y.vr.isNone then bad := bad.push (pc, "handler depths differ")
    for x in st[pc]! do
      for s in (flowStep F.n x F.body[pc]! (rs pc)).2 do
        bad := bad.push (pc, if rest && s == "read slot" then "read slot (in an &rest function: guarded by nargs)" else s)
  return bad

def flowReport (fns : Array (FnI × Array Raw)) (stop : Array Bool) (offs : Array Nat) (out : IO.FS.Stream) : IO Unit := do
  let mut tally : Std.HashMap String Nat := {}
  let mut nf := 0
  for f in [0:fns.size] do
    let (F, rs) := fns[f]!
    let bad := flowFn (fun g => stop.getD g false) F fun i => rs.getD i default
    if bad.size > 0 then nf := nf + 1
    for (pc, s) in bad do
      let key := s!"{s} by {match F.body[pc]! with | .bchk .. => "bchk" | _ => hex (rs.getD pc default).opc}"
      let c := tally.getD key 0
      tally := tally.insert key (c + 1)
      if c < 40 then out.putStrLn s!"{key}: fn {f} (bytecode {offs[f]!}) ins {pc} args {(rs.getD pc default).args}"
  IO.println s!"FLOW: {nf} functions of {fns.size} with a read the rules do not allow"
  for (s, c) in tally.toArray.qsort (fun a b => a.2 > b.2) do IO.println s!"  {c}  {s}"

/-- What a dump says, or a page of `gen/pages.lisp`. -/
structure Lines where
  rs : Array Raw := #[]
  fs : Array FRaw := #[]
  cold : Std.HashMap Nat Cold := {}
  /-- `h`: a function's slots in registers -/
  homes : Std.HashMap Nat (List (Nat × Nat)) := {}
  /-- `k`: a function outside the module, its linkage cell and its word -/
  links : Std.HashMap Nat (Nat × Nat) := {}
  /-- `t`, `r`: this page is a thunk; with a cache or not, where it goes or whose it is, and the places of its name -/
  thk : Option (Bool × Nat × List Nat) := none
  bad : Nat := 0
  deriving Inhabited

def Lines.add (x : Lines) (l : String) : IO Lines := do
  let l := (l.dropEnd 1).toString
  let no : IO Lines := do if x.bad < 9 then IO.eprintln s!"unparsed: {l}"
                          return { x with bad := x.bad + 1 }
  if l.startsWith "i " then
    match parseI l with
    | some r => return { x with rs := x.rs.push r }
    | none => no
  else if l.startsWith "f " then
    match (l.splitOn " ").drop 1 |>.mapM (·.toInt?) with
    | some [o, len, n, e, ob] => return if len ≠ 0 then { x with fs := x.fs.push ⟨o.toNat, len.toNat, if n < 0 then 100000 else n.toNat, e.toNat, ob.toNat⟩ } else x
    | _ => no
  else if l.startsWith "c " then
    match nats l with
    | some [o, c, a, b, _] => return { x with cold := x.cold.insert o ⟨c, a, b⟩ }
    | _ => no
  else if l.startsWith "h " then
    let rec two : List Nat → Option (List (Nat × Nat))
      | [] => some []
      | a :: b :: r => (two r).map ((a, b) :: ·)
      | [_] => none
    match nats l with
    | some (o :: r) => match two r with
      | some hs => return { x with homes := x.homes.insert o hs }
      | none => no
    | _ => no
  else if l.startsWith "k " then
    match nats l with
    | some [t, c, w] => return { x with links := x.links.insert t (c, w) }
    | _ => no
  else if l.startsWith "q " || l.startsWith "r " then
    match nats l with
    | some (a :: r) => return { x with thk := some (l.startsWith "q ", a, r) }
    | _ => no
  else return x

/-- A page: its first word's index, its words, its lines (positions from the page's start). -/
structure Page where
  i : Nat
  ws : Array UInt32
  ls : Lines
  deriving Inhabited

def hexNat (s : String) : Nat := s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 55)) 0

/-- The pages in the file, how many the builder gave up, the `%KREST`s, the linkage cells and the patched pads (place, thunk, words). -/
def readPages (file : String) (base : Nat) : IO (Array Page × Nat × List Nat × Array Nat × Array (Nat × Nat × List UInt32)) := do
  let h ← IO.FS.Handle.mk file .read
  let mut ps : Array Page := #[]
  let mut cur : Option Page := none
  let mut no := 0; let mut krest := []; let mut cells := #[]; let mut pads := #[]
  while true do
    let l ← h.getLine
    if l.isEmpty then break
    if l.startsWith "p " then
      if let some p := cur then ps := ps.push p
      let [b, _] := (nats (l.dropEnd 1).toString).getD [] | throw (.userError s!"unparsed: {l}")
      if b < base ∨ (b - base) % 4 ≠ 0 then throw (.userError s!"a page at {b}")
      cur := some ⟨(b - base) / 4, #[], {}⟩
    else if l.startsWith "x" then no := no + 1
    else if l.startsWith "e " then krest := (nats (l.dropEnd 1).toString).getD []
    else if l.startsWith "l " then cells := cells ++ ((nats (l.dropEnd 1).toString).getD [0]).toArray
    else if l.startsWith "u " then
      let [_, a, t, w0, w1, w2, w3] := (l.dropEnd 1).toString.splitOn " " | throw (.userError s!"unparsed: {l}")
      let some a := a.toNat? | throw (.userError s!"unparsed: {l}")
      if a < base ∨ (a - base) % 4 ≠ 0 then throw (.userError s!"a pad at {a}")
      pads := pads.push ((a - base) / 4, t.toNat?.getD 0, [w0, w1, w2, w3].map fun w => UInt32.ofNat (hexNat w))
    else if let some p := cur then
      cur := none
      if l.startsWith "w " then
        cur := some { p with ws := ((l.dropEnd 1).toString.splitOn " ").drop 1 |>.foldl (fun a w => a.push (UInt32.ofNat (hexNat w))) p.ws }
      else cur := some { p with ls := ← p.ls.add l }
  if let some p := cur then ps := ps.push p
  return (ps, no, krest, cells, pads)

/-- The image's words, and each page's where it is.  `ps`: sorted. -/
def codeWith (a : Array UInt32) (ps : Array Page) : Code where
  len := ps.foldl (fun n p => max n (p.i + p.ws.size)) a.size
  word i := if h : i < a.size then some a[i] else Id.run do
    -- the last page that starts at i or before
    let mut lo := 0
    let mut hi := ps.size
    while lo < hi do
      let m := (lo + hi) / 2
      if ps[m]!.i ≤ i then lo := m + 1 else hi := m
    if lo = 0 then none else let p := ps[lo - 1]!; p.ws[i - p.i]?

/-- The functions of page `p`, each with its place in the bytecode, from the words `code`; `n`: how many functions are before them. -/
def Page.fns (p : Page) (push pop : UInt64) (base : Nat) (code : Code) (n : Nat) : Array (HomeF × Nat) × Nat := Id.run do
  let sh : Nat → Nat := (p.i + ·)
  let rs := p.ls.rs.map fun r => { r with at? := r.at?.map fun (a, b) => (sh a, sh b) }
  let cold := p.ls.cold.fold (fun m k c => m.insert k { c with a := sh c.a, b := sh c.b }) ({} : Std.HashMap Nat Cold)
  let mut fnAt : Std.HashMap Nat Nat := {}
  for k in [0:p.ls.fs.size] do fnAt := fnAt.insert p.ls.fs[k]!.off (n + k)
  let word (t : Nat) : UInt64 := match fnAt[t]? with
    | some f => UInt64.ofNat (base + 4 * sh p.ls.fs[f - n]!.obj + 3)
    | none => UInt64.ofNat (p.ls.links.getD t (0, 0)).2
  let jit : Jit := { push, pop, word, cell := fun t => UInt64.ofNat (p.ls.links.getD t (0, 0)).1 }
  let mut k := 0
  let mut out := #[]
  for F in p.ls.fs do
    let (f, raws, k') := mkFn (some jit) base code rs fnAt cold { F with ent := sh F.ent, obj := sh F.obj } k
    k := k'
    out := out.push (homed code (p.ls.homes.getD F.off []) f raws, F.off)
  return (out, p.ls.bad + if k ≠ rs.size then 1 else 0)

/-- `n` times: one bit of one word of the pages is the other one, the page's functions are read again from the words as they are then, and
checked.  How many were not noticed, and where. -/
def flips (n : Nat) (H : HImg) (ps : Array Page) (first : Array Nat) (push pop : UInt64) : IO Unit := do
  -- the thunks: every bit of every word, the cache's too (its words are no code, and may be anything)
  let mut seen := 0; let mut data := 0; let mut lost := 0
  let I := H.img
  unless H.thks.all I.thkB do IO.println "a thunk is refused as it is"
  for t in H.thks do
    for k in [0:24] do
      for b in [0:32] do
        let i := t.1 + k
        let code : Code := { H.code with word := fun j => if j = i then (H.code.word j).map (· ^^^ (1 <<< b.toUInt32)) else H.code.word j }
        if !({ I with code } : Img).thkB t then seen := seen + 1
        else if k ≥ (if t.2.cache then 19 else 16) then data := data + 1
        else lost := lost + 1
  IO.println s!"every bit of the {H.thks.size} thunks changed, one at a time: {seen} noticed, {lost} not, and {data} behind their code"
  let keep := (List.range ps.size).filter fun k => ps[k]!.ls.thk.isNone
  let (ps, first) := ((keep.map fun k => ps[k]!).toArray, (keep.map fun k => first[k]!).toArray)
  let total := ps.foldl (fun n p => n + p.ws.size) 0
  let mut x : UInt64 := 0x9E3779B97F4A7C15
  let mut missed := 0; let mut outside := 0
  for _ in [0:n] do
    x := x ^^^ (x <<< 13); x := x ^^^ (x >>> 7); x := x ^^^ (x <<< 17)
    let mut at_ := (x >>> 8).toNat % total
    let bit := (x &&& 31).toUInt32
    let mut k := 0
    while at_ ≥ ps[k]!.ws.size do at_ := at_ - ps[k]!.ws.size; k := k + 1
    let p := ps[k]!; let i := p.i + at_; let old := p.ws[at_]!
    let code : Code := { H.code with word := fun j => if j = i then some (old ^^^ (1 <<< bit)) else H.code.word j }
    let (fs, _) := p.fns push pop H.base code first[k]!
    let mut fns := H.fns
    for q in [0:fs.size] do fns := fns.set! (first[k]! + q) fs[q]!.1
    let H' : HImg := { H with code, fns }
    let J := H'.img
    let ok := (List.range fs.size).all fun q => H'.fnB fs[q]!.1 && J.fnB (first[k]! + q) J.fns[first[k]! + q]!
    if ok then
      missed := missed + 1
      -- no instruction's and no prologue's word: what is between two functions
      let inside := fs.any fun (f, _) => f.f.ent ≤ i && i < f.f.adr.getD f.f.body.size 0
      unless inside do outside := outside + 1
      if inside || missed - outside + outside ≤ 5 then IO.println s!"  not noticed: page {H.base + 4 * p.i} word {at_} {hex old.toNat} bit {bit}{if inside then "" else ", between functions"}"
  IO.println s!"one bit changed, {n} times: {n - missed} noticed, {missed} not, {outside} of these in words between functions"

/-- The image `I` and the pages that its program made.  `gcw`: the place of the collector's first word. -/
def checkPages (file : String) (nflip : Nat) (gcw : Option Nat) (ws : Array UInt32) (I : Img) : IO UInt32 := do
  let (ps, no, krest, cells, pads) ← readPages file I.base
  let ps := ps.qsort fun p q => p.i < q.i
  for k in [1:ps.size] do
    if ps[k]!.i < ps[k - 1]!.i + ps[k - 1]!.ws.size then IO.println s!"two pages in one place: {I.base + 4 * ps[k]!.i}"; return 1
  -- the image's words as the program left them: the pads it patched
  let ws' := pads.foldl (fun a (i, _, w) => (List.range 4).foldl (fun a k => a.set! (i + k) (w.getD k 0)) a) ws
  let code := codeWith ws' ps
  -- the handler's routines: where the image itself calls them
  let find (want : Ins → Option Nat) : Option UInt64 := I.fns.findSome? fun F => (F.body.findIdx? fun x => (want x).isSome).bind fun i =>
    (want F.body[i]!).map fun o => let p := F.adr.getD i 0 + o; UInt64.ofNat (I.base + 4 * ((p : Int) + Img.off26 I.code p).toNat)
  let some push := find (fun x => match x with | .setjmp _ => some 5 | _ => none) | IO.println "no setjmp in the image"; return 1
  let some pop := find (fun x => match x with | .longjmp _ => some 12 | _ => none) | IO.println "no longjmp in the image"; return 1
  let mut fns : Array HomeF := I.fns.map fun f => { f }
  let n0 := fns.size
  let mut who : Array (Nat × Nat) := #[]   -- for each new function its page and its place in the bytecode
  let mut bad := 0
  let mut start : Array Nat := #[]
  for p in ps do
    start := start.push fns.size
    let (fs, b) := p.fns push pop I.base code fns.size
    bad := bad + b
    for (f, off) in fs do
      fns := fns.push f
      who := who.push (I.base + 4 * p.i, off)
  -- the thunks: where each goes, by the image's tables and the file's words
  let mut objs : Std.HashMap Nat Nat := {}
  for f in [0:fns.size] do objs := objs.insert (I.base + 4 * fns[f]!.f.obj) f
  let mut thks : Array (Nat × Thk) := #[]
  for p in ps do
    if let some (cache, a, ix) := p.ls.thk then
      let to : Option Nat := if cache then objs[a]? else
        let w := (ws.getD ((a - I.base) / 4 + 3) 0).toNat
        if w &&& 0xFFFFE01F = 0xD28A4011 then (krest[w / 32 % 256]?).bind (objs[·]?) else none
      -- a name may be in the vector more than once: any of its places will do
      let t? := to.bind fun to => (ix.map fun idx => (p.i, (⟨cache, idx, to⟩ : Thk))).find? fun t => ({ code, base := I.base, fns := I.fns } : Img).thkB t
      match t? with
      | some t => thks := thks.push t
      | none => bad := bad + 1; IO.println s!"NOT a thunk as its tables say: {I.base + 4 * p.i} {" ".intercalate (p.ws.toList.map fun w => hex w.toNat)}"
  let mut reds : Array Nat := #[]
  let thkPl : Std.HashSet Nat := thks.foldl (fun m t => m.insert (I.base + 4 * t.1)) {}
  for (i, t, w) in pads do
    match I.fns.findIdx? fun F => F.ent == i && F.obj == i + 4 with
    | some f => reds := reds.push f
    | none => bad := bad + 1; IO.println s!"a patched pad of no function: {I.base + 4 * i}"
    let q := (w.getD 2 0).toNat + 2 ^ 32 * (w.getD 3 0).toNat
    unless q = t ∧ thkPl.contains t do bad := bad + 1; IO.println s!"the pad at {I.base + 4 * i} goes to {q}, and its name's thunk is {t}"
  if pads.size > 0 then IO.println s!"{pads.size} call pads patched, {(pads.filter fun (_, t, w) => (w.getD 2 0).toNat + 2 ^ 32 * (w.getD 3 0).toNat = t && thkPl.contains t).size} of them to their name's thunk"
  let H : HImg := { code, base := I.base, fns, gen := I.gen, stw := I.stw, thks, reds }
  let thkAt : Std.HashSet Nat := thks.foldl (fun m t => m.insert (I.base + 4 * t.1)) {}
  -- what the pages name, what the linkage cells and the thunks' caches hold: a function's address or a thunk's
  let kind (a : Nat) : Nat := if a = 0 then 0 else if objs.contains a then 1 else if thkAt.contains a then 2 else 3
  let count (as : List Nat) : String := let c := as.map kind; s!"{as.length}: {c.count 1} a function, {c.count 2} a thunk, {c.count 0} nothing, {c.count 3} something else"
  IO.println s!"{thks.size} thunks, {(thks.filter (·.2.cache)).size} of them with a cache"
  IO.println s!"  addresses in the pages' names {count (ps.toList.flatMap fun p => p.ls.links.toList.map fun (_, _, w) => w - 3)}"
  IO.println s!"  in the linkage cells {count cells.toList}"
  IO.println s!"  in the thunks' caches {count ((ps.toList.filter fun p => p.ls.thk.any (·.1)).map fun p => (p.ws.getD 22 0).toNat + 2 ^ 32 * (p.ws.getD 23 0).toNat)}"
  let J := H.img
  let mut total := 0; let mut others : Std.HashMap Nat Nat := {}; let mut kinds : Std.HashMap String Nat := {}
  let mut homes := 0; let mut slots := 0
  for f in [n0:fns.size] do
    if fns[f]!.hs ≠ [] then homes := homes + 1; slots := slots + fns[f]!.hs.length
    for x in J.fns[f]!.body do
      total := total + 1
      if let .other c := x then others := others.insert c (others.getD c 0 + 1)
      let key := insName x
      kinds := kinds.insert key (kinds.getD key 0 + 1)
  let nw := ps.foldl (fun n p => n + p.ws.size) 0
  IO.println s!"{ps.size} pages made at run time ({no} given up), {nw} words, {fns.size - n0} functions, {total} instructions; {homes} functions with {slots} slots in registers; {bad} lines or pages not understood"
  IO.println s!"  {" ".intercalate ((kinds.toArray.qsort fun a b => a.2 > b.2).toList.map fun (k, v) => s!"{k}:{v}")}"
  if others.size > 0 then IO.println s!"  without a theorem: {" ".intercalate ((others.toArray.qsort fun a b => a.2 > b.2).toList.map fun (k, v) => s!"{hex k}:{v}")}"
  let mut nb := 0
  let mut byOp : Std.HashMap String Nat := {}
  for f in [n0:fns.size] do
    let F := J.fns[f]!
    let (pg, off) := who[f - n0]!
    let hb := H.fnB fns[f]!
    if hb && J.fnB f F then continue
    nb := nb + 1
    let mut first := true
    unless hb do
      byOp := byOp.insert "homes" (byOp.getD "homes" 0 + 1); first := false
      if byOp.getD "homes" 0 ≤ 3 then IO.println s!"page {pg} fn at {off}: the slots in registers {fns[f]!.hs}"
    for i in [0:F.body.size] do
      let x := F.body[i]!
      if insOk J f F i x then continue
      let a := F.adr.getD i 0; let b := F.adr.getD (i + 1) 0
      let key := insName x
      let c := byOp.getD key 0
      byOp := byOp.insert key (c + 1); first := false
      if c < 3 then
        IO.println s!"page {pg} fn at {off} ins {i} {key} at {a - (pg - I.base) / 4}-{b - (pg - I.base) / 4}: {" ".intercalate ((List.range (b - a)).map fun x => hex (code.getD (a + x) 0).toNat)}"
        IO.println s!"   {" ".intercalate ((want F.n x).map fun x => hex x.toNat)}  cache {F.cch.getD i []}"
    if first then
      byOp := byOp.insert "prologue" (byOp.getD "prologue" 0 + 1)
      if byOp.getD "prologue" 0 ≤ 3 then IO.println s!"page {pg} fn at {off}: prologue, n {F.n}"
  if nb > 0 then IO.println s!"NOT PLACED: {nb} functions made at run time; at fault: {byOp.toList.map fun (a, b) => s!"{a} {b}"}"; return 1
  -- without the collector's first word, too (`Proofs/SettledHomes.lean`)
  let blanked := Task.spawn fun _ => match gcw with
    | some k => (code.word k).isSome && ({ J with code := { code with word := fun i => if i = k then some 0 else code.word i } } : Img).placedB
    | none => false
  -- and without the one to which that goes (`Proofs/AmongX.lean`)
  let blanked2 := Task.spawn fun _ => match gcw with
    | some k => (code.word (k + 1279)).isSome && code.word (k + 1279) != some wLit17 && ({ J with code := { code with word := fun i => if i = k ∨ i = k + 1279 then some 0 else code.word i } } : Img).placedB
    | none => false
  -- and with the traps into a safe region and out of one as one step each, without their first words (`Runs.trap`)
  let ts := J.fns.toList.flatMap trapWs
  let blanked3 := Task.spawn fun _ => match gcw with
    | some k =>
      let z : Std.HashSet Nat := .ofList (k :: (k + 1279) :: ts)
      let H' : HImg := { H with code := { code with word := fun i => if z.contains i then some 0 else code.word i }, fns := H.fns.map fun (F : HomeF) => { F with f := { F.f with body := F.f.body.map trapI } } }
      ts.all (fun i => (code.word i).isSome && code.word i != some wLit17) && H'.homesB && H'.img.placedB
    | none => false
  -- and with those out of one as `Runs.wake`, and the polls as `Runs.look0`, without the words that load the flag
  let ls := J.fns.toList.flatMap lookWs
  let blanked4 := Task.spawn fun _ => match gcw with
    | some k =>
      let z : Std.HashSet Nat := .ofList (k :: (k + 1279) :: ls)
      let H' : HImg := { H with code := { code with word := fun i => if z.contains i then some 0 else code.word i }, fns := H.fns.map fun (F : HomeF) =>
        let F' : HomeF := { F with f := { F.f with body := F.f.body.map lookI } }
        { F' with f := { F'.f with cch := lookC F'.fn.body F.f.cch } } }
      ls.all (fun i => (code.word i).isSome && code.word i != some wLit17) && H'.homesB && H'.img.placedB
    | none => false
  if bad == 0 && others.isEmpty && H.homesB && J.placedB then
    unless blanked.get do IO.println "NOT placed without the collector's first word"; return 1
    unless blanked2.get do IO.println "NOT placed without the collector's first word and word 1278"; return 1
    unless blanked3.get do IO.println "NOT placed with the traps as one step"; return 1
    unless blanked4.get do IO.println "NOT placed with the polls' flag others' to write and the registers old behind a safe region"; return 1
    IO.println s!"placed without the collector's first word, too, and without that and word 1278, and with the {ts.length} traps into safe regions and out as one step each, without their first words; and with the registers old behind them and the flag of the {ls.length - ts.length} polls others' to write, without the words that load it"
    IO.println "PLACED: the image and the pages, every instruction's code the proved template, every slot in a register as the bytecode has it"
    if nflip > 0 then flips nflip H ps start push pop
    return 0
  IO.println "NOT PLACED"
  return 1

unsafe def main (args : List String) : IO UInt32 := do
  let dump :: _ := args | IO.eprintln "usage: imgcheck DUMP"; return 2
  let bytes ← IO.FS.readBinFile (dump ++ ".bin")
  let mut code : Array UInt32 := Array.mkEmpty (bytes.size / 4)
  for i in [0:bytes.size / 4] do
    let b := fun k => (bytes.get! (4 * i + k)).toUInt32
    code := code.push (b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24))
  -- the words of the finished file instead, when it is given: its one segment is at 0x400000, the code at +0x78
  if let some file := (args.dropWhile (· ≠ "--elf")).drop 1 |>.head? then
    let elf ← IO.FS.readBinFile file
    let mut diff := 0
    for i in [0:code.size] do
      let b := fun k => (elf.get! (0x78 + 4 * i + k)).toUInt32
      let w := b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24)
      if w ≠ code[i]! then diff := diff + 1
      code := code.set! i w
    IO.println s!"words of {file}: {diff} are not the dump's"
  let h ← IO.FS.Handle.mk (dump ++ ".txt") .read
  let mut ls : Lines := {}
  while true do
    let l ← h.getLine
    if l.isEmpty then break
    ls ← ls.add l
  let ⟨rs, fs, cold, _, _, _, bad0⟩ := ls
  let mut bad := bad0
  IO.println s!"{code.size} words, {fs.size} functions, {rs.size} instructions, {cold.size} cold calls, {bad} lines not understood"
  let mut fnAt : Std.HashMap Nat Nat := {}
  for i in [0:fs.size] do fnAt := fnAt.insert fs[i]!.off i
  let mut fns : Array FnI := #[]
  let mut k := 0
  for F in fs do
    let (f, _, k') := mkFn none 0x400078 code rs fnAt cold F k
    k := k'
    fns := fns.push f
  if let some file := (args.dropWhile (· ≠ "--sym")).drop 1 |>.head? then
    let gs := genOf code 0x400078 fns .sub
    let table (g : Nat) (s0 : Sym.Sy) (Fs : List (List (Sym.C × Bool))) (name : String) : IO (Option (String × Nat)) := do
      let seen ← IO.mkRef #[]
      for F in Fs do
        if (← symTrace fns F gs g 0 s0 seen).isNone then return none
      let seen ← seen.get
      return some (leanTbl name fns seen, seen.size)
    if let some (t, n) ← table 2974 Sym.two (Sym.mulCases.map Sym.MCase.facts) "mulT" then
      IO.FS.writeFile (file ++ ".mul") t
      IO.println s!"mul: {n} instructions"
    -- with the least fixnum: each case starts from its own state
    let seen ← IO.mkRef #[]
    for (s0, F) in (Sym.sqS, Sym.sqF) :: Sym.leastCases.map fun c => (c.s0, c.facts) do
      match ← symTrace fns F gs 2974 0 s0 seen with
      | none => return 1
      | some (r, o) => if args.contains "--state" then IO.println s!"{repr r.reg}\n{repr (r.mem.take 60)}\n{repr (o.filter fun o => !Sym.okOb 576 32 o)}"
    IO.FS.writeFile (file ++ ".least") (leanTbl "leastT" fns (← seen.get) (each := true))
    IO.println s!"mul, least: {(← seen.get).size} instructions"
    if args.contains "--mul" then return 0
    if let some (t, n) ← table 2976 Sym.two (Sym.subCases.map fun (neg, l, w, r) => Sym.subFacts neg l w r) "subT" then
      IO.FS.writeFile (file ++ ".sub") t
      IO.println s!"sub: {n} instructions"
    let some (t, n) ← table 2972 Sym.two (Sym.addCases.map fun (neg, w) => Sym.addFacts neg w) "addT" | return 1
    IO.FS.writeFile file t
    IO.println s!"add: {n} instructions"
    return 0
  if args.contains "--conc" then
    let some gm := genOf code 0x400078 fns .mul | return 1
    let gs := genOf code 0x400078 fns .sub
    IO.println s!"mul {gm}"
    let ns := ((args.dropWhile (· ≠ "--conc")).drop 1).filterMap String.toInt?
    let cls ← IO.mkRef (#[] : Array (List (Sym.C × Bool)))
    let rec go : List Int → IO Unit
      | a :: b :: l => do
        let w (n : Int) : UInt64 := UInt64.ofInt (2 * n)
        let ρ : Nat → UInt64 := fun i => match i with | 0 => w a | 1 => w b | 17 => 0x10000000 | 18 => 0x20000000 | 19 => 0xDEAD0001 | 101 => 0 | _ => 0x7000000
        let F ← IO.mkRef (Sym.mulFix 4096); let R ← IO.mkRef #[]; let seen ← IO.mkRef #[]
        let r ← symConc fns R ρ F gs gm 0 (Sym.two.lit (if w a = Sym.leastW then some 0 else none) (if w b = Sym.leastW then some 1 else none)) seen
        let F1 := (← F.get).filter fun (c, _) => match c with | .tz (.x _) (.k 1) => false | _ => true
        if (← cls.get).contains F1 then return ← go l
        cls.modify (·.push F1)
        if args.contains "--short" then
          IO.println s!"== {(← cls.get).size}: {a} * {b}: {if r.isSome then "ran" else "stopped"}, {(← R.get).size} names"
          let nm (e : Sym.E) : String := ((((toString (repr e)).replace "A64proof.Sym." "").replace "\n" " ").replace "  " "")
          for (c, b) in F1.drop (Sym.mulFix 4096).length do
            match c with
            | .eq (.x n) d => if b ∧ 200 ≤ n then pure () else IO.println s!"    {b} eq x{n} {nm d}"
            | c => IO.println s!"    {b} {((toString (repr c)).replace "A64proof.Sym." "").replace "\n" " "}"
          return ← go l
        IO.println s!"== {a} * {b}: {if r.isSome then "ran" else "stopped"}, {(← seen.get).size} instructions, {((← seen.get).toList.map (·.1)).eraseDups.length} functions"
        for (c, b) in (← F.get).drop (Sym.mulFix 4096).length do IO.println s!"  {((toString (repr c)).replace "A64proof.Sym." "").replace "\n" " "} {b}"
        if let some (s, _) := r then IO.println s!"  = {((toString (repr (s.get 16))).replace "A64proof.Sym." "").replace "\n" " "}"
        go l
      | _ => pure ()
    go ns
    return 0
  -- a function's instructions, by its place in the bytecode
  if let some o := (args.dropWhile (· ≠ "--show")).drop 1 |>.head? then
    for f in [0:fs.size] do
      if some fs[f]!.off = o.toNat? then
        IO.println s!"function {f}, {fns[f]!.n} slots"
        for i in [0:fns[f]!.body.size] do IO.println s!"{i} {showIns fns[f]!.body[i]!}"
    return 0
  if args.contains "--flow" then
    let mut gs : Array (FnI × Array Raw) := #[]
    k := 0
    for F in fs do
      let (f, r, k') := mkFn none 0x400078 code rs fnAt {} F k
      k := k'
      gs := gs.push (f, r)
    IO.FS.withFile (dump ++ ".flow") .write fun h => flowReport gs #[] (fs.map (·.off)) (.ofHandle h)
    return 0
  let ga := genOf code 0x400078 fns .add; let gs := genOf code 0x400078 fns .sub; let gm := genOf code 0x400078 fns .mul
  let img : Img := { code := code, base := 0x400078, fns := fns, stw := true, gen := fun | .add => ga | .sub => gs | .mul => gm }
  let genName := fun (g : Option Nat) => match g with | some g => s!"{g} (bytecode {fs[g]!.off})" | none => "not found"
  IO.println s!"behind the checked arithmetic: add {genName ga}, sub {genName gs}, mul {genName gm}"
  let slow := fns.foldl (fun (n : Nat × Nat) F => F.body.foldl (fun n x => match x with
    | .x (.poll ..) => (n.1, n.2 + 1) | .x o => if o.gen.isSome then (n.1 + 1, n.2) else n | _ => n) n) (0, 0)
  IO.println s!"slow ways checked with them: {slow.1} of overflow, {slow.2} of yield"
  let guards := fns.foldl (fun n F => F.body.foldl (fun n x => if gSite x ≠ 0 then n + 1 else n) n) 0
  IO.println s!"calls of the shared-store guard, each with the routine's words where it goes: {guards}"
  -- without one of the three nothing would be said of its tails
  unless ga.isSome && gs.isSome && gm.isSome do bad := bad + 1
  -- what `generic_add` takes for granted of the program; and that a table with one instruction moved, or one of another function, is noticed
  let tables := [("GENERIC-ADD", Sym.addT, ga == some 2972), ("GENERIC-SUBTRACT", Sym.subT, gs == some 2976), ("GENERIC-MULTIPLY", Sym.mulT, gm == some 2974), ("GENERIC-MULTIPLY with -2^62", Sym.leastT, gm == some 2974 && gs == some 2976)]
  for (name, T, g) in tables do
    let n := T.foldl (fun n t => t.2.2.foldl (fun n p => n + p.2.length) n) 0
    let ok := g && Sym.hasB img T
    let mut wrong := 0; let mut tried := 0
    for h : t in [0:T.length] do
      let (f, m, l) := T[t]
      for T' in [T.set t (f + 1, m, l), T.set t (f, m + 1, l), T.set t (f, m, l.map fun (q, p) => (q, p.map fun (pc, i) => (pc + 1, i))), T.set t (f, m, (0, [(l.getLast!.1, .call 0)]) :: l)] do
        tried := tried + 1
        if Sym.hasB img T' then wrong := wrong + 1
    IO.println s!"behind {name}: {n} instructions of {T.length} functions, {if ok then "as its theorem has them" else "NOT as its theorem has them"}; {tried - wrong} of {tried} altered tables noticed"
    unless ok && wrong = 0 do bad := bad + 1
  -- the collector's words: `scan_word` and `copy_object` once, the scan loop where it calls them from
  let stands (T : List UInt32) (at_ : Nat) : Bool := (List.range T.length).all fun i => code[at_ + i]? == T[i]?
  let places := (List.range code.size).filter fun i => code[i]? == Gcr.scanW.head? && stands Gcr.scanW i
  match places with
  | [a] =>
    let ps : List (String × List UInt32 × Nat) := [("the park", Gcr.parkW, 1158), ("the entry", Gcr.entAW, 1278), ("the CPU's block", Gcr.entHW, 1306), ("whether all are to stop", Gcr.entIW, 1374), ("the way back without a collection", Gcr.bakW, 1376), ("the entry's counters", Gcr.entBW, 1409), ("the clock", [clkW9], 1449), ("the space's block", Gcr.entCW, 1450), ("the flag and the waits", Gcr.takW, 1492), ("the flag given back", Gcr.givW, 3390), ("the entry's park", Gcr.cmW, 1306), ("the stop", Gcr.stpAW, 1492), ("the others' records", Gcr.stpBW, 1518), ("the lock arena", Gcr.stpCW, 1583), ("the stopped threads", Gcr.recW, 1833), ("a piece's objects", Gcr.wkAW, 1921), ("the lock arena", Gcr.arnW, 2022), ("its objects", Gcr.wkBW, 2026), ("the registers", Gcr.entDW, 1606),
      ("the roots", Gcr.rootW, 1708), ("the way past the old space", Gcr.gapW, 2126), ("the scan loop", Gcr.loopW, 2487), ("the way out of it", Gcr.finZW, 2587), ("the clearing", Gcr.finAW, 2680),
      ("the question for a new space", Gcr.finBW, 2864), ("and for old ones", Gcr.finCW, 2918), ("the swap", Gcr.finDW, 3247), ("the clock again", [clkW9], 3285), ("the counters", Gcr.finEW, 3286), ("the arena, emptied", Gcr.evaW, 3323), ("the flag", Gcr.relW, 3390), ("the registers kept meanwhile", Gcr.popW, 3424), ("the return", Gcr.finFW, 3427)]
    IO.println s!"the collector: scan_word at {hex (0x400078 + 4 * a)}"
    -- the word before it is where x28 points
    let first := 0 < a && code[a - 1]? == some Gcr.trampW
    IO.println s!"  the word before it: {if first then "a branch to the entry, as the theorem has it" else "NOT as the theorem has it"}"
    unless first do bad := bad + 1
    for (n, T, d) in ps do
      let ok := stands T (a + d)
      -- one word further it must not stand, or the comparison says nothing
      let off := stands T (a + d + 1)
      IO.println s!"  {n}: {T.length} words {if ok then "as the theorem has them" else "NOT as the theorem has them"}"
      unless ok && !off do bad := bad + 1
  | l => IO.println s!"the collector: scan_word NOT found once, but {l.length} times"; bad := bad + 1
  -- each `fn-addr`'s word against the entry of the function it names (`XOp.lic` says only which word it is)
  if args.contains "--elf" then
    let mut good := 0; let mut undef := 0; let mut wrong := 0
    for r in rs do
      if r.opc = 0xA7 then
        match r.args, r.at? with
        | [_, t], some (a, _) => match fnAt[t.toNat]? with
          | some f => if (halves code a 2).toNat = 0x400078 + 4 * fs[f]!.obj + 3 then good := good + 1 else wrong := wrong + 1
          | none => undef := undef + 1
        | _, _ => wrong := wrong + 1
    IO.println s!"fn-addr: {good} hold their function's entry, tag 3; {undef} name no function; {wrong} wrong"
  let mut others : Std.HashMap Nat Nat := {}
  let mut total := 0
  let mut proved := 0
  let mut full := 0
  let mut merged := 0
  for f in fns do
    let mut ok := true
    total := total + f.body.size
    for i in f.body do
      if i.spec then proved := proved + 1 else
        ok := false
        let c := match i with | .other c => c | _ => 999
        others := others.insert c (others.getD c 0 + 1)
      if let .bchk .. := i then merged := merged + 1
    if ok then full := full + 1
  IO.println s!"{k} instructions used, {total} after merging ({merged} bounds checks); {proved} proved, {total - proved} not; {full} functions have none of those"
  for (c, v) in others.toArray.qsort (fun a b => a.2 > b.2) do IO.print s!" {if c = coldOp then "cold" else hex c}:{v}"
  IO.println ""
  let after (o : String) : Option String := (args.dropWhile (· ≠ o)).drop 1 |>.head?
  -- the collector's first word is the one before its scan
  let gcw : Option Nat := match places with
    | [a] => if 0 < a then some (a - 1) else none
    | _ => none
  if let some file := after "--pages" then
    if bad ≠ 0 ∨ k ≠ rs.size then IO.println "the dump is not understood"; return 1
    return ← checkPages file (((after "--flips").bind (·.toNat?)).getD 0) gcw code img
  -- the program must not need the collector's first word (`Proofs/Settled.lean`): it is placed in the code without it, too
  let blanked := Task.spawn fun _ => match gcw with
    | some k => ({ img with code := code.set! k 0 } : Img).placedB
    | none => false
  -- nor the one to which that goes (`Proofs/AmongX.lean`; with `cut_blank` that is what `Pth.goesX` asks of the code)
  let blanked2 := Task.spawn fun _ => match gcw with
    | some k => decide (k + 1279 < code.size) && code[k + 1279]? != some wLit17 && ({ img with code := (code.set! k 0).set! (k + 1279) 0 } : Img).placedB
    | none => false
  -- and with the traps into a safe region and out of one as one step each, without their first words (`Runs.trap`; again `cut_blank`)
  let ts := fns.toList.flatMap trapWs
  let blanked3 := Task.spawn fun _ => match gcw with
    | some k => ts.all (fun i => decide (i < code.size) && code[i]? != some wLit17) &&
      ({ img with code := (ts.foldl (fun (c : Array UInt32) i => c.set! i 0) ((code.set! k 0).set! (k + 1279) 0) : Array UInt32), fns := fns.map fun (F : FnI) => { F with body := F.body.map trapI } } : Img).placedB
    | none => false
  -- and with those out of one as `Runs.wake`, and the polls as `Runs.look0`, without the words that load the flag
  let pw := fns.toList.flatMap lookWs
  let blanked4 := Task.spawn fun _ => match gcw with
    | some k => pw.all (fun i => decide (i < code.size) && code[i]? != some wLit17) &&
      ({ img with code := (pw.foldl (fun (c : Array UInt32) i => c.set! i 0) ((code.set! k 0).set! (k + 1279) 0) : Array UInt32), fns := fns.map fun (F : FnI) =>
        let b := F.body.map lookI
        { F with body := b, cch := lookC b F.cch } } : Img).placedB
    | none => false
  if img.placedB && bad == 0 && k == rs.size then
    unless blanked.get do IO.println "NOT placed without the collector's first word"; return 1
    unless blanked2.get do IO.println "NOT placed without the collector's first word and word 1278"; return 1
    unless blanked3.get do IO.println "NOT placed with the traps as one step"; return 1
    unless blanked4.get do IO.println "NOT placed with the polls' flag others' to write and the registers old behind a safe region"; return 1
    IO.println s!"placed without the collector's first word, too, and without that and word 1278, and with the {ts.length} traps into safe regions and out as one step each, without their first words; and with the registers old behind them and the flag of the {pw.length - ts.length} polls others' to write, without the words that load it"
    IO.println "PLACED: every instruction's code is the proved template, every branch and call reaches its target"
    return 0
  let mut nb := 0
  let mut byOp : Std.HashMap String Nat := {}
  for f in [0:fns.size] do
    let F := fns[f]!
    if F.n > 256 then
      nb := nb + 1
      byOp := byOp.insert "no frame" (byOp.getD "no frame" 0 + 1)
      if byOp.getD "no frame" 0 ≤ 3 then IO.println s!"fn {f} (bytecode {fs[f]!.off}): no frame"
      continue
    if img.fnB f F then continue
    nb := nb + 1
    let mut first := true
    for i in [0:F.body.size] do
      let x := F.body[i]!
      if insOk img f F i x then continue
      let a := F.adr.getD i 0
      let b := F.adr.getD (i + 1) 0
      let key := insName x
      let c := byOp.getD key 0
      byOp := byOp.insert key (c + 1)
      first := false
      if c < 3 then
        IO.println s!"fn {f} (bytecode {fs[f]!.off}) ins {i} {key} at {a}-{b}: {" ".intercalate ((List.range (b - a)).map fun x => hex (code.getD (a + x) 0).toNat)}"
        let r := match x with | .op o => toString (repr o) | .fr o => toString (repr o) | _ => ""
        IO.println s!"   {r}: {" ".intercalate ((want F.n x).map fun x => hex x.toNat)}  cache {F.cch.getD i []}"
    if first then
      byOp := byOp.insert "prologue" (byOp.getD "prologue" 0 + 1)
      if byOp.getD "prologue" 0 ≤ 3 then IO.println s!"fn {f} (bytecode {fs[f]!.off}): prologue or pad, n {F.n} ent {F.ent} obj {F.obj}"
  IO.println s!"NOT PLACED: {nb} functions; at fault: {byOp.toList.map fun (a, b) => s!"{a} {b}"}"
  return 1
