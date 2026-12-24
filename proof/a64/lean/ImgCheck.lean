import A64proof.Check
import Std.Data.HashMap

/-!
# `imgcheck DUMP [--elf FILE] [--flow]`

Reads `DUMP.txt` and `DUMP.bin` (`bin/dump-image`: every instruction of a CLI build's translation
and its native words), makes the `Img`, and runs `Img.placedB`: exit 0 when it is true, so `Placed`
holds for the image (`Img.placedB_sound`).  An opcode the spec does not have becomes `.other`, and
the counts are printed.  When the check fails, the functions and
instructions at fault are listed.

`--flow`: instead, whether the program keeps the rules of `Runs` (below), to `DUMP.flow`.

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
def halves (code : Array UInt32) (a n : Nat) : UInt64 :=
  (List.range n).foldl (fun v k => v ||| (UInt64.ofNat ((code.getD (a + k) 0).toNat / 32 % 65536) <<< UInt64.ofNat (16 * k))) 0

/-- The offset of the first `b.CC` in the instruction's words (its slow way is not in the dump's text). -/
def slowOff (code : Array UInt32) (cc : Nat) (r : Raw) : Int :=
  match r.at? with
  | none => 0
  | some (a, b) => match (List.range (b - a)).find? fun k => let w := (code.getD (a + k) 0).toNat; w / 2 ^ 24 = 0x54 ∧ w % 32 = cc with
    | some k => let o := (code.getD (a + k) 0).toNat / 32 % 524288; if o < 262144 then Int.ofNat o else Int.ofNat o - 524288
    | none => 0

/-- The instructions of `XOp` (`load` and `store` of a slot in the thread's window: bit 2 of the
width, `+width-tls-bit+`; bit 3 changes nothing here).  What it takes from the words, a constant or an offset, is then checked by `placedB`. -/
def xOf (code : Array UInt32) (r : Raw) : Option XOp :=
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
    | 0x14, d :: _ => some (.lic d (halves code a 4) true)
    | 0xA7, d :: _ => some (.lic d (halves code a 2) false)
    | 0x36, [d, a, w] => some (.logi .and d a (UInt64.ofNat w))
    | 0x37, [d, a, w] => some (.logi .or d a (UInt64.ofNat w))
    | 0x38, [d, a, w] => some (.logi .xor d a (UInt64.ofNat w))
    | 0x92, [] => some (.poll (slowOff code 1 r))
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
def insOf (tgt fn : Int → Option Nat) (ex : Bool) (code : Array UInt32) (r : Raw) : Ins :=
  let other := Ins.other r.opc
  -- `fn-addr` of a name the build has no function for: NIL (`mov`), or in a build before that fix
  -- the constant 0, which no template here is
  if r.opc = 0xA7 ∧ r.args.drop 1 = [0xFFFFFFF0] then
    let d := (r.args.headD 20).toNat
    if d < 14 ∧ (code.getD ((r.at?.map (·.1)).getD 0) 0) >>> 24 = 0xAA then .op (.mov d 19) else other else
  if let some x := xOf code r then .x x else
  if let some x := fOf r then .f x else
  if let some x := bOf r then .b x else
  if let some x := laneOf r then .lane x else
  if let some x := blkOf r then .blk x else
  let br (o : Op) (d : Int) : Ins := match tgt (r.next + d) with | some t => .br o t | none => other
  if r.args.isEmpty || r.args.all (0 ≤ ·) then
    match r.opc, r.args.map Int.toNat with
    | 0x02, [0x510] => .setjmp none | 0x02, [0x511] => .longjmp none | 0x02, [0x512] => .clearH none | 0x02, [0x530] => .copyArgs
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
    | 0x80, [t] => match fn t with | some g => .call g | none => other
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
def coldOf (tgt fn : Int → Option Nat) (rs : List Raw) : Ins := Id.run do
  let sins (r : Raw) : Option SIns := match r.opc, r.args.map Int.toNat with
    | 0x12, [s] => some (.push s)
    | 0x13, [d] => some (.pop d)
    | 0x10, [d, s] => some (.mov d s)
    | 0xBC, [n] => some (.nargs n)
    | _, _ => none
  let (pre, rest) := rs.span (·.opc != 0x80)
  let (post, last) := (rest.drop 1).span (·.opc != 0x40)
  match pre.mapM sins, rest.head?.bind (fun c => c.args.head?.bind fn), post.mapM sins, last with
  | some p, some g, some q, [b] => match tgt (b.next + b.args.headD 0) with
    | some t => return .cold p g q t
    | none => return .other coldOp
  | _, _, _, _ => return .other coldOp

/-- Function `F`, its instructions the ones in `rs` from index `i`; and the index after it. -/
def mkFn (code : Array UInt32) (rs : Array Raw) (fnAt : Std.HashMap Nat Nat) (cold : Std.HashMap Nat Cold) (F : FRaw) (i0 : Nat) : FnI × Array Raw × Nat := Id.run do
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
    let ins := if r.opc = coldOp then coldOf tgt (fun p => fnAt[p.toNat]?) ((List.range cnt).map fun q => rs[k + q]!)
      else if cnt = 5 then
        match r.args, rs[k + 1]!.args, rs[k + 2]!.args with
        | [x, _], [o], [d, v] => match tgt (rs[k + 1]!.next + o) with
          | some t => .bchk x.toNat d.toNat v.toNat t
          | none => .other 1001
        | _, _, _ => .other 1001
      else insOf tgt (fun p => fnAt[p.toNat]?) true code r
    body := body.push ins
    -- the first instruction is the FRAME-ENTER: the prologue's words come before its own
    adr := adr.push (if adr.isEmpty && F.n ≠ 100000 then a + 11 else a)
  let fin := if h : groups.size > 0 then
      let (k, cnt, _, r) := groups[groups.size - 1]
      if r.opc = coldOp then ((cold.toList.find? fun c => c.2.a = groups[groups.size - 1].2.2.1).map (·.2.b)).getD 0
      else (rs[k + cnt - 1]!.at?.map (·.2)).getD ((rs[k + cnt - 2]!.at?.map (·.2 + 1)).getD 0)
    else F.obj
  adr := adr.push fin
  -- the slot cache: empty where a branch goes
  let mut isT : Array Bool := Array.replicate (body.size + 1) false
  for x in body do
    match x with
    | .br _ t | .bchk _ _ _ t | .cold _ _ _ t => isT := isT.setIfInBounds t true
    | _ => pure ()
  let mut cch : Array Cache := #[[]]
  for k in [0:body.size] do
    let C := if isT[k + 1]! then [] else nextC cch[k]! body[k]! groups[k]!.2.2.2
    cch := cch.push C
  return (⟨F.n, F.ent, F.obj, body, adr, cch⟩, groups.map (·.2.2.2), i)

/-- One instruction's part of `Img.fnB`, and the words expected. -/
def insOk (I : Img) (f : Nat) (F : FnI) (i : Nat) (x : Ins) : Bool :=
  if h : F.n ≤ 256 then
    letI := Loc.of F.n h
    let C := F.cch.getD i []
    I.slowB (F.adr.getD i 0) (F.cch.getD (i + 1) []) x && (!x.spec || (Img.insB I.code I.base I.ent (I.adr f) C (F.adr.getD i 0) (F.adr.getD (i + 1) 0) x && Img.tgtB (I.cch f) x &&
      (F.cch.getD (i + 1) []).all fun e => (C.next x).contains e))
  else false

/-- The function that the first tail of the kind `k` calls. -/
def genOf (code : Array UInt32) (base : Nat) (fns : Array FnI) (k : Gen) : Option Nat := do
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

def want (n : Nat) (x : Ins) : List UInt32 :=
  if h : n ≤ 256 then
    letI := Loc.of n h
    match x with | .op o => opT 0 0 o | .fr o => emitF o | .x o => emitX o | .f o => emitFp o | .lane o => emitLane o | .blk o => emitBlk 0 0 o | .b o => A64proof.emitB 0 o | .setCenv r => setCenvT r | .getCenv d => getCenvT d | .sys k => sysT k | .sysA k => sysAT k | .clock q => clockT q | .page => pageT | .jit => jitT | .serial => serialT | .exit => exitT | .setTp => setTpT | .clone => cloneT | .signals => sigT | .saveCtx q => saveCtxT q | .restoreCtx q => restoreCtxT q | .stop o => stopT o | _ => []
  else []

def xName : XOp → String
  | .skip _ => "skip" | .tls _ => "tls" | .lic .. => "lic" | .logi .. => "logi" | .poll _ => "poll" | .chk .. => "chk"
  | .u8ref .. => "u8ref" | .u8set .. => "u8set" | .arith .. => "arith" | .mulc .. => "mulc" | .addi .. => "addi"
  | .sapAddr .. => "sapaddr" | .f32ref .. => "f32ref" | .f32set .. => "f32set" | .dsb => "dsb" | .iflush => "iflush" | .safe _ => "safe" | .constV .. => "constv"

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
  let mut rs : Array Raw := #[]
  let mut fs : Array FRaw := #[]
  let mut cold : Std.HashMap Nat Cold := {}
  let h ← IO.FS.Handle.mk (dump ++ ".txt") .read
  let mut bad := 0
  while true do
    let l ← h.getLine
    if l.isEmpty then break
    let l := (l.dropEnd 1).toString
    let mut ok := true
    if l.startsWith "i " then
      match parseI l with
      | some r => rs := rs.push r
      | none => ok := false
    else if l.startsWith "f " then
      match (l.splitOn " ").drop 1 |>.mapM (·.toInt?) with
      | some [o, len, n, e, ob] => if len ≠ 0 then fs := fs.push ⟨o.toNat, len.toNat, if n < 0 then 100000 else n.toNat, e.toNat, ob.toNat⟩
      | _ => ok := false
    else if l.startsWith "c " then
      match nats l with
      | some [o, c, a, b, _] => cold := cold.insert o ⟨c, a, b⟩
      | _ => ok := false
    unless ok do bad := bad + 1; if bad < 10 then IO.eprintln s!"unparsed: {l}"
  IO.println s!"{code.size} words, {fs.size} functions, {rs.size} instructions, {cold.size} cold calls, {bad} lines not understood"
  let mut fnAt : Std.HashMap Nat Nat := {}
  for i in [0:fs.size] do fnAt := fnAt.insert fs[i]!.off i
  let mut fns : Array FnI := #[]
  let mut k := 0
  for F in fs do
    let (f, _, k') := mkFn code rs fnAt cold F k
    k := k'
    fns := fns.push f
  if args.contains "--flow" then
    let mut gs : Array (FnI × Array Raw) := #[]
    k := 0
    for F in fs do
      let (f, r, k') := mkFn code rs fnAt {} F k
      k := k'
      gs := gs.push (f, r)
    IO.FS.withFile (dump ++ ".flow") .write fun h => flowReport gs #[] (fs.map (·.off)) (.ofHandle h)
    return 0
  let ga := genOf code 0x400078 fns .add; let gs := genOf code 0x400078 fns .sub; let gm := genOf code 0x400078 fns .mul
  let img : Img := { code := code, base := 0x400078, fns := fns, stw := true, gen := fun | .add => ga | .sub => gs | .mul => gm }
  let genName := fun (g : Option Nat) => match g with | some g => s!"{g} (bytecode {fs[g]!.off})" | none => "not found"
  IO.println s!"behind the checked arithmetic: add {genName ga}, sub {genName gs}, mul {genName gm}"
  let slow := fns.foldl (fun (n : Nat × Nat) F => F.body.foldl (fun n x => match x with
    | .x (.poll _) => (n.1, n.2 + 1) | .x o => if o.gen.isSome then (n.1 + 1, n.2) else n | _ => n) n) (0, 0)
  IO.println s!"slow ways checked with them: {slow.1} of overflow, {slow.2} of yield"
  let guards := fns.foldl (fun n F => F.body.foldl (fun n x => if gSite x ≠ 0 then n + 1 else n) n) 0
  IO.println s!"calls of the shared-store guard, each with the routine's words where it goes: {guards}"
  -- without one of the three nothing would be said of its tails
  unless ga.isSome && gs.isSome && gm.isSome do bad := bad + 1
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
  if img.placedB && bad == 0 && k == rs.size then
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
      let key := match x with
        | .op o => ((toString (repr o)).splitOn " ").headD "" | .br .. => "br" | .bchk .. => "bchk"
        | .fr o => "fr " ++ ((toString (repr o)).splitOn " ").headD ""
        | .x o => "x " ++ xName o | .f _ => "f" | .lane _ => "lane" | .blk _ => "blk" | .b _ => "b" | .call _ => "call" | .callInd _ => "callind" | .callC _ => "callc" | .ret => "ret"
        | .setCenv _ => "setcenv" | .getCenv _ => "getcenv" | .cold .. => "cold" | .setjmp _ => "setjmp" | .longjmp _ => "longjmp" | .clearH _ => "clearh" | .copyArgs => "copyargs" | .sys _ => "sys" | .sysA _ => "sysA" | .clock _ => "clock" | .page => "page" | .jit => "jit" | .serial => "serial" | .exit => "exit" | .setTp => "settp" | .clone => "clone" | .signals => "signals" | .saveCtx _ => "savectx" | .restoreCtx _ => "restorectx" | .movH .. => "movh" | .enterH .. => "enterh" | .stop _ => "stop" | .other _ => "other"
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
