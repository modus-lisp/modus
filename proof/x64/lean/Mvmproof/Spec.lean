import Mvmproof.X64

/-!
# The MVM, heap-free slice: state and meaning of each opcode

What an MVM instruction does, at the word level, for the opcodes that never touch the heap
(`docs/plan.md` §0).  Sources: the opcode table `mvm/mvm.lisp`, the interpreter
`mvm/interp.lisp` (the other executable meaning), the tag scheme (`+fixnum-shift+` 1 on x64: a
fixnum `n` is the word `2n`, tag 0).

**Words, not values.**  A register holds a 64-bit word.  The arithmetic opcodes are defined on
every word, as the word operation the native code does (`:add` is addition mod 2^64): on two
tagged fixnums that is the tagged sum when it does not overflow, and the interpreter computes
the same wrap (`%mvm-wrap-tagword-add`).  What a sum of a non-fixnum means is the front end's
business: this spec makes no type distinction.

**Flags.**  The branch opcodes read the result of the last compare: `cc` holds it (`eq`: equal,
`lt`: signed less), or `none` when the last instruction that set it was not a compare.
`v` is the overflow bit of the last `:adds`/`:subs`.  An instruction that leaves them
unspecified sets them to `none`; a branch that reads a `none` is undefined (`Res.undef`), an
obligation on the front end.  `:mov` and `:li` keep both, as the x64 code does (the front end
puts them between a compare and its branch).

**Memory** (slice 2: the opcodes that read the heap).  `mem` is bytes at 64-bit addresses, the
machine's memory as the MVM program sees it.  A read is defined at every address: `:car` of a
word is the 8 bytes one below it, whatever the word is.  That a non-list traps (the native code
faults on an unmapped page; the interpreter signals) is not in this spec: memory here is total,
so the claim is about the reads that do not fault.  The type tests (`:consp`, `:obj-subtag` ...)
are word tests: tag 1 is a cons, tag 9 an object, `tWord` is T, and NIL is whatever VN holds.

**Registers.**  V0-V15 are 0-15, VR 16, VA 17, VL 18, VN 19 (NIL), VSP 20, VFP 21, VPC 22.
The slice's operands are 0-19 (`okReg`): the stack and frame pointers belong to the call opcodes.
-/

namespace Mvmproof

/-- An operand of a slice opcode: V0-V15, VR, VA, VL, VN. -/
def okReg (r : Nat) : Prop := r < 20

instance : DecidablePred okReg := fun r => inferInstanceAs (Decidable (r < 20))

/-- The result of a compare: equal, signed less. -/
structure CC where
  eq : Bool
  lt : Bool
  deriving DecidableEq, Repr

/-- What `:cmp a b` records. -/
def CC.cmp (a b : UInt64) : CC := ⟨a == b, slt a b⟩

/-- What `:test a b` records: the AND against zero. -/
def CC.test (a b : UInt64) : CC := ⟨a &&& b == 0, sgn (a &&& b)⟩

structure S where
  reg : Nat → UInt64
  cc : Option CC
  v : Option Bool
  mem : Nat → UInt8

/-- T (`+t-value+`): an immediate with the object tag. -/
def tWord : UInt64 := 0xDEAD1009

/-- The vectors with a run-time element count: `:alloc-array`, `:alloc-string` (a word per
element, count untagged), `:alloc-u8`, `:alloc-f32` (packed, count a tagged fixnum). -/
inductive Vec where
  | array | string | u8 | f32
  deriving DecidableEq, Repr

def Vec.subtag : Vec → Nat
  | .array => 0x32 | .string => 0x31 | .u8 => 0x11 | .f32 => 0x12
def Vec.tagged : Vec → Bool
  | .array | .string => false | .u8 | .f32 => true
/-- Bytes per element. -/
def Vec.esize : Vec → Nat
  | .array | .string => 8 | .u8 => 1 | .f32 => 4
/-- The whole object: header, padding word, elements, rounded up to 16 bytes. -/
def Vec.bytes (k : Vec) (n : Nat) : Nat := 16 * ((k.esize * n + 31) / 16)

inductive Op where
  | mov (d s : Nat)
  | li (d : Nat) (imm : UInt64)
  | add (d a b : Nat)
  | sub (d a b : Nat)
  | adds (d a b : Nat)
  | subs (d a b : Nat)
  | band (d a b : Nat)
  | bor (d a b : Nat)
  | bxor (d a b : Nat)
  /-- tagged fixnum multiply, divide (truncating) and remainder (`:mod` is `rem`) -/
  | mul (d a b : Nat)
  | div (d a b : Nat)
  | mod (d a b : Nat)
  | neg (d s : Nat)
  | inc (d : Nat)
  | dec (d : Nat)
  /-- shift counts are the instruction's imm8 -/
  | shl (d s : Nat) (n : Nat)
  | shr (d s : Nat) (n : Nat)
  | sar (d s : Nat) (n : Nat)
  /-- the count is the fixnum in `Vc`, modulo 64 -/
  | shlv (d s c : Nat)
  | sarv (d s c : Nat)
  | cmp (a b : Nat)
  | test (a b : Nat)
  /-- the imm32 field, as an unsigned 32-bit number; it is sign-extended -/
  | cmpImm (a : Nat) (imm : UInt32)
  | testImm (a : Nat) (imm : UInt32)
  | br | beq | bne | blt | bge | ble | bgt | bvs
  | bnull (s : Nat)
  | bnnull (s : Nat)
  /-- the word at `[Vs - 1]`, `[Vs + 7]` -/
  | car (d s : Nat)
  | cdr (d s : Nat)
  /-- slot `idx` (the imm8) of the object: the word at `[Vo + 8*idx + 7]` -/
  | objRef (d o : Nat) (idx : Nat)
  /-- element `Vi` (a fixnum word) of the object: the word at `[Vo + 4*Vi + 7]` -/
  | aref (d o i : Nat)
  /-- `2^w` bytes at the raw address `Va`, zero-extended (`w` 0-3) -/
  | load (d a : Nat) (w : Nat)
  /-- the low 4 bits, as a fixnum -/
  | objTag (d s : Nat)
  /-- T or NIL: a cons (tag 1) that is not NIL / anything else -/
  | consp (d s : Nat)
  | atom (d s : Nat)
  /-- the header's subtag (low byte) / element count (the rest), as a fixnum; 0 when `Vs` is
  not an object pointer -/
  | objSubtag (d s : Nat)
  | arrayLen (d s : Nat)
  /-- `Vs` to the word at `[Vd - 1]`, `[Vd + 7]` -/
  | setcar (d s : Nat)
  | setcdr (d s : Nat)
  /-- `Vs` to slot `idx` of the object: the word at `[Vo + 8*idx + 7]` -/
  | objSet (o : Nat) (idx : Nat) (s : Nat)
  /-- `Vs` to element `Vi` of the object: the word at `[Vo + 4*Vi + 7]` -/
  | aset (o i s : Nat)
  /-- the low `2^w` bytes of `Vs` to the raw address `Va` (`w` 0-3) -/
  | store (a s : Nat) (w : Nat)
  /-- a new cons at VA (the allocation pointer, vreg 17) holding `Va`, `Vb`; VA moves past it -/
  | cons (d a b : Nat)
  /-- the same, its two words not written -/
  | allocCons (d : Nat)
  /-- a new object of `n` slots and subtag `st` at VA: header, then zeros to its (16-byte
  aligned) end -/
  | allocObj (d : Nat) (n : Nat) (st : Nat)
  /-- a system-area pointer at VA: an object of one word, `Va` as it is; VA moves past it -/
  | sapNew (d a : Nat)
  /-- a new vector at VA whose element count is in `Vn` -/
  | allocVec (k : Vec) (d n : Nat)
  /-- collect unless VA < VL (signed), unless VA + `n` < VL -/
  | gcCheck
  | gcCheckN (n : Nat) (ex : Bool)
  /-- collect unless VA + the size `Vc` asks for < VL; `kind` 0: `Vc` is a count of words, 1: a
  tagged count of bytes.  `ex` (in both): the code checks again after the collection and calls
  the heap-exhausted routine when the object still does not fit. -/
  | gcCheckR (r kind : Nat) (ex : Bool)
  /-- byte `Vi` (a fixnum) of the byte vector: the byte at `[Vo + Vi/2 + 7]`, as a fixnum -/
  | u8ref (d o i : Nat)
  /-- the low byte of `Vs`'s fixnum value to byte `Vi` of the byte vector -/
  | u8set (o i s : Nat)
  deriving DecidableEq, Repr

/-- The outcome of one instruction: on to the next, to the branch target, to the collector
(which then comes back here), or undefined. -/
inductive Res where
  | next (s : S)
  | jump (s : S)
  | gc (s : S)
  | undef

def S.set (s : S) (d : Nat) (w : UInt64) : S := { s with reg := upd s.reg d w }

/-- The flags no longer meaningful. -/
def S.clobber (s : S) : S := { s with cc := none, v := none }

/-- Signed overflow of `a + b`, `a - b`. -/
def addOv (a b : UInt64) : Bool := sgn a == sgn b && sgn (a + b) != sgn a
def subOv (a b : UInt64) : Bool := sgn a != sgn b && sgn (a - b) != sgn a

/-- Logical shift left / right by `n`, 0 from 64 up. -/
def shlW (w : UInt64) (n : Nat) : UInt64 := if n < 64 then w <<< n.toUInt64 else 0
def shrW (w : UInt64) (n : Nat) : UInt64 := if n < 64 then w >>> n.toUInt64 else 0
/-- Arithmetic shift right by `n`: from 63 up, the sign everywhere. -/
def sarW (w : UInt64) (n : Nat) : UInt64 := (w.toInt64 >>> (min n 63).toUInt64.toInt64).toUInt64

/-- A count in a register: a fixnum word's integer, modulo 64. -/
def cntW (w : UInt64) : Nat := (sarW w 1 &&& 63).toNat

/-- The address of byte `Vi` (a fixnum) of the byte vector `Vo`. -/
def u8a (s : S) (o i : Nat) : UInt64 := s.reg o + sarW (s.reg i) 1 + 7

/-- A fixnum word's integer: the word shifted right one, arithmetically (its tag dropped). -/
def untag (w : UInt64) : Int := ival (sarW w 1)

/-- `:mul`: the first operand untagged times the second, mod 2^64 (on two fixnum words, the
tagged product wrapped to the word). -/
def mulW (a b : UInt64) : UInt64 := sarW a 1 * b

/-- `:div` / `:mod`: the truncating quotient / remainder of the untagged words, tagged again
(wrapped to the word: most-negative-fixnum ÷ -1 is most-negative-fixnum). -/
def divW (a b : UInt64) : UInt64 := wOfInt (2 * (untag a).tdiv (untag b))
def modW (a b : UInt64) : UInt64 := wOfInt (2 * (untag a).tmod (untag b))

/-- An object pointer: tag 9 and not T, which carries the tag but is an immediate.  T is `0x1008` above NIL,
and `nil` is the word VN holds: the code has no other T to compare with. -/
def isObj (w nil : UInt64) : Bool := w &&& 0xF == 9 && w != nil + 0x1008

/-- A cons: tag 1 and not NIL (`nil` is the word VN holds; it carries the cons tag). -/
def isCons (w nil : UInt64) : Bool := w != nil && w &&& 0xF == 1

/-- An object's header word, at `[w - 9]`. -/
def header (mem : Nat → UInt8) (w : UInt64) : UInt64 := read64 mem (w - 9)

/-- `k` zero words from `a`. -/
def zeroW (m : Nat → UInt8) (a : UInt64) : Nat → Nat → UInt8
  | 0 => m
  | k + 1 => write64 (zeroW m a k) (a + UInt64.ofNat (8 * k)) 0

/-- The words of an object of `n` slots after its header: the padding word, the slots, and the
alignment tail. -/
def objWords (n : Nat) : Nat := 2 * ((n + 3) / 2) - 1

/-- A system-area pointer's header word: one word, subtag #x16. -/
def sapHeader : UInt64 := 0x116
/-- `:sap-new`'s 32 bytes: the header, the address, and two words of nothing (the header's size is that of one element). -/
def sapMem (m : Nat → UInt8) (p v : UInt64) : Nat → UInt8 :=
  write64 (write64 (write64 (write64 m p sapHeader) (p + 8) v) (p + 16) 0) (p + 24) 0

/-- Its header word. -/
def objHeader (n st : Nat) : UInt64 := UInt64.ofNat (256 * n + st)

/-- The element count a count operand stands for. -/
def Vec.count (k : Vec) (w : UInt64) : Nat := if k.tagged then (sarW w 1).toNat else w.toNat

/-- The memory of a new vector of `n` elements at `a`: the header, then zeros to its end.
A string's words are not zeroed: they hold what the memory held. -/
def Vec.mem (k : Vec) (m : Nat → UInt8) (a : UInt64) (n : Nat) : Nat → UInt8 :=
  let m1 := write64 m a (objHeader n k.subtag)
  if k = .string then m1 else zeroW m1 (a + 8) (k.bytes n / 8 - 1)

/-- `Vd` := `w`, and the allocation pointer moves `size` bytes. -/
def S.alloc (s : S) (d : Nat) (w : UInt64) (size : Nat) : S :=
  ((s.set d w).set 17 (s.reg 17 + UInt64.ofNat size)).clobber

/-- Where a run-time-sized allocation is taken to end. -/
def checkEnd (va c : UInt64) (kind : Nat) : UInt64 :=
  (if kind = 0 then c <<< 3 else sarW c 1) + 32 + va

/-- On when `e` is below the limit, else to the collector. -/
def check (s : S) (e : UInt64) : Res := if slt e (s.reg 18) then .next s.clobber else .gc s.clobber

/-- A conditional branch on `c`. -/
def branch (s : S) (c : Option Bool) : Res :=
  match c with
  | some true => .jump s
  | some false => .next s
  | none => .undef

/-- What one instruction does. -/
def step (s : S) : Op → Res
  | .mov d r => .next (s.set d (s.reg r))
  | .li d imm => .next (s.set d imm)
  | .add d a b => .next (s.set d (s.reg a + s.reg b)).clobber
  | .sub d a b => .next (s.set d (s.reg a - s.reg b)).clobber
  | .adds d a b => .next { s.set d (s.reg a + s.reg b) with cc := none, v := some (addOv (s.reg a) (s.reg b)) }
  | .subs d a b => .next { s.set d (s.reg a - s.reg b) with cc := none, v := some (subOv (s.reg a) (s.reg b)) }
  | .band d a b => .next (s.set d (s.reg a &&& s.reg b)).clobber
  | .bor d a b => .next (s.set d (s.reg a ||| s.reg b)).clobber
  | .bxor d a b => .next (s.set d (s.reg a ^^^ s.reg b)).clobber
  | .mul d a b => .next (s.set d (mulW (s.reg a) (s.reg b))).clobber
  | .div d a b => if untag (s.reg b) = 0 then .undef else .next (s.set d (divW (s.reg a) (s.reg b))).clobber
  | .mod d a b => if untag (s.reg b) = 0 then .undef else .next (s.set d (modW (s.reg a) (s.reg b))).clobber
  | .neg d r => .next (s.set d (0 - s.reg r)).clobber
  | .inc d => .next (s.set d (s.reg d + 2)).clobber
  | .dec d => .next (s.set d (s.reg d - 2)).clobber
  | .shl d r n => .next (s.set d (shlW (s.reg r) n)).clobber
  | .shr d r n => .next (s.set d (shrW (s.reg r) n)).clobber
  | .sar d r n => .next (s.set d (sarW (s.reg r) n)).clobber
  | .shlv d r c => .next (s.set d (shlW (s.reg r) (cntW (s.reg c)))).clobber
  | .sarv d r c => .next (s.set d (sarW (s.reg r) (cntW (s.reg c)))).clobber
  | .cmp a b => .next { s with cc := some (CC.cmp (s.reg a) (s.reg b)), v := none }
  | .test a b => .next { s with cc := some (CC.test (s.reg a) (s.reg b)), v := none }
  | .cmpImm a imm => .next { s with cc := some (CC.cmp (s.reg a) (sx32 imm)), v := none }
  | .testImm a imm => .next { s with cc := some (CC.test (s.reg a) (sx32 imm)), v := none }
  | .br => .jump s
  | .beq => branch s (s.cc.map (·.eq))
  | .bne => branch s (s.cc.map (! ·.eq))
  | .blt => branch s (s.cc.map (·.lt))
  | .bge => branch s (s.cc.map (! ·.lt))
  | .ble => branch s (s.cc.map fun c => c.eq || c.lt)
  | .bgt => branch s (s.cc.map fun c => !c.eq && !c.lt)
  | .bvs => branch s s.v
  | .bnull r => branch s.clobber (some (s.reg r == s.reg 19))
  | .bnnull r => branch s.clobber (some (s.reg r != s.reg 19))
  | .car d r => .next (s.set d (read64 s.mem (s.reg r - 1)))
  | .cdr d r => .next (s.set d (read64 s.mem (s.reg r + 7)))
  | .objRef d o idx => .next (s.set d (read64 s.mem (s.reg o + UInt64.ofNat (8 * idx + 7))))
  | .aref d o i => .next (s.set d (read64 s.mem (s.reg o + (s.reg i <<< 2) + 7))).clobber
  | .load d a w => .next (s.set d (readZ s.mem (s.reg a) (2 ^ w)))
  | .objTag d r => .next (s.set d ((s.reg r &&& 0xF) <<< 1)).clobber
  | .consp d r => .next (s.set d (if isCons (s.reg r) (s.reg 19) then tWord else s.reg 19)).clobber
  | .atom d r => .next (s.set d (if isCons (s.reg r) (s.reg 19) then s.reg 19 else tWord)).clobber
  | .objSubtag d r =>
    .next (s.set d (if isObj (s.reg r) (s.reg 19) then (header s.mem (s.reg r) &&& 0xFF) <<< 1 else 0)).clobber
  | .arrayLen d r =>
    .next (s.set d (if isObj (s.reg r) (s.reg 19) then (header s.mem (s.reg r) >>> 8) <<< 1 else 0)).clobber
  | .setcar d r => .next { s with mem := write64 s.mem (s.reg d - 1) (s.reg r) }
  | .setcdr d r => .next { s with mem := write64 s.mem (s.reg d + 7) (s.reg r) }
  | .objSet o idx r => .next { s with mem := write64 s.mem (s.reg o + UInt64.ofNat (8 * idx + 7)) (s.reg r) }
  | .aset o i r => .next { s with mem := write64 s.mem (s.reg o + (s.reg i <<< 2) + 7) (s.reg r) }.clobber
  | .store a r w => .next { s with mem := writeN s.mem (s.reg a) (s.reg r) (2 ^ w) }
  | .cons d a b =>
    .next { s.alloc d (s.reg 17 + 1) 16 with
      mem := write64 (write64 s.mem (s.reg 17) (s.reg a)) (s.reg 17 + 8) (s.reg b) }
  | .allocCons d => .next (s.alloc d (s.reg 17 ||| 1) 16)
  | .allocObj d n st =>
    .next { s.alloc d (s.reg 17 + 9) (8 * objWords n + 8) with
      mem := zeroW (write64 s.mem (s.reg 17) (objHeader n st)) (s.reg 17 + 8) (objWords n) }
  | .sapNew d a =>
    .next { s.alloc d (s.reg 17 + 9) 32 with mem := sapMem s.mem (s.reg 17) (s.reg a) }
  /- a count that fits the header, and an object that ends below 2^64 (a negative count does
  neither) -/
  | .allocVec k d r =>
    if k.count (s.reg r) < 2 ^ 56 ∧ (s.reg 17).toNat + k.bytes (k.count (s.reg r)) < 2 ^ 64 then
      .next { s.alloc d (s.reg 17 + 9) (k.bytes (k.count (s.reg r))) with
        mem := k.mem s.mem (s.reg 17) (k.count (s.reg r)) }
    else .undef
  | .gcCheck => check s (s.reg 17)
  | .gcCheckN n _ => check s (s.reg 17 + UInt64.ofNat n)
  | .gcCheckR r kind _ => check s (checkEnd (s.reg 17) (s.reg r) kind)
  | .u8ref d o i => .next (s.set d (readZ s.mem (u8a s o i) 1 + readZ s.mem (u8a s o i) 1)).clobber
  | .u8set o i v => .next { s with mem := writeN s.mem (u8a s o i) (sarW (s.reg v) 1) 1 }.clobber

/-- The registers an instruction reads and writes are slice operands. -/
def Op.ok : Op → Prop
  | .mov d s | .neg d s | .shl d s _ | .shr d s _ | .sar d s _ => okReg d ∧ okReg s
  | .car d s | .cdr d s | .objTag d s => okReg d ∧ okReg s
  | .objRef d o idx => okReg d ∧ okReg o ∧ idx < 256
  | .aref d o i => okReg d ∧ okReg o ∧ okReg i
  | .load d a w => okReg d ∧ okReg a ∧ w < 4
  | .setcar d s | .setcdr d s => okReg d ∧ okReg s
  | .objSet o idx s => okReg o ∧ okReg s ∧ idx < 256
  | .aset o i s => okReg o ∧ okReg i ∧ okReg s
  | .u8ref d o i => okReg d ∧ okReg o ∧ okReg i
  | .u8set o i s => okReg o ∧ okReg i ∧ okReg s
  | .store a s w => okReg a ∧ okReg s ∧ w < 4
  /- the result is not the allocation pointer itself -/
  | .cons d a b => okReg d ∧ d ≠ 17 ∧ okReg a ∧ okReg b
  | .allocCons d => okReg d ∧ d ≠ 17
  | .allocObj d n st => okReg d ∧ d ≠ 17 ∧ n < 65536 ∧ st < 256
  | .sapNew d a => okReg d ∧ d ≠ 17 ∧ okReg a
  | .allocVec _ d n => okReg d ∧ d ≠ 17 ∧ okReg n
  | .gcCheckN n _ => 0 < n ∧ n < 2 ^ 31
  | .gcCheckR r _ _ => okReg r
  /- the template reads VN after writing Vd -/
  | .consp d s | .atom d s => okReg d ∧ okReg s ∧ d ≠ 19
  /- and its byte load has no form for VA (R12) -/
  | .objSubtag d s | .arrayLen d s => okReg d ∧ okReg s ∧ d ≠ 19 ∧ d ≠ 17 ∧ s ≠ 17
  | .li d _ | .inc d | .dec d => okReg d
  | .mul d a b | .div d a b | .mod d a b | .shlv d a b | .sarv d a b
  | .add d a b | .sub d a b | .adds d a b | .subs d a b | .band d a b | .bor d a b | .bxor d a b =>
    okReg d ∧ okReg a ∧ okReg b
  | .cmp a b | .test a b => okReg a ∧ okReg b
  | .cmpImm a _ | .testImm a _ | .bnull a | .bnnull a => okReg a
  | _ => True

end Mvmproof
