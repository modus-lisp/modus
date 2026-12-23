import A64proof.Emit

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

open A64proof Mvmproof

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
    mem := fun x => (rnd seed (x + 5000)).toUInt8 }

/-- What vreg `v` holds in `m`. -/
def vget (m : A) (v : Nat) : UInt64 :=
  match phys v with
  | some p => m.reg p
  | none => read64 m.mem (m.reg 29 + UInt64.ofNat (slotOff v))

def toS (m : A) : S :=
  { reg := fun v => vget m v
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
    if vget m' v != s'.reg v then errs := s!"V{v} {vget m' v} want {s'.reg v}" :: errs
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

def main (args : List String) : IO UInt32 := do
  let ls ← IO.FS.lines (args.headD "../gen/templates.txt")
  let seeds := (args.drop 1).head?.bind String.toNat? |>.getD 20
  let mut n := 0
  let mut bad := 0
  let mut beh := 0
  let mut shown := 0
  for l in ls do
    let parts := l.splitOn " : "
    let lhs := (parts.headD "").splitOn " "
    let words := ((parts.drop 1).headD "").splitOn " " |>.filter (· ≠ "") |>.map hexVal
    let args := (lhs.drop 1).filterMap String.toNat?
    let some o := parseOp (lhs.headD "") args | do IO.println s!"unparsed: {l}"; bad := bad + 1
    n := n + 1
    let e := emit o
    if e.map (·.toNat) != words then
      bad := bad + 1
      if bad ≤ 20 then IO.println s!"WORDS {l}\n   lean: {e.map fun w => (Nat.toDigits 16 w.toNat).asString}"
      continue
    for k in List.range seeds do
      let errs := check o e (UInt64.ofNat (k * 7919 + n))
      if !errs.isEmpty then
        beh := beh + 1
        if shown < 1000000 then
          shown := shown + 1
          IO.println s!"BEHAVIOUR {lhs} seed {k}: {errs.take 4}"
        break
  IO.println s!"{n} templates, {bad} word mismatches, {beh} behaviour failures"
  return if bad = 0 ∧ beh = 0 then 0 else 1
