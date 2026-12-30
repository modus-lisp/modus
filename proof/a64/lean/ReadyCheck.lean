import A64proof.StartAll

/-!
# `readycheck DIR [--stack N] [--flips]`, `readycheck --all DIR [--stack N]`

Reads a program's memory where it starts (`gen/snap.sh` writes DIR) and asks `Snap.ok` of it: exit 0 when it is true, so its heap is ready (`Snap.ok_sound`), and so it is after every collection (`Snap.alive`).
Where the program then collects, it asks that the first thread's bindings are in the block that `Snap.bindOk` allows (up to 960), so the heap stays ready while it binds (`Snap.bind_alive`).
The run may use N bytes of stack below where it is, 1 MB when not given.

A byte that DIR does not have counts as missing, not as 0: when `Snap.ok` would look at one, the answer is no.  `--flips`: then each word changed, and some bytes of the bitmaps, and whether it notices.

With `--all`, DIR is what `gen/first-snap.sh` writes: the memory where a collection of the first thread's space starts, other threads being stopped.  Then it asks `SnapA.okS` of it, which says that what the collector goes by, the
heap, the others' roots and the room are as `ReadyS` and `FitS` ask (`SnapA.okS_sound`).  The set of objects that have to have room is made here, from all that can be got at; `okS` looks whether it will do.

What it reads is not trusted to be the program's: the theorem is about a process with this memory.
-/
open A64proof.Start
open Mvmproof (sarW)

def hex (s : String) : Option Nat := s.toList.foldlM (init := 0) fun n c =>
  if c.isDigit then some (16 * n + (c.toNat - 48)) else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 87)) else none
def hx (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

structure Chunk where
  at_ : Nat
  data : ByteArray

/-- The memory; 0 where there is none, `has` says where there is. -/
def mem (cs : Array Chunk) (a : Nat) : UInt8 := Id.run do
  for c in cs do
    if c.at_ ≤ a && a < c.at_ + c.data.size then return c.data.get! (a - c.at_)
  return 0
def has (cs : Array Chunk) (a n : Nat) : Bool := cs.any fun c => c.at_ ≤ a && a + n ≤ c.at_ + c.data.size

/-- The words whose value `Snap.ok` goes by. -/
def words (s : Snap) : List UInt64 :=
  [0x10000E00, 0x10000E18, 0x10000E40, 0x10000040, 0x10000048, 0x10000050, 0x10000058, 268435600 + s.tp] ++ s.zeros ++ (if s.tp = 0 then [268438880] else []) ++
    (if s.hb = 0 then [] else [268435456 + s.hb + 3160])

/-- The objects that the words `ws` lead to. -/
partial def reach (s : SnapA) (g : Sp) (S : Std.HashSet Nat) : List Nat → Std.HashSet Nat
  | [] => S
  | w :: ws =>
    let x := w / 16 * 16
    if s.ptB g w || S.contains x then reach s g S ws else
      let k := bt s.M g.c g.pb x
      let h := (Mvmproof.read64 s.M (UInt64.ofNat x)).toNat
      reach s g (S.insert x) ((List.range (oz k h / 8)).foldl (fun l i => if lk k h i then (Mvmproof.read64 s.M (UInt64.ofNat (x + 8 * i))).toNat :: l else l) ws)

def all (dir : String) (stack : Nat) : IO UInt32 := do
  let mut regs : List (String × Nat) := []
  let mut cs : Array Chunk := #[]
  for l in ← IO.FS.lines s!"{dir}/SNAP" do
    match (l.splitOn " ").filter (· ≠ "") with
    | ["r", n, v] => match hex v with
      | some v => regs := (n, v) :: regs
      | none => IO.eprintln s!"bad line: {l}"; return 2
    | ["m", a, f] => match hex a with
      | some a => cs := cs.push ⟨a, ← IO.FS.readBinFile s!"{dir}/{f}"⟩
      | none => IO.eprintln s!"bad line: {l}"; return 2
    | [] => pure ()
    | _ => IO.eprintln s!"bad line: {l}"; return 2
  cs := cs.qsort fun a b => a.data.size > b.data.size
  let some sp := regs.lookup "sp" | IO.eprintln "no sp"; return 2
  let R := (Array.range 31).map fun i => ((regs.lookup s!"x{i}").getD 0).toUInt64
  if (List.range 31).any fun i => (regs.lookup s!"x{i}").isNone then IO.eprintln "a register is missing"; return 2
  let some tp := regs.lookup "TPIDR_EL0" | IO.eprintln "no TPIDR_EL0"; return 2
  let snap (cs : Array Chunk) : SnapA :=
    let s : SnapA := { M := mem cs, lo := sp - stack, va := R[24]!, vl := R[25]!, tp := tp.toUInt64, sp := sp.toUInt64, reg := fun i => R.getD i 0, pe := 0, S := {} }
    let pe := (List.range s.np).foldl (fun e j => if s.ps j = 0 then e else max e (s.pq j).toNat) (max (max (s.fr + s.sz) s.te) s.g.lb)
    { s with pe := pe }
  let withS (s : SnapA) : SnapA :=
    let g := s.g
    let ws := (s.owL ++ s.otL ++ s.stL.filter (· < s.hi)).map (fun c => (Mvmproof.read64 s.M (UInt64.ofNat c)).toNat) ++ SnapA.frS.map fun i => (s.reg i).toNat
    { s with S := reach s g {} ws }
  /- All that is looked at is in DIR. -/
  let there (cs : Array Chunk) (s : SnapA) : List (String × Bool) :=
    let w (l : List UInt64) := l.all fun a => has cs a.toNat 8
    let g := s.g
    let n := (max (max g.hi g.te) g.lb - g.pb + 127) / 128
    [("the collector's words are there", w (s.kwA ++ s.xwA ++ s.xrA ++ s.zeroA)), ("the bitmaps", has cs g.b n && has cs g.c n), ("the space and the arena", has cs g.lo (s.va.toNat - g.lo) && (g.la == g.lb || has cs g.la (g.lb - g.la))),
     ("the caller's stack", has cs (sp - 304) (s.hi - (sp - 304))), ("the words that say where the others' roots are, and the roots", w s.koL && (s.owL ++ s.otL).all fun c => has cs c 8),
     ("the threads' pieces", (List.range s.np).all fun j => s.ps j = 0 || has cs (s.ps j).toNat ((s.pq j).toNat - (s.ps j).toNat) && has cs (g.c + ((s.ps j).toNat - g.pb) / 128) (((s.pq j).toNat - (s.ps j).toNat) / 128 + 1))]
  let s := snap cs
  let there := there cs s
  if there.any (!·.2) then
    for (n, b) in there do IO.println s!"  {if b then "yes" else "NO "}  {n}"
    IO.println "NOT READY"; return 1
  let s := withS s
  let g := s.g
  IO.println s!"stopped at {hx ((regs.lookup "at").getD 0)}, collector {hx R[28]!.toNat}"
  IO.println s!"spaces {hx s.fr} and {hx s.ts}, {hx s.sz} bytes each, in use up to {hx s.va.toNat}; arena {hx g.la} to {hx g.lb}; stack {hx s.lo} to {hx s.hi}, now {hx sp}; bitmaps {hx s.b} and {hx s.c}"
  IO.println s!"others stopped: {((List.range 16).filter fun k => decide (s.act k))}; their roots: {s.otL.length}; the arena is {if s.anA then "looked at" else "emptied"}; can be got at: {s.S.size} objects, {hx (s.S.toList.map (s.szB g)).sum} bytes"
  let mut good := true
  let call := ("the registers are those of a call of the collector", R[18]! == 0x10000000 && R[25]! != 0 && R[28]!.toNat == (regs.lookup "at").getD 0 && R[30]! &&& 3 == 0)
  for (n, b) in there ++ [call] do
    IO.println s!"  {if b then "yes" else "NO "}  {n}"
    good := good && b
  if !good then IO.println "NOT READY"; return 1
  for (n, b) in s.partsA do
    IO.println s!"  {if b then "yes" else "NO "}  {n}"
    good := good && b
  IO.println (if good then "READY" else "NOT READY")
  return if good then 0 else 1

def main (args : List String) : IO UInt32 := do
  let usage := do IO.eprintln "usage: readycheck DIR [--stack N] [--flips] | readycheck --all DIR [--stack N]"; return (2 : UInt32)
  match args with
  | "--all" :: d :: rest => match rest with
    | [] => return ← all d 0x100000
    | ["--stack", n] => match n.toNat? with | some n => return ← all d n | none => return ← usage
    | _ => return ← usage
  | _ => pure ()
  let (dir, stack, flips) ← match args with
    | [d] => pure (d, 0x100000, false)
    | [d, "--flips"] => pure (d, 0x100000, true)
    | [d, "--stack", n] => match n.toNat? with | some n => pure (d, n, false) | none => return ← usage
    | _ => return ← usage
  let mut regs : List (String × Nat) := []
  let mut cs : Array Chunk := #[]
  let mut bs : List (Nat × Nat × Nat) := []
  for l in ← IO.FS.lines s!"{dir}/SNAP" do
    match (l.splitOn " ").filter (· ≠ "") with
    | ["r", n, v] => match hex v with
      | some v => regs := (n, v) :: regs
      | none => IO.eprintln s!"bad line: {l}"; return 2
    | ["m", a, f] => match hex a with
      | some a => cs := cs.push ⟨a, ← IO.FS.readBinFile s!"{dir}/{f}"⟩
      | none => IO.eprintln s!"bad line: {l}"; return 2
    | ["b", w, n, a] => match hex w, hex n, hex a with
      | some w, some n, some a => bs := bs ++ [(w, n, a)]
      | _, _, _ => IO.eprintln s!"bad line: {l}"; return 2
    | [] => pure ()
    | _ => IO.eprintln s!"bad line: {l}"; return 2
  let some sp := regs.lookup "sp" | IO.eprintln "no sp"; return 2
  let some va := regs.lookup "x24" | IO.eprintln "no x24"; return 2
  let some vl := regs.lookup "x25" | IO.eprintln "no x25"; return 2
  let some tp := regs.lookup "TPIDR_EL0" | IO.eprintln "no TPIDR_EL0"; return 2
  let snap (cs : Array Chunk) : Snap := { M := mem cs, lo := sp - stack, va := va.toUInt64, vl := vl.toUInt64, tp := tp.toUInt64 }
  let s := snap cs
  let there (cs : Array Chunk) (s : Snap) : Bool := (words s).all (fun a => has cs a.toNat 8) && has cs s.b s.len && has cs s.c s.len
  IO.println s!"stopped at {hx ((regs.lookup "at").getD 0)}, collector {hx ((regs.lookup "x28").getD 0)}"
  IO.println s!"spaces {hx s.fr} and {hx s.ts}, {hx s.sz} bytes each; next object {hx va}, limit {hx vl}; stack {hx s.lo} to {hx s.hi}, now {hx sp}; bitmaps {hx s.b} and {hx s.c}, {hx s.len} bytes each"
  let mut good := true
  let say (n : String) (b : Bool) : IO Unit := IO.println s!"  {if b then "yes" else "NO "}  {n}"
  let t := there cs s
  say "all that is looked at is there" t
  good := good && t
  let r := decide (s.lo + stack = sp ∧ sp ≤ s.hi)
  say "the stack pointer is in the stack" r
  good := good && r
  if t then
    for (n, b) in s.parts do say n b
    good := good && s.ok
  match bs.find? (fun b => b.1 / 256 ≠ 0) with
  | none => IO.println "no bindings seen at a collection: nothing said of them"
  | some (w, _) =>
    let hb := w / 256 * 256
    IO.println s!"bindings from {hx (hb + 0x10001000)} on:"
    for (n, b) in s.partsB hb.toUInt64 960 do say n b
    good := good && s.bindOk hb.toUInt64 960
    for (w', n, a) in bs do
      let b := w' / 256 * 256 == hb && sarW n.toUInt64 1 == (n / 2).toUInt64 && n / 2 ≤ 960 && sarW a.toUInt64 1 == hb.toUInt64 + 0x10001000
      say s!"a collection: {n / 2} there" b
      good := good && b
  IO.println (if good then "READY" else "NOT READY")
  if flips && good then
    -- the parts that a change breaks, by where the change is
    let set (a : Nat) (v : UInt8) : Array Chunk := cs.map fun c => if c.at_ ≤ a && a < c.at_ + c.data.size then { c with data := c.data.set! (a - c.at_) v } else c
    let mut n := 0
    let mut missed : List String := []
    let probe (a : Nat) (v : UInt8) : Bool := let cs' := set a v; let s' := snap cs'; there cs' s' && s'.ok
    for a in words s do
      for i in [0, 1, 7] do
        n := n + 1
        let y := a.toNat + i
        if probe y (mem cs y ^^^ 0x10) then missed := s!"{hx a.toNat}+{i}" :: missed
    for m in [s.b, s.c] do
      for y in [m, m + s.len / 2, m + s.len - 1] do
        n := n + 1
        if probe y 1 then missed := hx y :: missed
    IO.println s!"changes: {n}, not noticed: {missed.length}{if missed.isEmpty then "" else " " ++ toString missed.reverse}"
  return if good then 0 else 1
