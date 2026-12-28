import A64proof.Start

/-!
# `readycheck DIR [--stack N] [--flips]`

Reads a program's memory where it starts (`gen/snap.sh` writes DIR) and asks `Snap.ok` of it: exit 0 when it is true, so its heap is ready (`Snap.ok_sound`), and so it is after every collection (`Snap.alive`).
Where the program then collects, it asks that the first thread's bindings are in the block that `Snap.bindOk` allows (up to 960), so the heap stays ready while it binds (`Snap.bind_alive`).
The run may use N bytes of stack below where it is, 1 MB when not given.

A byte that DIR does not have counts as missing, not as 0: when `Snap.ok` would look at one, the answer is no.  `--flips`: then each word changed, and some bytes of the bitmaps, and whether it notices.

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

def main (args : List String) : IO UInt32 := do
  let usage := do IO.eprintln "usage: readycheck DIR [--stack N] [--flips]"; return (2 : UInt32)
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
