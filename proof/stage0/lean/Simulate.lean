import Stage0.Statement
import Lean.Data.PersistentHashMap
import Std.Data.HashMap

/-!
`simulate`: run the statement's machine (`Stage0/Cpu.lean`), its own `step` and `exec`, on the ROM's bytes, with an honest host and
a small blob, and see that it gets from the reset vector to a state that `AtBlob` describes; and with another blob (`changed`), or a
hash that is wrong in its last byte (`last`), to the stop.  A test, not a proof: that the machine has a rule for all the ROM does (`Step.wild`), and that the statement is
not false of the ordinary run.  The 32-bit code is `M32.lean`'s relation, which cannot be run: its instructions are only
decoded here, and what it leaves (the tables, the C-bit's mask) is put in memory as rom.lisp says.

The machine's memory and registers are functions, one closure deeper with every write; so they are made tables again as it goes,
and the record of events is cut to the PVALIDATEs, which is all the machine reads of it.
-/

open Snpfw Snpfw.Fwl Stage0

abbrev Mem := Lean.PersistentHashMap UInt64 UInt8
def get (m : Mem) (rom : ByteArray) (a : UInt64) : UInt8 :=
  if Rom.base ≤ a.toNat then rom.get! (a.toNat - Rom.base) else (m.find? a).getD 0
def put (m : Mem) (a : UInt64) (l : List UInt8) : Mem := (l.foldl (fun (m, a) b => (m.insert a b, a + 1)) (m, a)).1

def cpos := 51
def hw (hash : List UInt8) : Hw where
  hash := hash
  cpu := ⟨fun _ _ => (0, 0, 0, 0), fun r => if r = 0xC0010131 then 7 else 0, false⟩
  cpos := cpos
  rmp := fun p => p % 0x1000 == 0 && ((0xFFFF0000 ≤ p && p ≤ 0xFFFFFFFF) || (0x800000 ≤ p && p < 0x812000))
  host := fun _ => 0
  hostMem := fun _ _ => 0
  pvalidate := fun _ => 0
  o := fun _ => 0

/-- The file directory: a count, then (size, item, name). -/
def be (n v : Nat) : List UInt8 := (List.range n).map fun i => .ofNat (v / 256 ^ (n - 1 - i))
def directory (size : Nat) : List UInt8 :=
  let entry := fun (size item : Nat) (name : String) =>
    be 4 size ++ be 2 item ++ [0, 0] ++ name.toUTF8.toList ++ List.replicate (56 - name.length) 0
  be 4 3 ++ entry 9 0x20 "etc/other" ++ entry size 0x21 "opt/modus/blob" ++ entry 7 0x22 "opt/modus/blob2"

def fail (s : String) : IO α := throw (.userError s)

def main (args : List String) : IO UInt32 := do
  let changed := args.contains "changed"
  let blob := "a small blob for the simulated stage 0".toUTF8.toList
  let served := if changed then blob.set 5 0 else blob
  let last := args.contains "last"
  let hash := Spec.Sha256.sha256 blob
  let H := hw (if last then hash.set 31 (hash.getD 31 0 + 1) else hash)
  -- (through a reference, so that the compiler does not work them out again at every step)
  let rom : ByteArray ← (← IO.mkRef ⟨(Rom.file H.hash).toArray⟩).get
  let romP ← (← IO.mkRef H.rom).get
  -- 1. the first instructions, from the reset state
  let mem0 : Nat → UInt8 := fun a => if Rom.base ≤ a then rom.get! (a - Rom.base) else 0
  let mut s : Start.S := ⟨0xFFF0, fun _ => 0xDEADBEEF, 2, 0x10, ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩,
    fun _ => ⟨0, 0, 0xFFFF, 0x93, false⟩, ⟨0, 0xFFFF⟩, ⟨0, 0xFFFF⟩, mem0⟩
  for _ in List.range 9 do
    match Start.step H.o s with
    | some s' => s := s'
    | none => fail s!"no rule at {s.cs.base + s.eip}"
  unless ip s = Rom.code32 ∧ s.cs.flat ∧ (s.seg 3).flat ∧ s.idtr = ⟨0, 0⟩ do fail s!"the start ends at {ip s}, IDTR {repr s.idtr}"
  -- 2. the 32-bit code: every instruction decodes, up to the far jump
  let mut a := Rom.code32
  let mut n := 0
  let mut going := true
  while going do
    match decode32 a (romP.drop (a - Rom.base)) with
    | some (_, len) => a := a + len; n := n + 1
    | none => going := false
  let j := Rom.file H.hash |>.drop (a - Rom.base)
  unless j.take 7 = [0xEA] ++ le 4 Rom.entry ++ [0x10, 0] ∧ (Start.desc s.gdtr 0x10).map (·.2) = some true do fail s!"no instruction at {a}"
  -- 3. what it leaves
  let cb := 2 ^ cpos
  let mut m : Mem := .empty
  m := put m 0x800000 (le 8 (0x801023 + cb))
  for i in List.range 4 do m := put m (.ofNat (0x801000 + 8 * i)) (le 8 (0x802023 + 0x1000 * i + cb))
  for i in List.range 2048 do m := put m (.ofNat (0x802000 + 8 * i)) (le 8 (0xE3 + 0x200000 * i + (if i = 3 then 0 else cb)))
  m := put m 0x806010 (le 8 cb)
  let shared := fun x : UInt64 => 0x600000 ≤ x && x < 0x800000
  let st : St := { host := H.host, nexit := 0, rmp := H.rmp, trace := [], mem := get m rom, shared := shared, hostMem := H.hostMem }
  let some seg := Start.desc s.gdtr 0x10 | fail "no code segment"
  let mode : Mode := ⟨seg, s.gdtr, s.cr0 ||| 0x80000000, 0x40 ||| 0x20, (0x1000 ||| 0x100) ||| 0x400, s.eflags &&& ~~~arithFlags⟩
  let mut c : C := ⟨Rom.entry, fun _ => 0x1234567890ABCDEF, false, true, 0, 0x800000, s.idtr, mode, st⟩
  for x in [0, 0xFFF, 0x5FFFFF, 0x600000, 0x7FFFFF, 0x800000, 0x1000000, 0x3FFFFFFF, 0x40000000, 0xFFFFFFFF] do
    unless walk cpos c.st.mem c.cr3 x = some (x, !shared (.ofNat x)) do fail s!"the tables do not map {x} onto itself"
  -- 4. the 64-bit code, by `exec`, until it leaves the ROM or stops
  let mut code : Std.HashMap Nat (I × Nat) := {}
  let mut (steps, item, offset, asked) := (0, 0, 0, 0)
  let mut stopped := false
  while Rom.base ≤ c.rip ∧ !stopped do
    let (i, len) ← match code[c.rip]? with
      | some d => pure d
      | none => match decode64 c.rip (romP.drop (c.rip - Rom.base)) with
        | some d => code := code.insert c.rip d; pure d
        | none => fail s!"no instruction at {c.rip}"
    if i = .known .hlt then stopped := true
    -- the honest host: page-state changes, the GHCB's registration, and fw_cfg's DMA through the GHCB
    if i = .vmgexit then
      asked := asked + 1
      let req := c.msr
      let ans ← if req &&& 0xFFF = 0x14 then pure 0x15 else if req &&& 0xFFF = 0x12 then pure (req ||| 1)
        else if req &&& 0xFFF = 0x100 then pure req
        else if req = 0x600000 then do
          let f := fun a n => ((List.range n).foldl (fun v i => v * 256 + (get m rom (a + .ofNat i)).toNat) 0)
          unless word (get m rom) 0x600398 = 0x05180040 ∧ word (get m rom) 0x6001F8 = 0x106000 ∧ word (get m rom) 0x600390 = 0x7B do fail "a strange exit"
          let (ctl, len, to) := (f 0x601000 4, f 0x601004 4, UInt64.ofNat (f 0x601008 8))
          if ctl / 8 % 2 = 1 then (item, offset) := (ctl / 65536, 0)
          if ctl / 2 % 2 = 1 then
            let data := if item = 0x19 then directory served.length else if item = 0x21 then served else []
            m := put m to ((data.drop offset).take len ++ List.replicate (len - (data.length - offset)) 0)
            offset := offset + len
          pure req
        else fail s!"a strange request {req}"
      c := { c with st := { c.st with host := fun _ => ans } }
    let mm := m
    c := { c with st := { c.st with hostMem := fun _ a => get mm rom a } }
    match exec H (c.rip + len) (steps % 2 = 0, steps % 3 = 0) c i with
    | none => fail s!"no rule for {repr i} at {c.rip}{if i = .pvalidate then s!", of page {(c.reg 0).toNat}" else ""}"
    | some c' =>
      c := c'
      if c.st.seen.any fun a => !a.write && 0x811000 ≤ a.addr && a.addr < 0x812000 then fail "a load from the secrets page"
      let events := c.st.trace
      match events.getLast? with
      | some (.store at8 w) =>
        if 0x800000 ≤ at8 ∧ at8 < 0x806000 then fail "a store to the page tables"
        let mem := c.st.mem
        m := put m at8 ((List.range w.toNat).map fun i => mem (at8 + .ofNat i))
      | _ => pure ()
      let mm := m
      let regs := (Array.range 16).map c.reg
      c := { c with reg := fun q => regs[q]?.getD 0, st := { c.st with mem := get mm rom, seen := [], trace := events.filter fun | .pvalidate .. => true | _ => false } }
    steps := steps + 1
  -- 5. where it is
  IO.println s!"{n} 32-bit instructions decoded; {steps} 64-bit steps, {code.size} instructions, {asked} requests, {c.st.trace.length} PVALIDATEs"
  if stopped then
    IO.println s!"stopped, GHCB MSR {c.msr.toNat}, {if c.msr = 0x4A100 then "code 4: the hash" else "?"}"
    return if (changed ∨ last) ∧ c.msr = 0x4A100 then 0 else 1
  let at_ := c.st.mem
  let checks : List (String × Bool) := [
    ("rip", c.rip == blobAt), ("rdi", c.reg 7 == .ofNat handoffAt),
    ("sha256", Spec.Sha256.sha256 (bytesAt at_ blobAt blob.length) == H.hash), ("the blob", bytesAt at_ blobAt blob.length == blob),
    ("own", (List.range blob.length).all fun i => !c.st.shared (.ofNat (blobAt + i)) && c.st.rmp (pageOf (.ofNat (blobAt + i)))),
    ("handoff", (List.range 14).all fun i => word at_ (handoffAt + 8 * i) == (handoff cpos blob.length).getD i 0),
    ("rsp", let r := (c.reg 4).toNat; 0x808000 ≤ r && r + 8 ≤ 0x810000 && r % 8 == 0), ("cr3", c.cr3 == 0x800000),
    ("mode", let m := modeAt 0x10 0x40 0x1000
      decide (c.mode.cs = m.cs ∧ c.mode.gdtr = m.gdtr ∧ c.mode.cr0 = m.cr0 ∧ c.mode.cr4 = m.cr4 ∧ c.mode.efer = m.efer ∧ c.mode.rflags = m.rflags)),
    ("pages", (List.range 0x8000).all fun i =>
      let p := 0x1000 * i
      c.st.rmp (.ofNat p) == ((0x800000 ≤ p && p < 0x812000) || (blobAt ≤ p && p < limitOf blob.length))),
    ("digest", bytesAt at_ (handoffAt + 112) 32 == H.hash), ("idt", c.idtr.limit == 0)]
  for (what, ok) in checks do IO.println s!"{if ok then "ok  " else "FAIL"} {what}"
  return if !changed ∧ !last ∧ checks.all (·.2) then 0 else 1
