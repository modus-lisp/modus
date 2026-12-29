import Shim.Statement
import Std.Data.HashSet
import Std.Data.HashMap

/-!
`simulate`: run the statement's machine (`Shim/Cpu.lean`: its own `decode`, `exec` and `deliver`) on the released shim's bytes,
from a state such as `Stage0.AtBlob` describes, with an honest host, and check what the claim says of the run.  A test, not a proof:
that the machine has a rule for all the shim does (`Step.wild`), that the statement is not false of the ordinary run, and, with the
shim's bytes changed (`MUTANT`), that it is false then.

  simulate BLOB ROM run [MUTANT]     the whole run to the kernel's first instruction; `AtKernel` checked, byte for byte
  simulate BLOB ROM twins            two runs, keys different, in step: equal but for the two secret pages, at every step
  simulate BLOB ROM stop             events: before the interrupt table (nothing changes), after it (STOP, to its end, and events
                                     inside STOP at each of its first 160 steps), during the last step (RAM zeroed)
  simulate BLOB ROM refuse           a host that refuses: a page state, a PVALIDATE, the GHCB, a port: TERMINATE, and the loop
  simulate BLOB ROM mutant NAME      the shim's bytes changed: the run must break the claim (it says how)

The machine's memory is one array for all of RAM (and one for the ROM), and its records are taken out after every step: the model's
memory, registers and records are functions and lists, one closure or element longer with every step, which changes nothing but the
time.  So between steps the state is made of arrays again.  Two of the model's premises are checked here another way: `Mapped` (that
no store reaches the page tables in force, and the walk at the CR3 write), and `Fresh` (a set of the pages asked for).
-/

open Shim Snpfw Snpfw.Fwl

def ramTop : Nat := 0xAF000000

/-- RAM, the ROM, the validated pages (a byte a 4 KB page below 4 GB), the pages PVALIDATE was asked for. -/
structure Mach where
  ram : ByteArray
  rom : ByteArray
  valid : ByteArray
  asked : Std.HashSet UInt64

@[inline] def Mach.get (m : Mach) (a : UInt64) : UInt8 :=
  let n := a.toNat
  if n < ramTop then m.ram.get! n else if 0xFFFF0000 ≤ n ∧ n < 2 ^ 32 then m.rom.get! (n - 0xFFFF0000) else 0
@[inline] def Mach.ok (m : Mach) (g : UInt64) : Bool := g.toNat < 2 ^ 32 && m.valid.get! (g.toNat / 4096) != 0
def Mach.set (m : Mach) (a : UInt64) (v : UInt8) : Mach :=
  let n := a.toNat
  if n < ramTop then { m with ram := m.ram.set! n v } else if 0xFFFF0000 ≤ n ∧ n < 2 ^ 32 then { m with rom := m.rom.set! (n - 0xFFFF0000) v } else m

/-- What is kept between steps: the state, its functions put back as arrays. -/
def compact (s : S) : S :=
  let r := (Array.range 16).map s.reg
  let x := (Array.range 16).map s.xmm
  { s with reg := fun i => r.getD i 0, xmm := fun i => x.getD i 0, log := [],
           st := { s.st with trace := [], mem := fun _ => 0, rmp := fun _ => false } }

/-- The state the model runs on: `core`'s, with memory and pages from `m`, shared bytes by `sh` (one bit each 2 MB). -/
def install (m : Mach) (sh : Array Bool) (s : S) : S :=
  { s with st := { s.st with mem := m.get, rmp := fun g => m.ok g, shared := fun x => x.toNat < 2 ^ 32 && sh.getD (x.toNat / 0x200000) false } }

def gateForB (t : Start.Tab) (ok : UInt64 → Bool) : Bool :=
  (List.range 256).any fun v => [4, 8, 16].any fun n => decide (n * v + n - 1 ≤ t.limit) && ok (pageOf (.ofNat (t.base + n * v)))

/-- The honest host's answer to the GHCB MSR request `req` (and `refuse`: the exits at which it says no). -/
def answer (req : UInt64) (no : Bool) : UInt64 :=
  if req &&& 0xFFF = 0x14 then (if no then 0x100000015 else 0x15)
  else if req &&& 0xFFF = 0x12 then (if no then 0 else req ||| 1)
  else req

/-- One step's outcome. -/
inductive Out where
  | ok (s : S) (recs : List Rec) (evs : List Ev) (validated : Option UInt64)
  | stuck (why : String)
  | left

structure Cfg where
  cpos : Nat := 51
  /-- the n-th GHCB exit is refused (PSC, registration), or the n-th IOIO exit's answer is an error -/
  refuseExit : Nat := 0x7FFFFFFFFFFF
  /-- the n-th PVALIDATE fails with this code -/
  pvFail : Nat × UInt64 := (0x7FFFFFFFFFFF, 0)

def hwOf (c : Cfg) : Hw := ⟨c.cpos, fun n => if n = c.pvFail.1 then c.pvFail.2 else 0, fun _ _ _ => false, Keyproof.Ops.intel⟩

/-- One instruction of the model, on `core` installed over `m`; or an event. -/
def step1 (c : Cfg) (m : Mach) (sh : Array Bool) (core : S) (ev : Option (Nat × List UInt64)) : Out × Array Bool :=
  let H := hwOf c
  let s0 := install m sh core
  -- the host: its answer to the request about to be made, and what it shows in shared memory (zeros: every IOIO exit done)
  let no := s0.st.nexit = c.refuseExit
  let s := { s0 with st := { s0.st with host := fun _ => answer s0.msr no,
                                         hostMem := fun _ a => if no ∧ a.toNat = ghcb + 0x398 then 1 else 0 } }
  match ev with
  | some (v, fr) =>
    if !gateForB s.idtr s.st.rmp then (.ok s [] [] none, sh)
    else match deliver s v fr with
      | some s' => (.ok s' s'.log [] none, sh)
      | none => (.stuck s!"an event the model does not follow: vector {v}", sh)
  | none =>
  match decode s.rip s.fetch with
  | none => (.stuck s!"nothing decodes at {s.rip.toNat}", sh)
  | some (i, len) =>
    if !(List.range len).all fun k => s.priv (s.rip + .ofNat k) then (.stuck s!"code not the guest's at {s.rip.toNat}", sh) else
    match i with
    | .wrcr 3 q =>
      -- `Known.cr3`: the new tables, walked at both ends of each 2 MB
      let v := s.reg q
      let base := v.toNat % 2 ^ H.cpos
      if v.toNat / 2 ^ H.cpos > 1 ∨ base % 4096 ≠ 0 ∨ base ≥ 2 ^ 32 then (.stuck "CR3: not a table's address", sh) else
      let walks := (Array.range 2048).map fun j => (Stage0.walk H.cpos s.st.mem (.ofNat base) (0x200000 * j),
                                                   Stage0.walk H.cpos s.st.mem (.ofNat base) (0x200000 * j + 0x1FFFFF))
      let good := (Array.range 2048).all fun j => match walks[j]! with
        | (some (a, c1), some (b, c2)) => a = 0x200000 * j ∧ b = 0x200000 * j + 0x1FFFFF ∧ c1 = c2
        | _ => false
      if !good then (.stuck "CR3: the new tables do not map the low 4 GB onto itself", sh) else
      let sh' := (Array.range 2048).map fun j => match walks[j]! with | (some (_, c1), _) => !c1 | _ => false
      (.ok { s with rip := s.rip + .ofNat len, cr3 := v } [] [] none, sh')
    | _ =>
      if i = .pvalidate ∧ m.asked.contains (s.reg 0) then (.stuck s!"PVALIDATE of {(s.reg 0).toNat}, asked for before", sh) else
      match exec H (s.rip + .ofNat len) s i with
      | none => (.stuck s!"no rule for {(repr i).pretty 200} at {s.rip.toNat}{if i = .pvalidate then s!", page {(s.reg 0).toNat}" else ""}", sh)
      | some s' =>
        let val := if i = .pvalidate ∧ s'.reg 0 = 0 then some (s.reg 0) else none
        (.ok s' s'.log s'.st.trace val, sh)

def le8 (v : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (v / 256 ^ i)

def rubbish (a : Nat) : UInt8 := UInt8.ofNat ((a * 2654435761 + 12345) / 65536 % 256 ||| 1)

/-- The start: the blob's first instruction, as `Stage0.AtBlob` describes it (stage 0's tables, hand-off, CPUID page, the launch's
and the blob's pages valid), memory full of rubbish elsewhere and after the blob's end; the secrets page `keys`. -/
def start (cfg : Cfg) (blob rom : ByteArray) (keys : Nat → UInt8) : IO (Mach × S) := do
  let cb := 2 ^ cfg.cpos
  let mut ram := ByteArray.emptyWithCapacity ramTop
  for a in [0:ramTop] do ram := ram.push (rubbish a)
  let put := fun (ram : ByteArray) (a : Nat) (l : List UInt8) => (l.foldl (fun (r, a) b => (r.set! a b, a + 1)) (ram, a)).1
  for i in [0:0x6000] do ram := ram.set! (0x800000 + i) 0
  ram := put ram 0x800000 (le8 (0x801023 + cb))
  for i in [0:4] do ram := put ram (0x801000 + 8 * i) (le8 (0x802023 + 0x1000 * i + cb))
  for i in [0:2048] do ram := put ram (0x802000 + 8 * i) (le8 (0xE3 + 0x200000 * i + (if i = 3 then 0 else cb)))
  -- the hand-off (only its C-bit word is read)
  for i in [0:0x1000] do ram := ram.set! (0x806000 + i) 0
  ram := put ram 0x806010 (le8 cb)
  -- the CPUID page as the host fills it (any bytes; the shim copies it), the secrets page
  for i in [0:0x1000] do ram := ram.set! (0x811000 + i) (keys i)
  for i in [0:blob.size] do ram := ram.set! (0x1000000 + i) (blob.get! i)
  let mut valid := ByteArray.mk (Array.replicate (2 ^ 20) 0)
  let mut asked : Std.HashSet UInt64 := {}
  for p in [0:2 ^ 20] do
    let a := 0x1000 * p
    if (0xFFFF0000 ≤ a ∧ a < 2 ^ 32) ∨ (0x800000 ≤ a ∧ a < 0x812000) then valid := valid.set! p 1
    if Shim.blobAt ≤ a ∧ a < validEnd then
      valid := valid.set! p 1
      asked := asked.insert (.ofNat a)
  let st : St := { host := fun _ => 0, nexit := 0, rmp := fun _ => false, trace := [] }
  let s : S := ⟨.ofNat Shim.blobAt, fun r => if r = 7 then 0x806000 else if r = 4 then 0x80FFF8 else 0, fun _ => 0,
    ⟨false, false, false, true, false, false⟩, false, false, false, 0x80000011, 0, 0x800000, 0x60, 0x1500,
    (⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩, true), ⟨Stage0.Rom.gdt, 31⟩, ⟨0, 0⟩, ⟨0, 0, 0xFFFF, 0x8B, false⟩, 0x600000, st, [], 0⟩
  pure (⟨ram, rom, valid, asked⟩, s)

def stage0Shared : Array Bool := (Array.range 2048).map fun j => j == 3

/-- What a run did, as the claim's checks need it. -/
structure Run where
  /-- (the steps so far) -/
  steps : Nat := 0
  evs : Array Ev := #[]
  bad : Array String := #[]
  com1 : String := ""
  secretLoads : Std.HashSet UInt64 := {}
  armedAt : Option Nat := none
  /-- a running hash of what the twins claim compares (all but the two secret pages), and its value every 2^20 steps -/
  digest : UInt64 := 0xCBF29CE484222325
  marks : Array UInt64 := #[]

def Run.new : Run := { steps := 0 }

def Run.fail (r : Run) (why : String) : Run := if r.bad.size < 20 then { r with bad := r.bad.push why } else r

def inShim (s : S) (addrs : Std.HashSet Nat) : Bool := addrs.contains s.rip.toNat

def armedNow (m : Mach) (sh : Array Bool) (s : S) (cpos : Nat) (code : ByteArray) : List String :=
  let mem := m.get
  let chk := fun (what : String) (b : Bool) => if b then [] else [what]
  chk "Armed.idtr" (s.idtr == ⟨0x18000, 0xFFF⟩) ++ chk "Armed.gdtr" (s.gdtr == ⟨0x1A200, 47⟩) ++
  chk "Armed.tr" (s.tr == ⟨0x20, 0x1A240, 0x67, 0x8B, false⟩) ++ chk "Armed.sse" (s.cr0 &&& 0xC == 0 && s.cr4 &&& 0x200 != 0) ++
  chk "Armed.cr3" (s.cr3 == .ofNat (0x10000 + 2 ^ cpos)) ++
  chk "Armed.tables" ((List.range 0x6000).all fun i => mem (.ofNat (0x10000 + i)) == tableByte cpos (0x10000 + i)) ++
  chk "Armed.shared" ((Array.range 2048).all fun j => sh[j]! == decide (SharedRegion (0x200000 * j))) ++
  chk "Armed.code" ((List.range (0x1A2B0 - 0x18000)).all fun i =>
    let x := 0x18000 + i
    !((stoppingAt ≤ x ∧ x < wipeEndAt + 8) ∨ (0x1A000 ≤ x ∧ x < 0x1A200)) || mem (.ofNat x) == (if x = 0x1A225 then 0x8B else code.get! (x - 0x17000))) ++
  chk "Armed.lowValid" ((List.range 0xA0).all fun p => m.ok (.ofNat (0x1000 * p))) ++
  chk "Armed.wipe" (let w := Stage0.word mem wipeEndAt
    (w == 0 && (List.range 0x1000).all fun i => mem (.ofNat (0x811000 + i)) == 0) ||
    (w == ramEnd && (List.range ((ramEnd - kernelAt) / 0x1000)).all fun p => let a := kernelAt + 0x1000 * p
      m.ok (.ofNat a) || sh.getD (a / 0x200000) false))

@[inline] def mix (h v : UInt64) : UInt64 := (h ^^^ v) * 0x100000001B3

/-- The twins claim's view of a step: the state but its memory, and the step's records and requests, with what was stored in
the two secret pages left out. -/
def digestOf (h0 : UInt64) (c : S) (recs : List Rec) (evs : List Ev) : UInt64 := Id.run do
  let mut h := mix h0 c.rip
  for i in [0:16] do h := mix (mix h (c.reg i)) (.ofNat (c.xmm i).toNat)
  h := mix h (.ofNat (if c.fl.cf then 1 else 0) + (if c.fl.pf then 2 else 0) + (if c.fl.af then 4 else 0) + (if c.fl.zf then 8 else 0) +
    (if c.fl.sf then 16 else 0) + (if c.fl.of then 32 else 0) + (if c.intr then 64 else 0) + (if c.df then 128 else 0))
  h := mix (mix (mix (mix (mix h c.cr0) c.cr3) c.cr4) c.msr) (.ofNat (c.idtr.limit + c.gdtr.base + c.st.nexit + c.npv))
  for rec in recs do
    h := mix (mix h rec.addr) (.ofNat ((if rec.write then 256 else 0) + (if Hidden rec.addr.toNat then 0 else rec.val.toNat)))
  for e in evs do h := mix h (match e with | .msr q => q | .pvalidate g _ _ => g ^^^ 0x5A5A5A5A | _ => 7)
  return h

/-- Run from `core` while the CPU is in the shim (`limit` steps at most), with events `events` (by step number). -/
partial def go (cfg : Cfg) (code : ByteArray) (addrs : Std.HashSet Nat) (m0 : Mach) (sh0 : Array Bool) (core0 : S) (r0 : Run)
    (limit : Nat) (events : Std.HashMap Nat (Nat × List UInt64)) (watch : S → Mach → Run → Run) (stopWhen : S → Bool) :
    Mach × Array Bool × S × Run × Option String := Id.run do
  let mut m := m0
  let mut sh := sh0
  let mut core := core0
  let mut r := r0
  let mut gateArmed := false
  while r.steps < limit do
    if !inShim core addrs then return (m, sh, core, r, none)
    if stopWhen core then return (m, sh, core, r, none)
    let (out, sh') := step1 cfg m sh core events[r.steps]?
    sh := sh'
    match out with
    | .left => return (m, sh, core, r, none)
    | .stuck why => return (m, sh, core, r, some why)
    | .ok s' recs evs val =>
      let tabLo := s'.cr3.toNat % 2 ^ cfg.cpos / 4096 * 4096
      for e in evs do
        r := { r with evs := r.evs.push e }
      for rec in recs do
        if rec.write then
          if tabLo ≤ rec.addr.toNat ∧ rec.addr.toNat < tabLo + 0x6000 then r := r.fail s!"a store to the page tables in force, {rec.addr.toNat}"
          if rec.shared ∧ ¬ GhcbPage rec.addr ∧ rec.val ≠ 0 then r := r.fail s!"SharedStores: {rec.addr.toNat}"
          if rec.shared ∧ rec.addr.toNat = ghcb + 0x1F8 then r := { r with com1 := r.com1.push (Char.ofNat rec.val.toNat) }
        else
          if Secret0 rec.addr.toNat then
            if rec.rip.toNat ≠ copyInsn then r := r.fail s!"SecretLoads: loaded at {rec.rip.toNat}"
            if r.secretLoads.contains rec.addr then r := r.fail "SecretLoads: a byte loaded twice"
            r := { r with secretLoads := r.secretLoads.insert rec.addr }
          if CopyPage rec.addr.toNat ∧ rec.rip.toNat ≠ takeRead0 ∧ rec.rip.toNat ≠ takeRead1 then
            r := r.fail s!"SecretLoads: the copy loaded at {rec.rip.toNat}"
      let c := compact s'
      r := { r with digest := digestOf r.digest c recs evs }
      if r.steps % 0x100000 = 0 then r := { r with marks := r.marks.push r.digest }
      -- the stores, into the arrays (the model's own closures are gone now)
      for rec in recs do
        if rec.write then m := m.set rec.addr rec.val
      for e in evs do
        if let .pvalidate p _ _ := e then m := { m with asked := m.asked.insert p }
      if let some p := val then m := { m with valid := m.valid.set! (p.toNat / 4096) 1 }
      core := c
      r := { r with steps := r.steps + 1 }
      r := watch core m r
      if !gateArmed ∧ core.idtr.limit ≠ 0 then
        gateArmed := true
        r := { r with armedAt := some r.steps }
        for why in armedNow m sh core cfg.cpos code do r := r.fail s!"after LIDT: {why}"
  return (m, sh, core, r, none)

def expectedRequests : Array Ev := requests.toArray

def fail (s : String) : IO α := throw (.userError s)

/-- The checks of `AtKernel` (and `Requests`), on the state the run ends in. -/
def atKernel (cpos : Nat) (blob : ByteArray) (rom : ByteArray) (keys cpuid : Nat → UInt8) (code : ByteArray) (m : Mach) (sh : Array Bool)
    (s : S) (r : Run) (s0 : S) : List (String × Bool) :=
  let mem := m.get
  let m0 : UInt64 → UInt8 := fun a =>
    let n := a.toNat
    if 0x811000 ≤ n ∧ n < 0x812000 then keys (n - 0x811000)
    else if 0x810000 ≤ n ∧ n < 0x811000 then cpuid (n - 0x810000)
    else if Shim.blobAt ≤ n ∧ n < Shim.blobAt + blob.size then blob.get! (n - Shim.blobAt)
    else if 0xFFFF0000 ≤ n ∧ n < 2 ^ 32 then rom.get! (n - 0xFFFF0000) else 0
  let wrongMem := Id.run do
    let mut bad := 0
    let mut first := 0
    for p in [0:2 ^ 20] do
      if m.valid.get! p != 0 && !(sh.getD (p / 512) false) then
        for i in [0:4096] do
          let x := 0x1000 * p + i
          if mem (.ofNat x) != expected cpos m0 x then
            if bad = 0 then first := x
            bad := bad + 1
    return (bad, first)
  [("rip", s.rip == .ofNat kernelAt),
   ("regs", s.reg 15 == 0xDEAD0001 && s.reg 12 == 0x10000000 && s.reg 14 == 0x9C000000 && s.reg 4 == 0xC000000 && s.reg 5 == 0xC000000),
   ("flags", !s.intr && !s.df && !s.tf),
   ("mode", s.cs == s0.cs && s.cr0 == ((s0.cr0 &&& ~~~0xC) ||| 2) && s.cr4 == (s0.cr4 ||| 0x600) && s.efer == s0.efer),
   (s!"armed {armedNow m sh s cpos code} wipe-end {Stage0.word mem wipeEndAt} stopping {Stage0.word mem stoppingAt}", (armedNow m sh s cpos code).isEmpty && Stage0.word mem wipeEndAt == ramEnd && Stage0.word mem stoppingAt == 0),
   ("gates", (List.range 256).all fun v =>
      Stage0.word mem (0x18000 + 16 * v) == gateLo v && Stage0.word mem (0x18008 + 16 * v) == 0 &&
      Stage0.bytesAt mem (0x19000 + 7 * v) 7 == [0xB0, .ofNat v, 0xE9] ++ (List.range 4).map fun i => UInt8.ofNat ((stopAt - (0x19007 + 7 * v)) / 256 ^ i)),
   ("pages", (List.range (2 ^ 20)).all fun p => (m.valid.get! p != 0) == (decide (InRam (0x1000 * p)) || decide (RomByte (0x1000 * p)))),
   (s!"mem ({wrongMem.1} bytes wrong{if wrongMem.1 > 0 then s!", the first at {wrongMem.2}" else ""})", wrongMem.1 == 0),
   (s!"requests ({r.evs.size} of {expectedRequests.size})", r.evs == expectedRequests),
   ("shared stores, secret loads", r.bad.isEmpty),
   (s!"secrets page loaded once ({r.secretLoads.size} bytes)", r.secretLoads.size == 0x1000),
   (s!"COM1: the shim's message, {r.com1.length} characters", r.com1 == "stage0-builder: kernel to #x100000, jump\r\n"),
   ("for keyproof: the crypto block", (List.range Keyproof.Block.bytes.length).all fun i => mem (Keyproof.blockLo + .ofNat i) == Keyproof.Block.bytes.getD i 0),
   ("for keyproof: private RAM", (List.range (2 ^ 20)).all fun p => !decide (Keyproof.InRam (0x1000 * p)) || (m.valid.get! p != 0 && !(sh.getD (p / 512) false)))]

/-- The bytes of the mutants: where the released bytes are changed, and to what. -/
def mutants : List (String × String × List (Nat × List UInt8)) := [
  ("twice", "step 5's first range to 0x801000: 0x800000, valid from the launch, PVALIDATEd again", [(0x17E, [0x41, 0xBD, 0x00, 0x10, 0x80, 0x00])]),
  ("returns", "the stub of vector 32 a RET: the gate returns to the shim", [(0x20E0, [0xC3])]),
  ("shared", "the PD entry shared for 0xBE00000 (the kernel's stack) instead of 0xC000000", [(0x131, [0xFC, 0x22, 0x01, 0x00])]),
  ("nozero", "the last step does not zero what is past the kernel", [(0x9014, [0x00, 0x00, 0x00, 0x00])]),
  ("orig", "step 3 does not zero the secrets page where the PSP put it", [(0x9E, [0x00, 0x00, 0x00, 0x00])]),
  ("copy-msg", "step 3 copies the secrets page to the message page", [(0x8A, [0x00, 0x20, 0x02, 0x00])]),
  ("nosse", "step 0 leaves CR4.OSFXSR as it was: STOP's MOVDQU has no rule", [(0x1B, [0x00, 0x04])])]

/-- What STOP must have done, checked at the states it says (`Erased`), and that it never leaves (`InStop`), after step `at_`. -/
def stopWatch (at_ : Nat) (s : S) (m : Mach) (r : Run) : Run := Id.run do
  if r.steps ≤ at_ then return r
  let mut r := r
  let mem := m.get
  let rip := s.rip.toNat
  if !(stopAddrs.contains rip) then r := r.fail s!"after the event, not in STOP: {rip}"
  let xz := (List.range 16).all fun i => s.xmm i == 0
  if rip = terminateExit ∧ Stage0.word mem stoppingAt ≤ 8 then
    unless xz && (List.range 128).all fun i => mem (.ofNat (0x1C020 + i)) == 0 do r := r.fail "Erased.atRequest"
  if rip = stopSay then
    let w := Stage0.word mem wipeEndAt
    unless (List.range 0x1000).all (fun i => mem (.ofNat (0x1C000 + i)) == 0 && mem (.ofNat (0x22000 + i)) == 0 && mem (.ofNat (0x811000 + i)) == 0) do
      r := r.fail "Erased.atSay: a page not zero"
    unless (List.range (w - kernelAt)).all fun i => mem (.ofNat (kernelAt + i)) == 0 do r := r.fail "Erased.atSay: RAM not zero"
    unless xz && [0, 1, 2, 3, 5, 6, 8, 9, 10, 11].all fun q => s.reg q == 0 do r := r.fail "Erased.atSay: a register"
    r := { r with com1 := r.com1 ++ "<said>" }
  return r
where
  stopAddrs : Std.HashSet Nat := Std.HashSet.ofList ((Bytes.starts.filter fun o => 0x2000 ≤ o ∧ o < 0x2A10).map low)

def stopRequest (e : Ev) : Bool := e == ioReq || (List.range 256).any fun c => e == .msr ((0xB100 : UInt64) ||| (UInt64.ofNat c <<< 16))

def patched (blob : ByteArray) (name : String) : IO ByteArray := do
  let some (_, what, patch) := mutants.find? (·.1 = name) | fail s!"no mutant {name}"
  IO.println s!"mutant {name}: {what}"
  let mut b := blob
  for (at_, bs) in patch do
    for (x, i) in bs.zipIdx do b := b.set! (at_ + i) x
  return b

def main (args : List String) : IO UInt32 := do
  let blobAll ← IO.FS.readBinFile (args.getD 0 "builder.blob")
  let rom ← IO.FS.readBinFile (args.getD 1 "stage0.rom")
  let mode := args.getD 2 "run"
  let mname := args.getD 3 ""
  let blob ← if mode = "mutant" ∨ mode = "runmut" then patched blobAll mname else pure blobAll
  let code := blob.extract 0 0xB000
  let addrs : Std.HashSet Nat := Std.HashSet.ofList shimAddrs
  let cfg : Cfg := {}
  let keysA : Nat → UInt8 := fun i => UInt8.ofNat ((i * 7919 + 17) % 251 + 1)
  let keysB : Nat → UInt8 := fun i => UInt8.ofNat ((i * 104729 + 3) % 241 + 2)
  let keys := if mode = "run-b" then keysB else keysA
  let cpuidOf : Nat → UInt8 := fun i => rubbish (0x810000 + i)
  let noEv : Std.HashMap Nat (Nat × List UInt64) := {}
  let nowatch := fun (_ : S) (_ : Mach) (r : Run) => r
  let never := fun (_ : S) => false
  let fails ← IO.mkRef 0
  let say := fun (b : Bool) (what : String) => do
    IO.println s!"{if b then "ok  " else "FAIL"} {what}"
    unless b do fails.modify (· + 1)
  let t0 ← IO.monoMsNow
  let (m0, s0) ← start cfg blob rom keys
  let secs := fun (_ : Unit) => do return ((← IO.monoMsNow) - t0) / 1000
  match mode with
  | "run" | "run-b" | "runmut" =>
    -- the whole run, to the kernel; `runmut`: a mutant that only the whole run can show
    let (m, sh, s, r, stuck) := go cfg code addrs m0 stage0Shared s0 Run.new 2000000000 noEv nowatch never
    IO.println s!"{r.steps} steps in {← secs ()} s; {r.evs.size} requests; armed after step {r.armedAt}"
    for b in r.bad do say false b
    if let some why := stuck then say false s!"stuck: {why}"
    if stuck.isNone then
      for (what, ok) in atKernel cfg.cpos blob rom keys cpuidOf code m sh s r s0 do
        say ok what
      -- the twins' digest: the run's, and memory's but for the two secret pages
      let mut h : UInt64 := r.digest
      for x in [0:ramTop] do
        unless Hidden x do h := mix h (m.ram.get! x).toUInt64
      IO.println s!"digest {r.marks.size} marks {r.marks.toList.foldl mix 0} final {h}"
    let n ← fails.get
    if mode = "runmut" then
      say (n > 0) s!"{mname}: the claim is broken"
      return if n > 0 then 0 else 1
    return if n = 0 then 0 else 1
  | "mutant" =>
    if mname = "returns" then
      -- the event: vector 32 a few steps after LIDT, the frame as the CPU pushes it (RIP first)
      let (m1, sh1, s1, r1, _) := go cfg code addrs m0 stage0Shared s0 Run.new 3000000 noEv nowatch (fun s => s.idtr.limit ≠ 0)
      let at_ := r1.steps + 5
      let (m2, sh2, s2, r2, _) := go cfg code addrs m1 sh1 s1 r1 at_ noEv nowatch never
      let evs : Std.HashMap Nat (Nat × List UInt64) := ({} : Std.HashMap _ _).insert at_ (32, [s2.rip, 0x10, 2, s2.reg 4, 0x18])
      let (_, _, s3, r3, st3) := go cfg code addrs m2 sh2 s2 r2 (at_ + 200) evs (stopWatch at_) never
      IO.println s!"event 32 at step {at_}, at {s2.rip.toNat}: now at {s3.rip.toNat}; {r3.bad.toList.take 2} {st3}"
      let broke := !r3.bad.isEmpty ∨ st3.isSome
      say broke "returns: the claim is broken (Stops)"
      return if broke then 0 else 1
    let (_, _, _, r, stuck) := go cfg code addrs m0 stage0Shared s0 Run.new 3000000 noEv nowatch never
    IO.println s!"{r.steps} steps; {r.bad.toList.take 3}; {stuck}"
    let broke := stuck.isSome ∨ !r.bad.isEmpty
    say broke s!"{mname}: the claim is broken"
    return if broke then 0 else 1
  | "stop" =>
    -- 1. an event before the interrupt table: no gate, nothing changes
    let (m1, sh1, s1, r1, _) := go cfg code addrs m0 stage0Shared s0 Run.new 1000 noEv nowatch never
    let ev1 : Std.HashMap Nat (Nat × List UInt64) := ({} : Std.HashMap _ _).insert 1000 (14, [0, s1.rip, 0x10, 2, s1.reg 4, 0x18])
    let (_, _, s2, r2, _) := go cfg code addrs m1 sh1 s1 r1 1001 ev1 nowatch never
    say (s2.rip == s1.rip && r2.evs.size == r1.evs.size && (List.range 16).all fun i => s2.reg i == s1.reg i)
      "an event before LIDT finds no gate: nothing changes"
    -- 2. after LIDT, in step 5: STOP, to its end; WIPE-END is 0 still
    let (mA, shA, sA, rA, _) := go cfg code addrs m0 stage0Shared s0 Run.new 3000000 noEv nowatch (fun s => s.idtr.limit ≠ 0)
    let (mA, shA, sA, rA, _) := go cfg code addrs mA shA sA rA (rA.steps + 2000) noEv nowatch never
    let at_ := rA.steps
    let frame := [0x0E, sA.rip, 0x10, 0x202, sA.reg 4, 0x18]
    let once := fun (c : Cfg) (evs : List (Nat × Nat × List UInt64)) (n : Nat) =>
      let e := evs.foldl (fun (h : Std.HashMap Nat (Nat × List UInt64)) (k, v, f) => h.insert k (v, f)) {}
      go c code addrs mA shA sA rA (at_ + n) e (stopWatch at_) never
    let (_, _, sE, rE, stE) := once cfg [(at_, 14, frame)] 60000
    let reqs := rE.evs.extract rA.evs.size rE.evs.size
    say (rE.bad.isEmpty && stE.isNone && reqs.all stopRequest && (rE.com1.splitOn "<said>").length == 2 && reqs.back? == some (.msr 0x10B100))
      s!"an event in step 5: STOP, said and erased, {reqs.size} requests, TERMINATE 0x10, at {sE.rip.toNat} {rE.bad.toList.take 2} {stE}"
    -- 3. a second event at each of STOP's first 160 steps
    let mut bad2 := 0
    for k in [0:160] do
      let (_, _, _, rk, stk) := once cfg [(at_, 14, frame), (at_ + 1 + k, 2, [sA.rip, 0x10, 2, sA.reg 4, 0x18])] 20000
      let reqs := rk.evs.extract rA.evs.size rk.evs.size
      unless rk.bad.isEmpty && stk.isNone && reqs.all stopRequest && reqs.back? == some (.msr 0x10B100) do
        bad2 := bad2 + 1
        if bad2 < 3 then IO.println s!"  second event at +{k}: {rk.bad.toList.take 2} {stk}"
    say (bad2 = 0) "a second event at each of STOP's first 160 steps: STOP to the end, the keys and XMM zero at TERMINATE"
    -- 4. twelve events ten steps apart (each STOP gets past its count, none to its end): from the ninth on, straight to TERMINATE
    let (mF, _, sF, rF, stF) := once cfg ((List.range 12).map fun k => (at_ + 10 * k, 2, [sA.rip, 0x10, 2, sA.reg 4, 0x18])) 2000
    let reqsF := rF.evs.extract rA.evs.size rF.evs.size
    say (rF.bad.isEmpty && stF.isNone && reqsF == #[.msr 0x10B100] && Stage0.word mF.get stoppingAt == 12)
      s!"twelve events, ten steps apart: STOP, the ninth to TERMINATE at once, nothing said; at {sF.rip.toNat}"
    -- 5. a port refused inside STOP: TERMINATE 9
    let (_, _, _, r9, st9) := once { cfg with refuseExit := sA.st.nexit + 1 } [(at_, 14, frame)] 60000
    say (r9.bad.isEmpty && st9.isNone && r9.evs.back? == some (.msr 0x9B100)) "a port refused in STOP: TERMINATE 9"
    let n ← fails.get
    return if n = 0 then 0 else 1
  | "where" =>
    -- (a diagnostic) the first step at which a byte `Armed.code` covers is not the blob's
    let codeWatch := fun (_ : S) (m : Mach) (r : Run) =>
      if r.steps % 0x10000 ≠ 0 ∨ r.armedAt.isNone ∨ !r.bad.isEmpty then r else
      match (List.range (0x1A2B0 - 0x18000)).find? (fun i =>
          let x := 0x18000 + i
          !((stoppingAt ≤ x ∧ x < wipeEndAt + 8) ∨ (0x1A000 ≤ x ∧ x < 0x1A200)) &&
          m.get (.ofNat x) != (if x = 0x1A225 then 0x8B else code.get! (x - 0x17000))) with
      | some i => r.fail s!"step {r.steps}: byte {0x18000 + i} is {m.get (.ofNat (0x18000 + i))}, not {code.get! (0x18000 + i - 0x17000)}"
      | none => r
    let (_, _, s, r, st) := go cfg code addrs m0 stage0Shared s0 Run.new 2000000000 noEv codeWatch (fun _ => false)
    IO.println s!"{r.steps} steps, at {s.rip.toNat}: {r.bad.toList} {st}"
    return 0
  | "stoptail" =>
    -- an event while the last step moves the kernel: STOP zeroes all of RAM from 1 MB
    let (mT, shT, sT, rT, _) := go cfg code addrs m0 stage0Shared s0 Run.new 2000000000 noEv nowatch (fun s => s.rip.toNat = low 0x9000)
    let (mT, shT, sT, rT, _) := go cfg code addrs mT shT sT rT (rT.steps + 100000) noEv nowatch never
    let at_ := rT.steps
    let ev : Std.HashMap Nat (Nat × List UInt64) := ({} : Std.HashMap _ _).insert at_ (13, [0, sT.rip, 0x10, 2, sT.reg 4, 0x18])
    let (_, _, _, rE, stE) := go cfg code addrs mT shT sT rT (at_ + 200000000) ev (stopWatch at_) never
    let reqs := rE.evs.extract rT.evs.size rE.evs.size
    say (rE.bad.isEmpty && stE.isNone && (rE.com1.splitOn "<said>").length == 2 && reqs.back? == some (.msr 0x10B100))
      s!"an event in the last step ({at_}, at {sT.rip.toNat}): STOP zeroes RAM to {ramEnd}, TERMINATE; {rE.bad.toList.take 2} {stE} {← secs ()} s"
    let n ← fails.get
    return if n = 0 then 0 else 1
  | "refuse" =>
    -- the host refuses: TERMINATE with the code, then HLT for good, in the shim, its requests before a prefix of `requests`
    let cases : List (String × Cfg × UInt64) := [
      ("the first page state", { cfg with refuseExit := 0 }, 7), ("a PVALIDATE", { cfg with pvFail := (100, 2) }, 8),
      ("a page state in step 5", { cfg with refuseExit := 29345 + 2000 }, 7), ("the GHCB", { cfg with refuseExit := 160 + 512 + 28672 }, 6)]
    for (what, c, code9) in cases do
      let (_, _, sR, rR, stR) := go c code addrs m0 stage0Shared s0 Run.new 3000000 noEv nowatch never
      let term : Ev := .msr ((0xB100 : UInt64) ||| (code9 <<< 16))
      let pre := rR.evs.pop
      let okPrefix := pre == expectedRequests.extract 0 pre.size
      say (stR.isNone && rR.bad.isEmpty && rR.evs.back? == some term && okPrefix && rR.steps == 3000000 && inShim sR addrs)
        s!"{what} refused: TERMINATE {code9}, then the loop at {sR.rip.toNat}; the requests before it a prefix of `requests` ({pre.size})"
    let n ← fails.get
    return if n = 0 then 0 else 1
  | _ => fail s!"no mode {mode}"
