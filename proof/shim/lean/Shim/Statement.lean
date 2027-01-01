import Shim.Bytes
import Shim.Cpu
import Keyproof.Statement
import Keyproof.Block

/-!
# What is claimed of the entry shim

The shim is the code between stage 0's jump and the builder kernel's first instruction (`scripts/snp-stage0-builder.lisp`, as the
bytes `Shim/Bytes.lean` has of release 20261228's blob).  `Claim`, at the end, has five parts:

* `Reaches`: from where stage 0's theorem leaves the CPU (`Stage0.AtBlob`), whatever the host answers, shows or injects, the CPU is
  in the shim with its requests so far a prefix of one fixed list, or stopped, or at the kernel's first instruction in the state
  `AtKernel` says: the memory, which pages are valid and which shared, the page tables, the descriptor tables, the registers.
* `Stops`: once its interrupt table is in force, an event leads only to STOP, which never returns, and erases what it says.
* `KeysStay`: the secrets page's bytes change nothing but the copy of it (the twins claim); and they are loaded once
  (`SecretLoads`, in `Reaches`).
* `HostIndependent`: what the host answers decides only whether the shim stops.
* `Hands`: what the kernel gets is what keyproof's `Entry` asks of the machine for the crypto block.

To review the claim, read this file, then `Shim/Cpu.lean` (the CPU).  proof/shim/README.md says it in words.  The proof is in
`Shim/Proof/`; `Shim/Proved.lean` states the theorem and proves it from there.
-/

namespace Shim

open Snpfw Snpfw.Fwl

set_option autoImplicit false

/-! ## Where things are (the builder's layout, `builder.efi.layout`, and the shim's listing) -/

/-- The blob, where stage 0 leaves it; its first 64 KB are the shim and zeros, the kernel follows. -/
def blobAt : Nat := 0x1000000
def kernelAt : Nat := 0x100000
def kernelSize : Nat := Bytes.blobSize - 0x10000
/-- The end of the pages stage 0 validated for the blob: its end, rounded up to 64 KB (0x3710000). -/
def validEnd : Nat := Stage0.limitOf Bytes.blobSize
def ramEnd : Nat := 0xAF000000
/-- The GHCB, the shared region's last page. -/
def ghcb : Nat := 0xC1FF000

/-- The guest's private RAM as the kernel has it: below 640 KB, and from 1 MB to the end of RAM but the two shared regions
(keyproof's `InRam`, the same three ranges). -/
def InRam (a : Nat) : Prop := a < 0xA0000 ∨ (0x100000 ≤ a ∧ a < 0xC000000) ∨ (0xC200000 ≤ a ∧ a < 0xA8000000)
instance (a : Nat) : Decidable (InRam a) := inferInstanceAs (Decidable (_ ∨ _))
/-- The two regions the shim shares with the host: 2 MB at 0xC000000 (fw_cfg's buffer, the PSP's messages, the GHCB) and the
results region, 112 MB at 0xA8000000. -/
def SharedRegion (a : Nat) : Prop := (0xC000000 ≤ a ∧ a < 0xC200000) ∨ (0xA8000000 ≤ a ∧ a < ramEnd)
instance (a : Nat) : Decidable (SharedRegion a) := inferInstanceAs (Decidable (_ ∨ _))
/-- Stage 0's ROM, validated by the launch. -/
def RomByte (a : Nat) : Prop := 0xFFFF0000 ≤ a ∧ a < 2 ^ 32
instance (a : Nat) : Decidable (RomByte a) := inferInstanceAs (Decidable (_ ∧ _))
/-- The secrets page, where the PSP puts it (stage 0's 0x811000), and the shim's copy of it. -/
def Secret0 (a : Nat) : Prop := 0x811000 ≤ a ∧ a < 0x812000
instance (a : Nat) : Decidable (Secret0 a) := inferInstanceAs (Decidable (_ ∧ _))
def CopyPage (a : Nat) : Prop := 0x1C000 ≤ a ∧ a < 0x1D000
instance (a : Nat) : Decidable (CopyPage a) := inferInstanceAs (Decidable (_ ∧ _))
def GhcbPage (a : UInt64) : Prop := ghcb ≤ a.toNat ∧ a.toNat < ghcb + 0x1000
instance (a : UInt64) : Decidable (GhcbPage a) := inferInstanceAs (Decidable (_ ∧ _))

/-- The listing's offset `o` is at `blobAt + o` in the blob, and, for `o ≥ 0x1000` (LOW-IMAGE), at `0x17000 + o` once step 1 has
copied it to the interrupt table's place, 0x18000.  The shim runs both copies: its steps 0 to 5, and what they call, in the blob;
STOP and the last step in low RAM. -/
def low (o : Nat) : Nat := 0x17000 + o

/-- Addresses in low RAM, by the listing (`mkbytes.py` checks they are where it says). -/
def stopAt : Nat := low 0x2700          -- STOP
def stopSay : Nat := low 0x27C8         -- STOP, once it has zeroed what it zeroes
def terminateExit : Nat := low 0x2850   -- TERMINATE's VMGEXIT, the request to end the guest
def stoppingAt : Nat := low 0x2A10      -- STOP's count of its own beginnings
def wipeEndAt : Nat := low 0x2A18       -- the end of the RAM STOP zeroes: 0 until the shim's last step
def copyInsn : Nat := blobAt + 0x93     -- step 3's REP MOVSQ, which copies the secrets page
def takeRead0 : Nat := blobAt + 0x204   -- TAKE's read of a page's first byte, after PVALIDATE (CVE-2024-36331)
def takeRead1 : Nat := blobAt + 0x209   -- and of its last

/-! ## The start: where stage 0's theorem leaves the CPU -/

/-- ASSUMED, not of the bytes: the blob stage 0 ran is release 20261228's.  Its SHA-256 is the one in the ROM (`AtBlob`), and
nobody has another file with that SHA-256.  What the claim uses of that: its first 64 KB are the shim's and zeros (`Bytes.byte`),
and it is `Bytes.blobSize` long, which is the size `AtBlob` is taken at.  The kernel, the rest of it, is whatever it is: the claim
speaks of it as the bytes at `blobAt + 0x10000`. -/
def OurBlob (c : Stage0.C) : Prop := ∀ o < 0x10000, c.st.mem (.ofNat (blobAt + o)) = Bytes.byte o

/-- The shim's CPU `s` is stage 0's `c`: what stage 0's model has, it has the same; the rest (the XMM registers, CR2, TR, the
flags stage 0's model does not keep) is whatever it is.  The records start empty. -/
structure From (c : Stage0.C) (s : S) : Prop where
  rip : s.rip = .ofNat c.rip
  reg : s.reg = c.reg
  zf : s.fl.zf = c.zf
  cf : s.fl.cf = c.cf
  cs : s.cs = c.mode.cs
  gdtr : s.gdtr = c.mode.gdtr
  cr0 : s.cr0 = c.mode.cr0.toUInt64
  cr4 : s.cr4 = c.mode.cr4.toUInt64
  efer : s.efer = c.mode.efer
  intr : s.intr = (c.mode.rflags >>> 9 &&& 1 == 1)
  df : s.df = (c.mode.rflags >>> 10 &&& 1 == 1)
  tf : s.tf = (c.mode.rflags >>> 8 &&& 1 == 1)
  cr3 : s.cr3 = c.cr3.toUInt64
  idtr : s.idtr = c.idtr
  msr : s.msr = c.msr
  st : s.st = c.st
  log : s.log = []
  npv : s.npv = 0

/-- **The start**: the CPU at the blob's first instruction, as stage 0's theorem leaves it, for this blob. -/
def Start (H : Hw) (s : S) : Prop :=
  ∃ (H0 : Stage0.Hw) (cr0 cr4 : UInt32) (efer : UInt64) (c : Stage0.C),
    Stage0.AtBlob H0 (Stage0.modeAt cr0 cr4 efer) Bytes.blobSize c ∧ OurBlob c ∧ H.cpos = H0.cpos ∧ From c s

/-! ## What the shim asks of the host -/

/-- The 4 KB pages of `[lo, hi)`. -/
def pages (lo hi : Nat) : List UInt64 := (List.range ((hi - lo) / 0x1000)).map fun i => .ofNat (lo + 0x1000 * i)

/-- TAKE of `[lo, hi)`: for each page, the GHCB MSR protocol's page state change to private (request 0x014, operation 1 in bits
52-55), then its PVALIDATE.  SHARE: the change to shared (operation 2). -/
def takeReqs (lo hi : Nat) : List Ev := (pages lo hi).flatMap fun p => [.msr (p ||| (0x14 : UInt64) ||| ((1 : UInt64) <<< 52)), .pvalidate p 0 1]
def shareReqs (lo hi : Nat) : List Ev := (pages lo hi).map fun p => .msr (p ||| (0x14 : UInt64) ||| ((2 : UInt64) <<< 52))
/-- A GHCB exit with the GHCB at 0xC1FF000 (IO-INFO's port access: a character to COM1). -/
def ioReq : Ev := .msr (.ofNat ghcb)

/-- **Everything the shim asks of the host, in order**, from the blob's first instruction to the kernel's: low RAM taken; the two
regions shared; the GHCB registered (request 0x012); the rest of RAM taken (not stage 0's 72 KB at 0x800000, nor the blob's pages,
which are valid already); and the 42 characters of its message, each a GHCB exit. -/
def requests : List Ev :=
  takeReqs 0 0xA0000 ++ shareReqs 0xC000000 0xC200000 ++ shareReqs 0xA8000000 ramEnd ++ [.msr (.ofNat (ghcb + 0x12))] ++
  takeReqs kernelAt 0x800000 ++ takeReqs 0x812000 blobAt ++ takeReqs validEnd 0xC000000 ++ takeReqs 0xC200000 0xA8000000 ++
  List.replicate 42 ioReq

/-- STOP's requests, and the shim's when it refuses to go on: a GHCB exit (a character), or TERMINATE (request 0x100, reason
set 0xB, the code in bits 16-23). -/
def StopRequest (e : Ev) : Prop := e = ioReq ∨ ∃ c : UInt64, c < 256 ∧ e = .msr ((0xB100 : UInt64) ||| (c <<< 16))

/-- The requests since the start are a prefix of `requests`, then perhaps STOP's or a refusal's. -/
def Requests (s0 s : S) : Prop :=
  ∃ k t, s.st.trace = s0.st.trace ++ requests.take k ++ t ∧ ∀ e ∈ t, StopRequest e

/-- What the host is given in shared memory: every byte stored to a shared one is in the GHCB, or zero (STOP zeroes all of RAM
from 1 MB up, the shared regions too). -/
def SharedStores (s : S) : Prop := ∀ r ∈ s.log, r.write = true → r.shared = true → GhcbPage r.addr ∨ r.val = 0

/-- The secrets page where the PSP put it is loaded only by step 3's copy, each byte at most once; the copy's page only by TAKE's
two reads of a page it has just validated (step 1's, before the copy is made). -/
def SecretLoads (s : S) : Prop :=
  (∀ r ∈ s.log, r.write = false → Secret0 r.addr.toNat → r.rip = .ofNat copyInsn) ∧
  (∀ r ∈ s.log, r.write = false → CopyPage r.addr.toNat → r.rip = .ofNat takeRead0 ∨ r.rip = .ofNat takeRead1) ∧
  ((s.log.filter fun r => !r.write && decide (Secret0 r.addr.toNat)).map (·.addr)).Nodup

/-! ## The page tables, the interrupt table, STOP -/

/-- The 8-byte entry at `a` of the shim's page tables at 0x10000: the PML4 (one entry), the PDPT (four), four PDs of 2 MB pages
mapping the low 4 GB onto itself, with the C-bit but in the two shared regions; present, writable, accessed, dirty. -/
def tableWord (cpos a : Nat) : Nat :=
  if a = 0x10000 then 0x11023 + 2 ^ cpos
  else if 0x11000 ≤ a ∧ a < 0x11020 then 0x12023 + 0x1000 * ((a - 0x11000) / 8) + 2 ^ cpos
  else if 0x12000 ≤ a ∧ a < 0x16000 then
    let va := 0x200000 * ((a - 0x12000) / 8)
    0xE3 + va + (if SharedRegion va then 0 else 2 ^ cpos)
  else 0
def tableByte (cpos x : Nat) : UInt8 := .ofNat (tableWord cpos (x / 8 * 8) / 256 ^ (x % 8))

/-- Gate `v` of the interrupt table at 0x18000: a present interrupt gate of privilege 0, selector 0x10, on IST1, to EXC-v, the
7-byte stub at 0x19000 + 7v that is `MOV AL, v; JMP STOP`. -/
def gateLo (v : Nat) : Nat := let t := 0x19000 + 7 * v; t % 65536 + 0x10 * 65536 + 0x8E01 * 2 ^ 32 + t / 65536 * 2 ^ 48
def Gates (s : S) : Prop := ∀ v < 256,
  Stage0.word s.st.mem (0x18000 + 16 * v) = gateLo v ∧ Stage0.word s.st.mem (0x18008 + 16 * v) = 0 ∧
  Stage0.bytesAt s.st.mem (0x19000 + 7 * v) 7 =
    [0xB0, .ofNat v, 0xE9] ++ (List.range 4).map fun i => UInt8.ofNat ((stopAt - (0x19007 + 7 * v)) / 256 ^ i)

def stopping (s : S) : Nat := Stage0.word s.st.mem stoppingAt
def wipeEnd (s : S) : Nat := Stage0.word s.st.mem wipeEndAt

/-- **STOP is armed**: the state from the shim's LIDT on.  The descriptor tables, the TSS and the interrupt table are the shim's
and in force; the page tables are the shim's, in force, below 1 MB and outside all that STOP zeroes; STOP's code is the blob's,
and the pages it uses are valid; and `WIPE-END` is 0 with the original secrets page zero, or the end of RAM with all of
[1 MB, end of RAM) the CPU's to store to.  `STOPPING`, STOP's count, is whatever it is. -/
structure Armed (H : Hw) (s : S) : Prop where
  idtr : s.idtr = ⟨0x18000, 0xFFF⟩
  gdtr : s.gdtr = ⟨0x1A200, 47⟩
  tr : s.tr = ⟨0x20, 0x1A240, 0x67, 0x8B, false⟩
  cs : s.cs.2 = true
  sse : s.cr0 &&& 0xC = 0 ∧ s.cr4 &&& 0x200 ≠ 0
  cr3 : s.cr3 = .ofNat (0x10000 + 2 ^ H.cpos)
  tables : ∀ x, 0x10000 ≤ x → x < 0x16000 → s.st.mem (.ofNat x) = tableByte H.cpos x
  shared : ∀ x : UInt64, s.st.shared x = true ↔ SharedRegion x.toNat
  mapped : Mapped H s
  /-- the interrupt table, the resident block but its two words, the GDT and the TSS: the blob's, the TSS's descriptor busy -/
  code : ∀ x, ((0x18000 ≤ x ∧ x < stoppingAt) ∨ (wipeEndAt + 8 ≤ x ∧ x < 0x1A000) ∨ (0x1A200 ≤ x ∧ x < 0x1A2B0)) →
    s.st.mem (.ofNat x) = if x = 0x1A225 then 0x8B else Bytes.byte (x - 0x17000)
  /-- low RAM's pages valid: the tables, the interrupt table, STOP, its stack, the copy of the secrets page, the message page -/
  lowValid : ∀ p : UInt64, p.toNat % 0x1000 = 0 → p.toNat < 0xA0000 → s.st.rmp p = true
  wipe : (wipeEnd s = 0 ∧ ∀ i < 0x1000, s.st.mem (.ofNat (0x811000 + i)) = 0) ∨
    (wipeEnd s = ramEnd ∧ ∀ x : UInt64, kernelAt ≤ x.toNat → x.toNat < ramEnd → s.ok x = true)

/-- The CPU is at an instruction of the shim's listing: of its code, the resident block or the last step, in the blob or in low
RAM; or stopped. -/
def shimAddrs : List Nat := Bytes.starts.map (blobAt + ·) ++ (Bytes.starts.filter (0x1000 ≤ ·)).map low
def InShim : W → Prop
  | .run s => s.rip.toNat ∈ shimAddrs
  | .off => True

/-- The CPU is at an instruction of the resident block, in low RAM: STOP and what it calls. -/
def InStop (s : S) : Prop := s.rip.toNat ∈ (Bytes.starts.filter fun o => 0x2000 ≤ o ∧ o < 0x2A10).map low

/-! ## The end: the kernel's first instruction -/

/-- What memory holds where the kernel starts, in the bytes that are the guest's alone: the page tables; in low RAM the copy of
LOW-IMAGE (the interrupt table, the resident block, the kernel's words, the GDT, the TSS, the last step, the crypto block) but for
the copies of the secrets page and the CPUID page, `WIPE-END` set to the end of RAM and the TSS's descriptor busy; the rest of low
RAM zero; the kernel, the blob's bytes from 0x10000; stage 0's ROM as it was; and every other byte zero, the bytes after the
blob's end that the host chose among them.  `m0` is memory at the start. -/
def expected (cpos : Nat) (m0 : UInt64 → UInt8) (x : Nat) : UInt8 :=
  if 0x10000 ≤ x ∧ x < 0x16000 then tableByte cpos x
  else if CopyPage x then m0 (.ofNat (0x811000 + (x - 0x1C000)))
  else if 0x1E000 ≤ x ∧ x < 0x1F000 then m0 (.ofNat (0x810000 + (x - 0x1E000)))
  else if wipeEndAt ≤ x ∧ x < wipeEndAt + 8 then .ofNat (ramEnd / 256 ^ (x - wipeEndAt))
  else if x = 0x1A225 then 0x8B
  else if 0x18000 ≤ x ∧ x < 0x22000 then Bytes.byte (x - 0x17000)
  else if x < 0xA0000 then 0
  else if kernelAt ≤ x ∧ x < kernelAt + kernelSize then m0 (.ofNat (blobAt + 0x10000 + (x - kernelAt)))
  else if RomByte x then m0 (.ofNat x)
  else 0

/-- **The CPU at the kernel's first instruction**, `s0` being where it started. -/
structure AtKernel (H : Hw) (s0 s : S) : Prop where
  rip : s.rip = .ofNat kernelAt
  /-- what the kernel starts with (the UEFI stub's registers): R15 NIL, R12 the heap, R14 its end, RSP and RBP its stack -/
  regs : s.reg 15 = 0xDEAD0001 ∧ s.reg 12 = 0x10000000 ∧ s.reg 14 = 0x9C000000 ∧ s.reg 4 = 0xC000000 ∧ s.reg 5 = 0xC000000
  /-- interrupts off, DF and TF clear -/
  flags : s.intr = false ∧ s.df = false ∧ s.tf = false
  /-- stage 0's code segment, 64-bit, privilege 0; SSE on (CR0.MP set, EM and TS clear; CR4.OSFXSR and OSXMMEXCPT set);
  otherwise CR0, CR4 and EFER as they were -/
  mode : s.cs = s0.cs ∧ s.cr0 = (s0.cr0 &&& ~~~0xC) ||| 2 ∧ s.cr4 = s0.cr4 ||| 0x600 ∧ s.efer = s0.efer
  /-- STOP armed: the page tables, GDT, TSS and interrupt table, as `Armed` says, with `WIPE-END` the end of RAM -/
  armed : Armed H s ∧ wipeEnd s = ramEnd ∧ stopping s = 0
  /-- every gate to its stub, every stub to STOP -/
  gates : Gates s
  /-- validated are exactly the pages of private RAM and stage 0's ROM: each was validated once (`requests`), and nothing else -/
  pages : ∀ p : UInt64, s.st.rmp p = true ↔ p.toNat % 0x1000 = 0 ∧ (InRam p.toNat ∨ RomByte p.toNat)
  /-- and what they hold -/
  mem : ∀ x : UInt64, s.priv x = true → s.st.mem x = expected H.cpos s0.st.mem x.toNat
  /-- the requests: all of `requests`, and nothing else -/
  requests : s.st.trace = s0.st.trace ++ requests
  shared : SharedStores s
  secrets : SecretLoads s

/-! ## Claim 1: from stage 0's jump, the shim or the kernel -/

/-- `w` is reached from `w0` by the shim's instructions alone: every state before `w` was in the shim.  So a run ends at the first
instruction that is not the shim's, before the CPU does it. -/
inductive Run (H : Hw) (w0 : W) : W → Prop where
  | refl : Run H w0 w0
  | step {w w'} : Run H w0 w → InShim w → Step H w w' → Run H w0 w'

/-- The CPU in the shim, `s0` being where it started: at one of its instructions, with a rule for it; before LIDT with stage 0's
empty interrupt table (an event changes nothing), after it with STOP armed; and what it has asked, stored where the host sees, and
loaded of the secrets page, as said above. -/
structure Going (H : Hw) (s0 s : S) : Prop where
  shim : InShim (.run s)
  rule : ∃ w, Known H (.run s) w
  table : s.idtr = s0.idtr ∨ Armed H s
  requests : Requests s0 s
  shared : SharedStores s
  secrets : SecretLoads s

/-- **Claim 1.**  Every run from the start: the CPU is in the shim, or stopped, or at the kernel's first instruction as
`AtKernel` says. -/
def Reaches : Prop :=
  ∀ (H : Hw) (s0 : S), Start H s0 → ∀ w, Run H (.run s0) w → w = .off ∨ ∃ s, w = .run s ∧ (Going H s0 s ∨ AtKernel H s0 s)

/-! ## Claim 2: STOP -/

def keysZero (s : S) : Prop := ∀ i < 128, s.st.mem (.ofNat (0x1C020 + i)) = 0
def xmmZero (s : S) : Prop := ∀ i < 16, s.xmm i = 0

/-- What STOP has erased, where it says it has.  At its request to end the guest, if it had begun no more than eight times: the
four VMPCKs and the XMM registers.  Where it has done its whole work, which only its first beginning does: the copy of the secrets
page, the message page, the original secrets page, RAM from 1 MB to `WIPE-END`, the XMM registers, and the general registers but
RSP, RDI (where the zeroing stopped) and R12 to R15 (the vector, the frame's first two words, CR2: what it prints). -/
structure Erased (s : S) : Prop where
  atRequest : s.rip = .ofNat terminateExit → stopping s ≤ 8 → keysZero s ∧ xmmZero s
  atSay : s.rip = .ofNat stopSay →
    (∀ i < 0x1000, s.st.mem (.ofNat (0x1C000 + i)) = 0 ∧ s.st.mem (.ofNat (0x22000 + i)) = 0 ∧ s.st.mem (.ofNat (0x811000 + i)) = 0) ∧
    (∀ x, kernelAt ≤ x → x < wipeEnd s → s.st.mem (.ofNat x) = 0) ∧ xmmZero s ∧ ∀ r ∈ [0, 1, 2, 3, 5, 6, 8, 9, 10, 11], s.reg r = 0

/-- **Claim 2.**  From any state with STOP armed (the shim's after its LIDT, or the kernel's if it leaves the tables alone), an
event delivered: from then on, whatever the host does, events among it, the CPU is in STOP or stopped, never back where it was; it
erases what it says; it asks the host for nothing but characters and the end; and stores nothing to shared memory but in the
GHCB, or zeros. -/
def Stops : Prop :=
  ∀ (H : Hw) (s : S) (v : Nat) (fr : List UInt64) (s1 : S), Armed H s → Go H (.event v fr) (.run s) (.run s1) →
    ∀ w, Reach H (.run s1) w → w = .off ∨ ∃ s', w = .run s' ∧ InStop s' ∧ Erased s' ∧
      (∃ t, s'.st.trace = s.st.trace ++ t ∧ ∀ e ∈ t, StopRequest e) ∧
      ∀ r ∈ s'.log.drop s.log.length, r.write = true → r.shared = true → GhcbPage r.addr ∨ r.val = 0

/-! ## Claim 3: the keys -/

/-- The bytes that may hold the PSP's keys: the secrets page, and the shim's copy of it. -/
def Hidden (a : Nat) : Prop := Secret0 a ∨ CopyPage a
instance (a : Nat) : Decidable (Hidden a) := inferInstanceAs (Decidable (_ ∨ _))

/-- The CPU with those bytes, and what the record says was stored there, made 0. -/
def blank (s : S) : S :=
  { s with st := { s.st with mem := fun a => if Hidden a.toNat then 0 else s.st.mem a },
           log := s.log.map fun r => if Hidden r.addr.toNat then { r with val := 0 } else r }
def W.blank : W → W
  | .run s => .run (Shim.blank s)
  | .off => .off

/-- A run in the shim, by what the host does at each step. -/
inductive GoRun (H : Hw) : W → List Lab → W → Prop where
  | nil {w} : GoRun H w [] w
  | cons {w w1 w2 l ls} : InShim w → Go H l w w1 → GoRun H w1 ls w2 → GoRun H w (l :: ls) w2

/-- The CPU with the secrets page made 0 (where the PSP put it: the start's difference). -/
def blank0 (s : S) : S := { s with st := { s.st with mem := fun a => if Secret0 a.toNat then 0 else s.st.mem a } }

/-- **Claim 3.**  Two starts that differ only in the secrets page: for every run of the one, the other has a run as the host
does the same, and the two differ only in the secrets page and the shim's copy of it.  So nothing made from the keys is in a
register, the flags, an address, a request, or any other byte: the only places they are are those two pages.  (With `SecretLoads`
and `AtKernel.mem`: the original is loaded once and is zero from step 3 on, and the copy is the only one the kernel gets.)  The
copy's page is not let differ at the start: before step 1 validates it, it holds the host's bytes, and TAKE reads two of them. -/
def KeysStay : Prop :=
  ∀ (H : Hw) (s1 s2 : S) (ls : List Lab) (w1 : W), Start H s1 → blank0 s1 = blank0 s2 → GoRun H (.run s1) ls w1 →
    ∃ w2, GoRun H (.run s2) ls w2 ∧ w1.blank = w2.blank

/-! ## Claim 4: the host's answers decide only whether the shim stops -/

/-- Two CPUs that differ in what the host will answer and show, and in nothing else. -/
def HostTwins (s1 s2 : S) : Prop :=
  { s1 with st := { s1.st with host := fun _ => 0, hostMem := fun _ _ => 0 } } =
  { s2 with st := { s2.st with host := fun _ => 0, hostMem := fun _ _ => 0 } }

/-- The shim, or STOP, has asked to end the guest. -/
def Refused (s0 s : S) : Prop := ∃ e ∈ s.st.trace.drop s0.st.trace.length, ∃ c : UInt64, c < 256 ∧ e = .msr ((0xB100 : UInt64) ||| (c <<< 16))

/-- TAKE just after a PVALIDATE that failed: at one of the three instructions after it (0x1F6, JB; 0x1FC, TEST EAX, EAX; 0x1FE,
JNZ), with EAX, PVALIDATE's code, not 0.  (A PVALIDATE that did not fail leaves RAX 0.)  From there the shim goes to TERMINATE with
no request between: by the JB if PVALIDATE set CF, else by the JNZ. -/
def PvFailed (s : S) : Prop :=
  s.rip.toNat ∈ [blobAt + 0x1F6, blobAt + 0x1FC, blobAt + 0x1FE] ∧ s.reg 0 &&& 0xFFFFFFFF ≠ 0

/-- The shim is ending the guest: a PVALIDATE has just failed (`PvFailed`), or it is at TERMINATE or the HLT loop after it (in
either copy), or it has asked already.  (A refusal is a conditional jump to TERMINATE, which makes the request a few instructions
on; a failed PVALIDATE has already changed the pages one run has validated, two instructions before its jump.) -/
def Ending (s0 s : S) : Prop :=
  Refused s0 s ∨ PvFailed s ∨
  s.rip.toNat ∈ (Bytes.starts.filter fun o => 0x283C ≤ o ∧ o < 0x285B).flatMap fun o => [blobAt + o, low o]

/-- The same instruction next, the same requests, pages, tables and private memory. -/
def Same (s1 s2 : S) : Prop :=
  s1.rip = s2.rip ∧ s1.st.trace = s2.st.trace ∧ s1.st.rmp = s2.st.rmp ∧ s1.st.shared = s2.st.shared ∧
  ∀ a : UInt64, s1.priv a = true → s1.st.mem a = s2.st.mem a

/-- A run in the shim along which no state, the last included, is `E`. -/
inductive GoUntil (H : Hw) (E : S → Prop) : W → List Lab → W → Prop where
  | nil {s} : ¬ E s → GoUntil H E (.run s) [] (.run s)
  | cons {s w1 w2 l ls} : ¬ E s → InShim (.run s) → Go H l (.run s) w1 → GoUntil H E w1 ls w2 → GoUntil H E (.run s) (l :: ls) w2

/-- **Claim 4.**  Two runs from starts that differ in the host's answers, what it shows in shared memory and how PVALIDATE fails,
as the host does the same: until the first moment either is ending the guest, they are at the same instruction with the same
requests and the same private memory.  (So the GHCB's answers and the shared regions' bytes never decide what runs; with claim 1,
at the kernel too.)  Each run is asked to be not ending at every state, which, the two being in step, is the same as asking it of
both at every step. -/
def HostIndependent : Prop :=
  ∀ (H1 H2 : Hw) (s1 s2 : S) (ls : List Lab) (t1 t2 : S), Start H1 s1 → H2 = { H1 with pvalidate := H2.pvalidate } →
    HostTwins s1 s2 → GoUntil H1 (Ending s1) (.run s1) ls (.run t1) → GoUntil H2 (Ending s2) (.run s2) ls (.run t2) → Same t1 t2

/-! ## Claim 5: what the crypto block is given -/

/-- The kernel's CPU as keyproof's model has it: the bytes it can get at are the guest's alone. -/
def toKeyproof (s : S) : Keyproof.C := ⟨s.rip, s.reg, s.xmm, s.fl, s.st.mem, s.priv⟩

/-- **Claim 5.**  At the kernel's first instruction, the machine is as keyproof's `Entry` asks of it (`code`, `ram`): the crypto
block's bytes at 0x21000 (and so for as long as nothing writes that page), and all private RAM the guest's alone and within reach.
The rest of `Entry` (the stack, the return address) is the kernel's part, at each call. -/
def Hands : Prop :=
  ∀ (H : Hw) (s0 s : S), Start H s0 → AtKernel H s0 s →
    (∀ i < Keyproof.Block.bytes.length, (toKeyproof s).mem (Keyproof.blockLo + .ofNat i) = Keyproof.Block.bytes.getD i 0) ∧
    ∀ a : UInt64, Keyproof.InRam a.toNat → (toKeyproof s).ok a = true

/-! ## The claim -/

def Claim : Prop := Reaches ∧ Stops ∧ KeysStay ∧ HostIndependent ∧ Hands

end Shim
