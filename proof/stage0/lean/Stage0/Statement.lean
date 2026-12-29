import Stage0.Cpu
import Snpfw.Spec.Sha256

/-!
# What is claimed of stage 0

`OnlyTheBlob` and `NoSecretLoads`, at the end: a CPU launched with this ROM, whatever the host answers and injects, only ever leaves the ROM for
the first instruction of a blob whose SHA-256 is the one in the ROM, and never loads from the secrets page.  They are proved in
`Stage0/Proved.lean`, as `stage0` and `stage0_secrets`.

To review the claim, read this file, then `Stage0/Cpu.lean`.  proof/stage0/README.md says it in words.
-/

namespace Stage0
open Snpfw Snpfw.Fwl

set_option autoImplicit false

/-! ## The start: what the launch leaves -/

/-- The launch's pages: the ROM, and what its metadata names (0x800000 to 0x812000: zeros, the CPUID page, the secrets page). -/
def launched (page : UInt64) : Prop :=
  page.toNat % 0x1000 = 0 ∧ ((0xFFFF0000 ≤ page.toNat ∧ page.toNat < 2 ^ 32) ∨ (0x800000 ≤ page.toNat ∧ page.toNat < 0x812000))

/-- Entry `i` of the CPUID page (48 bytes each, after a header of 16): its leaf, and its EBX. -/
def leafOf (mem : Nat → UInt8) (i : Nat) : UInt32 := read32 mem (0x810010 + 48 * i)
def ebxOf (mem : Nat → UInt8) (i : Nat) : UInt32 := read32 mem (0x810010 + 48 * i + 28)

/-- The CPU as an SEV-SNP launch of this ROM starts it, `s` being its state at the reset vector.  The memory is whatever it is,
but for these. -/
structure Launch (H : Hw) (s : Start.S) (cr4 : UInt32) : Prop where
  /-- The registers the launch gives the CPU, which it measures (as far as the ROM depends on them).  CR4 is 0x40 there; what
  matters is that five-level paging is off. -/
  reset : Start.Reset s
  la57 : cr4 &&& 0x1000 = 0
  hash : H.hash.length = 32
  /-- The ROM's pages hold the ROM. -/
  rom : ∀ i < 0x10000, s.mem (Rom.base + i) = (Rom.file H.hash).getD i 0
  /-- The launch validates its own pages, and no other. -/
  pages : ∀ page, H.rmp page = true ↔ launched page
  /-- The host fills the CPUID page.  The PSP refuses to launch it unless each entry that its count covers is the CPU's; what
  the ROM needs of that is the C-bit's place, the low six bits of EBX of leaf 8000_001F.  The count is the host's word. -/
  cpuid : ∀ i, i < (read32 s.mem 0x810000).toNat → i < 64 → leafOf s.mem i = 0x8000001F → (ebxOf s.mem i &&& 63).toNat = H.cpos

/-- Such a launch there can be, for any hash and a C-bit at 51: the claim is about something. -/
theorem launch_possible (hash : List UInt8) (h : hash.length = 32) : ∃ H s, H.hash = hash ∧ H.cpos = 51 ∧ Launch H s 0x40 := by
  let mem : Nat → UInt8 := fun a =>
    if Rom.base ≤ a then (Rom.file hash).getD (a - Rom.base) 0
    else if a = 0x810000 then 1 else if a = 0x810010 then 0x1F else if a = 0x810013 then 0x80 else if a = 0x81002C then 51 else 0
  have dec : ∀ p, Decidable (launched p) := fun p => by unfold launched; infer_instance
  refine ⟨⟨hash, ⟨fun _ _ => (0, 0, 0, 0), fun _ => 7, false⟩, 51, fun p => decide (launched p), fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩,
    ⟨0xFFF0, fun _ => 0, 2, 0x10, ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩, fun _ => ⟨0, 0, 0xFFFF, 0x93, false⟩, ⟨0, 0xFFFF⟩, ⟨0, 0xFFFF⟩, mem⟩,
    rfl, rfl, ⟨⟨rfl, rfl, .inl rfl, rfl, rfl, rfl⟩, rfl, h, fun i _ => ?_, fun p => decide_eq_true_iff, fun i hi _ _ => ?_⟩⟩
  · show (if Rom.base ≤ Rom.base + i then _ else _) = _
    rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · have : i = 0 := Nat.lt_one_iff.mp hi
    subst this
    have e : ebxOf mem 0 = 51 := by
      simp only [ebxOf, read32, mem, Rom.base, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, ite_false, ite_true]
      rfl
    show (ebxOf mem 0 &&& 63).toNat = 51
    rw [e]; rfl

/-! ## The end: the first instruction of the blob -/

def blobAt : Nat := 0x1000000
def handoffAt : Nat := 0x806000

/-- The `n` bytes at `a`. -/
def bytesAt (mem : UInt64 → UInt8) (a n : Nat) : List UInt8 := (List.range n).map fun i => mem (.ofNat (a + i))

/-- The end of the pages validated for a blob of `size` bytes: its own end, rounded up to 64 KB. -/
def limitOf (size : Nat) : Nat := blobAt + (size + 0xFFFF) / 0x10000 * 0x10000

/-- The hand-off struct's words before the digest (docs/snp-stage0.md, "The hand-off"), for a blob of `size` bytes. -/
def handoff (cpos size : Nat) : List Nat :=
  [0x130677473, 7, 2 ^ cpos, 0x600000, 0x600000, 0x200000, blobAt, size, limitOf size,
   0x800000, 0x10000, 0x810000, 0x811000, 0x800000]

/-- The CPU's mode at the jump, of a launch with these CR0, CR4 and EFER: the 64-bit code segment that is third in the ROM's GDT (selector 0x10,
privilege 0; the GDT has four entries); protected mode and paging on, PAE on, long mode on and active, and the other bits as the launch
had them; and of RFLAGS only bit 1, which is always set: interrupts are off, DF and TF clear. -/
def modeAt (cr0 cr4 : UInt32) (efer : UInt64) : Mode :=
  { cs := (⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩, true), gdtr := ⟨Rom.gdt, 31⟩
    cr0 := cr0 ||| 0x80000001, cr4 := cr4 ||| 0x20, efer := efer ||| 0x500, rflags := 2 }

/-- Stage 0's page tables, in its 64 KB: a PML4 entry at 0x800000, four PDPT entries at 0x801000, 2048 entries of 2 MB at 0x802000,
all with the C-bit but the one for 0x600000.  (`mapped` below says what they map; this says where they are, which the blob needs to
know so as not to store over them while they are in force.) -/
structure Tables (cpos : Nat) (m : UInt64 → UInt8) : Prop where
  l4 : word m 0x800000 = 0x801023 + 2 ^ cpos
  l3 : ∀ i < 4, word m (0x801000 + 8 * i) = 0x802023 + 0x1000 * i + 2 ^ cpos
  l2 : ∀ k < 2048, word m (0x802000 + 8 * k) = 0xE3 + 0x200000 * k + if k = 3 then 0 else 2 ^ cpos

/-- **The CPU is about to run the blob's first instruction**, and the blob is the one the ROM names.  `mode`: what `modeAt` makes of
the launch's registers. -/
structure AtBlob (H : Hw) (mode : Mode) (size : Nat) (c : C) : Prop where
  rip : c.rip = blobAt
  fits : 0 < size ∧ size ≤ 0x6000000
  /-- The bytes there have the SHA-256 that is in the ROM.  **Of the bytes after them, up to `limitOf size`, nothing is said, and
  nothing can be: the host chose them.**  Stage 0 copies whole 64 KB pieces, and hashes the blob only. -/
  sha256 : Spec.Sha256.sha256 (bytesAt c.st.mem blobAt size) = H.hash
  /-- They are the guest's alone: each on a validated page, mapped with the C-bit. -/
  own : ∀ i < size, c.st.shared (.ofNat (blobAt + i)) = false ∧ c.st.rmp (pageOf (.ofNat (blobAt + i))) = true
  /-- These pages are validated, and no other: the launch's, and the blob's up to `limitOf size`. -/
  pages : ∀ p, c.st.rmp p = true ↔ launched p ∨ (p.toNat % 0x1000 = 0 ∧ blobAt ≤ p.toNat ∧ p.toNat < limitOf size)
  /-- RSP is in the stack, the upper 32 KB of stage 0's 64, and points at a quadword of it.  (Where, the proof does not say.) -/
  rsp : 0x808000 ≤ (c.reg 4).toNat ∧ (c.reg 4).toNat + 8 ≤ 0x810000 ∧ (c.reg 4).toNat % 8 = 0
  /-- CS, GDTR, CR0, CR4, EFER, and RFLAGS but for the arithmetic flags. -/
  mode : c.mode = mode
  /-- RDI has the hand-off's address, and the hand-off is right. -/
  rdi : c.reg 7 = .ofNat handoffAt
  handoff : ∀ i < 14, word c.st.mem (handoffAt + 8 * i) = (handoff H.cpos size).getD i 0
  digest : bytesAt c.st.mem (handoffAt + 112) 32 = H.hash
  /-- The page tables are in stage 0's 64 KB, -/
  cr3 : c.cr3 = 0x800000
  /-- and map the low 4 GB onto itself, to be read, written and executed, private but for the 2 MB at 0x600000. -/
  mapped : c.Mapped H
  shared : ∀ x : UInt64, x.toNat < 2 ^ 32 → (c.st.shared x = true ↔ 0x600000 ≤ x.toNat ∧ x.toNat < 0x800000)
  /-- There is still no gate: an event before the blob has its own table changes nothing. -/
  idt : c.idtr.limit = 0
  /-- PVALIDATE has been asked for the blob's pages and no other (of the launch's pages, none). -/
  asked : ∀ p, Ev.pvalidate p 0 1 ∈ c.st.trace → p.toNat % 0x1000 = 0 ∧ blobAt ≤ p.toNat ∧ p.toNat < limitOf size
  /-- The C-bit is in an entry's high half, where the ROM accepts it. -/
  cpos : 32 ≤ H.cpos ∧ H.cpos < 52
  /-- The tables in force are stage 0's own, in its 64 KB (`Tables`). -/
  tables : Tables H.cpos c.st.mem

/-! ## The secrets page -/

/-- An address in the secrets page, where the PSP leaves the keys for talking to it. -/
def Secret (a : Nat) : Prop := 0x811000 ≤ a ∧ a < 0x812000

/-- In 64-bit mode nothing loaded so far was from the secrets page (`seen` is every byte loaded or stored since the far jump); in
32-bit mode the instruction the CPU is at does not touch it.  (The first instructions, before that, load only from the ROM:
`Start.lean`'s machine has no other loads.) -/
def NoSecrets (H : Hw) : W → Prop
  | .low s cr3 cr4 efer => ∀ i len, In32 s → decode32 s.eip (H.rom.drop (s.eip - Rom.base)) = some (i, len) →
      ∀ k < (touches (s.m32 cr3 cr4 efer) i).2, ¬ Secret ((touches (s.m32 cr3 cr4 efer) i).1 + k)
  | .high c => ∀ a ∈ c.st.seen, a.write = false → ¬ Secret a.addr.toNat
  | .off => True

/-! ## The claim -/

/-- **Stage 0 runs the blob in its hash, or nothing.**  Take any host, any memory and any registers, launched as `Launch` says.  At
every moment, up to and with the first one at which the CPU is about to do an instruction that is not the ROM's: it is in the ROM, or
stopped; or that instruction is the first of a blob whose SHA-256 is the one in the ROM, in memory that is the guest's alone. -/
def OnlyTheBlob : Prop :=
  ∀ {H : Hw} {s : Start.S} {cr4 : UInt32} (_launch : Launch H s cr4) (cr3 : UInt32) (efer : UInt64) {w : W}
    (_run : Run H (.low s cr3 cr4 efer) w), InRom w ∨ ∃ size c, w = .high c ∧ AtBlob H (modeAt s.cr0 cr4 efer) size c

/-- **Stage 0 never loads from the secrets page**, at any moment of any such run. -/
def NoSecretLoads : Prop :=
  ∀ {H : Hw} {s : Start.S} {cr4 : UInt32} (_launch : Launch H s cr4) (cr3 : UInt32) (efer : UInt64) {w : W}
    (_run : Run H (.low s cr3 cr4 efer) w), NoSecrets H w

end Stage0
