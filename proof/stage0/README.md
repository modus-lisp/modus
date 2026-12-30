# Stage 0: what is proved

Stage 0 (`stage0/`) is the firmware the attested builder starts from: a 64 KB ROM that runs one file, the one whose SHA-256
is in the ROM. This is a proof, in Lean, of what that ROM's bytes do.

## The claim

> Take a CPU launched with this ROM as an SEV-SNP guest. Whatever the host answers, whatever it writes in the pages it shares with
> the guest, and whatever events it injects at whatever moments: as long as the CPU has only run the ROM's instructions, it is in
> the ROM, or stopped. The first instruction it comes to that is not the ROM's is the first one of a file whose SHA-256 is the one in
> the ROM, in memory that only the guest can read and write.

That is the theorem `stage0`. It also says what that file can count on at its first instruction (`AtBlob`, in `Statement.lean`):

- **the CPU**: 64-bit code at privilege 0, CS selector 0x10 of the ROM's GDT; CR0, CR4 and EFER as the launch set them, but for protected
  mode, paging, PAE and long mode, which are on; interrupts off, DF and TF clear; an empty interrupt table; RSP in stage 0's private 64 KB,
  somewhere in the upper half;
- **the memory map**: the low 4 GB onto itself, to be read, written and executed, private but for the 2 MB at 0x600000, by stage 0's own
  tables in its 64 KB (PML4 0x800000, PDPT 0x801000, PDs 0x802000: `tables`, so that the file knows what not to store over while they are
  in force); and exactly which pages are validated: the launch's, and the file's, rounded up to 64 KB;
- **the hand-off** that RDI points at;
- **what it asked for**: PVALIDATE of the blob's pages and no other (`asked`), and the C-bit where it accepts it, 32 to 51 (`cpos`).

**It does not promise anything about the bytes after the file's end**, up to the end of its last 64 KB: they are private and validated, but the host
chose what is in them.

A second theorem, `stage0_secrets`: at no moment of such a run does the ROM load from the secrets page, where
the PSP leaves the keys for talking to it.

Both hold for any hash, so one proof serves every builder. They say what can happen, not that the builder does start: a
host can always stop a guest. They say nothing about the file after its first instruction, or about side channels.

To review the claim, read `lean/Stage0/Statement.lean` (140 lines), then `lean/Stage0/Cpu.lean` (the CPU; 340 lines). One rule there does
much of the work: **where the model has no rule for what the CPU would do next, anything may happen.** So the claim cannot
be true because the model got stuck. The proof shows that the ROM never does anything the model does not cover:
an access to a page not validated, a PVALIDATE of a page that was validated or asked for before, a store to its own code or page tables.

**The proof assumes sound firmware and microcode, and the machine our releases are attested on does not have them**: see assumption 6.

## What it assumes

About the launch (the attestation report is how anyone else knows of it):

1. The CPU starts with the registers the launch measures, and the ROM's pages hold the ROM. Validated at that point are those pages
   and the 72 KB the ROM's table asks for, and nothing else.
2. There is one CPU. Another would need registers of its own (a VMSA), which the launch measures. The model relies on this
   wherever it says what private memory holds: only the instructions of this CPU change it (`Known`, in `Cpu.lean`).
3. The PSP refuses to launch a CPUID page with a false C-bit in it. *Tried here: it refused C-bit 47 and 50, the leaf under another
   number, and a false second entry. It does launch a page that says it has no entries, and the ROM halts on that.*

4. The guest's policy forbids debugging and migration. With either, the host's side could read or write private memory. The report has the
   policy, and `scripts/release-verify.py` accepts only the pinned one.
5. The CPU runs at VMPL 0, with SNPActive as its only SEV feature. The report has the VMPL, which must be 0; the features are in the
   registers the launch measures. (The ROM also halts unless SEV_STATUS says SEV, SEV-ES and SNP, and nothing more in its low half.)
6. The chip's firmware and microcode are sound: no known break of SNP's integrity. **The machine that attests modus's releases does not
   meet this.** It runs microcode 0x0A0011D5. There are published attacks on that (AMD-SB-3019 and later bulletins): whoever administers
   the machine can load microcode of their own, and then nothing below holds. AMD's fixed microcode needs 0x0A0011D9 or later
   already running, and the board has no newer BIOS. The pinned minimum TCB (`scripts/release-pins.txt`) is what this machine
   has, so reports from this firmware are accepted, with the caveat said; it refuses only what is older still. So today the
   theorem speaks of a host without those rights, or of another, sound machine. The proof is no better than the chip.

About the CPU:

7. It does what AMD's manual says of the instructions used, and SEV_STATUS is its own answer, not the host's.
8. A page the page tables mark with the C-bit is private: it holds what the guest last stored. So is all memory before paging is on. An access
   to a private page that is not validated is a fault, also if the host takes a page away later.
9. PVALIDATE says truthfully whether it validated a page, and a page it validated can be used: what the guest stores there stays.
   (The model has a rule for it only where no page was validated: see `exec`.) **The model has no caches.** On some CPUs, lines the host
   left in the cache for a page can still reach memory after PVALIDATE (CVE-2024-36331, CVE-2025-38560). Against that, stage 0 reads the
   first and the last byte of each page right after validating it, before it stores anything there, which is what AMD's own workaround in Linux
   does (`sev_evict_cache`). So this is assumed of PVALIDATE with those two reads. The proof shows that they are harmless and, through the byte
   comparison, that they are in the ROM; not that they are needed, or enough.
10. During an exchange with the host, the guest's registers and private memory stay as they are.
11. An exception or an injected event that finds no gate in the interrupt table changes nothing: the CPU shuts down. *Tried here with eight
   vectors, as exceptions, NMI and interrupts. A shutdown is not the end, though: a host can run the CPU again. Then it went on exactly
   where it was, so the model allows that.*

And in general: Lean's proof checker with its three standard axioms, and that `Snpfw/Spec/Sha256.lean` is SHA-256. "The file" means a
file with that hash. The definitions that `Statement.lean` and `Cpu.lean` use are part of what is trusted: snpfw's decoders
(`Decode.lean`, `M32.lean`, `Start.lean`) and `Machine.lean`'s loads, stores and exchanges. The compiler, its model of the
instructions and the source are not: the theorems are about the bytes.

## The proof

3,665 lines in `lean/Stage0/Proofs/`, and about 7,200 of snpfw's in `lean/Snpfw/`. `lean/Stage0/Proved.lean` lists the steps:

1. What `stage0.fw` does, as Lean functions, whatever the host answers.
2. So does the code compiled from it: by snpfw's theorem about its compiler, and the check that the ROM's program is that compiler's
   output, byte for byte (`program_compiled`).
3. So does the CPU running those bytes, with one memory for the stack and the rest, and the page tables checked at every step.
4. And the CPU gets there from the reset vector with the right page tables, or halts.

## Checking it

`stage0/test/proof.sh DIR` runs both checkers and says PASS for each: `lean.sh`, below, and then nanoda, a checker for Lean proofs
that shares no code with Lean (Rust, by others), over the two theorems and all they rest on (9,774 declarations), allowed the
three standard axioms and no other; without one of the three it refuses, as it should. Run it after any change here or under `stage0/`.

`stage0/test/lean.sh DIR` (Lean 4.36, through elan; no Mathlib) checks everything and prints PASS: that `Stage0/Rom.lean` is the ROM
`stage0/` makes, that Lean accepts the proof, and that both theorems rest on `propext`, `Classical.choice` and `Quot.sound` only. It takes
a few minutes. Nobody needs Lean to build modus.

`stage0/test/controls.sh DIR` then breaks stage 0 in seventeen ways (no hash check, 31 bytes of it, a page validated twice, or one of the launch's, or
one too many, the file's place shared or read-only, the secrets page read, a wrong C-bit, CS, CR4, stack, interrupts on, or without the two reads) and sees
the proof fail each time, and hold for a change that does no harm.
The run on record is in `stage0/test/records/2026-12-29/` (after `AtBlob.tables` was added; the ROM did not change): both checkers PASS
(nanoda: 9,779 declarations), all seventeen controls fail the proof, and the two that must pass (`same`, `tag`) do.

Without the proof:

- `launch_possible` in `Statement.lean`: such a launch exists, so the claim is about something.
- `lean/Simulate.lean` runs the model itself on the ROM's own bytes with an honest host: 3.5 million steps to the state the
  claim describes. With another file, or a hash wrong in its last byte, it stops. (Its 32-bit part is only decoded there, not run.)
- `stage0/test/snp.sh` runs the ROM on real SEV-SNP hardware against a hostile host.

## Files

`lean/Stage0/`: the ROM's bytes (generated), the CPU, the claim, the proof. `lean/Snpfw/`: from snpfw at ebc5b6c (MIT, © its authors).
Changed there:

- the stack's address (`X64.lean`, `Correct.lean`, `Program.lean`);
- the primitives' few instructions (`Encode.lean`, and their length in `EncodeOk.lean`);
- where the first instructions' machine finds the ROM; the #GP handler's part and unused instructions are out (`Start.lean`);
- PVALIDATE may fail with any code (`Machine.lean`, and one proof each in `Mod.lean`, `Halts.lean` and `Correct.lean`). Only the proof uses that;
- `Addr.lean` is the part of its `Fwl/Machine.lean` about addresses.

`stage0/validate.fw` is snpfw's too, but for the two reads. `Deep/` and `Gen/` are its front end's reading of `stage0/*.fw`; `Equiv/` and `Linked.lean` are generated proofs (`mkequiv.py`, `mklinked.py`).
