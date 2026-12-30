# Stage 0 and the builder's start: from the CPU's reset to the attested builder's kernel

An attested build runs in an AMD SEV-SNP guest.  What the guest runs, from its first instruction to the
builder's own kernel, is three pieces, all ours and all in this repository:

| piece | where | size | what vouches for it |
|---|---|---|---|
| **stage 0**, the launch firmware | `stage0/` | a 64 KB ROM | a proof (below), and tests |
| **the entry shim** | `scripts/snp-stage0-builder.lisp`, `snp-gcm-forms.lisp` | 4.7 KB of code and strings, 4 KB of interrupt table | tests; the crypto block in it proved (`proof/keyproof/`), the rest stated, not yet proved (`proof/shim/`) |
| **the builder's kernel** | `lib/bare-build-host.lisp` on the bare-metal image | 40 MB | tests, and three compilers that make the same bytes |

QEMU loads the ROM with `-bios`; the PSP measures all of it; it runs one file ("the blob": shim and kernel), the one whose
SHA-256 is in the ROM.  So the launch measurement in an attestation report names one ROM, one shim and one kernel.
docs/attested-release.md has what the builder does then, and what a report over its work is worth: **on the machine we have,
nothing against whoever administers it**, whose rights are enough for published attacks on its microcode.

```
sh stage0/build.sh BLOB stage0.rom                  # stage 0 for BLOB, by SBCL (HOST=ccl, abcl, modus: the same bytes)
scripts/make-attested-builder.sh DIR                # builder, shim, blob, ROM and the predicted measurement
scripts/ddc-builder.sh DIR                          # all of it made by SBCL, CCL and ABCL, and compared
scripts/stage0-attested-build.sh DIR                # one target's round in an SNP guest, and its checks

bash stage0/test/proof.sh DIR                       # the proof: Lean's checker, then a separate one (needs Lean)
bash stage0/test/snp.sh [DIR]                       # stage 0 on SEV-SNP hardware, against a hostile host, 5 min
python3 test/snp/builder-machine-test.py B DIR      # the builder in B on a plain machine that plays the host and the PSP
python3 test/snp/builder-inject-test.py B DIR       # events injected into the running builder, on SEV-SNP
python3 test/snp/gcm-test.py B                      # its cipher and its end of the keys, in this process
```

## Stage 0

From the reset vector it goes to 64-bit mode with every page encrypted but 2 MB it shares with the host, reads the blob
from QEMU's fw_cfg into private memory, checks its SHA-256 there, and jumps to it.  It refuses to go on unless the CPU
says SEV-SNP (SEV_STATUS exactly 7).  It is about 100 instructions of assembly (`stage0/rom.lisp`) and 110 lines of FWL,
a small language with a small compiler (`stage0/fwl.lisp`); nothing else of modus is in it, and any Common Lisp makes it.

**What is proved** (`proof/stage0/README.md`, which also lists what the proof assumes; sound firmware and microcode are
among it, and our machine does not have them): whatever the host answers, writes in shared
memory or injects, the CPU is in the ROM or stopped until it comes to the first instruction of a file with that SHA-256, in
memory only the guest can read and write; and the ROM never reads the secrets page.  It also says what that file can count on: the CPU's mode,
flags and stack, the memory map, which pages are validated, and the hand-off below.  The theorem is about the ROM's bytes,
not about a source, for any hash: `make-attested-builder.sh` makes the proved program with this builder's hash in it, and
`stage0/test/lean.sh` checks that the program is that one, byte for byte.
The entry shim's crypto block, which the blob runs, has a proof of its own (`proof/keyproof/README.md`); the rest of the shim does not.

**When to check the proof.**  `stage0/test/proof.sh` after any change under `stage0/` or `proof/stage0/`, and before a release
with a new builder.  It runs `lean.sh` and then nanoda, a checker for Lean proofs that shares no code with Lean, allowed
only Lean's three standard axioms; both must say PASS.  About 20 minutes.  It is not part of modus's build or of its gate: nobody needs
Lean to build modus.

Stops: the GHCB's termination request, reason set `#xA`, with a code (1 a page state refused, 2 PVALIDATE, 3 the blob is over
96 MB, 4 its hash, 5 no blob), or a silent HLT in the 32-bit code, or a shutdown for anything injected.

### The hand-off

At the jump: long mode, interrupts off, an empty interrupt table, a stack, the low 4 GB mapped onto itself in 2 MB
pages, and RDI at this struct, at `#x806000`:

| off | size | field |
|---|---|---|
| 0 | 4 | magic `"stg0"` (`#x30677473`) |
| 4 | 4 | version, 1 |
| 8 | 8 | SEV_STATUS: 7 |
| 16 | 8 | the C-bit's mask |
| 24 | 8 | the GHCB, registered |
| 32, 40 | 8, 8 | the shared 2 MB: `#x600000`, `#x200000`.  Only its first 32 pages were made shared; the others are neither shared nor valid |
| 48, 56 | 8, 8 | the blob: `#x1000000`, and its size |
| 64 | 8 | the end of the pages validated for it: a multiple of 64 KB.  **What is there past the blob's end the host chose** |
| 72, 80 | 8, 8 | stage 0's 64 KB: `#x800000`, `#x10000` |
| 88, 96 | 8, 8 | the CPUID page, the secrets page |
| 104 | 8 | the PML4 |
| 112 | 32 | the blob's SHA-256 |

Every field but the C-bit's mask, the size and the hash is a constant, and the shim uses the constants.

(The proof's README says the rest of what holds at that moment.)

### On the hardware

`stage0/test/snp.sh`: 56 checks on an EPYC 7C13, all passed; the record is in `stage0/test/records/`.  Among them: the PSP's
measurement is the predicted one; a report from inside a guest verifies up to AMD's root; a changed, longer, missing or
oversized blob; false CPUID pages; a fault put at eight places in the ROM, and twelve kinds of injected events, each a shutdown; a CPU
that the host runs on after a shutdown goes on where it was, and still refuses a changed blob.  `stage0/test/host.c` plays
the hostile host.

## The builder under stage 0

The blob is

| offset | what |
|---|---|
| 0 | the entry shim (44 KB, most of it zeros), padded to 64 KB |
| `#x10000` | the kernel: the bytes `builder.efi`'s UEFI stub would copy to `#x100000`, taken out of the PE file (`snp-stage0-blob.py kernel`) |

The PE file is only a container: UEFI cannot start this kernel, which uses what the shim leaves, at the addresses the
builder's build recorded (`OUT.layout` beside the image).  There is no way to run it without SEV-SNP.

What the shim does, in order (its head has the details):

0. takes a stack of its own, in the blob, and turns interrupts off and SSE on;
1. makes low RAM private, PVALIDATEs and zeroes it, and copies one image there: the interrupt table, the
   **resident block** (the routine all 256 gates lead to, and the GHCB's port I/O), the words the kernel reads with the GDT
   and the TSS, the last step, the **crypto block**;
2. gives the host the builder's two shared regions (2 MB at `#xC000000`: fw_cfg's buffer, the PSP's messages, the GHCB; 112 MB
   at `#xA8000000`: the results), and registers its GHCB;
3. copies the secrets page and the CPUID page to low RAM and zeroes the original of the first: the PSP's keys are in one place;
4. builds the page tables and loads the interrupt table: from here on any event ends the guest (docs/attested-release.md, "Exceptions").
   **Before**, stage 0's empty table holds: an event shuts the CPU down and changes nothing;
5. makes all other RAM private, PVALIDATEs it, reads each page's first and last byte (CVE-2024-36331) and zeroes it;
6. moves the kernel to `#x100000`, zeroes what is left of the blob to the end of its last 64 KB, and jumps.

A page that was already valid, a page state refused, a GHCB refused, a port refused: the guest ends, reason set `#xB`, codes
8, 7, 6, 9; an exception, `#x10`.

The new stage 0 made it simpler.  Gone are the path for plain machines, the one for stage 0's shared region, the copying and
checking of the hand-off, the list of ranges to leave alone, the code that built the descriptor tables, and the
window between loading its GDT and its interrupt table.  Its program went from 918 lines to 528.

**A flaw fixed on the way.**  Stage 0 takes the blob in 64 KB pieces and hashes the file; the bytes after the file's end
in the last piece are whatever the host put in the buffer.  The shim of before zeroed up to the file's end only.  Tried
with it on the new stage 0: 58,352 bytes of the host's choosing stayed in RAM that the kernel takes for zero, at `#x3611C10`, where the
layout has nothing.  They are zeroed now, and `builder-machine-test.py pages` has a host that puts rubbish there.

**PVALIDATE and caches (CVE-2024-36331, CVE-2025-38560).**  On CPUs without the CPUID bit COHERENCY_SFW_NO (`8000_001F` EBX[31]; our 7C13 does not have it) lines a
host left in the cache for a page can still be written to memory after the guest has validated it.  Linux (`sev_evict_cache`, commit
7b306dfa, by AMD) reads the first and last byte of each 4 KB page right after PVALIDATE: "a read from the first/last cache-lines of a
4K page using the guest key is sufficient to cause a flush of all cache-lines associated with that 4K page".  It says read, and a whole-page
REP STOS may write its lines without reading them first; and a write before the flush could be undone by it.  So the shim reads both bytes first.
Stage 0 does the same for the blob's pages (`validate.fw`), one page at a time, before it stores anything there.

### Its assembler

The shim and the test payload are Lisp forms, assembled by the encoder of the tree's own x86-64 compiler (MODUS.ASM:
`mvm/x64-asm.lisp`, and `mvm/x64-asm-host.lisp` for the instructions only boot code needs, on the build host only).  `scripts/snp-asm.lisp` lays
the program out and prints it as GNU-as source; `scripts/snp-asm.sh` assembles that with GNU as and llvm-mc and writes the
result only if all three agree on every byte.  `snp-asm.sh --battery` does the same for `test/snp/asm-host.lisp`, 354
instructions with the awkward operands.  Loading the MVM system costs SBCL two minutes, so an SBCL core with it is
kept, by a hash of the sources (`$SNP_STAGE0_CACHE`).

### The machine that plays the host

An SNP guest shows nothing of itself: no debugger, no look at its memory.  `test/snp/machine.py` runs the same ROM and blob, not
one byte changed, from the reset vector on under plain KVM, and plays everything outside them: SEV_STATUS, the GHCB, page
states, PVALIDATE, fw_cfg, COM1 and a PSP with keys of its own.  The C-bit is guest-physical bit 40 there, and an address with it
is other memory than the one without, so a page mapped the wrong way reads the wrong bytes.  It replaces the test ROMs of the
old stage 0, which ran another program than the measured one.  It says nothing about the hardware's own part; for that
there are the tests on SEV-SNP.

### The builder is made once

`scripts/make-attested-builder.sh DIR` makes the builder, its blob, the ROM for it and the predicted
measurement.  **A failed build is never signed as `ok`**: the build script runs as `modus --script` runs one (the first error
ends it), a missing output makes the result `failed`, and a translator error ends the build.

**The size of the guest.**  Two semispaces of 1112 MB, in a guest of 2800 MB; q35 has room for no more below its MMCONFIG
window.  The largest live heap seen in a build is 369 MB (macos-arm64).  The guest's `-m` comes from the builder's layout file (`:RAM-END`), so
script and image cannot disagree.

**Which chip signs (two-socket hosts).**  Not the one the guest runs on.  Linux sends every SEV
command to one master PSP.  Measured 2026-12-16 on a two-socket EPYC 7C13: guests pinned to CPU 0,
64 and 96 give the same chip_id and measurement.  So a pinned CHIP_ID says which chip attested, on a machine that may have two, and nothing
about which socket ran the guest.

**Three compilers.**  `scripts/ddc-builder.sh` makes the builder, the entry shim and the ROM with
SBCL, CCL and ABCL and compares them, down to the launch measurement: each compiler's own shim and builder are joined as
the blob, and its own stage 0 is made for that blob.  What the three share, and the comparison cannot speak for, is the source and the small
Python tools that cut out the kernel and join the blob.  The image holds a hash of its whole source text, so a
release's builder is reproduced only from that commit's source, untouched.

## What a verifier checks

`scripts/release-verify.sh` (docs/attested-release.md) checks a release against pins kept here.  To check a *builder*: rebuild it from source
(`scripts/ddc-builder.sh`), which ends in the launch measurement, and compare that with the report's.  The measurement is worked out
twice, by `scripts/snp-stage0-measure.py` (written from the SNP ABI and QEMU's launch code) and by sev-snp-measure; the
starting register state in it is sev-snp-measure's model of KVM's for both.  A QEMU or kernel that turns a VMSA feature on by
default would change it.

## What the host needs

An EPYC with SEV-SNP on in the BIOS (SMEE, SNP memory coverage, IOMMU, a non-zero SEV-ES ASID space), current AMD firmware
(Milan: 1.55 or later) and microcode with AMD's fixes, Linux 6.11 or later with `kvm_amd sev_snp=Y`, QEMU 9.1 or later, and for a verifier sev-snp-measure.  Ours: an EPYC 7C13, PVE's
6.14.11 kernel, QEMU 11.1.3; its microcode, 0x0A0011D5, is without them, and cannot be updated for now (docs/attested-release.md).  Not tried: another CPU generation, another QEMU or kernel, more than one vCPU (the proof is for one).

## Before 20261228: the first stage 0

The builders up to release 20261227's (`builder 30b7f65c...` in `scripts/release-pins.txt`) start from another stage 0,
`scripts/snp-stage0.lisp`: 1,090 lines of forms, tested but not proved.  It is gone from the tree, with its test ROMs and their tests;
**commit 84aa7f30** is the last that has it, and has this document as it was.  Those releases verify as before.  To rebuild one of
those builders, use `scripts/ddc-builder.sh` as that commit has it, with `TREE=` the builder's own commit.
