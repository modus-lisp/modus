# snp-stage0: our own SEV-SNP launch firmware

`scripts/snp-stage0.lisp` is a 64 KB ROM that replaces OVMF in the attested builder's trusted
path.  QEMU loads it with `-bios`; the PSP measures all of it; it runs one blob, and only the
blob whose SHA-256 is written into the ROM.  So the launch measurement in an attestation report
names exactly one ROM and therefore exactly one blob, and nothing in that path is code we did
not write.

```
sh scripts/snp-stage0.sh BLOB stage0.rom        # the ROM for BLOB
sh scripts/snp-stage0.sh --payload payload.bin  # the test blob
sh scripts/snp-stage0.sh --battery battery.bin  # the encoder battery (test/snp/asm-host.lisp)
sh scripts/snp-stage0.sh --test-plain BLOB TEST.rom   # a TEST ROM, for a machine without SEV-SNP
python3 test/snp/gcm-test.py BUILDER_DIR        # the builder's AES-GCM and key scan, in this process
sh test/snp/stage0-boot.sh [DIR]                # boot tests, plain QEMU (TCG + KVM), ~2 min
sh test/snp/stage0-offline.sh [DIR]             # SNP checks without SNP: QEMU's parsers, measurement
sh test/snp/stage0-snp.sh [DIR]                 # on an SNP host: report from the PSP, measurement == prediction
bash test/snp/stage0-cpuid-count.sh [DIR]       # on an SNP host: a CPUID page with COUNT 0, a missing C-bit
```

## What it does

1. **Reset vector → long mode.** 16-bit `start16` at `#xFFFFFF40` loads a GDT and enters 32-bit
   protected mode.  In 32-bit code it reads `SEV_STATUS` (MSR `C001_0131`), which the hypervisor cannot
   intercept.  It must be exactly 7, SEV|SEV-ES|SNP: anything else, or a #GP on the read (which the
   hypervisor can inject), halts.  There is no path without SEV-SNP in this ROM.
2. **The C-bit** comes from the **CPUID page** (entry for leaf `8000_001F`, EBX[5:0]), never from the
   CPUID instruction (a #VC, and the hypervisor's answer).  The *host* supplies that page.  The PSP
   checked the entries in it against the real CPU, but not that there are any, and its contents are not
   measured; so COUNT must be 1..64, the leaf must be there, and the bit must be 32..51.
3. **Page tables**: an identity map of the first 4 GB in 2 MB pages, in the pre-validated work
   area, with the C-bit set on every entry except the one 2 MB shared region.  Then PAE, EFER.LME
   (read-modify-write, so SVME stays set), paging, and a far jump into 64-bit code.
   Then **the C-bit is checked**: 8 random bytes (RDRAND), stored just before paging went on, must read
   back through the new tables.  If the bit were wrong this would read the host's memory or ciphertext.
   Nothing else is read or written first; a mismatch asks for termination, code 0A.
4. **GHCB**, all with the GHCB MSR protocol (`C001_0130` + VMGEXIT): SEV_INFO
   (GHCB version 2 must be in the hypervisor's range), page-state change of the 512 pages of the
   shared region to SHARED, GHCB GPA registration, and from then on port output through the GHCB
   page (IOIO exit `#x7B`).  No #VC handler: nothing before this point causes a #VC, and after it
   every I/O goes through the GHCB explicitly; an unexpected #VC is an exception and halts.
5. **The blob**: fw_cfg DMA (the access struct and a 1 MB bounce buffer in the shared region)
   reads the file directory, finds `opt/modus/blob`, checks 0 < size ≤ 96 MB.  Under SNP each
   4 KB page of the destination is first made PRIVATE (page-state change) and then PVALIDATEd
   (`CF=1`, "no change", is treated as failure).  The blob is read 1 MB at a time into the
   bounce buffer and copied to private memory at `#x1000000`.
6. **The hash** is computed over the **private copy**, after the last byte from the host has
   been copied in, so a host that changes the bounce buffer afterwards changes nothing.
   Mismatch → halt.  Match → fill the hand-off struct, `RDI` = its address, jump to `#x1000000`.
7. **Halt**: a line on COM1 (`snp-stage0: HALT: ... -- code NN`), then under SNP the GHCB
   TERMINATE request (reason set `#xA`, the code), then `cli; hlt` forever.

| code | meaning |
|---|---|
| 01 | fw_cfg directory too large |
| 02 | no `opt/modus/blob` (or empty) |
| 03 | blob larger than 96 MB |
| 04 | hash mismatch |
| 05 | fw_cfg DMA failed |
| 06 | GHCB protocol (version, registration) |
| 07 | page-state change refused |
| 08 | PVALIDATE failed |
| 09 | a port request was refused (no line: it could not be printed) |
| 0A | the C-bit check failed (no line) |
| exception | CPU exception in 64-bit code (vector printed), on the current stack; nothing is zeroed |

A halt in 32-bit code (SEV_STATUS, the CPUID page, any exception) is silent: `cli; hlt`, for good.

What the host supplies, and when: the fw_cfg directory and the blob's bytes (only through the
bounce buffer, only before the hash check) and GHCB responses.  None of it decides what runs.

## Memory map (guest physical)

| GPA | size | what | SNP state |
|---|---|---|---|
| `#xFFFF0000` | 64 KB | the ROM | measured (LAUNCH_UPDATE NORMAL) |
| `#x800000` | 64 KB | work: page tables (+0), hand-off (+`#x6000`), variables (+`#x7000`), stack (top +`#x10000`) | pre-validated, measured zeros (SNP_SEC_MEM) |
| `#x810000` | 4 KB | CPUID page | the host's; its entries PSP-checked, its contents not measured |
| `#x811000` | 4 KB | secrets page (VMPCKs for attestation requests) | PSP-filled (SECRETS) |
| `#x600000` | 2 MB | shared: GHCB (+0), fw_cfg DMA struct (+`#x1000`), bounce (+`#x100000`, 1 MB) | made shared at run time, C=0 |
| `#x1000000` | ≤ 96 MB | the blob | made private + PVALIDATEd at run time |

Everything else is untouched; under SNP it is neither validated nor shared.  The guest needs at
least 128 MB of RAM below 4 GB (`-m 512` in the tests).

## The hand-off (RDI, 64-bit, at `#x806000`)

| off | size | field |
|---|---|---|
| 0 | 4 | magic `"stg0"` (`#x30677473`) |
| 4 | 4 | version, 1 |
| 8 | 8 | SEV_STATUS as read: 7 (0 from the plain test ROM) |
| 16 | 8 | C-bit mask (0 from the plain test ROM) |
| 24 | 8 | GHCB GPA, registered for this vCPU (0 without SNP) |
| 32 | 8 | shared region base (`#x600000`) |
| 40 | 8 | shared region size (`#x200000`) |
| 48 | 8 | blob base (`#x1000000`) |
| 56 | 8 | blob size |
| 64 | 8 | end of the memory stage 0 validated (blob rounded up to 4 KB; 0 without SNP) |
| 72 | 8 | work area base |
| 80 | 8 | work area size |
| 88 | 8 | CPUID page GPA |
| 96 | 8 | secrets page GPA |
| 104 | 8 | PML4 (CR3) |
| 112 | 32 | the blob's SHA-256 as computed |

State at entry: long mode, CPL 0, interrupts off, the identity map above, stack in the work
area (the blob should set its own), stage 0's IDT (every vector halts with a message).

## Choices

- **OVMF-style metadata, not IGVM.**  QEMU's SNP launch without IGVM finds what to pre-validate
  in the GUIDed table at the end of the ROM (footer GUID `96b582de-…`, at size − 48) and the
  `ASEV` metadata it points to; without it QEMU refuses to start an SNP guest.  sev-snp-measure
  understands exactly this layout, and IGVM support in QEMU is a build option (`--enable-igvm`,
  QEMU ≥ 10.0) that a distribution QEMU may not have.  The table here has two entries: the SEV
  metadata offset and the SEV-ES reset block (QEMU requires a non-zero AP reset address; it is a
  16-bit `cli; hlt` loop, and the guest is meant to run with one vCPU).
- **fw_cfg DMA, not virtio-blk.**  About 60 instructions: an access struct, two port writes, a
  directory scan.  A virtio driver needs queues and PCI.  DMA rather than the byte-wise data
  port because under SNP every port access is a VMGEXIT.
- **Pre-validate only 80 KB** (work + CPUID + secrets, through the metadata), validate the blob
  at run time.  Pre-validating 96 MB through metadata would mean 24 576 more measured pages and
  a launch measurement that depends on the cap; validating at run time costs 2 VMGEXITs and one
  PVALIDATE per page.
- **Hash the private copy.**  The bounce buffer is the host's memory; the comparison is done on
  memory the host cannot change.
- **SHA-256** for the blob, because that is what `kiln`'s attested builds and release manifests
  already name.  The launch measurement itself is SHA-384 (the PSP's).
- **SEV-SNP or nothing.**  The ROM used to detect: one image ran with or without SEV, so that plain QEMU
  could test it.  But whatever says "no SEV" to the guest can be made to by the host, so the release ROM
  does not ask.  Tests on a plain machine use a test ROM, built by a flag from the same forms with the
  SNP steps left out (`--test-plain`) or simulated (`--test-simulated-snp`), and tagged at `#xFF20`.

## Source and the assembler check

The ROM is Lisp forms (`scripts/snp-stage0.lisp`, ~830 lines of program + ~200 of test-only
simulation), and they are assembled by the assemblers already in the tree -- no assembler of
its own:

- **64-bit code** goes through MODUS.ASM, the x86-64 encoder the boot stubs and
  translate-x64 use (`mvm/x64-asm.lisp`), plus `mvm/x64-asm-host.lisp`: the instructions boot
  code needs and the JIT never emits -- general memory operands (base + index*scale + disp,
  absolute, RIP-relative), MOV/ALU/TEST with memory and sized immediates, shifts and rotates,
  INC/DEC/NOT/NEG, MOVZX, BSWAP, MOV to a segment register, LIDT/LGDT, OUT, RDMSR/WRMSR,
  IRETQ, the REP string ops, VMGEXIT and PVALIDATE.  That file is loaded by
  `lib/load-mvm.lisp` on the SBCL host only and baked into no image.
- **32-bit code** (protected mode up to the page tables) goes through translate-i386.lisp's
  `I386-EMIT-*`, the encoder the i386 images use, with a host-only section at the end of that
  file (after `INSTALL-I386-TRANSLATOR`, the part the i386 native tier does not bake) for
  MOV to a segment or control register and back, LIDT, a far JMP, an ALU op on memory with an
  immediate, DEC, RDMSR/WRMSR, REP STOSD and IRET.
- **16-bit code** -- the eleven instructions from the reset vector to protected mode, and the
  AP park loop -- is literal bytes in the program, one form per instruction with its AT&T text
  (`(lit16 "mov %cr0,%eax" #x0F #x20 #xC0)`), as pcboot writes its boot sector.

`scripts/snp-stage0-forms.lisp` is the glue: labels and EQUs, data directives, passes until no
label moves, and a table from each instruction form to its encoder call and its GNU-as
spelling.  It prints the program as GNU-as source (`OUT.s`, labels symbolic, `.code16` /
`.code32` / `.code64`) and a listing (`OUT.lst`).  `scripts/snp-stage0.sh` assembles `OUT.s`
with **GNU as** and **llvm-mc**, rejects any relocation, and writes the ROM only if all three
byte strings are identical.  The label addresses in `OUT.s` are symbolic, so the other
assemblers lay the program out themselves: agreeing on 65 536 bytes means they agree on every
encoding *and* every offset, the 16-bit literal bytes included.  Every branch is rel32 (what
MODUS.ASM and translate-i386 emit), so the source writes `{disp32} jmp` to make the others do
the same.  llvm-mc 14 has no `vmgexit` mnemonic and GNU as refuses llvm's `rep vmmcall`, so
the source has `.if LLVM` around that one and the script defines `LLVM` for each.

`scripts/snp-stage0.sh --battery OUT` runs the same three-way check over
`test/snp/asm-host.lisp`: every encoder added for this, over the ModR/M edge cases (RSP/R12 and
RBP/R13 bases, extended registers, SIL needing a REX, absolute and RIP-relative operands,
8/16/32/64-bit sizes) -- 336 instructions (SSE / AES-NI, CRn and CPUID among them), 1679 bytes, identical in all three.

Loading the MVM system costs SBCL about two minutes, so `snp-stage0.sh` saves an SBCL core
with it loaded on first use, keyed by a hash of `lib/`, `mvm/` and `boot/`
(`$SNP_STAGE0_CACHE`, default `${TMPDIR:-/tmp}/modus-snp-stage0-UID`, ~70 MB); a build is then a
second or two.

Sizes: ROM 65 536 bytes, of which code + tables are `#x0000..#x117C` (~4.5 KB) plus 64 bytes of
16-bit code, the 52-byte metadata, the hash and the 62-byte table at the end; 674 instructions
(16/32/64-bit together).  Test payload: 12 240 bytes (8 KB of it zeroed buffers), about 400 instructions.

## Tests (all pass)

`test/snp/stage0-boot.sh` — plain QEMU 7.2, q35 and pc:

| case | result |
|---|---|
| honest blob, TCG / KVM / `-machine pc` | runs, payload prints the hand-off, exits 33 |
| the payload's AES-256-GCM known answer (TCG `-cpu max`, KVM `-cpu host`; skipped without AES-NI) | ok; a control blob with one expected byte changed reports FAIL |
| one byte flipped | `HALT: hash mismatch -- code 04` |
| no blob / wrong name / empty file | `HALT: no opt/modus/blob -- code 02` |
| 96 MB + 1 | `HALT: blob larger than 96 MB -- code 03` |
| exactly 96 MB (96 bounce chunks) | runs; same ROM with a short blob or the last byte changed halts 04 |
| #GP on the SEV_STATUS read, the plain test ROM (KVM) | handled, runs |
| the release ROM on a plain machine, TCG (SEV_STATUS 0) and KVM (#GP) | stops, silent; the plain test ROM runs on both |
| other fw_cfg files with neighbouring names | runs |
| **simulated SNP** (test build): SEV_STATUS 7, a CPUID page entry with C-bit 51, the hypervisor side of the GHCB MSR protocol and IOIO, and PVALIDATE, simulated inside the ROM | runs; 512 pages made shared; 1 PSC-private + 1 PVALIDATE per blob page (`#x6000` for 96 MB); every serial byte through a GHCB page whose valid bitmap and version are checked; halts end in TERMINATE with the code |

A test-only build changes the ROM (it is not the measured one); the production ROM is built
without either test key, and `stage0-offline.sh` checks two builds are byte-identical.

`test/snp/stage0-offline.sh`:

- reproducible; ROMs for two blobs differ only in the 32 hash bytes;
- **QEMU's own parsers** — `pc_system_parse_ovmf_flash`, `pc_system_ovmf_table_find`,
  `pc_system_parse_sev_metadata`, `sev_es_find_reset_vector`, extracted verbatim from a QEMU
  11.1.3 tree and compiled against stubs (`test/snp/stage0-qemu-parse.c`) — find the reset
  address `#xFFFFFF5A` and the three descriptors; with one footer byte zeroed they reject it;
- the launch measurement from `scripts/snp-stage0-measure.py` (written from the SNP ABI's
  PAGE_INFO chain and QEMU's launch code, not from sev-snp-measure) equals
  `sev-snp-measure --mode snp --vcpu-type EPYC-Milan --ovmf ROM` for 1 and 2 vCPUs, and a ROM
  for another blob measures differently.  The VMSA pages are sev-snp-measure's model of KVM's
  initial state (`--dump-vmsa`); that input is shared, not independently derived.

## What a verifier checks

1. The attestation report's signature chains to AMD (VCEK → ASK → ARK) — as `docs/snp-guest.md`.
2. Rebuild the blob from source, rebuild the ROM for it (`snp-stage0.sh`), and compute
   `sev-snp-measure --mode snp --vcpus 1 --vcpu-type EPYC-Milan --ovmf stage0.rom`; it must
   equal the report's MEASUREMENT.  That one number now covers the firmware and the blob.
3. Policy (debug off, …) and REPORT_DATA as the blob defines them.

## Verified on real SNP hardware (2026-12-16)

`sh test/snp/stage0-snp.sh [DIR]` -- EPYC 7C13 (Milan), PVE kernel 6.14.11 (`kvm_amd
sev_snp=Y`), QEMU 11.1.3, `-cpu EPYC-Milan -smp 1 -m 512 -bios stage0.rom`.  Record:
`test/snp/records/2026-12-16-stage0-epyc7c13-*` (ROM, payload, report, serial log, VCEK).

- **The launch measurement is the predicted one.**  The PSP's MEASUREMENT for the production
  ROM is `ced04005468f8440…2a61a2910`, equal to `snp-stage0-measure.py` and to
  `sev-snp-measure --mode snp --vcpus 1 --vcpu-type EPYC-Milan --ovmf ROM`.  Control: a ROM for
  another blob is predicted `d76c464f…` and measured `d76c464f…`.  So sev-snp-measure's model of
  KVM's initial VMSA holds for this host: SEV_FEATURES = SNPActive only (`--guest-features`
  default `0x1`).  `kvm_amd debug_swap=Y` does not enter it: with KVM_SEV_INIT2 the VMSA
  features are what QEMU asks for, and QEMU 11.1 asks for none.  A QEMU or kernel that turns
  on DebugSwap (or any other VMSA feature) by default would change the measurement; the
  prediction would then need `--guest-features`.
- **Everything inside `SEV_STATUS = 7`**: SEV_STATUS reads 7; the C-bit from the CPUID page
  (51, mask `0008000000000000`); the C-bit page tables; GHCB SEV_INFO, GPA registration, the
  page-state changes of the shared region and of each blob page, PVALIDATE; fw_cfg DMA through
  the shared bounce buffer; IOIO through the GHCB; the hash check on the private copy;
  TERMINATE at the end.  The guest runs, prints, and stops.
- **An attestation report from inside the guest.**  The test payload expands VMPCK0 (secrets
  page + `#x20`, the page's GPA from the hand-off) with AES-NI, builds MSG_REPORT_REQ with
  seqno = `msg_seqno_0` + 1 (`crypto/snp-guest.lisp`'s format), encrypts it with AES-256-GCM
  into a shared page, issues SNP_GUEST_REQUEST (GHCB exit `#x80000011`; exit_info_2 came back 0),
  copies the response into private memory, checks its seqno, type and size, recomputes and
  compares the tag, and prints the 1184-byte report.  REPORT_DATA is the payload's fixed
  `"modus snp-stage0 payload: attestation report request"`, zero-padded.
- **The signature**: `verify-report.py` with the VCEK from AMD KDS (`kds-fetch.py`):
  VCEK <- ASK <- ARK-Milan, signature valid, measurement and report_data match.  Control: one
  changed measurement byte -> INVALID.  Report version 3, policy `0x30000` (debug off), VMPL 0.

The cipher code is checked before any of that: the payload runs an AES-256-GCM known-answer
test (a vector from Python's `cryptography`, partial last block, both directions) on every
machine with AES-NI -- `stage0-boot.sh`'s TCG `-cpu max` and KVM `-cpu host` cases, with a
control ROM whose expected ciphertext is one byte off and must report FAIL -- and again under
SNP before the request; it also refuses the message with a bit of the ciphertext, the AAD or the tag
changed.  The cipher is the one the builder's shim uses, `scripts/snp-gcm-forms.lisp` (GHASH on
PCLMULQDQ; until 508e3f82 a bit-serial multiply).  The SSE/AES-NI encoders are MODUS.ASM's
(`mvm/x64-asm-host.lisp`: MOVDQU, MOVDQA, PXOR, PSHUFD, PSLLDQ, AESENC, AESENCLAST,
AESKEYGENASSIST, PCLMULQDQ, MOV to/from CRn, CPUID), covered by the three-assembler battery.

## Still not verified

- More than one vCPU on real hardware (the ROM parks APs; the measurement for 2 vCPUs is
  predicted offline only).
- Other hosts: a Genoa/Turin CPU (`--vcpu-type`), other QEMU/kernel versions, a provider's VMM.
- The stage-0 builder on another host.

## What the Proxmox host needs (EPYC 7C13, Milan)

Done as of 2026-12-16: kernel `6.14.11-9-bpo12-pve`, `kvm_amd sev_snp=Y`, a QEMU 11.1.3 built
for it (`/mnt/data-fast/claude/qemu-snp`).  What it took (it had SEV and SEV-ES but no
`sev_snp`, `sev_es=N`, kernel `6.8.12-8-pve` before):

- **BIOS**: SMEE (memory encryption) on; SEV-SNP support on; SNP memory coverage (RMP table)
  enabled; IOMMU on; a non-zero SEV-ES ASID space (the "SEV-ES ASID space limit" / minimum SEV
  non-ES ASID setting must leave ASIDs for SEV-ES/SNP).  Current AMD SEV firmware (Milan:
  ≥ 1.55) — `dmesg | grep SEV` shows the version.
- **Kernel**: SNP host support is upstream from 6.11; the PVE opt-in 6.14 kernel has it (PVE 9
  ships 6.14).  Expect `kvm_amd sev_snp=Y`, `/dev/sev`, and `SEV-SNP API` in dmesg.
- **QEMU**: ≥ 9.1 (`-object sev-snp-guest`).  PVE 8's 9.x builds and PVE 9's 10.x qualify.
  Launch by hand, or through PVE's `args:` line:
  `-machine q35,confidential-guest-support=sev0 -object sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1 -cpu EPYC-Milan -smp 1 -m 512 -bios stage0.rom -fw_cfg name=opt/modus/blob,file=BLOB -nodefaults -serial stdio`.
- **Tools**: sev-snp-measure for the verifier; snpguest (or our verifier) to read the report.

## The builder under stage 0

`scripts/make-attested-builder.sh DIR` makes the builder, its blob, the ROM for it and the predicted
measurement; `scripts/stage0-attested-build.sh WORKDIR` runs one target's round in an SNP guest and
checks it (docs/attested-release.md, "The LTS builder under stage 0", has the whole chain).  The
blob is

| offset | what |
|---|---|
| 0 | the entry shim (`scripts/snp-stage0-builder.lisp`, ~24 KB, padded to 64 KB) |
| `#x10000` | the kernel: the bytes `builder.efi`'s UEFI stub would copy to `#x100000`, taken out of the PE file (`snp-stage0-blob.py kernel` finds the stub's copy loop and reads its source offset and length) |

so stage 0's hash of the blob, and so the launch measurement, covers stage 0, the shim and the
builder.  The PE file is only a container: UEFI cannot start this kernel, which uses what the shim
leaves, at the addresses the builder's build recorded (`OUT.layout` beside the image):

- every RAM page below the results region (`#xA8000000`) made private, PVALIDATEd and zeroed,
  except stage 0's work area, CPUID and secrets pages and the blob itself (already validated);
- page tables at `#x10000` with the C-bit on everything but two shared regions: 2 MB at `#xC000000`
  (fw_cfg's bounce buffer, the PSP's request and response pages, the GHCB) and the results region,
  112 MB at `#xA8000000`, the end of RAM.  Both go shared by GHCB page-state change; stage 0's shared
  region goes back to private;
- the **resident block**, one page at `#x19000`: the routine all 256 IDT gates lead to, which stops
  the guest for good, and the explicit GHCB port I/O (docs/attested-release.md, "Exceptions").  The
  kernel installs no IDT and no handler of its own;
- a GDT with a TSS (the stop routine's own stack, IST1), the builder's GHCB registered, SSE on;
- the **crypto block**, one page at `#x21000`, and its three private pages: AES-256-GCM under VMPCK0 and
  the key scan (docs/attested-release.md, "Key material");
- the status words, copies of the secrets page and of the CPUID page, and a memory map (two free
  ranges) in the UEFI stub's shape;
- then the kernel moved to `#x100000`, the stub's registers, a jump.

No device is programmed.  The first round (2026-12-16, tree `ccae15ef`, `modus-linux-x64`
`59509299...` = SBCL's bytes) still emulated port I/O in a #VC handler and served its results over
HTTP; both are gone.

**One defect the round found, in the builder, not here.**  Building the x64 CLI, the builder's
copy of the 40 MB of native code (`extract-native-bytes`, mvm/cross.lisp) ran out of heap: the
translator's resolved fixup list, millions of entries, was still live.  The error was swallowed
and the image came out with no code ("native 0"), failing later on an index error.  The list is
dropped before the copy now, and the copy says why when it returns nothing.  It failed the same
under OVMF; a hosted builder (16 GB) never saw it.

**The size of the guest (2026-12-16).**  The layout was drawn for a 1 GB rented server: two
324 MB semispaces.  In the first whole release round five of eight targets failed in it.
linux-arm64 and macos-arm64 ran out of heap; the three `MODUS_BUILDER=1` targets hit a 2-hour
timeout.  The same builder-linux-x64 blob under plain KVM, its GC words read through the QEMU
monitor: from the start of translation 6 collections a second, each copying 308 MB, and no
progress.  What survives a collection, at most, in the 2.5 GB layout (two 1112 MB semispaces):

| target | collections | most survivors |
|---|---|---|
| linux-x64 | 18 | 252 MB |
| builder-linux-x64 | 20 | 263 MB (308 MB in the old layout, which collected at a worse moment) |
| builder-windows-x64 | 21 | 282 MB |
| kiln-windows-x64 | 22 | 283 MB |
| linux-arm64 | 22 | 359 MB |
| macos-arm64 | 22 | 369 MB |

Those are floors: a collection seldom falls on the peak.  The guest's `-m` comes from the
builder's layout file (`:RAM-END`), so script and image cannot disagree.

**A failed build is never signed as `ok`.**  The old builder signed `result ok` over
linux-arm64's missing output: LOAD reported the error and went on.  The build script now runs
as `modus --script` runs one (the first error ends it), a missing output makes the result
`failed`, and a translator error ends the build.  `test/snp/builder-plain-test.py BUILDER_DIR DIR`
checks it on a plain machine, with the refusals and the results region.

**Which chip signs (two-socket hosts).**  Not the one the guest runs on.  Linux sends every SEV
command to one master PSP.  Measured 2026-12-16 on a two-socket EPYC 7C13: guests pinned to CPU 0,
64 and 96 give the same chip_id and measurement; each launch adds 45 interrupts to the PSP at
0000:25:00.1 (node 0) and none to 0000:a2:00.1 (node 1), and `/dev/sev`'s GET_ID2 returns that one
id.  So a pinned CHIP_ID says which chip attested, on a machine that may have two, and nothing
about which socket ran the guest.

**Three compilers.**  `scripts/ddc-builder.sh` makes the builder, the entry shim and the ROM with
SBCL, CCL and ABCL and compares them, and (since 2026-12-24) goes on to what a report shows: each
compiler's own shim and builder are joined as the blob, its stage 0 is built for that blob, and the
ROM must measure to the `builder` line of `scripts/release-pins.txt`.  Before, it took the blob's hash
as given.  What the three share, and the comparison cannot speak for, is the source and the small
Python tools that cut out the kernel and join the blob.  The image holds a hash of its whole source text, so a
release's builder is reproduced only from that commit's image source, untouched; the build host's
own files (build scripts, `lib/*-host-compat.lisp`) may be newer.

This is the only route now.  The OVMF/UKI route (`attested-build-local.sh`, VPSBG) was removed
after a0e9422f (docs/attested-release.md, "The OVMF route, retired").
