# An attested release of everything

The goal: one audited source tarball per release, one small diverse-double-compiled builder
that serves many releases, and a confidential VM that builds every modus artifact from the
tarball and attests what it built.
Anyone who trusts their own audit of the tarball and their own DDC of the builder can then trust
every artifact, without building any of them; anyone who distrusts the attestation can still
rebuild any one artifact and compare.

## The chain

1. **The source.**  One tarball of the whole modus-lisp org, `modus-lisp-SRC.tar`, named by its
   SHA-256, `H`.  Auditing it is the human part; everything below is mechanical.  The tarball
   carries everything a build reads: every repository's sources and the pinned binary blobs
   (the Raspberry Pi firmware), and the one build recipe (below).

2. **The builder, diverse-double-compiled -- once, not per release.**  An x86-64 builder CLI
   (`MODUS_BUILDER=1`), a long-term-support builder: it knows nothing about any one release.
   A verifier DDCs it by building it with SBCL, CCL and ABCL and getting the same bytes from all
   three, on hardware of their choosing -- one image, about 20 minutes per host.  That shows the
   builder is its source's compiler and nothing else, which defeats a "trusting trust" compiler;
   it does not show any source is benign, which is the audit's job.

   It can build later releases because every build already gives the same bytes on every host:
   to release N+1's build scripts, the LTS builder is one more Common Lisp, like SBCL or CCL, so
   its outputs are the ones any other host would make.  The condition is the portability rule
   the build keeps anyway -- release N+1's scripts run on the LTS builder's Lisp.  When a release
   needs a newer builder, that is when a new LTS is cut and DDC'd.

3. **The confidential VM, told the tarball by HOST_DATA.**  The LTS builder boots as an AMD
   SEV-SNP guest.  The launch measurement covers the builder -- the same for every release.
   The tarball's hash `H` goes in `HOST_DATA`: the 32 bytes the host sets at `SNP_LAUNCH_START`,
   which the guest cannot change and every attestation report carries -- exactly a SHA-256.
   The guest learns `H` by asking for its own report at start-up.  So the report proves which
   builder ran (`MEASUREMENT`, computed in advance from the DDC'd image) and which tarball it
   was given (`HOST_DATA`).  (A measured kernel command line would also do; `HOST_DATA` needs
   nothing from the boot path and cannot be confused with other arguments.)

4. **The build.**  Inside the guest the builder fetches the tarball over any network -- integrity
   comes from `H`, confidentiality is not needed -- checks its hash, stops on a mismatch, and
   runs the build recipe: every hosted CLI (each OS and architecture), every bare-metal image,
   the web build, the boot media and the release zip, with nothing from outside the tarball.

5. **The attestation.**  The guest hashes every output and puts the root of a Merkle tree of
   (name, SHA-256) pairs in the report's 64-byte `REPORT_DATA`.  One report covers the whole set:
   `MEASUREMENT` the LTS builder, `HOST_DATA` the tarball, `REPORT_DATA` the outputs; it
   verifies against AMD's chain (ARK -> ASK -> VCEK).  The outputs, the tree and the report go
   to the release location (the dist repository today).

6. **The cross-check.**  Every output is reproducible: the same tarball and recipe give the same
   bytes on any host.  So the attestation is a convenience, not the only evidence -- a verifier
   who does not trust AMD rebuilds any output and compares it with the attested hash.

What is left to trust: AMD's PSP and firmware, for anyone who relies on the report; at least
one of the diverse compilers the verifier used for the LTS builder's DDC; and the audit of the
release's tarball.  A verifier repeats the DDC per LTS, and the audit per release.

## The build recipe

One file in the tarball names every output and how it is built: script, settings, output name.
The measurement covers the builder, `HOST_DATA` the tarball, and the tarball the recipe, so the
report implies the exact procedure.  The settings every output shares: `MODUS_SOURCE_COMMIT` per
repository as the tarball records it, `MODUS_BUILD_ID` derived from `H`, `MODUS_FASL=0`, and no
vessel or network outside the tarball.

## What exists, and what does not yet

Exists:
- reproducible builds on every host tried: the x86-64 Linux CLI and `modus.exe` are the same
  bytes built by SBCL, by the Linux builder and by the Windows builder; the builder builds
  itself (docs/building.md, release `bin/20261123` in the dist repository);
- DDC of the CLI: SBCL, CCL and ABCL agree;
- DDC of the bare-metal builder itself, and of stage 0 and the builder's entry shim
  (`scripts/ddc-builder.sh`): the builder of release round c398bd4f is the same 44,584,448 bytes
  (SHA-256 `a31365c4d245b675978e0d1fd3c0222df4775d83f625d716f238aba5703edf43`) from SBCL 2.2.9,
  CCL 1.12.2 and ABCL 1.9.2;
- the release zip (`scripts/make-release-zip.lisp`), the same bytes on SBCL and on modus;
- a trimmed source set (`scripts/make-source-tar.lisp`) with a deterministic tar writer;
- modus as an attested Nitro enclave (docs/nitro-enclaves.md).
- the builder as a measured SEV-SNP guest under our own launch firmware, no OVMF or UEFI in the
  path: stage 0 hashes one blob of entry shim + builder + inputs, and one report covers them;
  the x86-64 CLI it builds is SBCL's bytes (docs/snp-stage0.md, "The builder under stage 0";
  `scripts/stage0-attested-build.sh`).  This is the only SEV-SNP route (below).

To do:
- [ ] a builder release mode: read `H` from its own report's `HOST_DATA`, fetch the tarball,
      check it, refuse on mismatch, run the recipe
- [ ] the first LTS builder (one builder for several releases; its DDC is `scripts/ddc-builder.sh`)
- [ ] the org tarball as a deterministic artifact (sorted, fixed metadata, every repository at
      a recorded commit), written by modus
- [ ] the builder carries every translator: i386, 68k, arm32, PowerPC, RV64 beside x86-64,
      AArch64 and RV32, each target's output proved identical to SBCL's
- [ ] reproducibility proved for every target: Darwin AArch64 (in progress), the other hosted
      CLIs, every bare-metal image
- [ ] no external tools in any output's build:
  - [ ] macOS: a Mach-O writer and ad-hoc signer in Lisp, and the C wrapper's job (vessel's host/macos/)
        done in modus-emitted code
  - [ ] 68k boot blocks and loader assembled by modus (today binutils)
  - [ ] PC boot: a BIOS boot sector and loader of our own (today GRUB, xorriso, mtools)
  - [ ] Pi card and other disk images through fs-fat / fs-apple (today mtools)
  - [ ] the web build
- [ ] the recipe file, and one entry point that runs it
- [ ] the SNP guest: the builder booting under SEV-SNP with the memory a build needs (done:
      2.5 GB, from stage 0), the fetch / check / build / hash loop, the Merkle root in
      `REPORT_DATA`
- [ ] a verifier: report chain, `MEASUREMENT` against the DDC'd LTS image, `HOST_DATA`
      against the audited tarball, `REPORT_DATA` against the published outputs

## The LTS builder under stage 0 (2026-12)

`scripts/make-attested-builder.sh DIR` makes the builder ONCE: `builder.efi`, the stage-0 blob
(entry shim + builder kernel, nothing release-specific), the 64 KB ROM that runs exactly that blob,
and the launch measurement, predicted twice (sev-snp-measure, `snp-stage0-measure.py`).  A release
is one deterministic archive, `scripts/make-release-archive.py` (every checkout the eight targets
read, from git objects at recorded commits, and `build/recipe.sexp` naming each target's script,
environment and output); its SHA-256 `H` is the guest's `HOST_DATA` (QEMU `sev-snp-guest,host-data=`),
the archive itself goes in over fw_cfg (`opt/modus/inputs`), and so does the target's name
(`opt/modus/target`).  One guest per target: `scripts/stage0-attested-build.sh`,
`scripts/release-round.sh`.

What the guest does (lib/bare-build-host.lisp): asks the PSP once for a report to read `HOST_DATA`
(REPORT_DATA a fixed text); refuses if it is zero; copies the archive into private memory and
refuses unless its SHA-256 is `HOST_DATA`, before reading anything in it; refuses a target the
recipe does not have (or one over 64 printable characters, or an archive over the 128 MB slot);
builds; writes the manifest (it names `H`, the target, the script, the environment, each output's
hash); asks the PSP the second and last time, over SHA-512(manifest); then erases every copy of
VMPCK0..3 (the secrets page, the vector each request is built with, AES-GCM's key schedule) and
scans all of RAM for them, the scan before the erase being its own positive control (it must find
the secrets page).  Only if none is left does a NIC come up, and the server answers GET of its
results and nothing else.  A refusal or any error halts for good.  There is no REPL and nothing
reads the serial port: through 20261222 the builders dropped into the CL REPL on COM1 after the
round, and the host, which owns COM1, could ask for a report with any REPORT_DATA under the
builder's measurement.  `test/snp/builder-hole-test.py` types that attack at COM1 for the guest's
whole life and probes the server.

The verifier: `test/snp/verify-builder-report.lisp` (cl-sev-snp: chain, signature, validity,
chip_id/TCB against the VCEK, debug off, VMPL 0; plus MEASUREMENT == the builder's, HOST_DATA ==
`H`, REPORT_DATA == SHA-512(manifest), chip_id, reported TCB >= a minimum) and, independently,
`test/snp/verify-report.py --host-data H --min-tcb T`.

**A release is checked from a modus checkout: `scripts/release-verify.sh DIR NAME`** (2026-12-24).
What it trusts -- the builder's measurement, `H`, the chip, the minimum TCB, and the revoked
measurements -- is `scripts/release-pins.txt`, here.  The script releases used to ship read all of
them from the release's own directory, so a release altered to name a withdrawn builder passed.
`verify-report.py` now also requires the VCEK to be that chip's at that TCB (AMD's certificate
extensions), no migration agent, and a measurement that is not revoked.
`test/snp/release-verify-test.sh` holds it to that with altered releases.  A new release adds its
`release` line (and a new builder its `builder` line) before it is published.

**Known gap: injected #VC exceptions (found in review 2026-12-24; not demonstrated against us).**
Our guests run with SEV_FEATURES = SNPActive only, so the hypervisor may inject any exception,
#VC included, at any instruction (the WeSee attack, IEEE S&P 2024).  `ASSEMBLE-VC-HANDLER`
(boot/snp-x64.lisp) acts on the exit code it is given without checking that the interrupted
instruction could have caused it.  A host that can also single-step the guest could plausibly
disturb the HOST_DATA check or learn a VMPCK while it is in use, and so obtain a report the builder
did not mean to make.  It applies to every builder up to and including 20261223b's.  The processor's
own answer, Restricted or Alternate Injection, is not offered by the KVM we run (6.14 offers only
DebugSwap), so the handler has to do it.  Until then a report is good against anyone but a host
prepared to mount that attack; reproducing the bytes with SBCL does not depend on it.

**What compiles is the release's compiler (2026-12-23).**  Until fefe5ace, on a modus host
`mvm-load` did not load `mvm/` or `boot/` (lib/load-mvm.lisp), so the running image's compiler
compiled the archive's source and an LTS builder reproduced SBCL only for releases whose compiler
was its own: the SNP builder at 2ac795c2 built modus 257d1314's linux-x64 as 80b9a83c... where SBCL
(and the published 20261222) give d6245a82....  Now a builder runs a build script the way SBCL
does, as a generic CL host that loads the tree's compiler from source
(`%BUILDER-WITH-TREE-COMPILER`, mvm/builder.lisp; the hosted builder's `--script` and the bare
builder's `%AB-RUN-BUILD` both go through it):

- **A package overlay** (mvm/cl-packages.lisp, `%OVERLAY-START`): while it is on, a package the
  tree makes is registered under an internal name (`%TREE%MODUS-INT`) and shown under its own, and
  FIND-PACKAGE answers the tree's packages first, then the image's except its own `MODUS*` ones.
  So the tree's MODUS-INT, MODUS.ASM, MODUS.MVM.X64 ... are new packages and new functions; the
  image's evaluator, JIT and runtime keep running on theirs.  Function and global keys are made from
  the INTERNAL names, so nothing collides; the image's internal lookups of a `PKG::NAME` key use
  `%FIND-PACKAGE-INTERNAL`, which ignores the overlay.  A tree symbol never takes one of the image's
  own macros (`%OVERLAY-SYM-P`: EMIT-BYTES is a function in the tree, a bootstrap macro here).
- **No `:MODUS`, `:GENERA` or `:MODUS-*` on `*FEATURES*`**, so lib/load-mvm.lisp takes its `#-modus`
  path, as under CCL: it loads mvm/, boot/ and the translators and calls the tree's own BUILD-IMAGE.
- **`*JIT-HOT-ONLY*` NIL** for the build: every form the tree loads is native from its first call.
- On the bare builder `(sb-ext:run-program "/bin/chmod" ...)` after the output is written is a no-op.

`MODUS_BUILDER_COMPILER=own` keeps the old route (the image's compiler; right only when the trees'
compilers match).  Measured, hosted builder from fefe5ace (`MODUS_SOURCE_COMMIT`, `MODUS_BUILD_ID`,
`MODUS_FASL=0`), each output equal to SBCL's build of the same commit: 257d1314 linux-x64 d6245a82
(177 s; SBCL 227 s; the old own-compiler route 322-352 s), windows-x64 2ea4b717 (179 s), linux-arm64
686e0ece (206 s); c398bd4f linux-x64 e0805c29 (181 s); fefe5ace's own linux-x64 4ecffab6 (201 s).
With hot-only JIT the same build took 1188 s.  The SNP builder from fefe5ace (measurement
24d481bb...) built 257d1314's linux-x64 in a stage-0 guest as d6245a82 in 573 s, both report
verifiers passing and the VMPCKs erased.

## The OVMF route, retired (last commit that has it: a0e9422f)

Until a0e9422f there was a second way to run the builder as an SEV-SNP guest: the provider's
**OVMF** measured-direct-boot firmware (VPSBG's `OVMF_SEV_MEASUREDBOOT_4M.fd`, or a local copy
under QEMU).  The builder was a UKI (`scripts/make-uki.py`) with the input archive as its
`.inputs` PE section, QEMU's `-kernel`; OVMF hashed the UKI against the SEV hashes table in the
launch digest, and the UEFI stub itself made the image an SNP guest (`MODUS_UEFI_SNP`,
`boot/boot-uefi-snp.lisp`: detect, C-bit page tables, page-state change, GHCB, the EFI CC-blob
secrets page; a `:test` mode ran the #VC handler on a plain machine).  It ran for real on
VPSBG's EPYC VPS (attested SSH 2026-10-10, attested builds 2026-12-02; the reports stay in
`test/snp/records/`).  It is gone because:

- **The firmware has a bypass.**  OVMF's `QemuKernelFetchNamedBlobs` fetches every fw_cfg file
  `etc/boot/*`, `QemuKernelVerifyBlob` checks only `kernel`, `initrd` and `cmdline`, and
  `QemuLoadKernelImage` tries `LoadImage` of a blob named `shim` FIRST.  A host that adds
  `-fw_cfg name=etc/boot/shim,file=X` runs X under the launch measurement of our UKI; X has the
  VMPCKs and gets a report with any `REPORT_DATA`, indistinguishable from ours.  Measured under
  QEMU with VPSBG's firmware and a 1 KB EFI program (`UNMEASURED SHIM RAN`).  Our image never
  runs, so nothing in it can detect this.
- **It meant trusting the provider's firmware**: a large C program we did not write, whose
  build we could not reproduce, in the measured path, and a launch measurement that named it.
- **Stage 0 replaces it**: 64 KB of our own firmware, written as Lisp forms and assembled by the
  tree's encoders (cross-checked by GNU as and llvm-mc), that hashes one blob in private memory
  and runs only the blob whose SHA-256 is in the ROM.  The measurement names the ROM and so the
  blob, and nothing in the path is code we did not write (docs/snp-stage0.md).  It runs on our
  local SNP host (EPYC 7C13) under our QEMU.

Deleted with it: the UEFI image's SNP mode (`MODUS_UEFI_SNP`; the builder's kernel keeps its
SNP mode, `boot/snp-x64.lisp`, which the stage-0 shim needs), the stub's `.inputs` reader,
`make-uki.py`, `vpsbg-attested-build.sh` / `-spin-round.sh` / `-ssh-round.sh`,
`attested-build-local.sh` (the OVMF local round), the first-stage UEFI loader (`snp-stage1.s`,
docs/snp-stage1.md), `test/snp/sev-hashes-boot.sh` / `sev-hashes-table.py` / `stage1-boot.sh` /
`tiny-efi.py`, the rental kit (`snp-kit.sh`, `snp-host-bringup.sh`), the SNP attested-SSH
client and `test/run-uefi-snp-test.sh`, `modus-sh --compile-uefi`'s SNP-mode argument, and
docs/vpsbg-snp-status.md.  docs/snp-guest.md is that route's history and is kept as such.

