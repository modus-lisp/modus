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
      2.7 GB, from stage 0), the fetch / check / build / hash loop, the Merkle root in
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
hash); asks the PSP the second and last time, over SHA-512(manifest); then erases the secrets page's
copy, the only place a VMPCK is kept, and scans its RAM (private, but for the 2 MB region shared with the host at #x0C000000, which it also reads) -- [4 KB, 640 KB) and [1 MB, the end of
the archive's slot), less the page the scan's own patterns are in, which is zeroed after -- for both
halves of VMPCK0..3 and for each one's GHASH subkey, in both byte orders.  The first 4 KB (the GDT and
TSS) and the results region (written later) are not scanned.  A scan before the erase is its positive
control.  Only if nothing is left do its results go out: the manifest, the report, its
status, the log and the outputs, copied to a region it shares with the host, a done marker last;
then it halts for good.  The host reads them out of the guest's memory (`scripts/ab-results.py`,
QEMU's `pmemsave`; the layout is at the head of lib/bare-build-host.lisp) and checks every hash.
There is no NIC driver, no TCP and no HTTP server in the image.  A refusal or any error halts for
good.  There is no REPL and nothing reads the serial port: through 20261222 the builders dropped
into the CL REPL on COM1 after the round, and the host, which owns COM1, could ask for a report with
any REPORT_DATA under the builder's measurement.  `test/snp/builder-hole-test.py` types that attack
at COM1 for the guest's whole life.

**The release zip is a target too** (`zip`, 2026-12-27): with `SRC=FILE`, the other repositories,
`release-round.sh` puts the source of every repository but the website in the archive and one more guest makes
`modus-NAME.zip` (`mvm/build-release-zip.lisp`).  That guest builds the three CLIs the zip holds
itself, one after another, and zips them with the source, in about 23 minutes.  Three limits of the
builder shape it:

- *the archive's 128 MB slot*: the source is over 200 MB as files, so it goes in compressed, one 56 MB
  `build/src.tar.lzma` made by cram from `git archive`s; the archive is 85 MB.  `make-release-archive.py`
  stops at 100,000,000 bytes, which comes first: GitHub, which serves the releases, takes no file
  over 104,857,600;
- *the 64 MB for native code*: the tree's compiler takes about 30 MB of it and nothing is given back,
  so three builds cannot each load it.  It is loaded once, and between builds everything the last one
  changed is put back.  That this makes the same programs is checked, not assumed: the round
  compares them with the CLIs of the other targets, and so does `release-verify.sh`.  37 MB are used;
- *the 112 MB results region*, against a zip of 94 MB.

NAME is inside the archive (the recipe) and the zip (its one folder, its README), so a zip of another
name is another `H` and another round.  Without `RELEASE=NAME` it is the first 8 digits of modus's commit,
and the release can then be called anything.

**The builder has its own natrium.**  It bakes natrium's SHA-2 source, so its bytes depend on
natrium's commit as well as modus's: `d0b1b4c8` for the builder of 9bf290ff.  A later release's archive
names a later natrium; to rebuild the *builder* (`scripts/ddc-builder.sh`) use the builder's.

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

### Who says so: the release key (2026-12-24)

`release-pins.txt` counts only with `release-pins.sig`, and a release can carry `release.sig`: Nostr events
(kind 30078, BIP340) by one key.  Its public half is in `scripts/nostr_sig.py`; it is also the key modus's peas
are published under:

    npub1xthgtlmzyzdr47q0uc3vwje2epnj79kxfnclfjmrfsdmey2jcqmqyv9t4t

So whoever takes over the place the repository is kept cannot, for a checker who knows that key, add a
builder, un-revoke one, or sign a release.  They could change the scripts and the key in them, so compare the
key once with a copy from elsewhere, or pass `SIGNER=npub1...`.  They could also put back an older signed list:
its date is printed.  The secret is a file on the build machine; whoever has that machine can sign.

`scripts/release-nostr.lisp` signs, and publishes a release to Blossom servers, each file under its SHA-256.
`scripts/release-fetch.py` gets a release from any server and accepts only what was signed for.
`test/snp/release-sign-test.sh` holds both to that.

### Exceptions: what the hypervisor can inject, and what comes of it (2026-12-24)

Our guests run with SEV_FEATURES = SNPActive only, and the KVM we run (6.14) offers neither
Restricted nor Alternate Injection.  So the hypervisor can deliver any exception or interrupt, #VC
with any exit code included, at any instruction (WeSee, IEEE S&P 2024; Heckler, USENIX Security
2024).  Through 20261223b the builder's #VC handler emulated whatever exit code it was given and
resumed past the interrupted instruction, and the other fault vectors recovered into the innermost
HANDLER-CASE.  A host that can also single-step the guest could plausibly have used that to pass the
HOST_DATA check or to read a VMPCK out of a register, and so to get a report the builder did not
mean to make.  Found in review; not demonstrated against us.  Those builders keep the gap, and are
revoked in `scripts/release-pins.txt` since 20261224.

**The rule now: nothing is handled.**  From the entry shim's LIDT on, all 256 vectors
lead to one routine (`STOP`, scripts/snp-stage0-builder.lisp's resident block) on a stack of its
own.  It zeroes our copy of the secrets page and the crypto block's work pages, the registers (general
and XMM), and RAM from 1 MB up to a mark; it says which vector and how far up it zeroed
on COM1, asks the hypervisor to terminate the guest, and executes HLT with interrupts off for good.
It looks at neither the exit code nor the interrupted instruction: neither can be trusted, and
nothing needs them.  An exception inside STOP goes straight to the terminate request.

What differs before that point:

- the mark is 0 until the shim's last step, because before it RAM is not all the guest's to touch; so
  an exception in the shim zeroes the pages named and the registers, and no other RAM;
- between the shim's LGDT and its LIDT there is no usable gate (stage 0's name a code selector the new
  GDT does not have): an exception there is a triple fault, and the CPU shuts down;
- an exception anywhere in the shim leaves the PSP's own secrets page at `#x811000` as it was: the guest
  is dead and the page encrypted, but it is not zeroed;
- up to the LGDT it is stage 0's IDT: its 32 gates print a line, ask for termination and halt, on
  whatever stack is current, and **zero nothing**.  The keys are then where the PSP put them, in the
  secrets page, which stage 0 never reads.  Any vector past the table's end is a #GP and does the same;
- in stage 0's 32-bit code every exception halts, silently.

**So the builder must cause no #VC**, and does not:

| what | how |
|---|---|
| serial, fw_cfg | an explicit GHCB IOIO request (`IO-INFO`); no IN or OUT is executed |
| PCI config, NIC, PIC, PIT, PS/2 | gone |
| CPUID | a look in the launch's CPUID page (`%CPUID-WORD`); never the instruction.  The host supplies the page; the PSP checked the entries in it, not that a given leaf is there |
| RDTSC | KVM does not intercept it; a host that does ends the guest.  The rate is a nominal 2.0 GHz |
| MSRs | the GHCB MSR; stage 0 also reads SEV_STATUS and reads and writes EFER.  None is intercepted for an SNP guest (SEV_STATUS and the GHCB MSR cannot be; EFER by KVM's choice, and a host that did would end the guest) |
| HLT | an automatic exit, not a #VC |

No instruction is emulated, so there is no list of known addresses to get wrong.

**The build has no fault recovery either.**  Other bare images turn a #UD, #GP or #PF into a
HANDLER-CASE exit.  We expected the build to need that and measured that it does not: the whole
linux-x64 round ran under SNP, where the first exception of any kind would have ended it, and see
"What was tested" for the other targets.  It matters: an injected #PF in a build with recovery on
runs an error branch, and the report would be over whatever came of that.  A build that does take a
CPU fault now ends its guest; Lisp's own errors (a type check, heap exhaustion) are signalled, not
faulted, and are handled as before.

**Stage 0 had a hole of the same family.**  It read SEV_STATUS and took a #GP on that read as "no SEV"
(a CPU without the MSR faults).  Under SNP a host could inject that #GP: stage 0 would then build page
tables without the C-bit.  Instruction fetches and page-table walks stay private for an SNP guest
whatever the tables say, so it could not have replaced the code; what it could read and write from
there on is the data, the stack and the descriptor tables, the blob being checked and the hash it is
compared with among them.  Argued, not demonstrated, and in every builder up to 20261223b's.

The first fix (508e3f82) believed "no SEV" only where the CPUID page was empty, and was wrong: that page
is the *host's*.  The PSP checks the entries it is given, not that there are any, and the contents are
not in the measurement.  We launched a guest with COUNT = 0 on our own machine and the firmware took it
(`test/snp/stage0-cpuid-count.sh`).  Now:

- **the release ROM has no way to run without SEV-SNP.**  SEV_STATUS must read exactly 7; any other
  value, or a #GP, halts before a page table is built.  A plain machine needs a *test* ROM: other code,
  another measurement, a tag in its bytes that `make-attested-builder.sh`, `stage0-attested-build.sh`
  and `release-round.sh` refuse;
- COUNT must be 1 to 64 and leaf 8000_001F must be among the entries, or it halts;
- **the C-bit is tested before it is trusted**, as Linux's `sev_verify_cbit` does: 8 random bytes
  (RDRAND) stored while paging is off, when every access is private, must read back the same through the
  new page tables.  It is the first thing done with paging on, in registers only; a mismatch asks for
  termination (code 0A).

**Key material.**  No VMPCK is ever a Lisp object.  The two requests are sealed and opened in a fixed
private page by the entry shim's crypto block (`scripts/snp-gcm-forms.lisp`): AES-256 on AES-NI, GHASH
on PCLMULQDQ, with no table index and no branch that depends on the key, the GHASH subkey H or the text.  (The scan for leftover keys does stop
comparing at the first difference.)
The key schedule, H and the XMM and scratch registers are zeroed before it returns, and then the stack
below the call (`LISP-WIPE`).  Until 508e3f82 this was crypto/aes.lisp and gcm.lisp, whose S-box
look-ups and GHASH branches a host could watch.

**The HOST_DATA check** does not rest on one comparison: the archive is hashed and compared twice,
each time as the OR of all byte differences; the address the archive is mounted from is off by any
difference; and it is hashed and compared a third time before the report over the manifest.

What a hostile host can still do:

- **Stop, stall or starve the guest**, at any point, by any injected vector among other ways.  It
  gets no report, or no results.
- **Hand over nothing or garbage**: fw_cfg, the clock, GHCB answers.  A wrong archive is refused, a
  wrong target is recorded, a failed PSP request gives no report.
- **Change the results after the guest wrote them.**  They are in its memory.  The report over the
  manifest, and the manifest's hashes, are what a verifier checks.
- **Watch the ciphertext.**  An SNP guest's memory is encrypted with no freshness: the same 16 bytes at
  the same address give the same ciphertext, which the host can read, and by single-stepping it can
  read it after every store (CipherLeaks, USENIX Security 2021, which used the registers' save area; AMD
  has since randomized that one, not ordinary memory).
  **This is open.**  The key schedule and H are stored to memory while a request is sealed, and nothing
  here masks them.  What the cipher no longer leaks is which addresses it touches and which way it
  branches.  The page-level and cache behaviour of everything else is visible, and is not secret.
- **Whatever the hardware lets it do**: a bug in the PSP's firmware or the CPU, a physical attack.

What was tested (2026-12-24, EPYC 7C13, QEMU 11.1.3, KVM 6.14), and what was argued:

The builder is commit b7c8793d's, measurement `5f94f324adc98bc4...9fbcebaa`, unless said otherwise.

- *Under SNP, the builder*: linux-x64 of modus 8ca1cbc9 from the published archive,
  `3ce8ab4e80bdc238...f8fde7`, SBCL's bytes, both verifiers passing.  The guest ran to its end, so nothing
  in it caused a #VC or any other exception.  The scan found both halves of VMPCK0 and both forms of its H
  before the erase, and none after.  A changed archive, a wrong or a zero HOST_DATA, an unknown, missing or
  over-long target, a missing or oversize archive: each refused, keys gone, no results.  Two build
  scripts of our own take an exception for real inside a HANDLER-CASE, a #PF and a CPUID (#VC, exit code
  #x72): each guest said so, its terminate request ended QEMU, and no handler ran
  (`test/snp/builder-snp-fault-test.py`).  The forging forms typed at COM1: no report but the manifest's.
- *Under SNP, stage 0* (`test/snp/stage0-cpuid-count.sh`): with COUNT = 0 the PSP launched the guest and
  the release ROM halted without a character; with COUNT as it was, the same way of launching ran.
  COUNT = 65: the PSP itself refused.  A test ROM whose page tables lack the C-bit on stage 0's work
  area: the C-bit check asked for termination, code 0A.  One with no C-bit at all does not reach the
  check: its far jump finds no descriptor and the CPU shuts down.
- *The cipher* (`test/snp/gcm-test.py`), the blob's own bytes run in a process: 20,000 random messages
  sealed as Python's `cryptography` seals them, opened, and refused with one bit changed; crypto/gcm.lisp
  agrees on the 400 it was given; the work area zero after every call; the scan finds what is planted and
  not near misses.  With one shift count in the GHASH changed, the test fails.
- *On a plain KVM machine*, the same blob under the plain test ROM (`test/snp/builder-stop-test.py`): at
  four points of its life, INT N for all 256 vectors (two points) or 39 of them (the other two), #VC
  frames written as the hardware writes them for 12 exit codes, each old emulated one also with the
  return address at the instruction that would have caused it, real #DE #BP #UD #GP #PF, and an NMI.
  682 cases: each stopped, with the secrets page, the crypto pages and (past the shim) sampled RAM zero,
  in HLT with interrupts off, and an NMI after that changed nothing.  Gates pointed at an IRETQ were seen
  to resume, so the test can fail.  The register and stack wipe, with a control.
- *On a plain KVM machine*: the archive's other seven targets, each the published bytes, no CPU exception
  in any.  This was the builder of 508e3f82; the build side of the kernel has not changed since.
- *On a plain machine*: the release ROM is silent where SEV_STATUS reads 0 and where it faults.
- *Argued, not tested*: that a vector the hypervisor injects under SNP ends as the guest's own does (no
  attack was mounted; the gates and the code are the same); an injected #GP at stage 0's SEV_STATUS read,
  under SNP (every gate in that code halts); a host that supplies its own descriptor tables to a guest
  without a C-bit; that the cipher's time does not depend on the key (from its code: no such index or
  branch; not measured); that an instruction we never executed under SNP and that causes a #VC only stops
  the guest; that a host cannot learn a key from what a fault leaves in encrypted memory.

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

