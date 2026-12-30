# An attested release

One archive of sources per release, one small builder, compiled by three different compilers, that serves many
releases, and confidential guests that build each of the release's programs from the archive and attest what they built.
On sound hardware, anyone who trusts their own audit of the sources and their own three-compiler check of the builder could then trust
every program without building any of them.  Ours is not sound (next); anyone can
rebuild any one program and compare.

## What a report is worth today

**The reports hold against anyone but the administrator of the machine that made them.**  That machine, an EPYC 7C13, runs
microcode 0x0A0011D5, for which there are published attacks on SEV-SNP: whoever has administrator's rights on it can load microcode of
their own (AMD-SB-3019, and later bulletins), and then read the guest's keys or make it do anything.  It cannot be fixed for now:
AMD's fixed microcode needs 0x0A0011D9 or later already running, and the board has no newer BIOS.  We know of no forged report.

So:

- the evidence that needs no trust in us or in AMD is that every program is **byte for byte SBCL's build** of the published source;
- the minimum TCB in `scripts/release-pins.txt` is this machine's own.  It refuses older firmware.  It does not refuse this firmware;
- `scripts/release-verify.sh` prints the pins' `caveat` lines with its PASS, and they are signed like the rest;
- what follows about a hostile host, here and in docs/snp-stage0.md, is about what the *software* withstands: a host that uses the interfaces a host
  has, with the CPU and its firmware doing what AMD's manual says.  It is written for sound firmware, and is worth having when ours is.

## The chain

1. **The source.**  One tar archive per release, `release.tar`, named by its SHA-256, `H` (`scripts/make-release-archive.py`:
   from git objects at recorded commits, so anyone with the repositories makes the same one).  It carries every checkout the
   builds read, for the zip also the source of every other repository, and the recipe: `build/recipe.sexp`, which names each target's script,
   environment and output.  Auditing it is the human part; everything below is mechanical.

2. **The builder, made once and not per release.**  A bare-metal x86-64 image, its entry shim and stage 0
   (`scripts/make-attested-builder.sh`; docs/snp-stage0.md).  It knows nothing about any one release.
   SBCL, CCL and ABCL make the same bytes of all of it (`scripts/ddc-builder.sh`).  That shows it is its source and
   nothing a compiler put in, unless all three carry the same backdoor;
   it does not show any source is benign, which is the audit's job.

   It can build later releases because it runs a release's build scripts as one more Common Lisp, like SBCL or CCL: the
   scripts load the release's own compiler from the archive.  When a release
   needs a newer builder, a new one is made, checked and pinned.

3. **The guest, told the archive by HOST_DATA.**  One AMD SEV-SNP guest per target, on our own machine.  The launch measurement
   covers the builder, and is the same for every release.  `H` goes in `HOST_DATA`, 32 bytes the host sets at launch,
   which the guest cannot change and every attestation report carries.  The archive and the target's name reach the guest through
   QEMU's fw_cfg; there is no network in it.

4. **The build.**  The guest asks the PSP for a report of its own to learn `H`, copies the archive into private memory, stops unless
   its SHA-256 is `H`, and only then reads it; and builds the one target of the recipe that it was asked for.

5. **The attestation.**  The guest writes a manifest, a short text: `H`, the target, its script and environment, and the size and SHA-256 of
   the program it built.  A second report has the manifest's SHA-512 as its `REPORT_DATA`.  So one report says: `MEASUREMENT`, this
   builder; `HOST_DATA`, this archive; `REPORT_DATA`, this manifest and so this program; signed by the chip's key, which AMD's
   certificates vouch for.  A release has one manifest and one report per target.

6. **The cross-check.**  Every program is reproducible: the same archive and recipe give the same
   bytes on any host, and `scripts/release-round.sh` compares each guest's with SBCL's.  So the attestation is not the only
   evidence: a verifier who does not trust AMD rebuilds a program and compares.

What is left to trust: AMD's CPU, PSP and firmware, and with ours whoever administers the machine, for anyone who relies on the reports; at least
one of the three compilers; and the audit of the release's sources.

A release's targets today: the hosted CLIs for Linux x86-64 and AArch64, Windows and macOS, the web build, the builder CLIs for
Linux and Windows, Kiln for Windows, and the release zip.

## Not yet

- The bare-metal images, the other hosted CLIs (i386, 68k, arm32, PowerPC, RISC-V) and the boot media are not targets.  For that the builder
  must carry every translator, each image must be shown to be the same bytes from it as from SBCL, and what
  still needs tools from outside must do without: 68k boot blocks (binutils), PC boot media (GRUB, xorriso, mtools), Pi cards (mtools).
- One chip, ours, attests, and its firmware has known weaknesses ("What a report is worth today").
- A proof of the builder kernel; the entry shim is proved (`proof/shim/README.md`).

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
hash); asks the PSP the second and last time, over SHA-512(manifest); then erases the PSP's
keys and scans its private RAM for copies ("Key material", below).
Only if the scan finds none do its results go out: the manifest, the report, its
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
natrium's commit as well as modus's: `d0b1b4c8` for the builder of 9bf290ff, `79d44b6c` for the one of 6f517310.  A later release's archive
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
`test/snp/release-verify-test.sh` holds it to that with altered releases.
What a PASS does not mean is said there too: `caveat TEXT` lines, for every release, or `caveat MEASUREMENT TEXT`, for the releases of one builder.  A new release adds its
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

### Exceptions: what the hypervisor can inject, and what comes of it

Our guests run with SEV_FEATURES = SNPActive only, and the KVM we run (6.14) offers neither
Restricted nor Alternate Injection.  So the hypervisor can deliver any exception or interrupt, #VC
with any exit code included, at any instruction (WeSee, IEEE S&P 2024; Heckler, USENIX Security
2024).  Through 20261223b the builder's #VC handler emulated whatever exit code it was given and
resumed past the interrupted instruction, and the other fault vectors recovered into the innermost
HANDLER-CASE.  A host that can also single-step the guest could plausibly have used that to pass the
HOST_DATA check or to read a VMPCK out of a register, and so to get a report the builder did not
mean to make.  Found in review; not demonstrated against us.  Those builders keep the gap, and are
revoked in `scripts/release-pins.txt` since 20261224.

**The rule now: nothing is handled.**

- *In stage 0 and in the first part of the entry shim* the interrupt table is empty.  An event finds no gate and the CPU
  shuts down.  A host can run it again after that; then it goes on where it was, with nothing changed.
- *From the shim's LIDT to the end of the guest* all 256 vectors lead to one routine, `STOP`
  (scripts/snp-stage0-builder.lisp's resident block), on a stack of its own.  It zeroes our copy of the secrets
  page (the only one there is by then) and the message page, the general and XMM registers, and, once the shim is done, RAM
  from 1 MB up; it says on COM1 which vector and where, asks the hypervisor to terminate the guest, and executes HLT with
  interrupts off for good.  It looks at neither the exit code nor the interrupted instruction: neither can be trusted, and
  nothing needs them.  An event inside STOP starts it again for the keys and the registers only, some sixty instructions, and then the
  terminate request.  From the ninth on, straight to that: a host that sends events without end ends the guest, or, if it never lets
  two instructions pass, has a guest that does nothing.  Either way nothing leaves; what such a host can prevent is the wiping.

**So the builder must cause no #VC**, and does not:

| what | how |
|---|---|
| serial, fw_cfg | an explicit GHCB IOIO request (`IO-INFO`); there is no IN or OUT in the blocks |
| PCI config, NIC, PIC, PIT, PS/2 | gone |
| CPUID | a look in the launch's CPUID page (`%CPUID-WORD`); never the instruction.  The host supplies the page; the PSP checked the entries in it, not that a given leaf is there |
| RDTSC | KVM does not intercept it; a host that does ends the guest.  The rate is a nominal 2.0 GHz |
| MSRs | the GHCB MSR; stage 0 also reads SEV_STATUS and reads and writes EFER.  None is intercepted for an SNP guest (SEV_STATUS and the GHCB MSR cannot be; EFER by KVM's choice, and a host that did would end the guest) |
| HLT | an automatic exit, not a #VC |

No instruction is emulated, so there is no list of known addresses to get wrong.

**The build has no fault recovery either.**  Other bare images turn a #UD, #GP or #PF into a
HANDLER-CASE exit.  Here a build that takes a CPU fault ends its guest: an injected #PF in a build with recovery on
would run an error branch, and the report would be over whatever came of that.  No target takes one.
Lisp's own errors (a type check, heap exhaustion) are signalled, not faulted, and are handled as before.

### Key material

The PSP's four VMPCKs come in the secrets page.  Whoever has VMPCK0 can have the PSP sign a report over anything, under this
builder's measurement.  What is done about them:

- **One copy.**  The entry shim copies the secrets page to low RAM and zeroes the original before it does anything
  else with private data, and before its interrupt table is in force.
- **No VMPCK is ever a Lisp object.**  The two requests are sealed and opened in a fixed private page by the
  shim's crypto block (`scripts/snp-gcm-forms.lisp`).
- **Nothing made from a key is stored.**  The cipher, AES-256-GCM on AES-NI and PCLMULQDQ, keeps in XMM registers,
  and nowhere else, the round keys (made as each block needs them, two at a time, never kept), the GHASH subkey H, the keystream
  and the running hash.  The registers are zeroed before it returns, and then the stack below the call (`LISP-WIPE`).
- **No small piece of a key stands in a register.**  The CPU writes the registers to its save area at every exit, and the host reads that
  encrypted, at fixed places: single-stepping, it can tell when a register has a value it had before.  Of 128 secret bits that tells
  nothing; of one byte, or one bit, everything.  So key material is only ever compared 128 bits at a time, and the one bit "all equal"
  is all that reaches a flag or a general register.  In the key schedule no register depends on less than 64 bits of the key.  In
  the hash, one register depends on 51 bits of H or more, for the first block of a message, which is fixed.
  **Commit 9ff6fdd5's builder did not have this**: its scan put into a general register which bytes of a key equalled each 16 bytes of
  public memory, and gave the keys away byte by byte to a host that single-steps.  It was found in review.  That builder was never released.
- **Constant time**: no address, branch or count depends on the key, H or the text, but for the one bit "the tag is right".
- **The end of the keys.**  Before any result leaves, each VMPCK is counted in the guest's private RAM (each half of it, and
  its H in the three forms it could have), zeroed, and counted again.  The count before must find it, or the one after
  proves nothing.  If one is found after, no result leaves, and the guest ends in STOP, which zeroes RAM.  The scan sees whole, unchanged
  copies at multiples of 4 bytes.  It does not see one at another address, a part of a key, or a key in some other
  form.  It is a check that the design holds, not a barrier to a build script that means to keep a key: that one has the guest's
  full privileges, and is in the archive that `H` names.

**The HOST_DATA check** does not rest on one comparison: the archive is hashed and compared twice,
each time as the OR of all byte differences; the address the archive is mounted from is off by any
difference; and it is hashed and compared a third time before the report over the manifest.

### What a hostile host can still do

This is with sound firmware.  With ours, one with administrator's rights can do anything ("What a report is worth today").

- **Stop, stall or starve the guest**, at any point.  It gets no report, or no results.
- **Hand over nothing or garbage**: fw_cfg, the clock, GHCB answers.  A wrong archive is refused, a
  wrong target is recorded, a failed PSP request gives no report.
- **Change the results after the guest wrote them.**  They are in its memory.  The report over the
  manifest, and the manifest's hashes, are what a verifier checks.
- **Write stale cache lines over a page the guest has just validated** (CVE-2024-36331, on CPUs that do not have
  COHERENCY_SFW_NO, ours among them).  The shim does what AMD and Linux say to: it reads the first and last byte of each page after PVALIDATE,
  before it writes there.  So does stage 0, for the blob's pages (docs/snp-stage0.md).  That this is enough is their word; no test here shows it.
- **Watch the ciphertext.**  An SNP guest's memory is encrypted with no freshness: the same 16 bytes at
  the same address give the same ciphertext, which the host can read, and by single-stepping it can
  read it after every store (CipherLeaks, USENIX Security 2021).  **This is narrower than it was, and still open:**
  - *the secrets page* is in memory, twice in its life: where the PSP put it, and our copy.  Its ciphertext tells the host when it
    is written and when it is zeroed.  To learn a key from it the host would have to guess 16 random bytes;
  - *the messages to and from the PSP* are in memory in the clear (to the guest) while they are put together and read.  They are
    public: REPORT_DATA, and the report;
  - *the registers* go to the CPU's save area at every exit, XMM registers included, and a host that single-steps reads
    that area's ciphertext too: see "No small piece" above.  What is left there that we know of: a host that sends a false second answer from
    the PSP can learn a bit or so of H from a product's low half, at the price of the round, since the answer is refused; and the keys are
    new at every launch.  AMD has a defence for the save area (register protection, SEV_FEATURES bit
    14).  It is **not on** in our guests: stage 0 requires SEV_STATUS to be exactly 7, and QEMU 11.1 does not ask for it;
  - *everything else*: the archive, the build, the outputs.  None of it is secret.  The host can see which pages the guest touches,
    and when; that depends on no key.
- **Whatever the hardware lets it do**: a bug in the PSP's firmware or the CPU, a physical attack.  Ours has such bugs,
  and they are known.

### What is proved, what is tested, what is argued

**Proved** (`proof/stage0/README.md`, with its assumptions): of stage 0's ROM bytes, that whatever the host does the first
instruction outside the ROM is the first of the blob with the hash in the ROM, in private memory, with the CPU, the memory map and the validated pages in a stated condition; and that the ROM never reads the secrets page.  It assumes sound firmware and microcode, which our machine does not have.
And (`proof/keyproof/README.md`), of the crypto block in release 20261228's builder: whatever the PSP keys are, its path, general
registers, flags, addresses and stores are the same, but for eight named zero tests and the message's ciphertext and tag; LISP-GCM and
LISP-ERASE wipe the XMM registers and touch nothing outside their scratch; and when the erase is accepted, no form of a key is left
where the scan looks.  Not proved: that LISP-GCM is AES-256-GCM (it is tested; the PSP refuses anything else), what the XMM registers
hold while it runs, timing and caches.
And (`proof/shim/README.md`), of the entry shim between the two in the same builder: from stage 0's hand-off, whatever the host
answers, shows or injects, the CPU is in the shim, stopped, or at the kernel's first instruction with the tables, interrupt gates,
validated pages and every private byte as stated; any event after its LIDT goes to STOP, which wipes the keys and stops; the keys
change nothing but the secrets page and its copy; the host decides only whether it stops; and the kernel gets what the crypto
block's proof assumes.
Not proved: the kernel.

**Tested**, 2026-12-28, builder 6f517310 (EPYC 7C13, QEMU 11.1.3, KVM 6.14), measurement `08f5fa7c06981703...22aeacee`; the injections, refusals and
forging forms with the stage 0 of before its two reads, `3354b8890ffc6deb...7b5c2ec0`, and the same blob:

- *Whole rounds under SNP*: linux-x64 of release 20261227: SBCL's bytes, both
  verifiers passing.  (Its zip, the largest target, with the builder of 40f53763, which differs in the entry shim and one check.)
- *Injection into the running builder, under SNP* (`test/snp/builder-inject-test.py`): an NMI, a #UD, a #PF, and interrupts with vectors 29
  (#VC's) and 48, each in a guest of its own, at nine points: in the shim, during both PSP
  requests, before and at the HOST_DATA check, in
  the build, while the keys are erased, while the results go out, and in the last HLT.  Each guest stopped with that vector, at the
  place it was meant to be, was terminated, and gave no report or result it had not given before.  In the shim's first part the CPU shut down, and
  a guest run on after that made a good round.  A second event two milliseconds after the first, during STOP: ended, without a word.  The control:
  with gates that print a character and return, the same injections print it
  and the round goes on.  Two things the CPU here does not let a host inject into an SNP guest, and fails the entry, with the guest where it was:
  #VC as an *exception*, and software interrupts (event type 4), whatever the vector.
- *Refusals under SNP*: a changed archive, a wrong or a zero HOST_DATA, an unknown, missing or over-long target, a missing or
  oversize archive: each refused, keys gone, no results.  Two build scripts of our own that take an exception for real
  (`builder-snp-fault-test.py`).  Forging forms typed at COM1 for the guest's whole life (`builder-hole-test.py`): no report but the manifest's.
- *The same ROM and blob on a machine that plays the host* (`test/snp/builder-machine-test.py`; docs/snp-stage0.md):
  - every page validated once and the right ones shared; RAM zero at the kernel's start though the host filled it with rubbish;
  - *the crypto block under 64 sets of keys*, stepped from its first instruction to its last: at every step the same RIP, flags and
    general registers, and the same writes but for the message's ciphertext and tag; and no XMM register that differs with so few values that two of
    the 64 agree, or by one 32-bit word only.  The end of the keys runs there over part of the secrets page and 1 KB of memory made of
    near misses, of both halves and the three forms of H of all four keys; that the blob's own table of ranges and steps covers what it
    must is checked beside it;
  - *the same, with one bit of a key or of H flipped*, for each bit in turn: no bit of a general register, of the flags or of RIP changes, but where a whole half of a
    key is in the memory scanned, and that depends on all 128 bits; and every XMM register depends on none or on 64 at least.  One exception:
    in the hash's first block XMM2 depends on 51 bits of H (a request) or 62 (an answer).  It is harmless because that block is fixed, so the
    value never varies, and a host that would recognise it by its ciphertext must have seen that register hold each of 2^51 known values in the same guest;
  - controls, each caught: the scan of 9ff6fdd5; one byte of a key alone in a register; the secrets page scanned at every 4 bytes;
  - *in a round*: after each instruction of the four calls of the cipher, and of two stretches of 4,000 of the end of the keys, no round key, form of H or
    keystream block in the message page, the secrets page, 8 KB of stack or half a general register; all of RAM searched after each call;
  - events at seven points, all 256 vectors during the build, each the end with keys, registers and RAM found zero; a second event at each of STOP's
    first 160 instructions; bad answers from the PSP; a build that hides half a key in RAM: found, no results, RAM zeroed.
- *The cipher* (`test/snp/gcm-test.py`), the blob's own bytes run in a process: 20,000 random messages against Python's `cryptography`,
  400 against crypto/gcm.lisp; one bit changed is refused; the count finds what is planted and not near misses.
- *Stage 0 under SNP* (`stage0/test/snp.sh`): 56 checks.
- *Three compilers* make the same builder, shim, ROM and measurement (`scripts/ddc-builder.sh`).

**Argued, not tested**: that an event at any other instruction ends as at those we tried (the gates are the same); that the
cipher's time does not depend on the key (from its code; not measured); that an instruction we never executed under SNP and
that causes a #VC only stops the guest; that a host learns no key from ciphertext, as above
(the tests find a register with fewer than some 2^16 values, or one word, or that depends on fewer than 64 bits; they do not show that nothing
in between is of use to a host, nor that 2^51 is enough).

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
- **Stage 0 replaces it**: 64 KB of our own firmware that hashes one blob in private memory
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

