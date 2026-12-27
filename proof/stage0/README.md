# Stage 0: what is claimed

Stage 0 (`stage0/`) is the firmware the attested builder starts from: a 64 KB ROM that runs one file, the one whose SHA-256
is in the ROM. This page is about the claim to be proved of it. **The claim is written and type-checks. It is not
proved yet**: `Stage0/Statement.lean` ends in a `sorry`, and that is phase 2.

## The claim

> Take a CPU launched with this ROM as an SEV-SNP guest. Whatever the host answers, whatever it writes in the pages it shares with
> the guest, and whatever events it injects at whatever moments: as long as the CPU has only run the ROM's instructions, it is in
> the ROM, or stopped. The first instruction it comes to that is not the ROM's is the first one of a file whose SHA-256 is the one in
> the ROM, in memory that only the guest can read and write.

At that moment the hand-off is also right: the struct RDI points at, the memory map, and an empty interrupt table.

It holds for any hash, so one proof serves every builder. It says what can happen, not that the builder does start: a
host can always stop a guest. It says nothing about the file after its first instruction, or about side channels.

To review it, read `lean/Stage0/Statement.lean` (105 lines), then `lean/Stage0/Cpu.lean` (the CPU; 310 lines). One rule there does
much of the work: **where the model has no rule for what the CPU would do next, anything may happen.** So the claim cannot
be true because the model got stuck. The proof has to show that the ROM never does anything the model does not cover:
an access to a page not validated, a second PVALIDATE of a page, a store to its own code or page tables.

## What it assumes

About the launch (the attestation report is how anyone else knows of it):

1. The CPU starts with the registers the launch measures, and the ROM's pages hold the ROM. Validated at that point are those pages
   and the 72 KB the ROM's table asks for, and nothing else.
2. The PSP refuses to launch a CPUID page with a false C-bit in it. *Tried here: it refused C-bit 47 and 50, the leaf under another
   number, and a false second entry. It does launch a page that says it has no entries, and the ROM halts on that.*

About the CPU:

3. It does what AMD's manual says of the instructions used, and SEV_STATUS is its own answer, not the host's.
4. A page the page tables mark with the C-bit is private: it holds what the guest last stored. So is all memory before paging is on. An access
   to a private page that is not validated is a fault, also if the host takes a page away later.
5. PVALIDATE says truthfully whether it validated a page.
6. During an exchange with the host, the guest's registers and private memory stay as they are.
7. An exception or an injected event that finds no gate in the interrupt table changes nothing: the CPU shuts down. *Tried here with eight
   vectors, as exceptions, NMI and interrupts. A shutdown is not the end, though: a host can run the CPU again. Then it went on exactly
   where it was, so the model allows that.*

And in general: Lean's proof checker, and that `Snpfw/Spec/Sha256.lean` is SHA-256. "The file" means a file with that hash.

## Why phase 2 should be smaller than snpfw's proof

snpfw is about 27,000 lines of Lean. This ROM has no exception handlers, no port instructions, no other CPUs, no ACPI and no Linux, and most
of the assembly became compiled code. That drops the parts of snpfw's proof about handlers and events (the 64-bit handlers' machine, the 32-bit
#GP handler) and about Linux.

**Carries over.** The bytes of the program are exactly what snpfw's proved compiler makes of the same source; Lean checks that
(`program_compiled`). So these stay. I built them against this ROM's addresses and encoder:

- the compiler theorem (`Correct.lean`, `Program.lean`, 3,000 lines): unchanged but for the stack's address;
- the encoder's (`EncodeOk.lean`, `Machine.lean`, 800 lines): one number changed, the length of the routines;
- SHA-256 is SHA-256 (`Proofs/Sha256*.lean`), and the pages are validated in order, each once (`Proofs/Validate.lean`): unchanged. The
  second needs a small extension, since the CPU model here lets PVALIDATE fail with any code.

**To be redone**, on snpfw's pattern: the start and the page tables (other addresses, simpler tables); the two-memory
argument for the stack; the few instructions of the primitives (`Prims.lean`: tried, and it does not go through).

**New:** the loop that reads the file, the hand-off, and the joining of it all.

**What I expect to be hard:**

- *The joining.* The compiler's theorem says where a run ends up. The claim is about every moment on the way, and asks at each load and
  store that the page is validated. snpfw needed 900 lines for its version.
- *The page tables stay as they are.* The model checks them at every step, so every store has to be shown to miss them, the stack's
  too.
- *Any hash.* The proof computes with the ROM's bytes, and 32 of them are unknown.

## Checked already, without the proof

- `Stage0/Statement.lean`, `launch_possible`: such a launch exists, so the claim is about something.
- `lean/Simulate.lean` runs the model itself on the ROM's own bytes with an honest host: 3.5 million steps from the reset vector to the state the
  claim describes. With another file it stops. (Its 32-bit part is only decoded there, not run.)
- `stage0/test/snp.sh` runs the ROM on real SEV-SNP hardware against a hostile host.

## Files

`lean/Stage0/`: the ROM's bytes (generated), the CPU, the claim, the compiler check. `lean/Snpfw/`: snpfw's models and compiler at
ebc5b6c (MIT, © its authors); changed are only the stack's address (`X64.lean`), the primitives (`Encode.lean`), and where the first instructions'
machine finds the ROM (`Start.lean`, with the parts for the #GP handler taken out). `stage0/test/lean.sh` checks all of it against `stage0/`.
