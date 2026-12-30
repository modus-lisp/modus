# The entry shim: what is to be proved

The **entry shim** is the attested builder's code between stage 0's jump and the builder kernel's first instruction
(`scripts/snp-stage0-builder.lisp`): the first 0xB000 bytes of the blob stage 0 runs. Two neighbours are proved: stage 0
(`proof/stage0/`), whose theorem ends where the shim begins (`Stage0.AtBlob`), and the crypto block (`proof/keyproof/`), whose theorem
begins where the kernel calls it (`Keyproof.Entry`). This is the claim that joins them.
`lean/Shim/Proved.lean` states it as five theorems: `Reaches`, `Stops`, `KeysStay` and `Hands` are proved, from Lean's three
standard axioms; `HostIndependent` is still `sorry`.

The method is theirs: the Lisp is the source, the claim is about the bytes release 20261228's builder has (blob sha256
`faa6d2ec...`, `lean/Shim/Bytes.lean`, made and checked by `mkbytes.py`), and **where the model of the CPU has no rule, anything may
happen**, so the claim cannot hold because the model got stuck.

To review it: `lean/Shim/Statement.lean` (the claim, 400 lines), then `lean/Shim/Cpu.lean` (the CPU, 450 lines: stage 0's memory, pages,
host and page-table walk, keyproof's decoder and instructions, and what the shim adds).

## The claim

`Claim`, five parts. A *start* (`Start`) is the CPU as stage 0's theorem leaves it at the blob's first instruction, for this blob. A
*run* is any sequence of the CPU's steps, whatever the host answers to requests, puts in shared memory, makes PVALIDATE fail with,
and whatever events it injects (any vector, any frame, at any step), up to the first instruction that is not the shim's.

1. **`Reaches`: the shim, stopped, or the kernel as said.** In every run from a start the CPU is
   - in the shim, at one of the instructions of its listing, with a rule for it; before its LIDT with stage 0's empty interrupt
     table (an event changes nothing), after it with STOP armed (`Armed`); its requests to the host so far a prefix of one fixed list
     (`requests`) and then perhaps STOP's or a refusal's; or
   - stopped; or
   - at the kernel's first instruction, 0x100000, in the state `AtKernel` says:
     - RSP = RBP = 0xC000000, R12 0x10000000, R14 0x9C000000, R15 NIL; interrupts off, DF and TF clear; stage 0's 64-bit code segment;
       CR0, CR4 and EFER as stage 0 left them but SSE on;
     - CR3 the shim's tables: the low 4 GB onto itself in 2 MB pages, private but the two shared regions (2 MB at 0xC000000,
       112 MB at 0xA8000000);
     - the GDT (0x1A200), the TSS (busy, IST1 at 0x20000) and the interrupt table (0x18000) loaded, each of the 256 gates an interrupt
       gate on IST1 to its stub, each stub `MOV AL, v; JMP STOP`; `WIPE-END` set to the end of RAM, STOP's count 0;
     - validated exactly the pages of private RAM (below 640 KB, and 1 MB to the end of RAM but the shared regions) and stage 0's
       ROM; and **every byte that is the guest's alone is what `expected` says**: the tables; LOW-IMAGE (interrupt table, resident
       block, the kernel's words, GDT, TSS, last step, crypto block); the copy of the secrets page at 0x1C000 and of the CPUID page at
       0x1E000, byte for byte; the kernel at 0x100000, the blob's bytes from 0x10000 on; stage 0's ROM as it was; **zero everywhere
       else**, the bytes the host chose after the blob's end among them, and stage 0's 72 KB with the original secrets page;
     - its requests exactly `requests`: low RAM taken (page state private, PVALIDATE), the two regions shared, the GHCB registered, the
       rest of RAM taken, never one of the launch's or the blob's pages, each page once; 42 characters of its message.
   - and in every state: whatever it stored to shared memory is in the GHCB or zero (`SharedStores`), and the secrets page where the
     PSP put it is loaded only by step 3's copy, each byte once, the copy's page only by TAKE's two reads (`SecretLoads`).

2. **`Stops`: STOP.** From any state with STOP armed (the shim's after its LIDT; the kernel's too, as long as it leaves those tables
   and pages alone), once an event is delivered: whatever the host does from then on, more events included, the CPU is in STOP's code
   or stopped, never back where it was. At its request to end the guest, if it began no more than eight times, the four VMPCKs and
   the XMM registers are zero; where it has done its whole work (its first beginning only), the copy of the secrets page, the message
   page, the original secrets page, RAM from 1 MB to `WIPE-END`, the XMM registers and the general registers but RSP, RDI and R12-R15
   are zero. It asks the host for characters and the end, nothing else, and stores to shared memory only in the GHCB, or zeros.

3. **`KeysStay`: the keys.** Two starts that differ only in the secrets page: for every run of one, the other has the run with the same
   host actions, and the two differ only in the secrets page and the copy. No register, flag, address, request or other byte depends on
   a key. With `SecretLoads` and `AtKernel`: the original is read once and is zero from step 3 on, then overwritten by the kernel; the
   copy is the one the kernel gets.

4. **`HostIndependent`: the host decides only whether the shim stops.** Two runs from starts that differ in the host's answers, what it
   shows in shared memory and how PVALIDATE fails, with the same events: until the first moment either is ending the guest (at TERMINATE,
   which every refusal jumps to, or just after a PVALIDATE that failed, whose page the other run may have validated), they are at
   the same instruction with the same requests, pages, tables and private memory.

5. **`Hands`: what the crypto block is given.** At the kernel's first instruction the machine is as keyproof's `Entry` asks of it
   (`code`, `ram`): the block's bytes at 0x21000, and all of keyproof's `InRam` the guest's alone and within reach. The rest of `Entry`
   (the stack and the return address at each call) is the kernel's part.

What this adds to stage 0's claim, read together: from the reset vector, whatever the host does, the CPU is in the ROM, the shim or
STOP, stopped, or at the kernel's first instruction in this state; and the PSP's keys are then in one place.

## What it assumes

Everything stage 0's proof assumes (its README, 1-11), sound firmware and microcode among it, which **the machine our releases are
attested on does not have** (stage 0's assumption 6). And:

1. **The blob is ours** (`OurBlob`): stage 0's theorem says the blob's SHA-256 is the one in the ROM; this claim takes it to be release
   20261228's (its first 64 KB the shim's and zeros, its size), i.e. that nobody has another file with that SHA-256. The kernel is
   whatever the blob's bytes from 0x10000 are: the claim says it is copied, not what it is.
2. (Retired.) That stage 0 asked to validate only the blob's pages is now part of stage 0's theorem (`AtBlob.asked`, with
   `AtBlob.cpos`: 32 ≤ the C-bit's place < 52), proved there; the shim's start takes it from `AtBlob`.
3. **The CPU does what the AMD and Intel manuals say of the instructions the model has.** Keyproof's (its assumption 1); the ones this
   model adds: MOV to and from CR0/CR2/CR3/CR4 (only MP, EM, TS of CR0 and OSFXSR, OSXMMEXCPT of CR4 may change; a CR3 write only to
   tables that map the low 4 GB onto itself), LGDT, LIDT, LTR (it marks the TSS busy), REP MOVSB/MOVSQ/STOSB/STOSQ one element a
   step, CLI, CLD, HLT (the host may run the CPU on), JMP r64, MOV r8/m8/m16 imm, MOVZX, ROL/ROR, ADD/OR/AND/CMP with the accumulator,
   and the GHCB MSR protocol through WRMSR/VMGEXIT/RDMSR, as stage 0's model has it. SSE instructions have a rule only with SSE on.
4. **Event delivery** (`deliver`): a present 64-bit interrupt gate of privilege 0 on an IST stack, to a 64-bit code segment of
   privilege 0, with gate, descriptor, TSS slot and stack the guest's alone, goes to the gate's target on the IST stack aligned to 16,
   IF and TF clear (APM vol. 2, 8.9). The pushed words are left open: the claim holds for any. Anything else has no rule. With no gate
   at all (stage 0's empty table), stage 0's assumption 11: nothing changes.
5. **No TLB, no caches**: the CPU translates by the tables in memory (the model requires at every step that the tables in force say
   what it takes them to, so the proof must show nothing changes them while in force); the cache-line attack on PVALIDATE
   (CVE-2024-36331) as stage 0's assumption 9: the shim does the two reads after each PVALIDATE (`takeRead0`, `takeRead1`), and the
   claim names them.
6. **Instruction fetch** reads memory, only bytes that are the guest's alone. A store to the crypto block's page by one of keyproof's
   instructions has no rule (keyproof's model, taken as it is); the shim's REP copies, this model's, may write there.
7. One CPU; the host can take a validated page away only by causing a fault, which is an event (stage 0's assumptions 2, 8).

The trusted definitions: `Shim/Cpu.lean` and `Shim/Statement.lean`, stage 0's `Cpu.lean` and `Statement.lean` and what they use
(`Snpfw/Machine.lean`, its walk), keyproof's `Cpu.lean` and `Sse.lean`; `mkbytes.py`, that `Bytes.lean` is the released bytes.

## What it leaves out

- Whether the shim gets to the kernel at all: a host can always stop it, refuse it, or send events for ever.
- The kernel after its first instruction, but for `Stops`, which holds of any state with STOP armed.
- That the wipe happens: a host that injects an event before each STOP has zeroed the keys gets TERMINATE without it (the ninth goes
  there at once, by design; docs/attested-release.md, "Exceptions"). Erased says what is zero *if* STOP got there. (A change that
  makes the keys zero at TERMINATE in every case is proposed below.)
- What the pushed frame holds; what STOP prints (the vector, two words of the frame, CR2, WIPE-END: none of it secret, but not
  stated).
- Side channels: timing, caches, the ciphertext of memory and of the register save area (docs/attested-release.md, "What a hostile
  host can still do").
- The content of the CPUID page: copied as it is; what the PSP checked of it is stage 0's.
- More than one vCPU.

## The checks (`test.sh WORKDIR [BUILDER_DIR]`)

| check | what | result (2026-12-29) |
|---|---|---|
| `mkbytes.py` | `Bytes.lean` is the released blob's [0, 0xB000); the listing's bytes are the blob's; the padding to 0x10000 is zeros; its crypto block is keyproof's `Block.bytes`; the listing has, at the offsets the statement names, the instructions and labels it says | 9,312 bytes, 838 instructions |
| `lake build` | the statement, the model, the proof and the programs type-check; only `HostIndependent` uses `sorry` | PASS |
| `#print axioms`, nanoda | `reaches`, `stops`, `keysStay`, `hands`: propext, Classical.choice, Quot.sound, and nothing else; nanoda (`leanexport`, then checked again from nothing) passes them, and refuses them with Classical.choice not allowed | PASS |
| mutants, rebuilt | the proof rebuilt on each of the eight mutants' bytes (`stopgen/mkmut.py`) fails, first in the file the table below names | PASS, 8 of 8 |
| `Shim/Possible.lean` | proved by `decide +kernel`: the shim's bytes at 0xA000 are keyproof's block; LOW-IMAGE begins with the gates `Gates` names | PASS, no axioms |
| `decodecheck.py` | at each of the 838 instructions the model decodes the same length, instruction and operands as GNU objdump; they tile the code | PASS, 40 kinds |
| `cpucheck.py` | the instructions this model adds that run in user mode, against this CPU: 26 forms, 2,000 random cases each | PASS, 52,000 cases |
| `simulate run` | the model, honest host, RAM full of rubbish and more after the blob's end, from a start to the kernel: never stuck; every check of `AtKernel`, byte for byte over all of RAM; `Requests`, `SharedStores`, `SecretLoads`; STOP armed right after LIDT and at the kernel; the COM1 message | PASS: 427,242,837 steps, 14 of 14 checks, all 1,384,231 requests, 0 bytes wrong |
| `simulate run-b` | the same with other keys: the twins' digest (every step's state, records and requests but the two secret pages; all memory but them at the end) is the same | PASS: the same digest |
| `simulate stop` | an event before LIDT: nothing changes. After: STOP, never left, erased as `Erased` says, TERMINATE 0x10; a second event at each of STOP's first 160 steps; twelve events ten steps apart (the ninth to TERMINATE at once); a port refused in STOP (TERMINATE 9) | PASS, 5 of 5 |
| `simulate stoptail` | an event while the last step moves the kernel: STOP zeroes all of RAM from 1 MB to its end | PASS (2 hours: the wipe is 366M steps) |
| `simulate refuse` | a page state refused (step 1, step 5), a PVALIDATE failed, the GHCB refused: TERMINATE 7, 7, 8, 6, the HLT loop, the requests before a prefix of `requests` | PASS, 4 of 4 |
| `builder-machine-test.py pages shim-pvalidate stop-before` | the same ROM and blob on KVM (a real CPU, `test/snp/machine.py` playing the host): 687,520 pages valid, each once, 29,184 shared, the rest of RAM zero; the shim's PVALIDATE refusal; events before LIDT | PASS (the page counts are `AtKernel.pages`') |

**Mutations that must break it** (`simulate mutant NAME`, `simulate runmut NAME`): each a few bytes of the released shim changed, and
the model's run of them must break the claim; it says where.

| mutant | change | breaks |
|---|---|---|
| `twice` | step 5's first range to 0x801000: 0x800000, the launch's, PVALIDATEd again | no rule (PVALIDATE of a validated page): `Reaches` |
| `returns` | the stub of vector 32 a RET: the gate returns to the shim | after the event, not in STOP: `Stops` |
| `shared` | the PD entry made shared is the kernel stack's 2 MB, not the GHCB's | `Armed.tables`, `Armed.shared` after LIDT |
| `nozero` | the last step does not zero what is past the kernel | `AtKernel.mem` (the host's bytes after the blob's end) |
| `orig` | step 3 does not zero the original secrets page | `Armed.wipe` after LIDT |
| `copy-msg` | step 3 copies the secrets page to the message page | `AtKernel.mem`; the twins' digest |
| `nosse` | CR4.OSFXSR left as it was | `Armed.sse` after LIDT (and STOP's MOVDQU has no rule) |
| `smash` | step 6 stores the end of RAM 16 bytes too low, over the end of PUTHEX (STOP's code) | `Armed.code` at the kernel; `AtKernel.mem`, 7 bytes |

All eight were run on 2026-12-29 and break the claim where the table says.  The proof rebuilt on each mutant's bytes (`test.sh`: `Bytes.lean` and
`Decoded.lean` made again from them) fails at the changed instruction's step (2026-12-30): `twice` at 0x17E (`a3_017E`, A3a: the range step 5 gives TAKE),
`returns` in STOP's stubs (`stub_bytes`, Stop/Stub), `shared` at 0x12E
(`a1_012E`, A1f: the tables), `nozero` at 0x9013 (`a3_9013`, A3b), `orig` at 0x9D (`a1_009D`, A1b: the original's zeroing, which
`Armed.wipe` rests on), `copy-msg` at 0x89 (`a1_0089`, A1b), `nosse` at 0x1A (`a1_001A`, A1), `smash` at 0x1CD (`a3_01CD`, A3a: the
store of `WIPE-END`, which `Armed.code` rests on).  So `orig` and `smash`, which `Stops` alone did not catch, fail in `Reaches`.  (A first version of the
simulator's `Armed.code` check had its exclusion inverted, so it looked only at the bytes it means to skip; `smash` is the control that
the corrected check catches a store into STOP's code.)

The simulation is a test, not a proof: two of the model's premises are checked another way there (`Mapped`, by refusing a store to
the tables in force and walking new tables at each 2 MB; `Fresh`, by a set), and its memory is an array.  The run on record is in
`records/2026-12-29/`.

## The proof: an estimate

Stage 0's proof is 3,665 lines (and 7,200 of snpfw's); keyproof's 4,900 by hand and 2,250 generated. The shim is about 150
instructions outside STOP and the stubs, but its loops run over 687,520 pages and 40 MB, and its claim has two relational parts. All
by induction, nothing by running it:

| part | what | lines (guess) |
|---|---|---|
| model library | decoding lemmas, generated (838 instructions, both copies of the resident block); frame lemmas for loads and stores; `Mapped` kept by stores outside the tables; the shim's tables walk to the identity (a lemma per PD entry, 2048 by `decide`) | 1,500 + 3,000 generated |
| steps 0-4 | straight-line, continuation-passing specs as keyproof's `Reach`; the low-image copy and the secrets/CPUID copies as REP invariants | 1,200 |
| loops | TAKE (4 ranges, with the refusal branches), SHARE, the table loops, the kernel's overlapping forward copy, the zeroing past it, the message | 2,000 |
| `Reaches` | the run as a state machine over program points; events: no gate before LIDT, `Armed` kept after it (every store's footprint), delivery into STOP | 1,500 |
| `Stops` | STOP's invariant over nested beginnings, the count, the two erase points, the RAM wipe, puts/io-info loops; `Armed` kept by STOP | 1,500 |
| `KeysStay`, `HostIndependent` | a generic lemma (keyproof's `exec_rel`): a step whose loads avoid the secret pages (or only move them) keeps twins twins; then the footprints from `Reaches` | 1,400 |
| `Hands` | from `AtKernel` | 150 |

About 9,000 lines by hand and 3,000 generated: twice keyproof. **Split it in three**, on one model library: (A) `Reaches` and `Hands`,
the largest; (B) `Stops`, self-contained from `Armed`, which can go in parallel with A and serves the kernel too; (C) the two
relational claims, after A's invariants. Each with its own controls, as keyproof's `mkmutant.py` does: the proof rebuilt on each mutant
above must fail where the change is.

## Proposed, not made

To the shim, each making the proof smaller or the claim stronger, none weakening it:

1. **Zero the keys first in STOP**, before its count: `PXOR XMM0, XMM0` and the eight MOVDQU, then the count and the rest. Nine
   instructions more per event, still bounded, and `Erased.atRequest` loses its "if it began no more than eight times": the keys are
   zero at TERMINATE however many events came. (Today a host can get TERMINATE with the keys in memory, by an event before each STOP
   gets there; the guest is ended, so nothing reads them, but the claim must say "if".)
2. **One table loop** for the PD entries with the shared ranges as a test in it, or the two shared ranges written before the C-bit is
   ORed in, so that the tables' bytes are one formula rather than a loop and two patches (`tableWord`). A small gain.

To stage 0's statement: done. `AtBlob` now says which pages stage 0 asked PVALIDATE for and that `32 ≤ cpos < 52`, proved in its
proof (2026-12-29); its full request sequence is left out, as nothing here needs it.

## Files

`lean/Shim/`: `Bytes.lean` (generated), `Cpu.lean` (the CPU), `Statement.lean` (the claim), `Proved.lean` (the theorem),
`Possible.lean` (proved facts). `lean/Simulate.lean`, `DecodeCheck.lean`, `CpuCheck.lean`: the programs the checks run.
`mkbytes.py`, `decodecheck.py`, `cpucheck.py`, `test.sh`. The Lean project requires `../../stage0/lean` and `../../keyproof/lean`.
