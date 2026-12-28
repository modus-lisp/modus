# The crypto block and the PSP's keys: what is to be proved

The attested builder's entry shim has one page of code that touches the PSP's keys, the **crypto block**
(`crypto-start` to `crypto-end` in `scripts/snp-stage0-builder.lisp`, with `scripts/snp-gcm-forms.lisp`): LISP-GCM, which seals
and opens the messages to and from the PSP under VMPCK0 with AES-256-GCM, and LISP-ERASE, which ends the keys. This is the
**statement** of a claim about its bytes, in Lean, checked against a model of the CPU, with the proof not done (`sorry`). It
follows stage 0's method (`proof/stage0/README.md`): the Lisp is the source, but the claim is about the bytes the released builder
has; where the model of the CPU has no rule, anything may happen.

The bytes: 1,472 of them, `[0xA000, 0xA5C0)` of release 20261228's builder blob (sha256 `faa6d2ec...`), which the shim runs at
`0x21000`. `mkblock.py` takes them out of the blob and checks them against the shim's listing.

## The claim

`Claim` in `lean/Keyproof/Statement.lean`, four parts. A *call* is the CPU at LISP-GCM or LISP-ERASE as the builder's kernel calls
them (`Entry`): the block in its page, all of private RAM within reach, a stack clear of the secrets, message and code pages, a return
address outside the block; every register, XMM ones included, and every other byte of memory whatever it is. A *run* is any sequence
of the CPU's steps from there, for as long as it is in the block; it may end at any moment (the host can stop the CPU, or inject an
event, which goes to the shim's STOP, outside the block).

**1. The keys change nothing the host can see, but these** (`KeyIndependent`). Take two calls that differ in the four VMPCKs and in
the XMM registers, and in nothing else, and a run of each, as long as each other. If at the eight *zero tests* below the two came out the
same, then at every step they have the same RIP, general registers and flags, and every step loads and stores at the same addresses,
and stores the same bytes, but at the two *message stores*:

| where | what may differ |
|---|---|
| `0x2103B`, `0x21046` (LISP-ERASE) | whether a half of a VMPCK is zero, 128 bits (a VMPCK of zeros is no key, and is skipped) |
| `0x210E9` `0x210FD` `0x21110` `0x21123` `0x21137` (the scan) | whether these 16 bytes of RAM are this form of the key: the one bit "all 128 equal" |
| `0x21262` (opening) | whether the answer's tag is the one the key gives: the answer refused, or not |
| store at `0x21248` | the tag, when sealing |
| store at `0x21354` | a block of the payload: the ciphertext, when sealing; the decrypted text, when opening, only after the tag was right |

Where those two store is the same in both runs. A zero test is one only where the instruction at its address is that PTEST
(`ptestBytes`): the exceptions are of these instructions, not of addresses, so other code is not let off at them. (The first version
of the statement keyed them by address alone; the `old-count` control caught it, because the old loop happens to have an instruction
at `0x210E9`.) The claim holds for any functions in place of AESENC, AESENCLAST, AESKEYGENASSIST and
PCLMULQDQ, and for any values of the flags the manual leaves undefined, so it does not rest on the model's AES.

This is for all keys what `test/snp/builder-machine-test.py keys-differ` checks on 64 sets of them, and `depends-*` bit by bit, for
the general registers, RIP and the flags. With the zero tests as the premise, the counts the scan makes, which are sums of those bits,
need not be listed: they follow.

**2. The XMM registers.** They do hold key material: the key's halves, round keys, H, the keystream, the running hash. The claim says
of them:

- in claim 1, that nothing in them reaches what the host sees but through the eight zero tests and the two message stores. So nothing
  made from a key is ever stored, in the stack or anywhere: every other store stores the same bytes whatever the keys;
- in `GcmEnds` and `EraseEnds`, that all sixteen are zero when either routine returns.

It says nothing of what they hold while the block runs. The host does see that too, in a way: the CPU saves them, encrypted, at every
exit, and a host that single-steps can tell when a register holds a value it held before (docs/attested-release.md, "No small piece of a
key"). Against that the tests check that no XMM register depends on fewer than 64 bits of a key or of H, or takes few values. **That is
left to the tests, and should be.** Stated plainly it is false: in the hash's first block XMM2 depends on 51 bits of H (a request) or
62 (an answer); the tests list it as the one exception (`NARROW`), and docs/attested-release.md says why it is harmless (the block is
fixed, so the value never varies). It would be false in the scan too, if RAM held a copy of a key shifted by 4, 8 or 12 bytes:
XMM1 would hold one, two or three words of the key and zeros. And it could not be proved where it is true: that a value made by AES
from the key depends on 64 bits of it is a claim about AES that nobody can prove. Under an idealised AES (its outputs independent and
uniform) what is left, the key schedule's words and GHASH's products, is linear algebra over GF(2) that a machine could check; even
then the right measure is how many values a register can take, which is what `keys-differ` looks at, more than how many bits it
depends on.

**3. Erasure** (`EraseEnds`, `EraseClean`). When LISP-ERASE returns: every byte of the four VMPCKs is zero; all XMM registers are
zero, RAX is 0, RBX RBP R12-R15 kept, RSP above the return address; nothing has changed outside its records (the message page's first
128 bytes), the 64 bytes of stack below the return address and the keys; and for each key that was not zero, its record has a 1 and the
six counts: how many of the places the scan looks at held each half of the key, and one of the three forms of H, in memory as it was
before the key was zeroed and after. (H as AES gives it, reversed, and times x: `Spec.forms`.)

So (`EraseClean`), if the records were zero to begin with (the caller zeroes the page) and the counts are what the caller,
`%AB-ERASE-KEYS`, takes for success (VMPCK0 there; each key's halves found before, and nothing after): every key is zero, the XMM
registers are zero, and at no place the scan looks at, clear of the scratch, is any of the five forms of any key there was. *The places
the scan looks at* are written in the claim (`places`), not taken from the code: every 4-aligned 16 bytes of `[0, 0xA0000)`,
`[0x100000, 0xC000000)` and `[0xC200000, 0xA8000000)`, which is all private RAM, and in the secrets page every 16-aligned one. So
the claim fails for a table that misses a range (`short-scan`, below), as `scan-table` checks. There is one way out of the block other
than the return, an event, and it goes to STOP, which zeroes the keys itself; STOP is not part of this.

**4. That LISP-GCM is AES-256-GCM is not claimed.** See "Should the proof include AES-GCM" below.

## What it assumes

1. **The CPU does what Intel's SDM says of the instructions the model has** (`Cpu.lean`'s `exec`, `Sse.lean`), and fetches what memory
   holds. `test.sh` checks the model against the CPU it runs on: 74 instruction forms, random inputs (`cpucheck.py`); and the decoder
   against GNU objdump at all 279 instructions (`decodecheck.py`).
2. **An undefined flag is some function of the instruction and its operands** (`Hw.undef`): the claim holds for any such function, but
   not if the CPU set them at random.
3. **The shim left the machine as `Entry` says**: private RAM mapped and validated, the block in its page. The shim is not proved;
   stage 0's theorem covers the machine only up to the shim's first instruction.
4. **A store to the block's own page, or an access outside what can be reached, has no rule** (and so would make the claim false).
5. One CPU, as in stage 0: nothing else writes the guest's private memory, and nothing changes it between two steps.
6. What the host sees is the claim's `View`s and accesses. **Timing, caches and power are not in the model**; no address, branch
   or count depends on a key, but how long AESENC or PCLMULQDQ takes is not modelled. Nor is the ciphertext of the XMM registers' save
   area (claim 2).
7. Sound firmware and microcode, as for stage 0 (its assumption 6, which our machine does not meet).

## What it leaves out

- the shim around the block, STOP, and the kernel: that they keep no copy of a key, and call the block as `Entry` says;
- that what LISP-GCM computes is AES-256-GCM (claim 4);
- the XMM registers' values during the run, and the ciphertext of the save area (claim 2);
- a copy of a key the scan does not look for: at an address not a multiple of 4, part of one, or in another form; and memory outside
  private RAM. (docs/attested-release.md says the same.)
- what happens across calls: each call is claimed of separately, from memory equal but for the keys. A host can choose an answer from
  the PSP after seeing a request's ciphertext; the claim covers the open that follows as one more call.

## The checks (`test.sh WORKDIR`)

Without the proof:

- `mkblock.py`: `Keyproof/Block.lean` is the released blob's bytes, and the shim's listing has them there.
- `decodecheck.py`: at each of the listing's 279 instructions the model decodes the same length, instruction and operands as objdump,
  and they tile the code.
- `cpucheck.py`: the model and this CPU agree on 74 instruction forms, 2,000 random cases each, but for the flags the manual leaves
  undefined.
- `sim.py`: the model runs the released block, with `Ops.intel`: messages sealed are what Python's `cryptography` makes of them, opened
  are its plaintext, opened with one bit changed are refused and the page left as it was; sizes it must refuse it refuses; and
  LISP-ERASE's records are the counts done in Python. So the model of the CPU and the block do what the tests on real hardware say
  they do.
- `Keyproof/Possible.lean`, proved: a call of either entry exists, and two twins of one that differ in a key: the claim is about
  something.
- `controls` (`Controls.lean`), the claim's parts checked on pairs of runs of the model, and five controls that must fail them:

| | must |
|---|---|
| the released block: seal, open refused, an open one twin accepts and the other refuses, erase | agree at every step (the third up to the tag's zero test) |
| `old-count`: the scan's loop of commit 9ff6fdd5 (PCMPEQB, PMOVMSKB into EAX), keys whose low halves differ only in their first byte, one of which equals the byte at address 0 | break claim 1: EAX differs at the PMOVMSKB with every zero test the same; the released block on the same keys agrees |
| `h-to-stack`: GCM-TAG stores H at RSP | break claim 1 (the bytes stored) |
| `erase-half`: the high half of each key never zeroed | break `EraseEnds` |
| `no-wipe`: XMM8 not cleared | break `GcmEnds` |
| `short-scan`: the scan's table without the range a copy of a key is in | break `EraseClean`: the caller accepts and the copy is there; with the whole table the caller refuses |

LISP-ERASE runs there with the scan cut down to a few pages: the model takes about 0.2 ms a step, and the real scan is 20 billion.

## The proof: an estimate

Not started. What it takes, in the order it would be done:

1. **Stepping.** Lemmas that take the model through straight-line code of concrete bytes: decoding a known instruction is a
   computation, its `exec` a rewrite of the state. A tactic for it. 800-1,500 lines.
2. **Each instruction form, twice**: what it does to one state (for `Steps` never taking `wild`: every access in reach, no store to
   the code), and to two related ones (for claim 1: same GPRs, flags and memory outside the keys and the message page's tag and
   payload). About 45 forms. 600-1,000 lines.
3. **The routines**, each a lemma from its entry to its return: GCM-EVEN/ODD, GCM-AES (straight), GCM-DOT, GCM-KEY, GCM-WIPE, then
   the loops: GCM-CRYPT and GCM-TAG over the payload's blocks, COUNT over its five ranges (724 million places, by invariant, not by
   running), LISP-ERASE over the four keys. The relational invariant is simple, because nothing but the XMM registers and two kinds of
   store ever differs; what costs is the single-run facts it needs (where R12, RSI, RDI and RSP point at each instruction, the return
   addresses on the stack). 1,000-1,800 lines.
4. **The four parts**: claim 1 by induction over the two runs; `GcmEnds` and `EraseEnds` from the routines; COUNT's result as
   `count` over `places`, modulo 2^32, the three forms of H in one counter; `EraseClean` from `EraseEnds`. 600-1,200 lines.

So 3,000-5,500 lines, against stage 0's 3,665 (and the 7,200 of snpfw that it reused, which has nothing for this: the block is
written by hand, with SSE). No part needs anything Lean's standard axioms do not give, and nothing here needs evaluating in the kernel
beyond decoding. My estimate is four to eight weeks of a person who knows Lean, or several agent sessions of a few days each; most
of the risk is in step 1, the automation, and it is the part a proof of the rest of the shim would reuse.

**Changes that would make it easier, none weakening it** (proposed, not made):

- LISP-ERASE's test "is this key zero" as one PTEST of the two halves ORed (`POR XMM0, XMM1`), not two with a branch between: one zero
  test fewer, and it no longer tells "the low half is zero" apart from "the key is zero". The only change of the four that makes the
  claim stronger.
- GCM-TAG's length block made in registers (`MOVQ` / `PINSRQ` from RAX) instead of two pushes and a load from the stack: no memory
  reasoning in the hash.
- COUNT's three counts of H's forms in three registers instead of one: the record says which form was found, and the claim one count
  each instead of a sum modulo 2^32.

## Should the proof include AES-GCM (claim 4)?

**No, not now.** What it would add: that sealing gives AES-256-GCM's ciphertext and tag (SP 800-38D, FIPS 197), and that opening
accepts exactly the answers with the right tag. What it would cost, on top of the above:

- AES-256 and GCM written in Lean from the standards (a few hundred lines; there is no Mathlib here, so GF(2)[x] and its quotient by
  GHASH's polynomial from scratch);
- that the block's key schedule, made two round keys at a time from AESKEYGENASSIST, is FIPS 197's (straightforward);
- that GCM-DOT, four carry-less products and two folds by 0xC2..., is multiplication in GF(2^128) in RFC 8452's byte-reversed form,
  and that the byte reversals make GHASH's bit-reflected convention of it: the real algebra, and the bulk of the work;
- the loops: counters, the length block, the tag.

Estimate 2,500-4,000 more lines and as many weeks again as the rest. For what it buys: a GCM that was wrong would make the PSP
refuse every request, which every round on real hardware would show; one that accepted forged answers would let the host change a
report on its way back, but the report is signed by the chip's key and every verifier checks that signature, so it gains the host
nothing. It is tested already against Python's `cryptography` on 20,000 messages (`test/snp/gcm-test.py`) and here on the model. The
claims about the keys, which no test can cover for all of them, are where a proof buys most; AES-GCM's correctness is better
left to the tests until the rest is proved.

## Files

`lean/Keyproof/`: `Sse.lean` (the XMM instructions), `Cpu.lean` (the CPU, decoder, runs), `Spec.lean` (H and its forms),
`Block.lean` (the bytes, generated), `Statement.lean` (the claim), `Proved.lean` (the theorem, `sorry`), `Possible.lean` (proved:
there are such calls). `lean/Sim.lean`, `Simulate.lean`, `Controls.lean`, `CpuCheck.lean`, `DecodeCheck.lean`: the programs the
checks run. `mkblock.py`, `decodecheck.py`, `cpucheck.py`, `sim.py`, `test.sh`.
