# The crypto block and the PSP's keys: what is proved

The attested builder's entry shim has one page of code that touches the PSP's keys, the **crypto block**
(`crypto-start` to `crypto-end` in `scripts/snp-stage0-builder.lisp`, with `scripts/snp-gcm-forms.lisp`): LISP-GCM, which seals
and opens the messages to and from the PSP under VMPCK0 with AES-256-GCM, and LISP-ERASE, which ends the keys. This is a claim about
its bytes, in Lean, against a model of the CPU, and its proof: `theorem keyproof : Claim Block.bytes` (`lean/Keyproof/Proved.lean`),
from Lean's three standard axioms (propext, Classical.choice, Quot.sound) and nothing else, checked by Lean and again by nanoda. It
follows stage 0's method (`proof/stage0/README.md`): the Lisp is the source, but the claim is about the bytes the released builder
has; where the model of the CPU has no rule, anything may happen.

**To check it:** `test.sh WORKDIR` (below); the proof alone, `cd lean && lake build Keyproof.Proved`, then `#print axioms
Keyproof.keyproof`.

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
3. **The shim left the machine as `Entry` says**: private RAM mapped and validated, the block in its page. `proof/shim/`'s `Hands`
   proves it of the machine at the kernel's first instruction; that the kernel keeps it until it calls the block is not proved.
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

## The proof

`lean/Keyproof/Proof/`, 4,900 lines written by hand and 2,250 generated (`Decoded.lean`, `At.lean`, by `mkdecoded.py`: each
instruction as the model decodes it, which Lean checks). `Proof/Main.lean` puts the four parts together. **Read first:**
`Proof/Good.lean` (what a step must be for claim 1: `G`, and the relation between twins `R`), `Proof/Twin.lean`'s `lockstep`
(claim 1 from a run that keeps to `G`), `Proof/Step.lean`'s `Reach` (such runs, as the routines' specs give them), then
`Proof/Gcm3.lean`'s `lisp_gcm_spec` and `Proof/Proc.lean`'s `erase_spec`, and `Proof/Main.lean`.

- **Claim 1** is proved once for all code: two related states at an instruction that decodes from its bytes alone, whose bytes are not
  secret, that moves no secret into a general register, the flags or a store but at the claim's exceptions, step to related states
  with the same view and accesses (`exec_rel`, `rel_step`), so twin runs agree as long as one of them keeps to such steps and leaves
  the block (`lockstep`). What is particular to the block is that every run from an entry does: the routines' specs.
- **The routines**, each a lemma from its entry to its return in continuation-passing form (`∃ c', Reach H c c' ∧ P c'`): GCM-EVEN,
  -ODD, -AES, -DOT, -WIPE, -KEY (`Aes*.lean`, `Key*.lean`), GCM-CRYPT and GCM-TAG (`Crypt.lean`, `Tag.lean`, by induction over the
  blocks), COUNT (`Count*.lean`: its result is `count` over `places`, by induction over the table's rows and each row's places, not by
  running its 704,019,700 places), GCM and LISP-GCM (`Gcm*.lean`, every path: bad length, seal, open with the right tag and the
  wrong), LISP-ERASE (`Erase*.lean`, `Proc.lean`, by induction over the four keys).
- **The forms**: that the block's AES-NI key schedule, its byte reversal and GCM-DOT make `Spec.forms` for any `Ops` (`Forms.lean`).
- `Record` is made irreducible locally in `Proved.lean` and `Proof/Main.lean`: elaborating a term whose type mentions it otherwise has
  Lean try to decide its `if`, which unfolds `count`. The statement is as it was.

**What is trusted:** Lean's kernel (and, separately, nanoda's), the model (`Cpu.lean`, `Sse.lean`) and the assumptions above;
`mkblock.py`, that `Block.lean` is the released bytes (checked against the blob and the listing). Not `mkdecoded.py`: what it
writes, Lean proves.

## The checks (`test.sh WORKDIR`)

- `mkblock.py`: `Keyproof/Block.lean` is the released blob's bytes, and the shim's listing has them there.
- Lean builds the proof with no `sorry`; the sources have no `native_decide`, `bv_decide` or `axiom`; `#print axioms keyproof` is
  exactly `[propext, Classical.choice, Quot.sound]`; and **nanoda** (a checker of Lean's proofs written by others,
  github.com/ammkrn/nanoda_lib, as `proof/stage0/test/proof.sh` runs it) checks the theorem and the 5,432 declarations it rests on
  from leanexport's export, with those three axioms allowed, and refuses it without Classical.choice.
- `decodecheck.py`: at each of the listing's 279 instructions the model decodes the same length, instruction and operands as objdump,
  and they tile the code.
- `cpucheck.py`: the model and this CPU agree on 74 instruction forms, 2,000 random cases each, but for the flags the manual leaves
  undefined.
- `sim.py`: the model runs the released block, with `Ops.intel`: messages sealed are what Python's `cryptography` makes of them, opened
  are its plaintext, opened with one bit changed are refused and the page left as it was; sizes it must refuse it refuses; and
  LISP-ERASE's records are the counts done in Python.
- `Keyproof/Possible.lean`, proved: a call of either entry exists, and two twins of one that differ in a key: the claim is about
  something.
- `controls` (`Controls.lean`), the claim's parts checked on pairs of runs of the model, and five changed blocks that must break them;
  and the **proof rebuilt on each changed block** (`mkmutant.py` makes its bytes, `mkdecoded.py` its decoding lemmas), which must fail:

| | the model's runs must | the proof fails at |
|---|---|---|
| the released block: seal, open refused, an open one twin accepts and the other refuses, erase | agree at every step (the third up to the tag's zero test) | (it holds) |
| `old-count`: the scan's loop of commit 9ff6fdd5 (PCMPEQB, PMOVMSKB into EAX), keys whose low halves differ only in their first byte, one of which equals the byte at address 0 | break claim 1: EAX differs at the PMOVMSKB with every zero test the same; the released block on the same keys agrees | `Count1.lean` (`blk_E0`): at `0x210E9`, a zero test's address, is now the PMOVMSKB, and no step there keeps to `G` (the exception is for the PTEST's bytes) |
| `h-to-stack`: GCM-TAG stores H at RSP | break claim 1 (the bytes stored) | `Tag.lean` (`tag_tail`): the instruction at `0x213A3` is now a store of XMM7 to the stack, not one of the two message stores |
| `erase-half`: the high half of each key never zeroed | break `EraseEnds` | `Proc.lean` (`proc_c`): the second zero store is at R12 again, so the key's high half is not zero after it |
| `no-wipe`: XMM8 not cleared | break `GcmEnds` | `Key.lean` (`wipe_spec`): XMM8 is not zero at GCM-WIPE's return |
| `short-scan`: the scan's table without the range a copy of a key is in | break `EraseClean`: the caller accepts and the copy is there; with the whole table the caller refuses | `Count3.lean` (`table_row`): the table's rows are not the ones `places` is made of |

LISP-ERASE runs there with the scan cut down to a few pages: the model takes about 0.2 ms a step, and the real scan is 20 billion.

**Changes that would make a proof of a later block easier, none weakening it** (proposed, not made; the released block is what is
proved):

- LISP-ERASE's test "is this key zero" as one PTEST of the two halves ORed (`POR XMM0, XMM1`), not two with a branch between: one zero
  test fewer, and it no longer tells "the low half is zero" apart from "the key is zero". It makes the claim stronger.
- GCM-TAG's length block made in registers (`MOVQ` / `PINSRQ` from RAX) instead of two pushes and a load from the stack.
- COUNT's three counts of H's forms in three registers instead of one: the record says which form was found, and the claim one count
  each instead of a sum modulo 2^32.

## Should the proof include AES-GCM (claim 4)?

**No, not now.** What it would add: that sealing gives AES-256-GCM's ciphertext and tag (SP 800-38D, FIPS 197), and that opening
accepts exactly the answers with the right tag. The key schedule's part is done (`Forms.lean`: the block's is `Spec.roundKeys`); what
is left is AES-256 and GHASH written from the standards (no Mathlib here, so GF(2)[x] from scratch), that GCM-DOT is multiplication
in GF(2^128) in RFC 8452's byte-reversed form, and the loops' counters, length block and tag. For what it buys: a GCM that was wrong
would make the PSP refuse every request, which every round on real hardware would show; one that accepted forged answers would let the
host change a report on its way back, but the report is signed by the chip's key and every verifier checks that signature. It is
tested against Python's `cryptography` (`test/snp/gcm-test.py`, and `sim.py` here).

## Files

`lean/Keyproof/`: `Sse.lean` (the XMM instructions), `Cpu.lean` (the CPU, decoder, runs), `Spec.lean` (H and its forms),
`Block.lean` (the bytes, generated), `Statement.lean` (the claim), `Proved.lean` (the theorem), `Proof/` (its proof),
`Possible.lean` (proved: there are such calls). `lean/Sim.lean`, `Simulate.lean`, `Controls.lean`, `CpuCheck.lean`,
`DecodeCheck.lean`: the programs the checks run. `mkblock.py`, `mkdecoded.py`, `mkmutant.py`, `decodecheck.py`, `cpucheck.py`,
`sim.py`, `test.sh`, `mutants.txt` (where the proof of each changed block must fail).
