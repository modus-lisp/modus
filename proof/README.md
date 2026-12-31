# Proofs of the translators

Modus compiles Lisp to MVM bytecode, and one translator per CPU turns that into native code.
The proofs here say, in Lean 4, that the native code does what the bytecode means.

| directory | translator | proved at modus commit |
|---|---|---|
| [`x64/`](x64/README.md) | `mvm/translate-x64.lisp` | 48c73fd2 (2026-12-31) |
| [`a64/`](a64/README.md) | `mvm/translate-aarch64.lisp` | a3a12c59 (2026-12-24); uses the spec of `x64/` as of c7f2a1c2, not the newer one here |

[`stage0/`](stage0/README.md) is not about a translator: it is the proof that the attested builder's firmware (`stage0/`
at the top of the tree) runs the file whose hash is in it, or nothing, on a chip with sound firmware (ours does not have it: its README, assumption 6).
[`keyproof/`](keyproof/README.md) is the proof that the builder's code handling the PSP's keys (the entry shim's crypto block, of
release 20261228's builder) shows a watching host nothing that depends on the keys but eight named zero tests and a message's
ciphertext and tag, and leaves no key behind when its erase is accepted.  `keyproof/test.sh` checks it.
[`shim/`](shim/README.md) is the proof that joins the two, about the entry shim between stage 0's jump and the builder's kernel
(release 20261228's builder): it reaches the kernel only in a stated condition, its STOP stops, no key and no host answer decides
what runs, and it hands the crypto block what `keyproof/` assumes.  `shim/test.sh` checks it.

**The commit matters.**  A proof is about the bytes the translator emitted at that commit.  Where the translator has
changed since, the new code is not proved until the proofs have followed.  `x64/bin/build-check` tells which of the
enumerated templates changed.

## How it works

The translators stay in Lisp.  What is proved is their output (translation validation):

1. a spec of the MVM: what each opcode does to registers, memory and flags;
2. a model of the CPU: from bytes to what the instructions do;
3. the translator's templates written again in Lean, and compared byte for byte with the real ones;
4. a theorem for each template: its bytes, run on the model, do what the spec says;
5. a check of a whole built image: each instruction's code is the proved template, in its place, and each branch and
   call reaches its target.

## What is trusted

- the MVM spec and the CPU model, which are written by hand (the model is compared with the CPU and with `objdump`, the
  spec with Modus's interpreter);
- Lean's kernel, with its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide`,
  no `bv_decide`;
- the tools that take the bytes out of the translator and the image.

The compiler from Lisp to bytecode is not covered.  What each theorem asks for is in its directory's `docs/divergence.md`.

## Building

Lean comes with [elan](https://github.com/leanprover/elan); `lean-toolchain` names the version.  There is no Mathlib.

```
cd proof/x64/lean && lake build
```

It is a long build: a few hundred files, some of which take minutes.  Nothing in Modus's own build or acceptance gate uses this directory.
