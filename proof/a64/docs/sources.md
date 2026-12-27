# Sources

- `mvm/translate-aarch64.lisp`: the translator.  It covers the register map
  (`*a64-vreg-to-phys*`, around line 570), spill slots (`a64-spill-slot-offset`, `a64-fp-off`,
  around 3264-3375), the slot cache (`*a64-slot-cache*`, `a64-slot-cache-flush`), and
  `translate-mvm-insn`.
- `mvm/mvm.lisp`: opcode and vreg numbers (`+vreg-v0+` 0 to `+vreg-vfp+` 21).
- `lib/load-mvm.lisp`: loads the translator under SBCL (the generator uses it).
- `mvm/build-aarch64-cli.lisp` (around line 1451): the hosted CLI's build settings, which
  the generator copies: `*aarch64-stack-align-16*`, `*aarch64-linux-mode*`,
  `*aarch64-yield-nop*`, `*aarch64-fn-align-offset*` 120, `*aarch64-gc-bitmap-enabled*`,
  `*aarch64-gc-native-mcgc*`.
- `../x64/lean/Mvmproof/Spec.lean`: the MVM spec, used as is.
- Arm ARM (DDI 0487), A64 base instructions: encodings and pseudocode for the instructions
  in the template histogram.
- `aarch64-linux-gnu-objdump -D -b binary -m aarch64`: an independent decoder to cross-check
  `A64.lean`'s decoding of the template words.
