# Sources: what to read, where

## Modus (main checkout; HEAD c1aa98b7 when this was written)

- `mvm/mvm.lisp` — the opcode table: `(defopcode :name #xNN (operand kinds) "doc")`, 201 of
  them.  The heap-free slice is in the `#x20`-`#x48` range (arithmetic, compare, branch).
- `mvm/translate-x64.lisp` — the x64 translator.
  - `translate-single-instruction` (near line 13002): one MVM instruction to bytes in a
    code buffer; what step 3 drives.
  - `translate-instruction` (line ~2148): the big `cond` on opcodes; `:add` at ~3670 calls
    `emit-alu-rrr` with `emit-add-reg-reg`.
  - `*vreg-to-x64*` (~1583): V0 RSI, V1 RDI, V2 R8, V3 R9, V4 RBX, V5 RCX, V6 RDX, V7 R10,
    V8 R11, V9-V15 spilled, VR RAX, VA R12, VL R14, VN R15, VSP RSP, VFP RBP.
    `spill-offset`: V9 at RBP-40 ... V15 at RBP-88 (32 bytes of callee saves first).
  - `translated-code-bytes`: the bytes out of a buffer.
- `mvm/x64-asm.lisp` — the encoder helpers the templates use.
- `mvm/interp.lisp` — the MVM interpreter (the other executable meaning of each opcode);
  tags at the top (`+tag-fixnum+` 0).
- `mvm/compiler.lisp` — `+fixnum-shift+` (1).
- `mvm/target.lisp` — the per-target descriptor (fixnum width, tags).
- `tests/jit-diff.lisp` — JIT vs interpreter differential oracle.
- `docs/formal-verification-plan.md` — untracked in the modus tree (not committed); stages
  0-4; stage 1 is this project.  It says ACL2; this project uses Lean (see README).
- `docs/mvm.md` — prose description of the MVM.

## snpfw (`../snpfw`, local git only, no remote)

- `lean/Snpfw/Fwl/Decode.lean`, `Encode.lean`, `EncodeOk.lean` — byte decoder/encoder for
  FWL's instruction forms, and that they agree.
- `lean/Snpfw/Fwl/X64.lean` — instruction-level x86 semantics, `Reaches`.
- `lean/Snpfw/Fwl/Machine.lean`, `Proofs/RomMachine.lean` — byte-level machine and
  simulation.
- `lean/Snpfw/Fwl/M32.lean`, `Proofs/Reset32.lean`, `Proofs/Snp32.lean` — the most recent
  style for proving straight-line byte code: `st32` (one step: decode by `rfl`, then the
  `Exec` rule), `nrm` (normalise `UInt8.toNat` leftovers and `upd32`), `br` (both sides of a
  conditional jump), `Reaches32.at`.  Read these before writing the first proof here.
- `lean/Snpfw/KernelDecide.lean` — `kernel_decide`: a closed decidable fact checked by the
  kernel alone (the elaborator's `decide`/`rfl` can take 20+ minutes on big data; the kernel
  took ~1 s).  Useful for "this generated table has property P".
- `test/encoding.sh`, `test/cmpdis.py` — checking Lean's encodings against GNU objdump.
- `test/run.sh 100` — the differential test pattern (Lean-built code vs a C harness).

## Traps learned in snpfw

- Decode leaves `UInt8.toNat 251 % 8` terms: normalise with
  `simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceDiv, ..., ↓reduceIte, upd]` first.
- A final `rfl` on an unreduced machine state can run for 10+ minutes: normalise first.
- `(lemma ..).mono` can leave the state a metavariable when tactic blocks run; use
  `Reaches.mono (lemma ..) ...` with named `?goals`.
- A branch whose instruction also changes registers (`loop`) needs the jump target given
  explicitly.
- `contradiction` on large goals can hit `maxRecDepth`.
