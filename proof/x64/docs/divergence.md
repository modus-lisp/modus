# Divergence report

Every place the spec (`lean/Mvmproof/Spec.lean`), the interpreter and the x64 templates
disagree, and what was done.  Templates: modus c1aa98b7, `gen/templates.txt` (70,168, every
register pattern of the slice), run on the Lean x64 model from 20 random states each
(`tmpltest`, 2026-12-11).  "In the build" = seen by a logging hook in `translate-instruction`
during `mvm/build-generic-cli.lisp` (the x64 CLI); `gen/census.txt` has the opcode counts.

Reported to modus in `X64-ALU-ALIAS-BUG.md` (not fixed).

| # | what | templates | in the build | status |
|---|------|-----------|--------------|--------|
| 1 | `emit-alu-rrr`: Vd = Vb ≠ Va (or Vd spilled and Vb = VR) overwrites Vb before reading it; `(bor V5 VR V5)` = `mov rcx,rax; or rcx,rcx` | ~360 per ALU op (add sub adds subs band bor bxor) | **yes**: 3 × `bor`, in SSH-ENCRYPT-PACKET, SSH-MAKE-PACKET, %FMT-TABULATE | reported |
| 2 | `:cmp`/`:test` VR against a spilled vreg: both go through RAX, so the spilled value is compared with itself | 14 | no | reported |
| 3 | `:test-imm` through RAX with imm 0..255 is `test al, imm8`: SF is bit 7, not bit 63; blt/bge/ble/bgt differ for imm 128..255 | 8 | no | reported |
| 4 | `:shl` by imm8 ≥ 64: `shl r, n` is masked to `n & 63`; the interpreter and the spec give 0 (`:shr` and `:sar` handle it) | 1338 | no | reported |
| 5 | Spilled destination (ALU, shifts, neg, li, inc/dec) and spilled→spilled `:mov` use RAX as scratch: VR changes | (counted as "VR clobbered") | yes, by design | the theorems list VR as clobbered for these templates; the front end must not keep VR live across them (not checked yet) |

Each bug is exactly the precondition of a theorem (`lean/Mvmproof/Proofs/`), and the test's
wrong cases are the cases that precondition excludes:

| # | theorem | precondition |
|---|---------|--------------|
| 1 | `add_impl` … `subs_impl` (Alu.lean) | `phys b = some (dest d) → a = b` |
| 2 | `cmp_impl`, `test_impl` (Cmp.lean) | `¬ (a = 16 ∧ phys b = none) ∧ ¬ (b = 16 ∧ phys a = none)` |
| 3 | `testImm_impl` (Imm.lean) | `¬ ((phys a).getD 0 = 0 ∧ 128 ≤ imm ∧ imm ≤ 255)` |
| 4 | `shl_impl` (Unary.lean) | `n < 64` |
| 5 | every template with a spilled destination | VR is in the clobber set `clob d` |

Spec choices made (recorded, not divergences):

- Arithmetic is on 64-bit words for every word (no fixnum precondition): `:add` is `+` mod 2^64.
  The interpreter's `%mvm-wrap-tagword-add` computes the same wrap.
- Flags: `cc` (eq, signed lt) from `:cmp`/`:test`/`:cmp-imm`/`:test-imm`; `v` from
  `:adds`/`:subs`; everything else that the x64 code lets clobber the flags makes them `none`,
  and a branch on `none` is undefined (front-end obligation).  `:mov`/`:li` keep them.
  `:bnull`/`:bnnull` leave them `none` (the x64 code does a `cmp` with R15).
- Operands are V0-V15, VR, VA, VL, VN; VSP/VFP/VPC are not slice operands.
- The x64 CLI build never emits `:adds`/`:subs`/`:bvs`, `:inc`/`:dec`, `:shlv`/`:sarv`, `:ldb`
  or the `-imm` ALU forms (`:add-imm` ... `:xor-imm`, which translate-x64 does not handle).

Not yet compared: the spec against the interpreter (`mvm/interp.lisp`) on generated inputs.
