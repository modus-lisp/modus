# Divergence report

Every place the spec (`lean/Mvmproof/Spec.lean`), the interpreter and the x64 templates
disagree, and what was done.  Templates: modus c1aa98b7, `gen/templates.txt` (70,168, every
register pattern of the slice), run on the Lean x64 model from 20 random states each
(`tmpltest`, 2026-12-11).  "In the build" = seen by a logging hook in `translate-instruction`
during `mvm/build-generic-cli.lisp` (the x64 CLI); `gen/census.txt` has the opcode counts.
`:mul`/`:div`/`:mod` were added 2026-12-15: the 24,000 mul/div/mod templates (from modus main
c12f3e12), same test.  The census was redone at c12f3e12 with `bin/census` (`gen/census.lisp`):
mul 125, div 312, mod 310 sites, and the three `bor` sites of bug 1 are the only aliasing
sites of bugs 1, 2, 3, 4, 6 and 7 in the build.

**Counting fix (2026-12-15).**  `tmpltest` used to stop at the first seed that failed, and if
that seed differed only in VR it filed the template as "VR clobbered".  It runs every seed now,
and a VR-only difference counts as a clobber only when VR is not the destination.  That moved
bug 1 from ~360 to 380 per op and bug 4 from 1338 to 1600; both are now exactly the templates
the theorem's precondition excludes.

Reported to modus in `X64-ALU-ALIAS-BUG.md` and `X64-MULDIV-ALIAS-BUG.md`.
**Fixed 2026-12-16 on modus main, 9955f56a** (acceptance gate: 31 builds, ANSI 21,944/21,944
at both refs, the three DDCs; kiln/bin/ci 57 passed, 0 failed).  The Lean emitter follows the fix and the theorems no longer have preconditions
1-4, 6 and 7 (below).  The template counts in this table are from before the fix.

| # | what | templates | in the build | status |
|---|------|-----------|--------------|--------|
| 1 | `emit-alu-rrr`: Vd = Vb ≠ Va (or Vd spilled and Vb = VR) overwrites Vb before reading it; `(bor V5 VR V5)` = `mov rcx,rax; or rcx,rcx` | 380 per ALU op (add sub adds subs band bor bxor): exactly `phys b = some (dest d) ∧ a ≠ b` | **yes**: 3 × `bor`, in SSH-ENCRYPT-PACKET, SSH-MAKE-PACKET, %FMT-TABULATE (c1aa98b7 and main c12f3e12) | fixed (main 9955f56a) |
| 2 | `:cmp`/`:test` VR against a spilled vreg: both go through RAX, so the spilled value is compared with itself | 14 | no | fixed (main 9955f56a) |
| 3 | `:test-imm` through RAX with imm 0..255 is `test al, imm8`: SF is bit 7, not bit 63; blt/bge/ble/bgt differ for imm 128..255 | 8 | no | fixed (main 9955f56a) |
| 4 | `:shl` by imm8 ≥ 64: `shl r, n` is masked to `n & 63`; the interpreter and the spec give 0 (`:shr` and `:sar` handle it) | 1600: exactly n ≥ 64 | no | fixed (main 9955f56a) |
| 5 | Spilled destination (ALU, shifts, neg, li, inc/dec, mul) and spilled→spilled `:mov` use RAX as scratch: VR changes | (counted as "VR clobbered") | yes, by design | the theorems list VR as clobbered for these templates; the front end must not keep VR live across them (not checked yet) |
| 6 | `:mul`: when Vb's register is the destination's working register, the untag `sar dd,1` halves Vb before `imul` reads it.  `(mul V0 V0 V0)` gives x² for 2x² (tagged): a value off by a factor of 2 | 400: exactly `phys b = some (dest d)` (any a) | no | fixed (main 9955f56a) |
| 7 | `:div`/`:mod` with Vb = VR and Va ≠ VR: `loadV a` into RAX overwrites VR before Vb is read, so it divides Va by Va | 380 each | no | fixed (main 9955f56a) |
| 8 | `:div`/`:mod` use RAX, RCX, RDX (`cqo; idiv rcx`): VR, V5 and V6 change unless one is the destination, whether or not it is spilled | (by design) | yes | clobber set `kdiv d` = {VR, V5, V6} \ {d}; the front end must not keep V5/V6/VR live across a divide (not checked yet) |

Before the fix each bug was exactly the precondition of a theorem (`lean/Mvmproof/Proofs/`),
and the test's wrong cases were the cases that precondition excluded.  The fix and what the
theorems need now:

| # | theorem | precondition before | the fix (translator and `Emit.lean`) |
|---|---------|--------------|-----|
| 1 | `add_impl` … `subs_impl` (Alu.lean) | `phys b = some (dest d) → a = b` | Vb saved in R13 first (`seg_alias`); none now |
| 2 | `cmp_impl`, `test_impl` (Cmp.lean) | `¬ (a = 16 ∧ phys b = none) ∧ ¬ (b = 16 ∧ phys a = none)` | the spilled operand goes through R13; none now (`:bnull` keeps RAX, which is right there) |
| 3 | `testImm_impl` (Imm.lean) | `¬ ((phys a).getD 0 = 0 ∧ 128 ≤ imm ∧ imm ≤ 255)` | `test al` only for 0..127; none now |
| 4 | `shl_impl` (Unary.lean) | `n < 64` | `mov dd, 0` for n ≥ 64, as `:shr`; none now |
| 5 | every template with a spilled destination | VR is in the clobber set `clob d` | (design; unchanged) |
| 6 | `mul_impl` (MulDiv.lean) | `phys b ≠ some (dest d)` | Vb saved in R13 first (`seg_mulAlias`); none now |
| 7 | `div_implP`, `mod_implP` (MulDiv.lean) | `b = 16 → a = 16` | Vb pushed first when it is VR (`emit-divmod-operands`); none now |
| 8 | `div_implP`, `mod_implP` | clobber set `kdiv d` | (design; unchanged) |

`div`/`mod` theorems are `ImplP`, not `Impl`: they start from states where `step` is defined
(divisor not 0), because `idiv` by 0 faults (#DE) and the x64 model has no fault state.  The
model's `idiv` itself requires the quotient to fit (`idivOk`), and the proof derives that from
the operands being untagged (both within ±2^62).

Spec choices made (recorded, not divergences):

- Arithmetic is on 64-bit words for every word (no fixnum precondition): `:add` is `+` mod 2^64.
  The interpreter's `%mvm-wrap-tagword-add` computes the same wrap.
- Flags: `cc` (eq, signed lt) from `:cmp`/`:test`/`:cmp-imm`/`:test-imm`; `v` from
  `:adds`/`:subs`; everything else that the x64 code lets clobber the flags makes them `none`,
  and a branch on `none` is undefined (front-end obligation).  `:mov`/`:li` keep them.
  `:bnull`/`:bnnull` leave them `none` (the x64 code does a `cmp` with R15).
- `:mul` is `(Va >> 1) * Vb` on words (the low 64 bits); on fixnum words that is the tagged
  product.  `:div`/`:mod` untag both (`sar 1`), take the truncating quotient / remainder
  (`:mod` is `rem`, as in the interpreter), and tag the result (`shl 1`); divisor 0 is
  undefined.  All three leave the flags `none`.
- **Divergence from the interpreter: most-negative-fixnum `div` -1.**  The quotient is 2^62,
  one past the largest fixnum: the spec and the x64 code wrap it to the word for -2^62, and
  the interpreter returns a bignum.  The theorems are about the spec, so they hold; the
  difference is the wrap, the same as `:add` overflow.
- Operands are V0-V15, VR, VA, VL, VN; VSP/VFP/VPC are not slice operands.
- The x64 CLI build never emits `:adds`/`:subs`/`:bvs`, `:inc`/`:dec`, `:shlv`/`:sarv`, `:ldb`
  or the `-imm` ALU forms (`:add-imm` ... `:xor-imm`, which translate-x64 does not handle).

## The spec against the interpreter

`gen/interp.lisp` runs inside a modus CLI built at c1aa98b7 (the interpreter is image code: it
does not run on host SBCL).  Each case is a small bytecode program: `:li` each operand, the op,
then `mov VR, Vd; halt`, or for a compare each of the six conditional branches, one program
each.  `mvm-interpret` runs it, and `lean/IntTest.lean` (`inttest gen/interp-vectors.txt`)
checks the outcome against `step`.  4,000 cases (seeds 1-4, 2026-12-15); half draw fixnum
words (even), half any word.

| operands | cases | agree | differ |
|----------|-------|-------|--------|
| every word even (fixnum words) | 2,705 | 2,705 | 0 |
| some word odd, \|w\| < 2^62 | 867 | 812 | 55: every one a `:cmp`/`:cmp-imm` (I1) |
| some odd word with \|w\| ≥ 2^62 | 161 | 54 | 107: the `:li` loaded the wrong word (I2) |
| `:bnull`/`:bnnull` on NIL or a word | 262 | 262 | 0 |
| interpreter signalled | 5 | | `:cmp` on a non-object odd word (I1) |

The ops covered: mov li add sub band bor bxor neg inc dec shl shr sar (counts below and from
64), cmp test cmp-imm test-imm, the six conditional branches, bnull bnnull (with VN = NIL).

- **I0.** The interpreter has no arm for `:adds`, `:subs` or `:bvs`: those three are defined only
  by the spec and the x64 templates.  The x64 build never emits them (above).
- **I1. `:cmp`/`:cmp-imm` are value-level in the interpreter.**  Two integers compare by `=`/`<`;
  anything else is equal by `eql` and otherwise "greater" (flags 1), never "less".  `:cmp-imm`
  with an odd immediate compares words for equality only.  On a word that is not a real object
  (an odd word like 9), the type check reads through it: "Memory fault in compiled code" (5
  cases).  The spec and the x64 code compare words (signed).  They agree on fixnums, which is
  what ordering compares are emitted for; on other words only `beq`/`bne` are meaningful in
  both.  Equal-valued distinct bignums are another case: `eql` says equal and the words differ
  (not generated here: the harness has no heap objects).
- **I2. `:li` of an odd word with |w| ≥ 2^62 drops bit 0.**  Such immediates take
  `fetch-li-value` (interp.lisp:980), which computes floor(W/2) on the assumption that W is a
  fixnum's word.  Every later op then sees W - 1 (all 107 wrong ALU/mov/shift/compare
  results trace back to it).  No real object address is that large; a raw mask such as
  `#x7FFFFFFFFFFFFFFF` would be.  Whether any front end emits one is not checked.  Not fixed.

On fixnum words the interpreter also agrees with the spec where the x64 template does not:
`:shl` by 64 and up gives 0 (bug 4 above).
