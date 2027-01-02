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
- `:shlv`/`:sarv` shift the word of Vs by the count in Vc, untagged, mod 64 (what CL counts).
  `:sarv` can leave a bit of the number in the tag: the compiler clears it with a `:band`.
- **Divergence from the interpreter: a count over 63 or below 0.**  It shifts the number by the
  whole count (a negative one the other way), and its `:sarv` leaves a clean tag.  The compiler emits both opcodes only behind a test of the count.
- The x64 CLI build never emits `:adds`/`:subs`/`:bvs`, `:inc`/`:dec`, `:ldb`
  or the `-imm` ALU forms (`:add-imm` ... `:xor-imm`, which translate-x64 does not handle).
  `:shlv`/`:sarv` are in it since bdb707f6 (459 places).

## Slice 2: heap reads and type tests (2026-12-16)

`:car :cdr :obj-ref :aref :load :obj-tag :consp :atom :obj-subtag :array-len`: 14,400
templates from modus main 9955f56a (every register pattern; `:obj-ref` index 0, 1, 15, 16,
255; `:load` widths 0-3), `tmpltest` with 50 seeds.  The census of the x64 CLI build at
9955f56a: obj-ref 302k sites, load 109k, obj-tag 78k, cdr 28k, car 27k, aref 19k, obj-subtag
16k, array-len 14k, consp 914.

| # | what | templates | in the build | status |
|---|------|-----------|--------------|--------|
| 9 | `:aref` with the object in VR: the scaled index is computed in RAX first, so the object is gone before it is added; `(aref Vd VR Vi)` reads `[8*i + 7]` | 400 of 8,000: exactly `phys o = some 0` | no (0 sites) | fixed on modus main bd838172 (2026-12-16; gate: 31 builds, ANSI 21,944/21,944 at both refs, three DDCs; kiln/bin/ci 57 passed after a glass flake rerun): the address goes through R13 in that case.  `Emit.lean` and `aref_impl` follow the fix |
| 10 | `:aref` computes the address in RAX: VR changes unless it is the destination (or the object is VR, the fixed arm) | by design | yes | clobber set `karef d o` |
| 11 | `:load` with a spilled address or destination uses RAX without saving it | by design | yes | clobber set `kload d a` |
| 12 | `:consp`/`:atom` with destination VN: the template writes Vd and then reads VN for the other answer | 20 each | no (0 sites) | not a bug: VN is never a destination.  `Op.ok` requires `d ≠ 19`, the theorems assume it, the test checks those bytes only |

`:aset` has the shape of bug 9: see slice 3 below (bug 14).

What the slice-2 theorems say (`Proofs/Heap.lean`).  The MVM state has a byte memory, and
`MemRep s m` says it is the x64 memory everywhere outside the spill slots and the 16 bytes
below RSP (`Out`).  `ImplM k o`: from a state that represents `s` (registers, `MemRep`,
`StackOk`) **and in which every address the op reads (`reads s o`) is `Readable`** (outside
the frame area, no wrap), the bytes run to a state that represents `step s o`, with clobber
set `k`, the frame untouched and `MemRep` kept.  `Readable` is the obligation on the caller:
a heap read must not point into the current frame's spill slots or just below RSP.  The older
theorems lift unchanged (`Impl.toM`).

Spec choices for slice 2:

- Memory is total and there are no faults: `(car x)` of a non-list reads whatever is at
  `x - 1`.  The x64 model has no fault state either, so "the read faults" is not expressible;
  what is proved is the value when the read succeeds.
- The spec is word-level.  `:obj-tag` is `(w & 15) << 1`; `:consp` is "low 4 bits = 1 and
  w ≠ NIL" giving T (`#xDEAD1009`) or NIL (VN's word), `:atom` the reverse; `:obj-subtag` is
  the header's low byte, tagged, for a tag-9 word and 0 otherwise (the template guards the
  read, so `reads` is empty there); `:array-len` is `(header >> 8) << 1` under the same guard.
  The interpreter is value-level for these (it answers from its own object representation),
  so it is not compared here: the harness has no heap objects.
- `:load` is zero-extending at widths 1, 2, 4 and raw at 8, as the x64 code is (no tagging;
  the front end shifts).  `:car`/`:cdr`/`:obj-ref`/`:load` keep the flags; the others leave
  them `none`.
- `:ldb` is left out: the x64 build never emits it.

## Slice 3: heap stores (2026-12-16)

`:setcar :setcdr :obj-set :aset :store`: 12,400 templates from modus main bd838172 (every
register pattern; `:obj-set` index 0, 1, 15, 16, 255; `:store` widths 0-3), `tmpltest` with 30
seeds and a check of the 24 bytes around the written address.  All 12,400 were byte-identical
to the Lean emitter; 878 were wrong.  The census of the x64 CLI build at bd838172: obj-set
203,710 sites, store 7,640, setcdr 5,883, aset 2,421, setcar 525.

| # | what | templates | in the build | status |
|---|------|-----------|--------------|--------|
| 13 | `:setcar`/`:setcdr`/`:obj-set` with one operand spilled and the other in VR: the spilled one is loaded through RAX.  `(setcar V9 VR)` stores the cons's own address into its car; `(setcar VR V9)` stores to `[value - 1]`, a wild write | setcar 14, setcdr 14, obj-set 70 (14 × 5 indexes) | no (0 sites) | fixed on modus main (62b6456c, on main since 2026-12-16, gated): the temporary is R13 when the other operand is RAX |
| 14 | `:aset` builds the address in RAX: with the object in VR the object is gone before it is added (400), with the value in VR the address is stored instead of the value (400) | 780 of 8,000 (400 + 400 - 20) | no (0 sites) | same commit: when the object or the value is VR, the address is built in R13 (pushed and popped) and VR is kept |
| 15 | `:aset` otherwise leaves the address in RAX: VR is lost | by design | yes | clobber set `kaset o v` |

`:store` had no wrong template.  With the fix, 878 templates change and the other 11,522 are
byte-identical; all 12,400 are right on the model, and the theorems are about the fixed bytes.

What the slice-3 theorems say (`Proofs/Store.lean`).  `ImplW k o`: from a state that
represents `s` (registers, `MemRep`, `StackOk`) in which every address the op reads **or
writes** (`reads s o ++ writes s o`) is `Readable` (outside the frame's spill slots and the 16
bytes below RSP, no wrap), the bytes run to a state that represents `step s o` with clobber
set `k`, RSP, RBP and R13 unchanged (`Keeps`) and `MemRep` kept: the heap is the spec's heap
after the write, everywhere outside the frame area.  The obligation on the written address is
the caller's: a store must not point into the current frame.  `ImplM.toW` lifts the older
theorems.

Spec choices and scope for slice 3:

- `:setcar` writes 8 bytes at `d - 1`, `:setcdr` at `d + 7`, `:obj-set` at `o + 8*idx + 7`,
  `:aset` at `o + (i << 2) + 7`; `:store` writes the low 1, 2, 4 or 8 bytes of the value at
  the address word (raw, no untagging: the front end shifts).  All but `:aset` keep the flags.
- **Not covered: the generational card barrier and the shared-store guard.**  The templates
  are generated with neither label in the translator state, which is what bare x64 and the
  barrier-exempt functions emit.  The hosted CLI's stores end in the inline card mark; that
  tail is a later slice.
- No faults, as in slice 2: a store to an unmapped address is not expressible.

## Slice 4: allocation and GC checks (2026-12-16)

`:cons :alloc-cons :alloc-obj :alloc-array :alloc-string :alloc-u8 :alloc-f32 :gc-check
:gc-check-n :gc-check-r`: 9,999 templates (every register pattern; `:alloc-obj` of 0, 1, 2, 3,
14, 15, 16 slots; `:gc-check-n` of nine sizes; the checks with and without a heap-exhausted
routine).  Run from the `:cons` fix (modus branch `x64-cons-vr`, a498715c): all byte-identical
to the Lean emitter, none wrong over 10 seeds.  Main d89ca2bb: all 130,967 templates of
slices 1-4 byte-identical.  Against main d88a12b3 only bug 16's 140 differ.
Census of the x64 CLI build at d88a12b3: no site of bug 16.

| # | what | templates | in the build | status |
|---|------|-----------|--------------|--------|
| 16 | `:cons` with the car spilled and the cdr in VR: the car is loaded into RAX before the cdr is stored from it, so the cdr becomes a copy of the car | 140 of 8,000 | no (0 sites) | fixed on main with the audit below, d89ca2bb (the cdr is stored first) |
| 17 | `:gc-check-r` takes `count * 8 + 32 + VA` mod 2^64 and compares signed: a negative or huge count passes the check | (the count, not the template) | yes: `(make-array n)` with n = -1 made a vector of length 2^56-1, with n = 2^61 one of length 0 | the front end must bound the count (`gcCheckR_room`'s hypothesis); fixed on main, d89ca2bb (every run-time count is checked to be below 2^56; same one-instruction test as before) |
| 18 | `:alloc-obj` and the vectors build through RAX: VR is lost unless it is the destination.  `:cons` and `:alloc-cons` lose it only when an operand or the destination is spilled | by design | yes | clobber set `kalloc` |
| 19 | `:gc-check-n`, `:gc-check-r` compute in RAX: VR is lost (kept when it is the count and the check goes on) | by design: only emitted before an allocator that loses VR anyway | yes | clobber set `kvr` |

What the theorems say.

- `cons_impl`, `allocCons_impl`, `allocObj_impl` (`Proofs/Alloc.lean`): `ImplW`, as for stores.
  The bytes from VA up to the new VA must be outside the frame's scratch.
- `allocVec_impl` (`Proofs/Vec.lean`): the four vectors with a run-time count.  These contain a
  loop, so the claim (`ImplWP`) is from the states where the spec defines a result: count below
  2^56 (it must fit the header) and end address below 2^64.  It includes that the loop ends.
- `gcCheck_impl`, `gcCheckN_impl`, `gcCheckR_impl`, `gcCheckR_vr` (`Proofs/GcCheck.lean`): a
  check that goes on reaches the end of the template, one that does not reaches the `call` of
  the collector, with the same MVM state (`Res.gc`).  The second check is proved from any state
  the collector returns.  `:gc-check-r` on VR calls the collector with the count pushed.
- `gcCheck_room`, `gcCheckN_room`, `gcCheckR_room`: a check that goes on leaves room for the
  allocation it precedes (`VA + size < VL`), provided the sum does not pass 2^63.  This covers
  `fuse-gc-checks`' choice of kind for each allocator, `:alloc-f32`'s over-estimate included.

Spec choices and scope for slice 4:

- The result register is never VA itself (`Op.ok`: d ≠ 17).
- `:alloc-cons` leaves the two words as they were, `:alloc-string` its elements: the spec says
  so, rather than calling them undefined.
- **Not covered: the object-start and cons-kind bitmaps.**  The templates are the translator's
  with the bitmaps off.  A build with the generational collector (the hosted x64 CLI) also emits,
  after the header store, code that sets the object's start bit, and for a cons a `call` of the
  cons-kind setter.  Those forms are slice 5; what the bits are is item 54 of the plan.
- The collector itself, and the heap-exhausted routine, are not modelled: a run ends at the call (`Runs.gcEnd`), or goes on
  from what the outside says the collection did (`Runs.gcGo`, item 43 of the plan).  The routine no longer always ends the process:
  if the object only does not fit below the budgeted limit (3e8db547), it moves R14 up and goes back to the allocation.  That is proved of the machine (`Site.n`, item 92 of the plan), apart from `Runs`:
  the limit in the answer of `gcGo` stands for the one after the whole check, and no theorem joins the two.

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
  `fetch-li-value`, which computes floor(W/2) on the assumption that W is a fixnum's word.
  Every later op then sees W - 1 (all 107 wrong ALU/mov/shift/compare results trace back to
  it).  No front end emits one: a count of every `:li` in the x64 and i386 CLI builds (508k and
  494k) and in a sample of runtime compiles found none.  **Fixed** on modus branch
  `interp-li-odd` (2905a34a, on main since 2026-12-16, gated).
- **I3. `:neg` of an odd word with |w| ≥ 2^62 loses the top bit** (the result is 2^63 off), 8
  cases, hidden by I2 until that was fixed.  The arm shifted the word left and back.  **Fixed**
  on the same branch (d88a12b3).  With both fixes the 4,000 vectors agree on every op but
  `:cmp`/`:cmp-imm` (I1), and 8 cases signal instead of 5: three `:cmp` operands that had lost
  bit 0 now reach the type check as the odd words they are.  The vectors were run on x64 only;
  i386 is covered by the branch's `test/interp-li-odd-word.lisp`.  The same shift is in the
  interpreter's `mul64lo`/`mul64hi`/`acc128` arms, which nothing emits: not fixed.

(The table above is the interpreter at c1aa98b7, before both.)  `gen/interp-vectors.txt` is the
interpreter at fbc7a4ca, the same 4,000 cases: none signals, `:cmp` agrees on every word, and
19 differ, each a `:cmp-imm` with an odd immediate (I1).

On fixnum words the interpreter also agrees with the spec where the x64 template does not:
`:shl` by 64 and up gives 0 (bug 4 above).

## Found while reviewing the operand audit (outside the proved slices)

20. `itof`, `ftoi`, `fcmp` and the `sap-*` ops use RCX and RDX (V5, V6) as temporaries and do
    not save them, but V5 and V6 are ordinary compiler temporaries and can hold a live value.
    `(svref w (+ i (setf (car (cdr v)) (%float-to-int x))))`, compiled, keeps the cons in V5
    across `:ftoi` and then stores through the clobbered register: a memory fault on x64, the
    right answer on i386.  Reached only through the internal `%float-from-int` /
    `%float-to-int`; an IR scan of the hosted CLI found no baked site with V5 or V6 live.
    Fixed on main, d89ca2bb (saved and restored); `test/v5v6-float-sap.lisp`.

The audit itself (all on main, d89ca2bb) fixed the same kind of bug as 16 in ops no slice
covers yet: the element ops with the array or value in VR, `atomic-xchg`, `mul64lo/hi`,
`mul26lo/hi`, `acc128`, the bulk moves, float arithmetic, `sap-*`, `io-read/write`, and the
overflow calls of the checked arithmetic.  Afterwards every template was run in an emulator
with a distinct value in each register and spill slot: no op changes one that is not its
destination, apart from VR (the scratch register) and what calls and context switches change
by contract.  `ldb` of 32 bits or more had a truncated mask; nothing emits it.

## Found in slice 7

21. `:write-barrier` is a stub (one NOP), but with the object in a spill slot (V9-V15) the
    x64 arm loaded it into RAX first.  RAX is VR, and `compile-set-car`/`compile-set-cdr`
    (every `(setf (car x) v)`, `(setf (cdr x) v)`) leave the value in VR when they emit the
    barrier on the cell temp: eight nested `(setf (car ..))` returned a cell instead of 42, and
    the spilled cells held the next cell.  Not in the hosted CLI image (all 2,042 barriers are
    on register vregs); the spec treats the op as `Ins.skip` and leaves the spilled form
    unspecified until the fix lands.  Fixed on main c1faeb57 (2026-12-22; x64 arm emits
    only the NOP); `test/x64-write-barrier-spilled.lisp`.  The other translators shift in a
    scratch register no vreg maps to, or emit nothing.

22. (aarch64, found by its proofs) `:shl`/`:shr`/`:sar` by an imm ≥ 64 use the count mod 64
    (the UBFM/SBFM fields are masked): bug 4's class, on all three shifts.  Being fixed there.

## Found in the coroutine proof

23. An exit past the `handler-case` in `%co-entry` ends the whole process: `memory fault (SIGSEGV) with no handler armed ... pc #x0`,
    exit 70.  Two programs reach it on 160d7a6b (2026-12-24): a coroutine that signals a condition whose `:report` signals an error, and
    one that does `return-from` to a block of the code that created it.  `%with-computation-state` is a LET of specials, so the compiler arms a
    handler that undoes the bindings and longjmps again; a coroutine's window has no handler further out, and the model has no rule for
    that longjmp.  **Fixed on modus main 154407be** (2026-12-24): the function runs in `%co-run`, whose handler takes every condition and
    every exit, reports it, and gives NIL as the coroutine's value; the report's own errors are contained (`%contained`).

## Found while the proofs were moved (2027-01-01)

28. **A value in VR is lost beside a spilled temporary.**  On x64 every operation on a temporary in a frame slot (V9 and up) goes through RAX, which is VR.  The compiler leaves a call's result, or the left operand of an inline comparison or sum, in VR,
    and then takes such a temporary back.  A comparison holds two temporaries while it compiles its left operand, so three inside each other are enough: `(= (if (= (if (= (if (f x) 1 0) a) 1 0) b) 1 0) c)`, compiled at run time, takes `f`'s NIL for true.  A `return-from` that discards pushed values
    has the same fault.  It is so at 486a5fd9 and at 5d3306ff.  In the CLI's own code there are four such places at 5d3306ff, and none at 486a5fd9: the failure of `%MVM-INTERPRET-1`'s index checks (`%emit-index-check`), where the value should be NIL.  `imgcheck`'s report of reads without a known value has them.
    The translator does what the spec says: its `pop` leaves VR unknown there.  So this is outside what is proved, the compiler's side.  Fixed by the commit "compiler: a value in VR is not overwritten by the spilled temps around it" (2027-01-01); `test/vr-spilled-temps.lisp`.

## Found in the kernel's instructions (2027-01-02)

29. On bare metal `trap #x0531` (pages for code made at run time) adds the size to the region's next free byte and compares the sum with the region's end.  A negative size makes the sum wrap, and the trap then answers as if there were room.  The spec says just what the code does (`stepTr`, `.pageB`).
    The kernel has seven such places, six of them for the JIT and one for the collector's bitmap.  That no size there is negative is not proved.  Open.

## What the proofs over collections take from the collector (2026-12-25)

No bug here: these are the places where the theorems say less than the system does, or ask something of the collector that is not proved.  Plan items 43 to 45 have the whole of it.

- The collector's entry address is a parameter (`Gca`), and `imgcheck` finds that every GC check of the image calls that one address and nothing else does.
- `Moved` is what is asked of a collection, from the words the spec knows on the running stack and three roots in low memory.  It describes conses, vectors, symbols and closures, not objects of raw data.
- A reached word that has a pointer's tag and the address of a marked object of that kind is a reference to it.  An untagged number that matches a mark is changed by a collection, and the theorems say so: "Words that look like pointers", below.
- The collector also scans the stacks and binding stacks of coroutines that wait.  The theorems do not say so: what only a waiting coroutine holds is not promised to it.
- A check that asks for more room than a collection left ends the run in the spec.  In the image it does so only if the space has no room: below the space's own limit there is a budget, and the heap-exhausted routine moves that (`docs/collector.md`).  Proved of the machine: item 92 of the plan, and while other threads run item 93.  It asks that a count, as it is after the collection, is none that wraps (`Site.r`, `Site.v`); the first question asks the same (`slt_room`).
- Read against the collector's code on 2026-12-25: `docs/collector.md`, with bugs 24 to 27, all fixed on modus main ca60bbe8.
- The proof of the collector's root scan (`roots_ok`) is for one thread that runs.  Others may be stopped, and their stacks, values, bindings and regions are roots (items 85 and 86 of the plan); that they write nothing meanwhile is asked there, and no longer of `body_ok` and `Amid.coll` (items 87 to 89).  There is no old space.
- The proof of the rest (`coll_ok`, first root to return) has two ends: the collector returns, or what can be reached (`Geo.P`, any set closed under the objects' words that has the roots') is not below the new limit, and the process writes "heap exhausted" and ends with 137 (`CollFull.lean`).  It asks that there is room for the copies, up to `Geo.te`, which may be beyond the end of the space (`Wf.room`): the collector looks only when all is copied.
- `Moved` follows from that (`coll_moved`) if the marks are right (`Mks`): each is that of an object, and a cons mark is only where a start mark is.  The allocations keep them so (`Mks.op`, item 54 of the plan), and so do the coroutine proofs'
  own programs (item 55), which also know that each object they use is marked (item 57).
- From the call to the return the collector is the step the coroutine theorems take (`called_swept`), if at the call it is as `Called` and `Ent` say: threads are in use, but any other is stopped and none collects.  That theorem has nobody else write while the collection goes on; from the end of the wait to the release this is proved also with the others writing their own words (`body_among`, item 87 of the plan), and with their machines running beside it (`Amid.coll`, item 89).  With other threads that run at the call it is `call_ret` (item 90), next.  The entry's other ways are not proved: an arena with no room for another chunk, and a process that has not used threads.  Two ways that collect nothing are proved apart from this (item 70 of the plan): a full slice of the lock arena is given a new chunk (`refill_ok`), and a limit that a poll took away (R14 is 0 then) is put back (`limit_ok`), or if that does not let the program go on, the entry collects as from any other call (item 71).  The coroutine theorems do not use them.
- `call_ret` (item 90 of the plan) is a collection by the first thread, from its call to its return, while others run.  What it asks and does not prove:
  - The first thread has region 0, and only it collects there; the other threads, those that have not begun included, are there from the call to the return.
  - Nobody else writes the words that the first thread counts on in the entry: its frame and stack, its window's word 0x10005628, the region's words in the low page, its size 0x10000050 included, and 0x10000EE0, which counts the threads that collect.  So another thread does not collect a region of its own meanwhile.  A program that runs writes none of the handshake's words; one in a safe region writes only its stack, below the SP that it has published.
  - Whenever the others have stopped, the heap as it is then is one that the collection takes (`Cld`).  What the others did before that is the user's to show: the theorem gives how it came to that from the call (`Fro`; at each step each thread is where the model has it, and the first writes none of the others' own words: `Mid`), and that the first thread's words are as at the call.  For a thread that goes in and out of safe regions it is shown (`Io.Inv.rest`, item 94), and for one that comes to the collector's entry and parks (`Prk.Inv.rest`, item 95).  The first may store what it likes in its frames and in the objects of its region until it stops, and the heap need not be known at the call (`Rcx.Vary`, item 97); in the worked examples it makes no new object, and both threads stop with the same frame and frontier each time.
  - From the return to the end of the check that called it, `CallT.n`, `CallT.r` and `CallT.v` go on (item 93).  They ask besides that nobody else writes a count that is in memory, that it does not wrap, and that the return address does not look like a pointer to an object.
  - It says that the thread always has a step to take until it returns, not that it returns: another thread that never stops keeps it waiting.
  - That the coroutine theorems hold with other threads does not follow: they take the collection of `called_swept`, with nobody else.
- R12, R14 and R15 are not scanned: what they hold must be no pointer to an object.
- The coroutine theorem for the real machine (`co_real'`, item 62) asks where the collector's things are, what is in the words that do not change, 288 bytes set aside below each stack, and that the words above a stack's top point to nothing, of the memory the program starts in only.  It says that the coroutines come to the end their spec has, or that at one of the calls the heap is too full and the process writes so and ends (`Sys.Out`, item 73).  Of where things are it also asks (`Site.room`, item 74) that above each of the two spaces as many bytes are free, and covered by the bitmaps, as the lock arena can hold; modus lays its heap out so since bdb707f6 (`%RT-ARENA-SLACK`).  Of a single call of the collector it asks nothing.  Of the user's code it asks that no word it hands over (what it returns or sends to a coroutine, and the condition it signals) looks like the mark of a copied object: low four bits all 1, and an address the bitmaps have a bit for (`Nf`; item 72).  No Lisp value has those low bits.  It is about one thread: no other runs, and no slice of the lock arena is in use.
- The word that stops the threads (0x10000FC8) is written by the collector though the coroutines count on it.  It is 0 at the call and at the return, and the theorems say no more of it.

### Words that look like pointers

The collector has no types to go by.  It looks at each word of the registers it saves, of the stacks, of the binding stacks and of objects with tagged words, and decides from the word alone.

**The test** (`Isp`; the code that makes it: `CollScan.lean`).  A word is a reference if all of this holds:

- its low four bits are 1 (a cons) or 9 (another object);
- its address is in the space being emptied (or the lock arena);
- the start bitmap has a mark at that address;
- the cons bitmap says the same kind as the tag.

**What happens.**

- *No match*: the word stays as it is.  A number that only looks a little like a pointer is harmless.
- *Match*: the object is copied, and **the word is rewritten to the copy's address**.  If the word was a number, the program's number has changed without a sign, and the object is kept though nobody holds it.
  The second is only waste; the first is a wrong result.

**Which words are at risk.**  Fixnums never: their low bit is 0.  Characters and NIL: not at an address where objects are.  Only raw words are: what `:load` gives, addresses, the bits of a float, limbs of a big number, and only
if one is in a scanned register, a frame slot, the stack or a tagged-word object *when a collection starts*.  R12, R14 and R15 are not scanned, nor is what is inside objects of raw data (strings, bignums, byte vectors, float boxes).

**How likely.**  A match needs an odd value which, less its tag, is the address of a live object: for random 64-bit words next to impossible with a heap of a few gigabytes.  The words to fear are not random: addresses the code computes itself, such as a
raw pointer into an object, or a stale one to an object that has moved.  modus lowers the risk by giving raw slots a form with low bit 0 (`runtime/tags.lisp`, `mvm/float-slot-overrides.lisp`) and by
the second bitmap, which rejects a word of the wrong kind.

**What the proofs say of it.**  Nothing is asked of the words in the places that are scanned.  `Moved` is about the words that match a mark, as the collector is: a pointer is a word with a pointer's tag and the address of an object that is marked, of the kind the tag says
(`PtrC`, `PtrO`, of the objects `mkO`).  Such a word becomes the copy's address, whether the program meant it as a number or not; every other word stays as it is, whatever its tag.  So the theorems hold for a program that makes such a
number, too, and say what happens to it.  Up to 2026-12-27 they had the premise `Aims`, that no program does (plan item 57).  The coroutine code's own numbers stay as they are: the proofs show it by their low bits.

**What would make it smaller.**

1. A check over the image: no raw value is live in a scanned place at a `:gc-check` or a call.  It needs to know which registers hold raw values, which the MVM does not say; the compiler would have to tell.
2. Pin what a register or the stack refers to, and never rewrite that word (a mostly-copying collector; modus has `MOSTLY-COPYING-GC-DESIGN.md`).  Then no number there is ever changed, and the worst case is an object kept too long.
