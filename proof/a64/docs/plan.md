# Plan

## 0. What carries over from mvmproof, and what doesn't

Carries over unchanged: the MVM spec (`Mvmproof.Spec`: the state `S`, `Op`, `step`, `Res`,
`Op.ok`) and the method (generated templates, a Lean emitter checked word for word, one theorem
per template shape).

New for AArch64:

- **The machine model.**  32-bit fixed-width words.  Flags are NZCV.  x0-x30, with register 31
  meaning SP or XZR depending on the instruction.  Templates use 64-bit (`sf=1`) forms.
- **The register map** (`*a64-vreg-to-phys*`):

  | vreg | phys | | vreg | phys |
  |---|---|---|---|---|
  | V0-V3 | x0-x3 | | V14, V15 | spill: `[x29, #L-48]`, `[x29, #L-56]` |
  | V4-V8 | x19-x23 | | VR | **x0** (same as V0) |
  | V9, V10 | x6, x7 | | VA, VL, VN | x24, x25, x26 |
  | V11, V12, V13 | x4, x5, x8 | | VSP, VFP | sp, x29 |

  `L` is `*a64-locals-bytes*` (a per-function value; the templates are generated with the
  default 1024, so the slots are at x29+976 and x29+968).  x29 points at the bottom of the
  locals region, so the offsets are positive and scaled (`ldr x16, [x29, #976]`).  The scratch
  registers are x16 and x17.
- **VR and V0 share x0.**  The spec keeps them as two vregs, and no state where they differ can
  be represented.  So representation is per clobber set (mvmproof's `VRep k`), with the rule
  that at least one of V0 and VR is in `k`.  A template that writes V0 kills VR and the
  reverse.  The compiler must never rely on both: that's a front-end obligation, recorded here
  and checked later against real images.
- **The slot cache.**  `*a64-slot-cache*` remembers which frame slot is already in which
  register across instructions in a block.  It is flushed at labels and by most opcodes.  The
  generator flushes it before every template, so slice proofs are about cold-cache templates.
  A warm cache changes `obj-ref VFP` (frame-slot) templates, so the image check (later) must
  model it or flush points must be shown.
- **Flags.**  The spec's `cc` (eq, lt) is Z and N≠V after `cmp`/`subs`.  `v` is V.  The
  branches are `b.eq/ne/lt/ge/le/gt/vs`.  Check which templates leave NZCV alone (a spill
  `ldr`/`str` does; `mov` via `orr` does).

## 1. Slice 1: the heap-free core

The same opcodes as mvmproof slice 1: `add sub adds subs band bor bxor mov neg inc dec shl shr
sar cmp test cmp-imm test-imm li br beq bne blt bge ble bgt bvs bnull bnnull`.

Steps:

1. Generate `gen/templates.txt` (all 20 slice registers; immediate classes for `li`,
   `cmp-imm`, `test-imm`, shift counts 0-255).
2. `A64.lean`: decode and execute the instructions that appear (the histogram of
   `gen/templates.txt` lists them).  Expected: ADD/SUB/ADDS/SUBS (shifted reg, imm12), AND/ORR/EOR
   (shifted reg; logical immediate for `test-imm`), ANDS, ORR-as-MOV, SUB-from-XZR as NEG,
   UBFM/SBFM as LSL/LSR/ASR, MOVZ/MOVK/MOVN, LDR/STR (unsigned offset), B, B.cond, CMN.
3. `Emit.lean`, plus `tmpltest` against `gen/templates.txt`.
4. `Proofs/Rep.lean`: `vget`, `VRep` with the V0/VR rule, `FlagsOk` over NZCV, `Frame`.
5. One theorem per opcode family, then `slice1` collecting them.

**Done (2026-12-22).**  Files under `lean/A64proof/Proofs/`:

| file | proves |
|---|---|
| `Dec` | every encoder decodes back (objdump agrees on all 48,279 words) |
| `Word`, `Seg`, `Rep`, `Ops` | word arithmetic, code segments, the representation, one-instruction steps |
| `Alu` | `add sub adds subs band bor bxor` |
| `Unary` | `neg shl shr sar inc dec` |
| `Cmp` | `cmp test`, and `br beq bne blt bge ble bgt bvs bnull bnnull` |
| `Move` | `mov li`, including the general MOVZ/MOVN + MOVK `load-imm` |
| `CmpImm` | `cmp-imm` (CMP #i, CMN #-i, or via x17) and `test-imm` (TST #bitmask, or via x17) |
| `Slice1` | `slice1`: all of the above, collected |

Each theorem has one of four forms: `Impl` (writes a register), `ImplC` (sets `cc`), `BImpl` (a
conditional branch: the template is a prefix then `b.cond c`, and `c` holds exactly when the
spec jumps), or the unconditional `b`.

## 2. Slice 2: heap reads and type tests

`car cdr obj-ref aref load obj-tag consp atom obj-subtag array-len`.  **Done (2026-12-23).**

| file | proves |
|---|---|
| `Seg` | `Seg` now says "in some number of steps", so a template can jump forward inside itself |
| `Heap` | the new instructions, `seg_bif`/`seg_skip` (internal jumps), `MemRep` (the MVM's memory is the machine's outside the spill slots), `seg_rrB` (the arm around a body) |
| `Reads` | one theorem per op, in the form `ImplH` |
| `Slice2` | `slice2`: all of them, with the vregs each reads and writes |

`consp` and `atom` also use x9, x10 and x14, and read NIL from VN (`Op.ok` rules out VN as the
destination).

## 3. Slice 3: heap stores

`setcar setcdr obj-set aset store`.  **The plain stores: done (2026-12-23)**, `Proofs/Stores.lean`,
form `ImplW` with `slice3` collecting them.  A store's bytes must be outside the spill slots.  The
templates are generated with `*a64-card-barrier*` NIL and no TLS window.

## 4. Slice 4: the write barriers

**Done for one thread (2026-12-23).**  Around each tagged store, a build with threads has the
shared-store guard (value and target to x10/x11, load the gate at `#x10000DB8`, `cbz` past a
`bl`) and the card mark (load the card table's address from `#x10000CE0`, `cbz` past a `bl`).

| file | proves |
|---|---|
| `Card` | CBZ BL RET LDP LDRW STRB; `Reach` (a run from a fixed place: calls, returns, loops); the marking routine from `common2` to its `ret` |
| `Barrier` | the routine's entries, the call and return, both gates, the store and the mark together |
| `BarrierOps` | each of the four stores, and `barrier_impl` |
| `Marked` | `slot_marked`: the slot's own card is marked |

What the theorem needs of the rest of the system:

- `BarOk`, which it also keeps: x18 is the convention base, the guard's gate is 0, and the card table is
  apart from the words that describe it and from the frame's spill slots.
- `Linked`: the mark's `bl` goes to the right entry of a copy of the routine.  The image check has
  to show this for every site.
- The spec's flags survive `setcar setcdr obj-set`; the machine's do not when the table is on.  The
  theorem gives `s'.clobber`, so no branch may use flags from before a tagged store.
- x30 is lost.  The translator says every function saves it in its prologue; the calls-and-frames slice
  has to show it.
- `slot_marked`: cons pointers have tag 1, and the area's start is 16-byte aligned.  512 is not
  promised (a semispace's size is not a multiple of it) and not needed.

**Not covered:** the guard's routine, which runs once a second thread has started.  It needs a spec for
its refusal (a trap) first.

## 5. Later

As in mvmproof: allocation, GC checks, calls and frames, then a whole-image check
(`Placed`) of the hosted AArch64 CLI.
