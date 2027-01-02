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

**Done for one thread (2026-12-23); for more, section 22.**  Around each tagged store, a build with threads has the
shared-store guard (value and target to x10/x11, load the gate at `#x10000DB8`, `cbz` past a
`bl`) and the card mark (load the card table's address from `#x10000CE0`, `cbz` past a `bl`).

| file | proves |
|---|---|
| `Card` | CBZ BL RET LDP LDRW STRB; `Reach` (a run from a fixed place: calls, returns, loops); the marking routine from `common2` to its `ret` |
| `Barrier` | the routine's entries, the call and return, both gates, the store and the mark together |
| `BarrierOps` | each of the four stores, and `barrier_impl` |
| `Marked` | `slot_marked`: the slot's own card is marked |

What the theorem needs of the rest of the system:

- `BarOk`, which it also keeps: x18 is the convention base, the guard's gate is 0 (since section 22 any value), and the card table is
  apart from the words that describe it and from the frame's spill slots.
- `Linked`: the mark's `bl` goes to the right entry of a copy of the routine.  The image check has
  to show this for every site.
- The spec's flags survive `setcar setcdr obj-set`; the machine's do not when the table is on.  The
  theorem gives `s'.clobber`, so no branch may use flags from before a tagged store.
- x30 is lost.  The translator says every function saves it in its prologue; the calls-and-frames slice
  has to show it.
- `slot_marked`: cons pointers have tag 1, and the area's start is 16-byte aligned.  512 is not
  promised (a semispace's size is not a multiple of it) and not needed.

The guard's routine, which runs once a second thread has started, is section 22.

## 5. Slice 5: allocation and the GC checks

**Done (2026-12-23).**

| file | proves |
|---|---|
| `Bits` | the collector's mark routine (19 words, `BR x15`) and its call site; what a mark changes |
| `Alloc` | the straight code: conses, fixed-size objects, moving VA, the spill store |
| `Vec` | the zero loop, the word and packed vector templates, the size arithmetic |
| `AllocOps` | each allocator against the spec, `alloc_impl`, and that the bits are set |
| `GcCheck` | the three checks, `check_impl` |

What the theorems need of the rest of the system:

- `LinkedA`: each site's `B` goes to a copy of the right routine (start bit, then cons bit).  For the image check.
- `GcOk`, which `alloc_impl` also keeps: x18 is the convention base; the bitmaps' bytes (`C`), the three config
  words and the frame's spill slots are apart; every place an object may start (`H`) has its byte in `C`.
- The new object lies outside all of those, its start is 16-byte aligned, and VA's vreg is live.  The spec
  allocates without a check, so this is what a GC check before it has to give.
- The bit theorems need the two bitmaps' bytes for the object to be different.
- `check_impl`: the end asked for, the limit and (for a run-time count in fixnum form) the count are below 2^63.
  The template compares unsigned and shifts with LSR, the spec signed and with SAR.
- After a failed check the machine is at the trampoline with x30 at the word after the check.  It is not
  run again, so the trampoline must return only when the object fits.  Not proved.
- `alloc_impl` gives memory equal to the spec's except at `Loose` bytes.  To chain ops, those go into the
  set of bytes the program may not read before it writes them.

## 6. Slice 6: calls and frames

**Done (2026-12-23).**

| file | proves |
|---|---|
| `Frame` | the words: prologue, teardown, push, pop, frame slots, calls |
| `SpCode` | the SP instructions; the prologue and the teardown as straight code |
| `Act` | `ARep`: the machine in a function's activation.  Each frame op keeps it (`emitF_impl`) |
| `Entry` | into a function (`prologue_ok`), out of it (`ret_ok`) |
| `Lift` | every op of slices 1-5 in an activation (`op_ok`), the branches (`br_ok`) |
| `Program` | `Runs`, the spec of a program; `Placed`, the program in memory |
| `Call` | `runs_ok`, `function_returns` |

- It settles x30: the prologue saves it, the epilogue restores it, and nothing between relies on it.
- `Runs` gives each function what its frame and its pushes need of the stack, so there is no overflow.
- A run through a tail call, a failed GC check, or an op the spec lacks has no meaning yet.
- `Placed` is a hypothesis about a build.  Section 7 shows it for one.

## 7. The whole image

**Done (2026-12-23)** for the hosted AArch64 CLI built from modus 80c5cfd5: `PLACED`.

| file | does |
|---|---|
| `Cache` | the slot cache: `CInv`, that every op keeps it, slot reads through it; the merged bounds check (`bchk_ok`); NOPs |
| `Program` | `Ins`, with the merged check and instructions the spec lacks (`other`); `Placed` with the cache and padding |
| `Check` | `Img`, `placedB`, `placedB_sound` |
| `ImgCheck` | the program: reads the dump, runs `placedB`, counts, `--flow` |

- The check also covers the `Linked` sites (card marks) and `LinkedA` sites (mark routines): their branches
  are compared with the words of the routines' real places.
- `other` instructions take their place in the image, but `Runs` stops at them.
- Cold calls were `other` here; section 10 has them.

## 8. Slice 7: the opcodes without a spec, first part

**Done (2026-12-23).**  mvmproof's pin is now c7f2a1c2 (its slice 7r), for `TOp` and `stepT`.

| file | does |
|---|---|
| `Ext` | `XOp`: for each opcode the words, the meaning, what it reads and touches, when it may run |
| `ExtBase` | the new instructions (`mrs tpidr_el0`, `dmb`, `add` with ASR), the thread window's address, `ImplX` |
| `Ext` (Proofs) | a lemma per opcode, and `emitX_ok` |

- The machine has TPIDR_EL0 (`A.tp`), which no instruction here writes (`run_tp`); a run's thread window is `Env.fs`.
- The widths of `load` and `store`: bit 2 is the thread window, bit 3 (a convention-region address) changes nothing.
- The slow ways (`yield`'s stop, the overflow call) are outside: `XOp.pre` says when an instruction goes the other way.

## 9. Slice 7, second part: multiply, divide, `add-imm`, the closure environment

**Done (2026-12-23).**

| file | does |
|---|---|
| `MulDiv` | the new instructions (`madd msub smulh sdiv`, `subs` with ASR, `add`/`sub` with LSL 12) and the arithmetic |
| `Ext` (Proofs) | `arith_ok`, `mulc_ok`, `addi_ok`; `setCenv_seg`, `getCenv_seg` |
| `Act`, `Entry` | `ARep` and `Entry` hold x27 when the environment is known; a call hands it to the callee |

- `div` and `mod` give SDIV the tagged words.  The tag's factor of two cancels only when both words are fixnums, so
  `XOp.pre` asks for that, and for a divisor that is not 0.
- `mul-checked` is the spec's `mul` when the product fits; SMULH's word is then the sign of the low one (`mul_fits`).
- As in mvmproof, the caller's environment is unknown after a call.  (x27 is in fact restored.)  That costs
  nothing in the CLI: each of its 416 `get-cenv`s is on its function's way in.  392 have a call before them in the code, all
  in the argument count's error arm, which returns; no function sets the environment before it reads its own.

## 10. The shared cold calls

**Done (2026-12-23).**  20,824 places, 627 stubs.

| file | does |
|---|---|
| `Program` | `Ins.cold`; `Line`, the instructions around the call; `Runs.cold`; `stubT`, a stub's words |
| `Cold` | the site, the stub's push and pop of x15, `line_ok`; `Line.app`: words under its own do not change a line |
| `Call` | the case in `runs_ok`; `call_ok` now lets the callee know less of the caller's pushed words than the caller does |

- In a run the stub's word is unknown (`none`) to the callee.  The proof knows it: it is the way back, and the callee
  returns the caller's stack as it was (`Ret.up`).
- There is no template file for these.  `imgcheck` compares every site and stub with the emitter's words, and the
  stubs' 6,682 distinct words decode as objdump says.

## 11. Setjmp, longjmp, clear-handler

**Done (2026-12-23).**  Traps 0x510 (877 places), 0x511 (1,281) and 0x512 (1,228).

| file | does |
|---|---|
| `Handler` | the three traps' words, and the push and pop routines behind the program |
| `Win` (Proofs) | `Win fs L M`: the handler stack in the thread's window holds the list `L` |
| `Handler` (Proofs) | the two routines (`push_ok`, `pop_ok`), and x30 kept in the thread's word around their call (`keep_ok`) |
| `Trap` | `setjmp_ok`, `clear_ok` |
| `Jump` | `longjmp_ok`: the machine where it lands (`Fly`, `Thr`); `land_ok`: the owner's activation after the landing's words |
| `Program` | `End`, the two ways a run ends; `arm`, `land`, `kLand` |
| `Call` | the cases in `runs_ok`; `function_throws` |

- `L` has one more than the handlers the program armed: its first is whatever was armed before.  The three traps are the only
  instructions that write the handler stack.
- At a landing SP and x29 are the setjmp's, VR is T, V4-V8 are unknown, and V14, V15 and the slots are as the owner left them.
- V9-V13 come back from five words of the frame, which are slots 256+v of `Act.slot`.  A function's setjmps share them, so after an
  inner setjmp the outer handler gets the inner one's.  `land` says just that.
- `Runs` gives no meaning to a setjmp with 170 handlers armed, or to a longjmp when the program has none armed.  A longjmp made by the
  signal handler (a memory fault) is outside, as it is not an instruction's.
- There is no template file for these.  `imgcheck` compares every place and both routines with the emitter's words, and their 3,560
  words decode as objdump says.
- `imgcheck --flow` counts the handlers each function arms.  In the CLI every function that returns has cleared its own.

## 12. The arguments of an `&rest` function

**Done (2026-12-24).**  Trap 0x530, 434 places, the same 19 words in each: every function that has it has a frame of 128 slots.

| file | does |
|---|---|
| `Handler` | the words, `copyT` |
| `Copy` (Proofs) | the 32-bit `cbz`, the loop (`copy_loop`), the trap (`copy_ok`) |
| `Act` (Proofs) | `ARep.arg`: one argument in its slot, also for `frame-enter`'s copies |

- The meaning is mvmproof's: `enterSlots`, with `copyN` of the nargs dword.  Only the flags are lost, where x64 loses four vregs.
- A slot whose argument the caller did not push holds a word the program does not know.
- `Runs` asks for a count under 2^31 (`docs/divergence.md`), and for slots enough for what is copied.

## 13. System calls

**Done (2026-12-24).**  Traps 0x300 (275 places), 0x502 (133), 0x50B (33) and 0x500 (24), each with the same words at every place.

| file | does |
|---|---|
| `Kernel` | the number table (`sysMap`, `remap`); `stepK`, `runK`: the machine with a kernel; `EvOkA`, `LogOkA`: the machine's calls against the program's |
| `Sys` | the four traps' words |
| `Kernel` (Proofs) | `GoesK`, a run with a log; `svc_goes` |
| `Sys` (Proofs) | `sys_ok`, `sysX_ok` (an exit through a system-call trap), `serial_ok`, `exit_ok` |
| `Program` | the rules `sys`, `sysX`, `serial`, `exit`, and `callX`, `callIndX`, `coldX` for a callee that ends the process |
| `Call` | `Good` and the end theorems carry the log; `function_exits` |

- The spec's calls have x86-64's numbers, which the trap's words turn into AArch64's.  The table is compared word for word by `imgcheck`;
  that it is the right table is not proved (`docs/divergence.md` 8).
- `exit`, `exit_group`, `rt_sigreturn`, `clone` and `clone3` do not come back like other calls: `Runs` goes on only after the others (`nrOkA`),
  and it ends at `exit_group`.
- V1-V3 are lost, as the arguments go in their registers.  `--flow` finds no read of them after a trap.
- There is no template file.  `imgcheck` compares every place, and the 150 distinct words decode as objdump says.
- The proof image was built from modus 10d157ca and the two fixes (branch `a64-proof-image`); since section 23 from main a3a12c59 (`a64-proof-image-2`).

## 14. The small integer opcodes

**Done (2026-12-24).**  `percpu-ref` 38 places, `percpu-set` 29, `atomic-xchg` 16, `f32-set` 5, `f32-ref` 4, `sap-addr` 2.

- The address of the CPU's words is in the thread's window (`cpuA`), so an instruction reads two places: `XOp.base` and `XOp.span`.  `Runs.x`
  asks that both are the program's memory.
- Only offsets below 32,768 that are multiples of 8 (`XOp.ok`); the CLI has no other.
- `ldaxr` and `stlxr` are a load and a store that succeeds.

## 15. An instance

`Proofs/Instance.lean`: a program of three functions, a machine state, a process and a run that meet every hypothesis of
`function_returns`, so `demo_runs` has none left.  It was wanted because mvmproof once had a theorem whose layout hypothesis nothing could
meet, and only an instance showed it.  The program calls, pushes and pops, keeps a word in a frame slot, stores and loads, writes a
character, arms a handler and is brought back to it by a callee's longjmp.  The 194 words are laid out by the same templates and pass
`placedB` in the kernel.  Run on the machine model by evaluation, apart from the proof, they do the same: 186 instructions, 126 in x0
and in the cell, one `write` of "*".  The instance has no card table and no bitmaps, so it says nothing of the `Env.Ok` clauses about those;
`function_throws` and `function_exits` have the same hypotheses but for the run's end.

## 16. Doubles

`Fp.lean`.  The V registers are a field of the machine (`A.q`).  The floating-point instructions have a type, a decoder and a meaning of their
own (`FA`, `decodeF`, `execF`) and are steps of `stepK` only, as `svc` is.  So every proof about the other instructions stayed as it was, and
`run_q` says that those leave the V registers alone.  `SegF` is `Seg` for words with both kinds.  `Here` carries `FpOk`: V2-V7 and V16-V21 hold
what the activation's `fp` says, when it says something.  `stepFpA` is mvmproof's `stepFp` with ARM's arithmetic.

The boxed forms (`FpOp.boxes`) are not in `emitFp`; they have a family of their own.

## 17. New boxes

`Box.lean`.  `BOp` is an operation that puts one word into a new object: `val` is the word, `put` the object's memory (`boxMem` is mvmproof's),
`size` its bytes.  Its words are `preB` (the word made ready), the mark's site, `postB` (the object).  The proof is in the same three
pieces: `seg_preB`, `reach_site`, `seg_postB`, and `ARep.alloc` puts them together for any such object.  An operation more is a case in each
of `val`, `put`, `preB`, `postB`.  The conditions in `Runs.b` are those of the other allocators (`Can.new`).

`Single.lean` has the square root and the conversions between doubles and singles.  The root is taken of a whole number by `isqrt`, with
`isqrt_spec` to say it is the root, and rounded once.  `fsqrt`, `fround32` and `f32-load` compute after the mark, not before; so `srcB` is the
word as the words after the mark make it, and `seg_preB` says it for any state that the mark may leave (`After`).  `Lane.lean` is what makes
no box.  An FP vreg with a single in it holds 32 bits, zeros above.

## 18. Block operations

`Block.lean` has the words, `Proofs/BlkLoops.lean` the loops (`move_loop`, `fillW_loop`, `fillB_loop`: one turn, `Turn`, then induction), and
`Proofs/Block.lean` puts together the addresses, the guard's branch, the loops and the cards (`core_ok`, `reach_cards`, `blk_ok`).  The spec
is mvmproof's `BOp` and `stepB`.  The mark enters the routine at word 116, for a range already in x10 and x11.  (Threads: section 22.)  With one thread the guard's
call is never made, so the check takes any offset there.

## 19. The clock, the flush, new pages, `%JIT-CALL`, the "safe" traps

**Done (2026-12-24).**  Traps 0x302 (1 place), 0x310 (2), 0x311 (5), 0x531 (10), 0x532 (6), 0x533 (14), 0x542 (3), 0x543 (4).

- `dsb`, `iflush`, `safe` are rows of `XOp` (`Ext.lean`), the last two with fixed words (`iflushT`, `SafeWords.lean`).  `dsb`, `isb`, `dc cvau` and
  `ic ivau` decode to the machine's `dmb`, which does nothing.  The flush's loops end if the span does not reach the last 16 bytes of memory.
- `safe` has one way: the thread table's address is 0, or the table's stop-the-world word is.  The other way talks to the collector.
- `stepK` has a rule for `mrs x0, cntvct_el0` and `cntfrq_el0`: the next answer of the list, logged as a call with a number (2^32, 2^32 + 1) that no
  system call has.  That the time goes forward is not said.
- `callTail_ok` is the part of `sysA_ok` from the `svc` on, and `pageMap_ok` uses it.  `pageBump_ok` uses `sys_back` too, with the arena's word as "the
  kernel's" bytes (`putAns`).
- `Runs.jit` runs a function of `P`.  In the CLI the callee is always code made at run time, so this says what the four words do, no more.
- There is no template file; every place has the same words, compared by `imgcheck`.

## 20. The last 39 instructions

`save-ctx` (8) and `restore-ctx` (21), traps 0x400, 0x520, 0x540 (2), 0x541, 0x544 (2), and `halt`, `cli`, `sti`.  Done 2026-12-24.

- **A switch is a question.**  `br x17`, `restore-ctx`'s last word, is not decoded; the kernel's step (`stepK`) takes it as one more question, whose
  answer (`Ans`) is the whole machine as the switch back finds it, but x18 and x28.  Going away is an end of the run (`End.away`).  It passes
  out through the callers, as a longjmp does, to the activation whose `save-ctx` the answer names, and `Runs.resume` goes on from there.  The callers it
  passes may have armed no handler of their own (`B.hd = B.hd0`).
- **The window is a function of the log** (`tpW`): set by trap 0x541, or as the last switch back found it.
- **The signals' structures** lie in the function's own stack, which the program's memory does not show.  The log has calls with numbers of its own,
  with the words for arguments (`sigCall`, `altCall`), and `SetIs` reads the machine's structure at the pointer it passed.
- **The end** (`End.stop`): the machine is at the word, no step of the model follows.  A `restore-ctx` may also end a run so (`restoreOff`).
- The words of the templates are in the image only with Vq = V4 and V16; for the other registers they were not compared.

## 21. The slow ways of the checked arithmetic and of `yield`

Done 2026-12-24.  `Slow.lean` has the words and the meaning, `Proofs/Slow.lean` the machine, `Runs.slow` (with `slowT`, `slowX`, `slowA`) and
`Runs.pollS` the rules, `Placed.gen` and `Placed.stw` what has to be in memory.

- Each of the 11,715 `add-`, `sub-` and `mul-checked` sites has its own tail behind its function, 19 words of one shape; all of one
  opcode call the same function of the program (`GENERIC-ADD` and its siblings, by address and not by their call pad).  `Prog.gen` names the three.
- To the callee it is a call with Va and Vb in V0 and V1 and two unknown words pushed.  To the caller it is an instruction that changes Vd, and VA, VL
  and VN, which are the callee's: x0-x3 are pushed and popped, V4-V15 the callee keeps.  That needs the bytes above SP as they were, so `call_ok'`.
- What the callee returns is Vd, whatever it is.  That it is the sum is a statement about `GENERIC-ADD`'s bytecode, not about the translator.
- `yield`'s 10,075 tails are all the clamp (29 words): VL is put by in the active region's block, doubled, and becomes 0, so the next check of the
  allocation limit calls the collector.  There the run ends (`End.stop`).
- The slot cache behind these instructions may hold only V0-V16, which the slow ways keep; the check looks.
- The program says whether the slow ways are in its description (`Prog.gen`, `Prog.stw`); `imgcheck` says yes to both, and finds the three functions from
  the first tail of each kind.

## 22. The shared-store guard with threads

Done 2026-12-24.  `Guard.lean` has the routine's words and what it decides (`Pass`), `Proofs/Guard.lean` its runs, `Proofs/BlkPass.lean` the loop a block move
asks it in.

- The gate word may be anything, but constant during a run.  The main thread (TPIDR 0) and a process with one thread always pass.
- Let through, a store costs what a `bl` costs: x9-x15, the flags and x30, all lost to the spec already.
- The refusal is an end of the run (`End.stop`), with the memory it leaves given word for word: the site's address and a 1 in the thread's window.
  `Prog.site` names the address; `Placed.site` ties it to the image.  On the real system SIGILL's handler reads the two words.  No signal comes in this model.
- A fill asks about its one value, whatever the count, also when the count is 0.
- A block move pushes 4 registers while it asks, so with threads the rule wants 32 free bytes of stack instead of 16, and those bytes are unknown after it.

## 23. The move to modus main a3a12c59

Done 2026-12-24.  119 commits newer than 10d157ca.  For the hosted CLI the translator differs in one word, `clone`'s flags; the rest of what is new in
`translate-aarch64.lisp` runs only in the JIT, or for tail calls, which the build has off.  With that word changed the new image is `PLACED` at once: 9,511 functions,
3,725,393 instructions, none without a theorem.  The compiler's changes gave other bytecode but no new shape.  `--flow` has the same few functions.

- Build it with `MODUS_VESSEL` at `vessel.pin`'s commit (`scripts/vessel-checkout.sh`): `~/vessel` may be far behind.
- The mvmproof pin stays c7f2a1c2: nothing here needs its newer files.

## 24. What the JIT adds

`translate-mvm-to-aarch64` run in the image, for a form just compiled (`%jit-translate-page-1-aarch64`), differs from the image build in:

1. **Registers for frame slots** (`%a64-homes-plan`): of a function without setjmp, `&rest` copy, system call or context switch, the busiest slots live in those of
   V9-V13's registers it does not name.  A slot's store or load is a `mov`, and so is an argument past the fourth on entry.
2. **Calls through linkage cells**: `adrp x16; ldr x16,[x16,#lo12]; blr x16` for a function outside the module.  Proved: `Ins.callC a` calls what the cell at `a` holds then;
   the rules `callInd…` take it and `call-ind` alike (`Late`).
3. **Constants through a vector** the collector knows (`*aarch64-jit-constvec-root*`), not in the words.  Proved: `XOp.constV`.
4. **Addresses by value**, as a page is far from the image: `fn-addr` with four half-words, filled in when the page is there; the `GENERIC-` functions with a plain load of their
   address; the handler's two routines through the words `0x10000F90` and `0x10000F98`, which the image's start fills in.  No call pad.  Proved: `XOp.lic`; `GenAdr`, the words
   that load an address, whichever they are; `CallH`, a call by `bl` or through a word.  `Ins.setjmp (some w)` and its two siblings say where the routine is, and their rules
   want the word to hold that (`Via`): a program that overwrites it is not described.

**The first**: a function with homes is the function of the bytecode with its slot
accesses rewritten (`F'`), and `F'` is what `function_returns` is about.  So what was left is a statement about programs only: a run of `F` is a run of `F'`, its state the
same but for the homes.

- A callee finds V9-V15 unknown and, in the description, 0 (`kIn`, `Act.goIn`), so its run does not depend on where its caller keeps things.  The old rule let it read
  V9-V13.  `--flow` takes them as unknown on entry and finds no function of the image that reads one.
- `Proofs/Overlay.lean`: `ov H r s` is `s` with other words in the vregs `H`; every instruction that names none of them does the same there (`step_ov` and siblings).
  `Proofs/HomeOps.lean`: so do the conditions of the rules (what it reads and writes, where a block lies).
- Two new instructions, only in `F'` (`Ins`): `movH d s`, a slot access that is a `mov`, and `enterH np hs`, the entry's copies into homes (`Homes.lean`, words `movHT`,
  `enterHT`).  The source of a `movH` may be a register that the slot cache knows, not the home: `via`.
- `runs_homes` (`Proofs/HomeRuns.lean`): the induction over `Runs`.  `function_runs_homes`, `function_returns_homes`: the machine runs the words of `F'`, the result is
  that of the bytecode `F`.
- `HomeCheck.lean`: `HImg.homesB`, the check that a page's function is such an `F'`; `homesB_sound`.  `Proofs/Instance5.lean`: a concrete run, no hypothesis left.
- The same check on real pages is done (2026-12-24): `gen/pages.lisp`, `imgcheck --pages`; 604 pages of three libraries, all `PLACED` (README).
  - `Code` (`Check.lean`) is a lookup function with gaps, so that the image and pages gigabytes away from it are one code.
  - What the words were trusted for at first, the cell a call reads and the word of a `fn-addr`, now comes from the image's tables (`k` lines) or the page's place.
  - The pages had three things no theorem covered: `shlv`/`sarv` (`XOp.shv`; count below 64), `safepoint` with a stop asked for (`XOp.poll off true`: the clamp, then
    the collector's trap, where the run ends, `Runs.pollP`), and cold calls whose callee is a cell (`Callee`, `CalleeAt`).
  - Behind a slow way that calls, the slot cache may name only registers a callee keeps; the hints in `ImgCheck.lean` drop the others.
- **The thunks** (2026-12-24): `Thunk.lean`, `Proofs/Thunk.lean`, `Thru` in `Program.lean`, `thru_in` in `Call.lean`, `Img.thks` in `Check.lean`.  A thunk writes one word of the
  thread's block, `0x10000178`, so the late, cold and cell calls now give the callee a memory of their own (`Act.withM`).  It uses x9, x16 and x17, which no caller keeps.
  - Seven linkage cells of each run hold something the checker cannot name: the seven functions of `gen/pages.lisp` itself that were compiled before it began to write.
- **The patched pads** (2026-12-24): `patchT`, `patch_ok`, `Prog.pad`, `Red`, `Placed.red`, `Img.reds`.  A direct or cold call goes to a function's entry only if its pad is not patched
  (`Runs.call` and its siblings ask for that); a patched one is a late call like those through cells and thunks.  A function whose address was taken before runs its old body, as before.
  - `br x17` is how `restore-ctx` leaves for another coroutine, where the description of the machine stops.  Right behind `ldr x17, #8` it is now an ordinary jump (`mstep`), and
    `away_goes` asks that the word before it is another.
  - Not described: the moment of patching itself, with another thread in the pad.

## 25. What `GENERIC-ADD` and `GENERIC-SUBTRACT` compute

Done 2026-12-25.  Unlike the rest this is about the program's own code: Lisp functions, as bytecode, 8 for a sum and 21 for a difference.

- `Sym.run` (`Sym.lean`) goes through the bytecode with expressions for words: V0 and V1 are `x 0` and `x 1`.  A list of facts decides the branches; what the run needs besides (bytes that are
  the program's, places that are apart) it writes down.  `run_sound` (`Proofs/SymRun.lean`): when it returns, so does the program (`Runs`), with the words the expressions say.
- Which way the code goes depends on where the operands are: 5 cases for a sum, 11 for a difference (`addCases`, `subCases`).  Each is a run, evaluated by the kernel; `add_facts` and
  `sub_facts` say that there is no other case.
- The instructions come from tables that `imgcheck --sym FILE` wrote (`FILE` and `FILE.sub`).  They are not trusted: `Has` is the hypothesis, `hasB_sound` the check, and the
  normal run of `imgcheck` does it, and tries 116 altered tables.
- A difference makes an object more than it needs: `bignum-negate` builds -2^62 as a bignum at each call and compares by `=`, through the whole of the numbers' general comparison.  That is
  why it takes 1,382 instructions, and 2,192 bytes of stack.
- The kernel's time went into finding an instruction in its table: 50 microseconds for each step along a list.  Pieces of 16 brought a case from 39 s to 4.5 s, with `!!x = true` in place of
  `x = true`, whose decision evaluates `x` twice.  All 11 take most of a minute (`Proofs/GenSubRun.lean`).
- Found on the way, not a translator's bug: -2^62 is a fixnum from `+`, `-` and `*`, and a bignum from the reader, `1-` and `expt`.  `=` and `EQL` say they are the same, but a hash table
  with test `EQL`, and `CASE`, do not find one by the other.

## 26. What `GENERIC-MULTIPLY` computes

Done 2026-12-25.  Without -2^62: 1,874 instructions of 22 functions, 3,024 bytes of stack.

- `bignum-mul` takes absolute values and calls `%int-mul`.  With one side at most 2^31 - 1 that goes once over the limbs (`mulS`); otherwise both are taken apart into two digits of 31 bits,
  multiplied digit by digit in arrays, a row being skipped when its digit is 0, and put together again (`mulL`).  The loops end after a known number of turns, so `Sym.run` goes through them.
- 36 cases (`mulCases`): the signs, the kind (one side small, one of the two, or two digits each with a low digit 0 or not), and for a negative product whether its low limb is 0.
  `mul_runs1..4` (`Proofs/MulRun*.lean`) are the kernel's evaluations, nine to a file so that they run side by side, a minute and a half in all.
- New in the executor: arrays, conses, polls, checked and unchecked products, and **names**.  A fact `x i = e` for a new `i` lets later words be about `x i`; without names the expressions
  of the digits double at each use.
- `mul_facts` (`Proofs/GenMul.lean`): every overflowing pair is one of the cases, there are words for its names, and the limbs that come out are the product's.  The carries are in
  `Proofs/MulNum.lean` (numbers) and `Proofs/MulFacts.lean` (words).
- `imgcheck` compares the table in each normal run, and notices all of 88 altered ones.

**With -2^62** (`SymLeast.lean`, `Proofs/GenLeast.lean`): its absolute value is no fixnum, so `bignum-mul`'s `(- 0 a)` calls `GENERIC-SUBTRACT`, compares the bignum with 2^31 - 1 and forgets it;
`%int-mag` then has the limbs 0 and 1.

- `run` goes through a checked difference that overflows (`over`, `Sy.got`; `Runs.slow` in the proof), if it is told the function behind it (`G`).
- The run starts with the word -2^62 itself in the operand's register, so everything about it is evaluated.  A product by 0 or 1 is no computation (`E.mkMul`); that left out most names.
- 8 cases: which operand is the other one, its sign, one digit or two.  The low limb is 0, the high one the other operand's opposite (`least_facts`).
- (-2^62)^2 is a run without any unknown but VA, VL and VN.  Its result has three limbs, an array in an object.  The store of the array's pointer is the only one of a pointer by
  `aset` in all these runs: `Ob.lone`.  For a thread that is not the main one the guard would have to be shown to find both objects in the thread's own heap; not done.
- `generic_mul_any` puts them together with the 36.  The five files of runs take the kernel one to four minutes, by how busy the machine is.

## 27. The collector

Read 2026-12-25 (`docs/collector.md`).  The words are the image's (`tools/collwords.py`), run on symbols by `Cx.lean`; `Proofs/Cx.lean` proves that such a run is the machine's.
The model of the proof is mvmproof's, which did the same for x64.  One thread, no old space.

1. **Done: `copy_object` and `scan_word`** (`CollBody`, `CollRuns`, `Proofs/CollGeo`, `CollCopy`, `CollObj`, `CollScan`).  `sw_ok`: a call at the address `c` leaves the word alone if it is no pointer,
   else makes it point to the copy, which it makes if there is none (`Scan`); it returns to x30 with the other registers as they were, and besides that writes only the 16 bytes below SP.
   The bitmaps' bytes are written one at a time (`gb_read`, `gb_set`), and the words are copied by a loop of 16 bytes a round (`cp_loop`), where x64 has `rep movsq`.
2. **Done: what the copies made so far are** (`Proofs/CollInv`: `Wf`, `Inv`, taken over from mvmproof; `Proofs/CollStep`: a `Scan` keeps `Inv`).
3. **Done: the loop that scans the copies** (`CollLoop`, `Proofs/CollLoopRun`, `CollLook`, `CollLoopAll`).  `lp_all`: from the copies `L` the loop gets to its end with
   `L ++ L1`, all their words looked at that the collector looks at (`Se`: both of a cons, none of an object of plain bytes, of any other those from the third on).
   x64 goes word by word and calls `scan_word` for every one; here the loop goes object by object and calls it only for a word with the low bits 001.
4. **Done: the roots** (`CollRoots`, `Proofs/CollRs`, `CollRootsAll`).  `roots_ok`: from 0x211b4bc the code looks at every word of the stack, the eight fixed words, the extra values and the bindings,
   goes past the old space (there is none) and through the loop.  At its end (`Ended`) each root and each word of a copy is what it becomes, and the rest of memory is as it was.
   `Rcx.All` says what must be so before.
5. **Done: the entry and the end** (`CollEnds`, `Proofs/CollEntry`, `CollFin`, `CollAll`).  `ent_ok`: from the call to the first root, with memory as it was but for 32 words (`Em`, numbered by `Rcx.ea`).
   `fin_ok`: from the end of the loop to the return.  `Ret`: the marks of the space that is left are 0, the space's block has the other one's bounds, each register is what its word of the frame has
   become, x18 is as it was, x24 is the end of the copies, x25 the limit.  **`coll_ok`** is both and what is between: from the call to the return.
   The clock: `mrs x9, cntvct_el0` is a question to the outside like the other clock reads (`stepK`, `clkW9`), so the theorem is about `GoesK` with two of them in the log.
6. **Done: what that is to the program** (`Proofs/CollMoved`).  `coll_call`: from `blr x28`, the collector's first word, to the return; `Swept` says it of the machine at the call and the
   machine at the return.  `Reach`: the words the program can get at, from 28 registers and its roots, through objects.  `Moved`: each object it can get at is in the other space, as long,
   word for word the same but for the words the collector looks at, which are what the collection makes of them (`ρ`: a pointer to the copy with the same tag; any other word stays);
   two objects stay two; and the heap is as the next collection asks (`Wf`, the spaces having changed places), if no lock arena is being emptied.
   Registers, roots, x18, SP, the vector registers, x24 and x25, the way back and the rest of memory are said too.
   mvmproof's `Moved` is made for its coroutine theorems; here there are none, so this one speaks of all words that can be got at and takes nothing for granted of their tags.
7. **Done: an example** (`Proofs/CollExBase`, `CollExMem`, `CollExCode`, `CollEx`): a machine for which all that `coll_call` asks is so, and what a cons, a vector that holds it and a string are afterwards (`got`).

8. **Done: the marks a program makes** (`Proofs/Kept`, `BoxM`).  `Kept G M top`: `Wf` for a space filled up to `top`, and no mark from there on.  The program counts the bitmaps among its
   own bytes; for one allocation the bytes with its marks are lent to the system (`Env.lend`), so that the theorem about the template serves as it was, and taken back with the marks in them (`ARep.got`).
   The rules `Runs.opM` and `Runs.bM` are the allocations of such a program.  `Kept.opM`, `Kept.bM`: they keep `Kept`, up to the new allocation pointer; `Kept.store`: so does a store that
   is on no bitmap and no object's first word, but for the CAR of a cons.  `Kept.mach`: what holds of the program's memory holds of the machine's.  `EntB.wf` makes of it what a collection asks, `Swept.kept`
   has it again after one.  `Proofs/Instance14`: a program that makes a cons and an object, on a machine, with nothing assumed.
   They ask that there is room (`Rm`), that a cons's CAR and an object's subtag do not look like a forward (`NoF`), and that no sap is made: it takes 16 bytes and says 32 (`sap_long`; fixed after a3a12c59).

What is still taken for granted where the program calls: `Ent`, `Rcx.All`, `Geo.At`, `Rcx.Fin`, `Rcx.Pg`.  Nor is it proved that the request fits: `Swept.x24` and `x25` only say where the room is (bug 1 of `docs/collector.md`).
A word that only looks like a pointer to an object is one to the collector, and to these theorems: it is changed.

`imgcheck` finds `scanW` in the image, once, before it the branch to the entry, and the other pieces, from the entry to the return, at their distances from it, in each run.

## 28. Next

**The collector joined to `function_returns`.**  In two steps:

1. **Done: up to the collection's end.**  A check that finds no room ends the run (`Runs.gc`, `End.coll`), for the callers too.  `function_collects`: the machine is then where x28 says, on this stack,
   with the program's registers and memory (`AtColl`).  `function_collected` (`Proofs/Joined.lean`) goes on with `coll_call`: from the function's entry to the collection's end, `Kept` going in from the
   program's memory and coming out again.  What the collector asks besides is a premise there (`Rcx.At`), to be shown of the machine at the call.
   `Instance14` and `CollEx` are examples of the two halves, and `Instance15` of both together.
2. **Done: the run goes on after it.**
   - What a collection does with the words is settled beforehand, as the kernel's answers are: `Gc` (`Proofs/Act.lean`) has its `ρ`, the program's memory after it, VA and VL, its memory at the two
     clock reads, and `pre`, what it asks of the program's memory and VA.  `Env.gc n` is the one that comes when the kernel has been asked `n` times.  By default `pre` is false: then there is none.
   - `Runs.gcOn`: at a check without room the run goes on with the activation's vregs, slots, pushed words, arguments and environment put through `ρ`, VA and VL new (`Act.gcd`).
   - An end has the list of the collections that the run went through (`End.ret r K w gs`), and a caller goes on with its own words put through all of them (`Act.mvs`).
   - The machine (`Proofs/Gc.lean`): `Gc.mach` is the machine with its registers and its stack from SP up put through `ρ`, and `ARep.mach` says that it stands for the activation put through `ρ`.
     In `GoesG` a call of the collector is one step.  `Good` is said with it, so the templates' theorems stayed as they are; `GoesG.k` turns it into the machine's own run at the end.
   - What the slot cache knows of VA and VL is lost at a check (`Cache.next`), and `imgcheck` holds the image to that.
   - `function_returns`: the function returns to `E.gcw gs x30`, with the registers and the caller's stack as in `E.machs gs m`, the machine at the entry after those collections.
     `function_returns_homes` is the same with slots in registers.
   - The premise `Env.Gcs`: `ρ` leaves stack addresses and code addresses alone, and whenever the run comes to the collector it does what `Env.gc` says (`Colls`).  Without a collection it is nothing
     (`Env.Gcs.none`), and the theorems fill it in.
3. **Done: nothing taken for granted of the collector.**
   - `Env.st` (`Proofs/Settled.lean`) is a process whose `Env.gc` is what the machine's own run does.  The machine has one run and its log grows by two at each collection, so with `n` entries in the log
     the run calls the collector at most once; `gcOf n` is what that call does (`Proofs/Once.lean`).
   - For that a step of the program must not be a call of the collector by accident.  So the program is asked to be in the code without the collector's first word (`blank`), and `imgcheck` looks at that, too.
   - `Ready` (`Proofs/Ready.lean`) is what a program must have brought about at the check, said of its own memory, VA, the window and the config words: `Kept`, the spaces' bounds, one thread, no old space,
     no lock arena, and that the collector's words, the roots, the stack and the heap do not overlap.  `ready_at`: then all that `coll_call` asks is so.  `did_of`: what `Swept` says gives `Gc.Did`.
     `pre` is `Ready`.
   - `settled_returns` is `function_returns` for such a process, with no premise about the collector.  `settled_gc` says what a collection of the run was: `Swept`, of the machine at that call.
   - `Proofs/Instance15.lean`: a program makes a cons, finds no room, collects, and returns the cons, now in the other space with the same words, the heap as the next collection asks.  No hypothesis is left.
   - With slots in registers (`Proofs/SettledHomes.lean`): `settled_returns_homes` and `settled_gc_homes` say the same of code that the JIT made, by the bytecode's run.  In `Proofs/Instance16.lean` the cons
     is in a slot only when the collection comes, and that is V10's x7; the program returns it from the slot, moved.  No hypothesis is left.  `imgcheck --pages` checks the pages in the code without
     the collector's first word, too.
   - Wherever the program has a word: `End.coll` says which words the activations hold at the check, the function's own and its callers' (`Held`, `End.under`): slots, pushed words, arguments, the closure
     environment, vregs.  `AtColl.held`: each is in a register that the collector takes for a root or on the stack, a caller's V4-V13 being where the callee's prologue saved them.  `settled_gc` and
     `settled_gc_homes` conclude that the collection reached each, so `Swept` says what it is afterwards.  `Proofs/Instance17.lean`: the cons is in the caller's frame only, and the callee collects.
   - A heap that is ready stays ready (`Proofs/ReadyOn.lean`), so that need be shown only of a program's start.  `Ready.swept`: a collection leaves the heap ready in the other space, the bounds' words having
     changed places and the count of collectors being 0 again (new in `Swept`).  `st_alive`: so in `Env.st` it is ready after every collection, whatever the program did in between.  `Alive` is `Ready` for one
     of the spaces that `H` allows, with the allocation limit where a collection puts it.  For the program's own steps there is a theorem for each kind: an allocation (`Alive.opM`), a new double or single
     (`Alive.bM`), a stored word (`Ready.store`, `Ready.storeH`), whatever leaves the collector's words alone (`Ready.keep`), and a change of the number of values or bindings (`Ready.roots`: the new
     ones must be where roots can be).  A run's proof uses them step by step; nothing goes through `Runs` by itself.
     `Proofs/Instance18.lean`: a program collects twice, the cons goes to the other space and back, and the heap is shown ready once, before anything is made.
   - What a `setjmp` parked of V9-V13 is held, too (`Held`, slots 265 to 269; `ARep.held` by `ARep.park`): the five words are in the frame, which the collector scans anyway.  That a landing gives
     the handler the words as the collections have left them was so already (`Runs.caught`).  `Proofs/Instance19.lean`: the cons is in the parked word only when the collection comes; the program
     throws, and returns it from V9.  Between two `setjmp`s of one function the later one's words are the ones held, as at a landing.
   - The CLI's own start (`Start.lean`, `Proofs/Start.lean`, `ReadyCheck.lean`).  `gen/snap.sh` runs the CLI and writes down its registers and memory where it is about to make its first objects;
     `readycheck` asks `Snap.ok` of them.  `Snap.ok_sound`: yes means `Env.Ok` and `Alive` for that memory; `Snap.alive`: then the heap is ready after every collection of a run from there.
     The CLI of a3a12c59 answers `READY`, in two runs with different arguments, and the snapshot's x28 is the collector that `imgcheck` finds.
     The place is the first function that `KERNEL-MAIN` calls after `%GC-BITMAP-INIT`.  At `KERNEL-MAIN`'s own entry the heap is not ready: there are no bitmaps yet.
   - The bindings' window.  The word at 0x10000D60 says where the first thread's bindings are.  It is 0 where the snapshot is; `%DYNB-MAIN-INIT` sets it once at boot, to a fixed block at 0x10020000, and
     afterwards only its flag byte changes, which the collector masks off.  `Ready.win`: a window may move, if the two words that go with it are where they can be (`WinOk`) and the new roots where roots
     can be; `Ready.roots` is that with the window where it was.  `Snap.bind_ready` and `Snap.bind_alive` have it for the CLI: `readycheck` asks `Snap.bindOk` whether the block is apart from everything the
     collector goes by, with 960 bindings in it, the size of the block's stack, and then the heap stays ready while the program sets the word, binds and unbinds.  Any number of values is covered, too.
     `snap.sh` goes on to the program's first four collections and `readycheck` looks at the word, the count and the beginning there: 15 and 16 bindings, and in a program 2,000 deep in bindings 515 and 896,
     where the log ends.
4. **Open.**
   - That the request fits after a collection.  At a3a12c59 nothing makes sure of it; it is fixed on main after that.
   - The conditions of the program's steps (a CAR that looks like a forward, a store into a header or a bitmap, no sap) are the program's to show.
   - `readycheck` is about the memory of the runs that were looked at, under qemu-user, with a stack of 1 MB below where the program was.  What `KERNEL-MAIN` does before that is not proved to lead there.
   - A binding stack that has grown (`%DYNB-GROW`, when threads are on) is in a mapping of its own: `Ready.win` covers it, `readycheck` does not look at one.
   - The words of an activation that a context switch left on another stack are not among those of `Held`.  In the CLI only self-tests switch (29).

With the guard done, the larger things left out besides are not in the translator's templates: the collector with several threads or an old space, a signal's arrival, a new thread's own run,
and a change of the number of threads.  The smaller ones are listed at the head of `Program.lean`.

(A `mov` of a register that may hold nothing has a meaning since 2026-12-23: `Runs.movU`, `Line.movU`.  The machine has
some word there; `ARep.guess` names it, the move's theorem runs, `ARep.unmov` forgets it.)

## 29. Stacks that are not running: how much is left (read 2026-12-28; A, B and C are done, C for B's collections with limits)

**Context switches are not the case that matters here.**  `gen/switches.py` lists them in the image: 21 `restore-ctx`, as in the dump, in 13 functions of 9,511.  These are the scheduler of `net/actors.lisp`
and self-tests of `net/hosted-actors*.lisp` and `net/hosted-sync.lisp`.  By direct calls 28 functions lead there, all of them of that kind; `KERNEL-MAIN` does not.  Otherwise their addresses are only in
the tables that give a name its function, so a program gets there only by naming one (`modus-int::yield`).  The actor runtime and the coroutines (`ACTORS-START`, `COROUTINE-TRANSFER`) are linked into the
x64 CLI only.  So a theorem about words on a stack that was switched away from would be about self-tests.
(As read, not tried: on AArch64 the collector has no table of parked actors as on x64 (0x100050D0).  Such a stack's pointers into the first heap would not be followed.  Whoever brings actors or
coroutines to this CLI needs that first.)

**Threads are the case that matters.**  `SB-THREAD:MAKE-THREAD` turns threads on, and the collector's stop-the-world word stays set from then on, also after the last thread has ended.  Two kinds of
collection come then:

| | what runs | words not proved | lines, about | hours, about |
|---|---|---|---|---|
| A | a thread collects **its own heap**: its block is found through its window; its own stack and bindings; nobody is stopped | some 60 of the 235 at the entry | done, see below | |
| B | a collection of **the first heap**, from where all others are stopped to where they are let go: 16 thread records, each one's stack and window, a walk through each thread's heap, the lock arena emptied into to-space and cleared | 72 at the entry, 293 among the roots, 97 at the end | done in 2,530, see below | |
| C | both joined to programs: `Ready` with threads on, kept by the program's steps; each word on a stopped stack is moved as one's own are | | done, see below; for B's what must be so is asked at each collection, not shown to last | |
| D | the stopping itself: the flag, the parking, the futexes | 120 of `park`, and the waits | needs a model with threads in it: designed in section 30 | not estimated |

Where the numbers come from: the collection of one thread is 887 words and took some 6,250 lines, 7 a word, and about 7 hours by the commits, with x64's proof to go by.  For B there is no such proof to go by.
The hours are those of the session that does the proofs, builds included.

What helps: `Geo` has the lock arena as a second from-space already (`la`, `lb`), and `scan_word`'s runs for it are there (`swB1` to `swB4`).  The walk through a heap goes object by object as the scan
loop does.  A's way to the block is B's, too, so A comes first.

What B would assume: that the others are stopped, with SP and frontier published, and write nothing until the flag is cleared.  That is D, and it stays an assumption, as "other threads write only the
program's bytes" is one now.  What B would ask: that each thread's heap is well-formed up to its frontier, as `Kept` says it of the first.

**A is done (2026-12-28).**  `coll_call` is now about either caller (`Rcx.Who`): the only thread, threads never having been started, or one of several that collects its own heap.  What is the same is proved once.

- The space's block is a part of the setting (`Rcx.rb`), and `Rcx.Look` says how it is found: the gate word is 0 and the block is the first one, or the CPU's number is in a block that the thread's window names, and
  the space's block is in a list by that number.  The collector looks it up in seven places; `Rcx.Look.ask` answers all of them.
- New words: 23, at the entry (`entHW`, `entIW`, the end of `entCW`).  New in the model: `ldar`, decoded as the load that it is with one thread.
- `Proofs/CollEx*.lean` has a machine of each kind (`Md`), and the same proofs show for both that every condition holds.  In `got` the thread's stack, its window and its bindings hold what is moved.
- Against the real thing: `gen/thread-gc.sh` stops the CLI where a thread's collection starts.  Three collections: each condition that the script looks at held, the collector came by the pieces of the proof and
  no others, and the bounds had changed places afterwards.  It does not look at the heap's marks or at every condition of `Rcx.All` and `Rcx.Fin`.

What it asks for: nobody has asked all to stop, nobody else is collecting (the count at 0x10000EE0 is 0), x25 is not 0.
What it assumes, as the model has one thread: the others go on running, and they write none of the words that this collection reads or writes.  For the thread's heap, stack and window that is what the guard and
the stacks are for.  It is not so for the count and the times (0x10000EE0, 0x1000FF00 to 0x1000FF28), which all share: two threads that collect at once are not covered.

**C is done for A's collections (2026-12-28).**  What was said of runs with collections in them holds for a thread that collects its own heap, too: `settled_returns`, `settled_gc`, `settled_returns_homes`,
`settled_gc_homes`, `st_alive`.

- `Ready` reads from the program's memory which block the thread's space has (`useW`): the first one if the gate word is 0, else the one its window leads to.  With threads the four words on the way there are
  among the collector's words (`thL`), so the program's steps must leave them alone, as they must the others.  `Ready.who` is the one place that says what differs.
- What is asked about the old space (`od`, `old`, `c88`) is asked only of the first block.
- New conditions: a check that goes on after its collection has a limit that is not 0 (`Runs.gcOn`, `settled_gc`), as 0 is how a thread is told to stop; and a space is not empty (`Ready.pos`), so that a collection
  leaves such a limit.  `Snap.ok` asks for both at the start.
- `Instance15` to `Instance19` are each about both machines now.  `twice_thread` (`Instance18.lean`): a thread on CPU 2 collects its CPU's space twice.

What it leaves open: a run in which threads are started (the block changes from the first one to another; `Ready.win` asks that it stay); a look at a real thread's memory where it starts, as `readycheck` takes
at the first thread's (only the addresses that `gen/thread-gc.sh` found were compared: none overlaps another, a space or the stack); and what A assumes of the other threads, now for the whole run.

**B is done (2026-12-28).**  `call_stopped` (`Proofs/CollStopMoved.lean`): the first thread collects its space, from `blr x28` to the return, while the others are stopped.  What it says (`SweptS`) is what `Swept` says of
a collection with one thread, for more roots: everything that the caller **or a stopped thread** can get at has been copied word for word, and each word they hold is now the copy's address.  The next collection can start, the lock
arena's bytes are 0 and it has no marks, the first block has the new frontier and limit, and the flag is cleared.

- Three parts, each a theorem.  `stop_ok` (`CollStop.lean`): the flag is taken, the 16 records are looked at, the arena's bounds are noted.  `roots_stopped` (`CollStopRs`, `CollStopWk`, `CollStopAll`): each stopped thread's stack from
  its SP on, the values in its window, its bindings; the objects of each piece that was carved out for a thread, one after the other; the arena's, if it is not emptied.  `fin_stopped` (`CollStopFin.lean`): the end.
- `Proofs/CollStopEx*.lean`: a machine for which all of it holds, with one stopped thread.  In `got` that thread's stack holds the only pointer to an object in the arena, and its piece the only one to a cons: both have been moved, and a cons
  that both threads had is one cons still.
- `imgcheck` finds the new words where the proof has them.  What it leaves out of the first collection's words are the waits and wake-ups (`svc`), the old space, and the message.

What it asks for, besides what is asked with one thread:

- **The others are stopped at the call already** (`Stops.still`), and write nothing until the flag is cleared.  In a real run a thread may be running then, and the collector waits: that is D.
- Nobody else has the flag, and nobody waits for it (`Stops.who`, `Fs.wt`).
- A piece ends where an object ends (`Wlk.lay`), and so does the arena when it is looked at rather than emptied.
- The words `thread table + 0x13000`, the caller's token and 1, which the collector has on its own stack while it scans it, are no pointers into the heap.

**The room.**  `Wf.room` asked at first that the space and the arena together be no longer than the other space, as if all of it lived.  Now that is one way to have it; the other is that any different objects *that count* are no
longer together than the other space (`Geo.live` says which count).  What a root or an object that counts points to must count too (`Rcx.Ok.lv`, `Wf.cls`), and `Inv.liv` keeps that only those are copied.  With `Rcx.gt` those that count are
the ones that can be got at from the roots, and nothing is asked but that they have room (`Rcx.gt_fits`): **the space may be full.**  The collector's own four words are roots while the caller's stack is looked at, with what
the caller left there, and are written only after (`Rcx.nW`, `On.toW`, `On.ofW`).  The example's space is full to its last byte, and all that is in it would have no room (`full`); its last object is one that no one points to.
For runs, see C for B below.

**Against the real thing**: `gen/first-gc.sh`, two collections with one thread asleep.  The conditions that the script looks at held, and the collector came by the pieces of the proof and no others.
When threads are turned on the first space is made smaller, and in a3a12c59 its limit is then its very end, so it can fill up: at the first collection after that it was full, and 2 MB of arena came on top.  All of it would have had no room;
what was copied took 9 MB of 560.  (The script can only say afterwards how much could be got at: it is what was copied.)  On main the limit keeps its distance from the start since bdb707f6.

What B leaves open: D.

**C for B is done, with limits (2026-12-28).**  `stopped_returns` and `stopped_gc` (`Proofs/SettledStop.lean`): what `settled_returns` and `settled_gc` say of a run whose collections are of the caller's own space holds for one whose
collections may also be of the first space, for all threads.  With `_homes` in the name, for code with slots in registers.

- What a collection asks is in two parts now: `Rdy`, what both kinds ask, and on top of it `Ready` (the space is the caller's alone, no arena) or `ReadyS` (`Proofs/ReadyStop.lean`: threads are on, the caller is on CPU 0 and collects the
  first space, no other thread runs, the arena and the pieces are filled with objects, and the others' roots are where roots can be).  `readyS_run`: where `ReadyS` holds at the call, the collector does what `call_stopped` says.
  `didS_of`: that is all that a run takes for granted.
- `Kd` (`Proofs/Settled.lean`) is a kind of collection: what it asks, what it does.  The theorems about runs are for any kind that the collector is shown to do, and for either of two.
- `s_oth`: every place where a stopped thread has a root is one that the collection updates.
- `moved_run` (`Proofs/Instance20.lean`): the first thread makes a cons, finds no room, collects while thread 1 is stopped, and returns the cons; the pointers to it on thread 1's stack and in its window are the new ones, too.  Nothing is assumed.

The example was needed: at first `ReadyS` could not hold at all.  The list of the collector's words had the CPU's own cell in it, which for CPU 0 is the word at 0x10000F08, in the list already, and all of them were to be apart.  In the real CLI the
first thread is on CPU 0.  Now the cell is in the list only where it is another word (`thL`).

**In a run, too, there need be room only for what counts (2026-12-28).**  At first every object counted there.  What can be got at is not a matter of the program's memory alone: the collector saves 28 registers and looks at them, whatever
is in them, and at six words of its own frame that it has not written, which have what was there before.  So the room is asked of the machine at the call.

- `Kept` says nothing of room any more, so the steps of a program need not keep it.  A collection of a space of one's own has it anyway, the two being of one size and there being no arena (`Ready.fits`).
- `Rcx.Fits` (`Proofs/CollMoved.lean`) is what the collector asks: a set of objects (`Geo.live`) that has what the roots point to and what its own objects do, and that fits in the other space.  With no more in it than can be got at,
  it is only the room (`Rcx.gt_fits`), and it cannot have less (`Rcx.Fits.got`).  `FitS` (`Proofs/ReadyStopFit.lean`) is the same told of the machine at the call: the program's words, the registers, the stack, and those six words.
- What `Env.gc` asks at collection number `n` is about the one machine that the run brings to the collector then (`Env.prX`, `Proofs/Settled.lean`).  Where it holds whatever the machine is, `pre_any`; for the first collection
  `pre_first` takes the machine that a number of steps lead to, which the kernel can work out.
- `moved_run` (`Proofs/Instance21.lean`): the space is full to its end, nearly all of it one dead vector, and the three objects together are longer than the other space (`full`).  The first thread's cons and a vector in the arena that only
  the stopped thread points to are moved, and the run goes on.  Nothing is assumed.

So a full space, as the real CLI's is at its first such collection, is no longer in the way.

**The real CLI is ready there (2026-12-29).**  `gen/first-snap.sh` stops the CLI where a collection of the first space starts, once threads are on, and has it write its memory out; `readycheck --all` asks `SnapA.okS`
(`StartAll.lean`) of it.  `SnapA.okS_sound` (`Proofs/StartAll.lean`): yes means `Env.Ok`, `ReadyS`, and `FitS` for a machine with these registers.  `SnapA.okS_run`: so the collector, called there, comes back with everything moved
that could be got at, if it is in the code (`CollAtS`).

- Four collections were looked at, the first two of each of two programs, and all four are ready: with one thread asleep (26 and 35 million objects, all but some 92,500 of them dead), and with three that hold 28 MB of their own
  (2.9 million roots).  The first of each finds the space full to its end, and the arena in use; at the second the arena is empty.
- What can be got at, by the check, took 0x901DF0 and 0x901E00 bytes in the first program.  That is to the byte what the collector copied when `first-gc.sh` ran it.
- The set of objects that must have room is made by `readycheck`, and `okS` looks whether it will do; so is `pe`, up to where the bitmaps are taken to say something.
- It says no, by the right line, where the flag is taken, another thread runs, a mark is in the other space, or x25 is 0; and where a record's SP is moved by 4 bytes or far more bindings are claimed than there are, because it then looks at
  words that the snapshot does not have.

What that does not say: that other runs are ready.  A thread that still runs when the first one calls the collector makes the answer no (`still`): then the collector waits, and that is D.

**It need be shown once (2026-12-29).**  `ReadyS` lasts, as `Ready` does.

- `ReadyS.swept` (`Proofs/ReadyStopOn.lean`): a collection for all leaves all ready for the next.  The space is the other one, the arena is empty and begins anew, the pieces' objects are where they were (`SweptS.bits`: marks outside the
  heap stay), and the others' roots are at the same places (`s_same`).
- **There is room at every collection but the first**, whatever is live: the space and the other are of one size, and there is nothing in the arena (`ReadyS.fits`).  So `FitS`, which depends on the registers and on what is on the stack,
  is asked for once.
- The program's steps keep it: allocations (`ReadyS.opM`, `ReadyS.bM`), stores (`ReadyS.store`, `ReadyS.storeH`), a changed number of values or bindings and a bindings' window that moves (`ReadyS.win`, `ReadyS.roots`).  A store may be to
  a word where a stopped thread has a root, but to none that says where its roots are (`Rcx.KP`).
- `Alv` (`Proofs/SettledOn.lean`): the heap is as a collection of the one kind or the other wants it, with room.  `st_alv`: where a run starts so, it is so after every collection.  `stopped_alv`: so it is after the first collection that a
  run comes to, if that one had what it asks for, the space full and the arena in use.
- `SnapA.okS_lasts` (`Proofs/StartAll.lean`): **one check is enough.**  Where `readycheck --all` says yes at a collection, the heap is ready after it, and after every one that follows, if the program's steps in between are such as above.
- `twice_run` (`Proofs/Instance22.lean`): two collections with thread 1 stopped, the first of a full space with a vector in the arena.  Nothing is assumed.

Two conditions had to be made stronger for that, and `okS` with them: the words that say where the others' roots are must be none that the collection writes at its end (`ReadyS.kX`), and address 0 must be in no space (`ReadyS.z1`; before, in none of
those that are emptied).
On fresh memory of the real CLI, two collections of each of the two programs above, the answer is still yes; and no, by that line alone, where thread 1's window is moved so that its count of values is a word of the collector's.

The limits:

- The spaces and the arena are the same before and after a step.  Making an object in the arena, or a new piece, is none of the steps above: after it `ReadyS` holds of another arena, and that has to be shown anew.
- That the others are stopped, and write none of these words while the first thread runs, is assumed: D.

## 30. D: how the others come to be stopped.  A design (2026-12-29); D1, D2 and D3, most of D4 (2026-12-31)

`ReadyS` says of the other threads that none runs (`still`), that their stacks and windows are where their records say, and, tacitly, that they write none of the words the collection is about.  D is to show that.

**In a3a12c59 it is not true.**  Reading the handshake for this design showed it, and a search through all interleavings (`gen/stw-model.py`: each access to a shared word is a step) finds runs that go wrong:

1. *A parked thread goes on into the next collection.*  `park` sees the flag clear, says RUNNING and returns.  If another collector takes the flag between the look and the store, it has counted the thread as parked, and the thread runs while its objects are moved.
2. *A thread that wakes in a collection loses its stack.*  Leaving a safe region it says RUNNING, sees the flag, and says SAFE again.  The collector passes over a thread that says RUNNING when it comes to the roots, so one seen at that moment keeps its old addresses.
3. *A blocking call's own frame is in what it publishes*, and it stores the call's result there while the collector may be rewriting it.  (Not in the search, which has no stack words.)

These three were found on main by its tests and fixed there: 788fc779, 2026-12-24.  Two more were on main at 964de55a as well (repaired there on 2026-12-29: 0c65c5d9, 4767b417):

4. *The first thread can go on with an old frontier.*  Leaving a safe region, after the wait and before it says RUNNING, it compares the first space's count of collections with the one it knows and takes the frontier from the block.  It is still SAFE then, so
   another collection may be running.  That one adds to the count some way before it writes the new frontier (the arena is cleared in between).  Who looks in between takes the new count and the old frontier, and at the next look finds the count as it knows it.  It then
   allocates in the space that was left.  The search finds it in the version of 788fc779, with 2 threads and with 3, and finds nothing wrong if that look is taken out: the one that follows once the thread runs and the flag is clear does all that is needed.  Two threads were
   searched for up to 5 collections, three for 2.  Not seen in a real run: 23,000 sleeps of 0.1 ms, with some 1,500 collections by another thread, had none.  x64 and riscv64 have the same order in the source.
5. *Starting a thread can hold everything up.*  The one that starts a thread waits in a loop for its answer.  If a collection begins before the new thread has joined, the new thread waits for the collection's end, the collector for the starter, and the starter for the new thread.  The
   loop allocates nothing, so its poll does not park it.  Seen on x64, on the build of 2026-12-28: with another thread that collects the first space every 2 ms, 3 of 3 runs were still in that wait when they were stopped after 45 s, the starter
   at full speed and the other two asleep.  A fourth was let run on: after 64 s and 2,000,000,000 rounds the loop gave up, and MAKE-THREAD signalled an error (code -5).  Without the collections 13,700 starts took at most 0.13 s each.  The lock around a start had the same fault: one thread parked for a
   collection while it held it, another spinning on it (8 of 8 runs with three starters at once stood still).

A third came up when 5 was repaired, and is in a3a12c59 too.  A new thread has its starter's allocation registers and, the first time a slot is used, no per-CPU block.  It clears its binding filter in a loop; if that loop's poll finds the flag set, it puts the limit
away in a region's block it has no way to find: a memory fault (5 of 60 runs under qemu).  Repaired on main in 07344aa9: the limit of a new thread is 0 until it has a heap, and a poll leaves 0 alone.  D1 has a place for "born, no block yet".

And one more by reading only, in a3a12c59: a thread that is born during a collection says SAFE with 0 as its published SP, and a collector that has yet to come to its record would scan from address 0.  788fc779 passes over such a record.

**What can be said, then.**  Of a3a12c59 with a condition on the run, of the repaired handshake without one:

- `NoWake`: while the flag is held, no stopped thread says RUNNING, and none looks at the first space's block.  With it, what is left of the handshake in a3a12c59 is right (the search, 2 threads, up to 4 collections, says so).  3 needs its own: no blocking call returns in a collection.
- With the re-check of 788fc779, its scan of threads that say RUNNING, and 4 repaired, `NoWake` is not needed.  Then `still` is the wrong thing to say, though: a thread may say RUNNING for a moment in the middle of a collection.  It must become "is stopped, or is turning back".

**The model, in three layers.**

1. *The handshake alone.*  States are the shared words (flag, records' states, published SPs, the first block's count and frontier) and for each thread a place in the protocol; one access is one step; any thread may be next.  The number of threads is any up to 16.
   What is to be kept, whoever is next:
   - at most one thread is between taking the flag and clearing it, and the flag has its token;
   - once that one has passed record `i` in its wait, thread `i` is in `park`, in a safe region, on its way back into one, or not yet born or gone;
   - such a thread's SP and frontier are as it published them, and it writes only its state, the counts of waiters, and stack below its published SP;
   - whoever runs has a stack that every collection since its last stop has scanned, and, if the first space is its own, the frontier of the last one.
   The version is a parameter, as in the script, so that the same file has the invariant for the repaired one, the invariant under `NoWake` for a3a12c59, and runs 1, 2 and 4 as theorems that it fails without.
2. *The code does those steps.*  For each piece of code (`park`, the entry, taking the flag and waiting, the release, 0x542 and 0x543), every access to a shared word is a step of layer 1, and between two of them only the thread's own words are touched.
   (When this was written, 0x542 and 0x543 were proved for one thread only, and `park` and the waits not at all.)
3. *The collection is one block.*  Several machines (`A`) with one memory, one step of one of them at a time.  By layer 1 the others' steps while a collection runs touch no word that the collection reads or writes, so they can be moved to after it, and `stopped_returns` holds of what
   is left, as it is.  This needs something new: what a run *reads*, not only what it writes.  The state words are the exception, and layer 1 has to answer for them.

**Taken for granted, still:**

- *One memory, in one order.*  AArch64 does not promise that.  Each place that needs an order has its instruction, and the design is to list them as pairs, not to prove them enough: the state's store and the flag's load, against the flag's store and the state's load (`dmb` on both sides);
  the published SP before the state (`dmb`; `ldar`); the first block before the cleared flag (`dmb`; `ldar`).  The pair `ldaxr`/`stlxr` is one step that may also fail.
- *Futexes*: a wait may return at any time, a wake does nothing to memory.  That is all that safety needs.  That a collection does come about, or a wait does end, is not claimed; 5 shows that it need not.
- The program: a thread stops only where every pointer it has is on its stack, in its window or in a register that is saved; one in a safe region has none elsewhere.
- One region per thread.  Collections of a thread's own heap at the same time as others' share a few counts of times and bytes (0x10000EE0, 0x1000FF00 and after): these numbers may be wrong, and no proof here is about them.
- Threads that begin and end: a record's state 0 means that the thread touches no object.  Layer 1 has it as a place; that `%thr-trampoline` keeps to it is not proved.

**The order.**

| | what | how sure |
|---|---|---|
| D1 | layer 1: the invariant for the repaired handshake and for a3a12c59 under `NoWake`, and the runs that go wrong | small, and the search has already said how it comes out |
| D2 | `park`, the waits, the release and the entry as steps of layer 1, each thread by itself | like the loops of section 27; the `svc`s are answers of the kernel as before |
| D3 | what the collection reads | the largest and the least sure: every lemma about the collector's blocks would have to say it, unless it can be had for all instructions at once from what each one loads |
| D4 | several machines, and the others' steps moved out of the way | after D3, short |

D1 is worth having alone: it says what the handshake must be, it is not tied to one version, and it would show whether a change to it is right before a test does.  D3 should be tried on one loop before D2 is begun: if it is too much, D ends as "the handshake is right,
and the code between its steps was read".

**Against the real CLI.**  `readycheck --all` already refuses a collection where a record says RUNNING.  For D2, a stop at each access under gdb would show the order of the steps in one run; that is a check of the reading, as `gen/first-gc.sh` is for B.

**D1 is done** (2026-12-30: `Stw.lean`, `Proofs/Stw.lean`, `Proofs/StwRuns.lean`).  The machine has a place for each access to a shared word, any number of threads, and the version as a parameter in four points: `recheck` (who leaves a park looks at the flag again), `scan3` (a thread that says RUNNING is
scanned, one with no stack yet is not), `early` (region 0's block is looked at while still SAFE), `lim0` (a new thread's limit is 0).  In place of addresses it has the number of the last move that a stack, a frontier register or the block's frontier is up to date with.

- `now_good`: with all four as in 6fcf4e45, whoever is next: no thread runs with an address out of date, none runs while objects move, none faults.
- `calm_good`: any version, a3a12c59 among them, if every step is `Calm`: while another thread holds the flag nobody says RUNNING after a stop or looks at the block early, and no new thread joins or polls.  That is `NoWake` with two things more, both about new threads.
  `old_twice` is a run of a3a12c59 that is so, with a collection by each of two threads.
- `Inv.aside`: from when a thread has been waited for until the flag is given back, a step of it changes its place and nothing else: no shared word but its own state, not its stack, not its frontier.  This is what layer 3 needs of layer 1.
- The runs that go wrong are theorems: in a3a12c59 the lost stack, the run during a collection, the old frontier, the new thread scanned from 0 and the new thread's poll (`old_lost`, `old_during`, `old_stale`, `old_newborn`, `old_polls`); in 788fc779 the old frontier
  and the new thread's poll (`main1224_stale`, `main1224_polls`).
  And 6fcf4e45 with any one of the four points as it was goes wrong too (`needs_recheck`, `needs_scan3`, `needs_late`, `needs_lim0`), so none of them is there for nothing.

What it does not say:

- That the code does these steps in this order.  The machine was written from the source by reading; D2 shows it (below), for each thread by itself, but for a new thread's first steps (`born`, `j3`) and its last.
- That a collection comes about, or that a wait ends.  Defect 5 (starting a thread holds everything up) is of that kind and is not in it: whoever starts a thread is not a place of the machine.
- What a thread stores in its own frame while it is SAFE (defect 3).  `aside` is about the handshake's steps only.
- The frontiers of the other threads' own regions, which a collection of region 0 also goes by; only region 0's is in it.
- Memory in more than one order.
- The first thread, when it wants to collect and finds the flag taken, goes back for the flag with its old frontier, and puts that into the block when it parks.  In the machine nothing goes by it before the next collection writes the block, and it does not run before it has collected itself.  That the
  collector's code makes no use of the old one was read, not proved.

**D3 for the core of a collection** (2026-12-30: `Touch.lean`, `Proofs/Touch.lean`, `Proofs/TouchCore.lean`, `Proofs/TouchEx.lean`): the roots, `scan_word`, `copy_object` and the loop over the copies, with no other thread stopped.
It can be had for all instructions at once, and no proof about the machine had to be done again.  It was tried on the copy loop first.

- `I.touch`: the places an instruction loads from or stores to.  `exec_lay`: if none is in `D`, the instruction does the same whatever `D` holds, and leaves it.  This is proved once, for every instruction of `A64.lean`.
- `Qt D`: a run none of whose steps touches `D`.  `Qt.among`: if others write into `D` between its steps, whenever and whatever, it comes to the same machine but for what `D` holds, and that is what they wrote last.  This is already most of D4, for writes that stay in `D`.
- `Cs.goesT` lists what a run on symbols touches, and the kernel checks the list, as with `goes_def`.
- `Rch` itself says it now: the machine gets there *and touches none of the others' bytes on the way*.  Those bytes are `Oth.D`, an instance: a statement made with none in scope is about no others (`Oth.none`) and reads as before, so a file that
  says nothing of others needs no new proof.  `segQ` is `seg` with one thing more to show: that the places on the piece's list are not in `D`.
- `Rcx.Tc` is what the core touches: the spaces and the lock arena, the bytes with *their* marks (the bitmaps are for all spaces, and other threads set marks for their own), `scan_word`'s two words under the SP, the roots, and fifteen places that are only read (`Rcx.kwL`: which block has the space's bounds, where the stack's scan begins, the counts of extra values and bindings, the old space's word, the lock arena's bounds).
- `roots_touch`: from the first root to the end of the loop nothing else is touched, under the very conditions of `roots_ok`.  `roots_among`: so others may write everywhere else meanwhile.
- `table_free`: in the example with threads the whole thread table but its end is free, so the condition leaves the others what they need.

This is more than a step on the way.  A thread that collects a space of its own stops nobody (`Ent.own`), and the others do run and write all the time.  Till now that they do not disturb it was tacit; for its roots and its loop it is now a theorem, as long as they keep out of `Tc`.
That they do is not proved; the next part says what it asks.  Among other things it asks that no byte of a bitmap has marks of two spaces, which is so if the spaces' bounds lie a multiple of 128 bytes from the page base.

**D3 for the entry and the end, and so for a whole collection that stops nobody** (2026-12-30: `Proofs/TouchK.lean`, `Proofs/TouchColl.lean`; the proofs in `CollEntry.lean`, `CollFin.lean`, `CollAll.lean` and `CollMoved.lean` say it now themselves).

- The clock is read twice, and that is a step of `stepK`, not of `mstep`.  `QtK`: a run with such steps, none of which touches `D`; a clock read touches nothing.  `RchK` is to `GoesK` what `Rch` was to `Go`.
  `QtK.among`: with others at work the same is asked in the same order, and it comes to the same machine but for what `D` holds.  The answers are taken to be the same: that the others' work takes time is not in the model.
- `Rcx.Tw` is what a collection touches: what the core does (`Tc`), 52 words of the collector's (`Rcx.ea`: its frame, the space's block, the words in low memory) and five by which it finds which thread this is and whether it is to stop (`Rcx.xa`).
  The end clears marks 8 bytes at a time, but only those of the space that is left (`Geo.mb_gr`), so the rest of the bitmaps stays out of it here too.
- `call_touch`: from the call of the collector's first word to the return nothing else is touched, under the very conditions of `coll_call`.  `call_among`: others may write everywhere else at any time between, all that `Swept` says holds, and what they wrote is there in the end.
- `Use.amid`: the example with threads collects whatever the others write into the thread table below the word that says the table is in use.

What it asks of the others, then, is that they keep out of `Tw`.  Most of `Tw` is the thread's own: its spaces, their marks, its stack, its window, its block.  What is not:
- the count of those who collect (0x10000EE0) and the times and byte counts (0x1000FF00 to 0x1000FF28), which every collection writes.  So **two threads that collect at once are still not covered**.  The second also finds the count at 1, and goes a way through the entry that has not been followed;
- words that all read and that change seldom: whether there are threads, the thread table and that it is in use, whether all are to stop, the page base and the bitmaps, the old space's words.  A thread that stops all writes one of them; that is the handshake's matter (D1, D2);
- the fixed roots (`fixR`), which are looked at whoever collects, and written if they point into the space that is left.

**D3 for a collection that stops the others** (2026-12-30: `Proofs/TouchStop.lean`, `Proofs/TouchStopEx.lean`; the proofs in the six `CollStop*.lean` files say it now themselves).

- `Rcx.Ts` is what it touches.  Besides what one touches that stops nobody:
  - 31 words of the entry's and 52 of the end's (`Rcx.sa`, `Rcx.fa`): the flag, the lock arena's words with its 16 slices, the space's frontier and limit, some of the thread table's words, and stack at the SP;
  - of each of the 16 records the state; of a stopped thread's also its published SP, where its stack begins and its window, and in the window the counts of its extra values and bindings (`Rcx.rcL`).  The stacks and windows themselves are among the roots;
  - of each piece carved out for the others (`Rcx.pcL`), and of the lock arena if it is kept (`Rcx.anL`), for every object in it the byte with its mark, which says whether it is a cons, and if it is none its first word.
- `stop_touch`: from the call of the collector's first word to the return nothing else is touched, under the very conditions of `call_stopped`.  `stop_among`: so others may write everywhere else at any time between, all that `SweptS` says holds, and what they wrote is there in the end.
- `UseS.amid`: in the example with a stopped thread the kernel fills a buffer of 64 KB for that thread's system call while the first thread collects.

Two things came out otherwise than expected:

- *There is no system call to give a rule for.*  An earlier version of this section said that `QtK` had yet to say what a `futex` touches.  But no thread runs (`Stops.still`), so the collector's wait is not entered, and nobody waits for the flag (`Rcx.Fs.wt`), so it wakes no one: on this way there are
  only the two clock reads.  The calls belong to the ways that are not proved: the wait (D2), and a release that has someone to wake.
- *The collector reads marks that are not its own.*  Walking through the others' pieces it looks at the mark of every object there.  It writes none of them.  So for this collection the condition on bytes with marks of two spaces is not enough: the marks for the others' pieces must hold still, too.
  They do if the pieces' threads are stopped.

What it does not say:

- A record's state is in `Ts`.  So a stopped thread that comes back from a system call and changes its own state is not covered, even if it then turns back at once.  This is the handshake's matter, as said at the end of this section.
- That the others keep out of `Ts` is asked, not proved.  Nor is a second collection at the same time covered.

**What it took.**  Everything the collector's proofs know of the machine comes through `segQ`, but for the clock reads (`stepK`).  There are 212 pieces.
59 touch no memory; the others have 481 addresses, of 147 forms: about 160 from SP, 113 constants, 129 from another register, 80 through a word that was loaded.

| | pieces | addresses | |
|---|---|---|---|
| `scan_word`, `copy_object` | 40 | 65 | done |
| the loop over the copies | 20 | 14 | done |
| the roots | 35 | 30 | done |
| entry and end | 47 | 163 | done |
| other threads: the entry, the roots, the end | 70 | 209 | done |

The first three rows are where a collection of any size spends its steps.  Most of their addresses the proofs knew already; what had to be carried along was that an object's first word is in the heap and a mark's byte is that of an address in it.  In the entry and the end most are
in the frame or constants.  In the other threads' parts most are, too; new were the records, and the marks and first words of the objects in the pieces.

`D` is what the others may write while a collection runs: in a3a12c59, if the run is `Calm`, no state in a record (`Inv.aside_st`), but the counts of waiters, and their stacks below the published SP.
The collector does read the states; in 6fcf4e45 they can change meanwhile, so there `D` would not do for them, and the scan of the records would need an argument of its own.  The code itself is not in `D`'s question: the machine's code is apart from its memory.

**D2 for `park`** (2026-12-30: `Park.lean`, `Own.lean`, `Proofs/Own.lean`, `Proofs/Park.lean`, `Proofs/ParkAll.lean`): the 120 words before the collector's entry, in which a thread says PARKED and waits for the flag, do the steps of `Stw.next old`.

The other threads run meanwhile, so nothing is said about a run of `park`, only about one step at a time, and between two steps anybody may write.

- `Own`: a step of this thread.  It is `stepK`, but a STLXR may also fail.  (It may also succeed where another has written since the LDAXR.  No CPU does that; so more is covered than there is.)
- `cuts`: the 19 instructions that touch a word another thread writes or looks at, and the return.  All others touch only what is the thread's own (`Quiet`), so they come out the same whatever others do (`Way`).
- `Pk.At b p`: the thread is where the model's thread is at `p`, and its record says so.  `b`: it came because it wanted the flag itself.

| | |
|---|---|
| `Pk.start` | at the first word the thread is at `pPub` |
| `Pk.did_own` | after any step it is still at `p`; or it has gone on as the model does; or it has returned.  Out of the wait it goes only if it has just read 0 in the flag.  When it says PARKED, its SP, its frontier and x1-x4 are in memory (`Pub`) |
| `Pk.next_ok` | the same against `Stw.next old`: the step is there to be taken, and leaves the thread where the code is |
| `Pk.At.oth` | others may write anything but the thread's own words: 14 while it says RUNNING, 5 while it says PARKED.  So the collector may change the pushed x1-x4, and `Pk.Out` says that the thread returns with the changed ones |
| `Pk.At.goes` | it is never stuck |
| `Pk.ex_ok`, `Pk.ex_start` | a call for which all that is asked holds |

`did_own` also says which words the thread writes at each place (`may`): never the flag, the thread table's address or another's record; its state only where the model says so; while it waits, only the counts of sleepers and 16 bytes under its SP.
And it makes two system calls: a `FUTEX_WAKE` of one on the collector's word, a `FUTEX_WAIT` on the flag for 20 ms, with what it last read there, which was not 0.

`imgcheck` compares the 120 words with the image's.

What it does not say:

- Memory is one, in one order, as in the model.  `park` has a DMB before and after the store of PARKED and after that of RUNNING, and LDAR for the flag; that these are enough on a CPU that reorders is not shown.
- That the kernel writes nothing for the two calls is asked (`hκ`).  That it ever wakes the thread is not needed: the wait ends after 20 ms.  That the thread gets out at all is not said: that depends on the flag.
- That there are regions and a thread table (`Pk.Start`), and that the 19 words are apart (`Pk.Ok`), is asked of the caller.  Without them `park` goes another way, which is not proved.
- That others leave the thread's words alone is asked in `At.oth`.  For the collector until its scan it is `Tk.may` (below); for another thread in `park` it is `may`, but putting threads side by side is D4.
- The model takes the note of region 0's count (`pSnap`) and the look at region 0's block after `park`.  Those are the caller's code, not these 120 words (`cmW`, below).
- What section 30 found wrong with a3a12c59 is still wrong: the return does not look at the flag again.  `next_ok` shows that the code does just that.

**D2 for the collector's flag and its waits** (2026-12-31: `Take.lean`, `Proofs/Take.lean`, `Proofs/OwnX.lean`, `Proofs/TakeAll.lean`): the 93 words 1492 to 1584 of the collector, in which it takes the flag and waits until no other thread says RUNNING, do the steps of `Stw.next old` for 16 threads.
It is said as for `park`, about one step at a time while others write; and it has `park` in it, for the thread that finds the flag taken calls it and then tries again.

- `OwnX`: a step of this thread, where the store of a LDAXR/STLXR pair is one only if the word is still what the LDAXR found.  Without that two threads could take the flag, as `Own` lets a STLXR succeed at any time.  What was found is carried along with the machine; it is no register of it.
  A CPU asks for more, that nobody has written there at all.  And CLREX is a step, which does nothing here.
- `tcuts`: 16 cut points.  `Tk.At p v m`: the thread is where the model's is at `p`: at `cas`, in `park`, at `wait j`, or at `scan 0`, where the scan begins.

| | |
|---|---|
| `Tk.start` | with the thread table's address in x9 it is at `cas` |
| `Tk.did_own` | after any step until `scan 0` it is still at `p`, or it has gone on as the model does (`Tk.Mv`): it has the flag only if it found 0 there, and it goes past record `j` only if that is its own or it has just read a state there that is not RUNNING |
| `Tk.next_ok` | the same against `Stw.next old 16`, for a state of the model with the flag and all 16 states as in memory (`Tk.Rel`); after the step they are so again |
| `Tk.At.oth` | others may write anything but the thread's own words, which are listed for each place (`own`) |
| `Tk.At.goes` | it is never stuck |
| `Tk.ex_ok`, `Tk.ex_start`, `Tk.ex_rel` | an example for which all that is asked holds: thread 1 collects, thread 0 runs, thread 2 is parked |

What it writes is listed, too (`may`): the flag only at `cas`, and there only its token over 0; while it waits its own frame, the word that says it sleeps, and two counts; never another's record.
It has one system call besides `park`'s: a `FUTEX_WAIT` on the word that says it sleeps, for 10 ms.

`imgcheck` compares the 93 words with the image's.

What it does not say, besides what is said above for `park` (one order of memory, a kernel that writes nothing for a futex, the thread table that has to be there, others that keep off the thread's words):

- That the wait ends.  It does not while a thread says RUNNING.
- What is in x0 to x4, x8, x10 to x16 and x30 at `scan 0`.  x5 to x7, x17 to x29 and SP are as they were, and x9 has the thread table.
- That it fits what D3 has.  `stop_c` begins with the last two of these words, and the run of D3 as a whole asks that the flag is free and that nobody runs.  To put the waits in the place of that part is for D4.

**D2 for safe regions and for giving the flag back** (2026-12-31: `Safs.lean`, `Proofs/Safs.lean`, `Proofs/SafsAll.lean`): the 85 words of trap 0x542, the 202 of trap 0x543, and the 37 words 3390 to 3426 of the collector do the steps of `Stw.next old`, with threads armed.
It is said as for `park`: about one step at a time (`Own`), while others write.  The three have one description (`Sf`, `C.u` says which), as they share most of their words.

- `sfCuts`: 40 cut points (and 9 for the piece that comes next).  `Sf.At p g m`: the thread is where the model's is at `p`, and its record says so.  `g` is what it has of region 0: the count it noted, its frontier (x24) and its limit (x25).
- The two traps begin where the model has taken one step already: 0x542 at `sSnap`, 0x543 at `l3`.  The steps `run` to `sSnap` and `asleep` to `l3` are that the program comes to these instructions.

| | |
|---|---|
| `Sf.enter`, `Sf.leave`, `Sf.give` | at the first word it is at `sSnap`, `l3`, `front` |
| `Sf.did_own` | after any step until the end it is still at `p`, or it has gone on as the model does (`Sf.Mv`).  When it says SAFE, its SP and its frontier are in memory.  It is out of the wait only if it has just read 0 in the flag, and it goes to run only if it read 0 there while it said RUNNING.  When it clears the flag, region 0's frontier and limit are in the block and its count is noted |
| `Sf.next_ok` | the same against `Stw.next old 16`, for a state of the model with the flag, the count and the thread's note of it as in memory (`Sf.Rel`); after the step they are so again |
| `Sf.At.oth` | others may write anything but the thread's own words (`own`) |
| `Sf.At.goes`, `Sf.Out.regs` | it is at the end, with SP and the caller's registers as they were but for x9 to x16 and x0 (which is NIL; the release gives back x0 and x9 too), or it can go on |
| `Sf.ex_ok`, `Sf.ex_enter`, `Sf.ex_leave`, `Sf.ex_give`, `Sf.ex_rel` | for each of the three an example for which all that is asked holds |

Their system calls: a `FUTEX_WAKE` of one on the collector's word (0x542, and 0x543 when it says SAFE again), a `FUTEX_WAIT` on the flag for 20 ms (0x543), and a `FUTEX_WAKE` of all on the flag (the release).

`imgcheck` compares the 37 words with the image's; the traps' words it has compared all along.

What it does not say, besides what is said above for `park`:

- The limit is read one instruction after the frontier, and the model has no limit.  In the early look the thread still says SAFE, so a collection may come between the two; the count has changed then, and the thread, which goes round again, finds that and reads both again.
- That only the first thread has region 0 (`h0`), and that region 0's frontier is not read when it is out of date (`hf`), is asked in `next_ok`.  D1 has the second for the runs that are `Calm`.
- The count is asked not to have gone round 2^64.
- The release was in D3 already, for when nobody sleeps on the flag.  To put this one in its place is for D4.
- What section 30 found wrong with a3a12c59 is still wrong: 0x543 says RUNNING before it looks at the flag.

**D2 for the way from the collector's entry into `park` and back** (2026-12-31: `cmW` in `Safs.lean`, `Proofs/ComeAll.lean`): the 68 words 1306 to 1373 of the collector.  A thread whose limit a poll has made 0, or whose space is full, comes there; if another has the flag it notes region 0's count, calls `park`,
and looks at region 0's block when it is out.  It is the fourth piece of the description above (`C.u = 3`), with `park` in it.

| | |
|---|---|
| `Sf.come` | at word 1306, with the thread table's address in x9, it is at `run` |
| `Sf.did_on` | after any step until word 1374 or 1402 it is still at `p`, or it has gone on as the model does (`Sf.MvP`): `run` to `pSnap` only if it has just read a flag that is not 0, then as `park` does, then `rCnt false` |
| `Sf.next_on` | the same against `Stw.next old 16`, the model's thread choosing to park where it has the choice (`act`) |
| `Sf.On.oth`, `Sf.On.goes` | others may write anything but the thread's own words (`ownP`); it is at an end, or it can go on |
| `Sf.ex_cok`, `Sf.ex_come`, `Sf.ex_onrel` | an example for which all that is asked holds: thread 0 comes, thread 1 has the flag |

`imgcheck` compares the 68 words with the image's.  What it does not say is what is said above for the others.

**D2 is done**: every access to a shared word that a place of the model stands for is one that the code makes there, between a thread's first step and its last, but for two kinds that are elsewhere:

- `scan` and the collection itself are D3's, a run with nobody in the way, not single steps.
- `out`, `born` and `j3`, a thread that ends or begins, are not proved (`%thr-trampoline`, "taken for granted" above).

And what a running thread chooses (`Act`) is the program's.

**D4, the threads side by side** (2026-12-31: `Proofs/Side.lean`, `Proofs/Together.lean`): 16 threads, one memory (`Ws`), and one step of one of them at a time, whichever.  What D2 has of each thread by itself holds of all at once.

- `Lc` has all the words that the handshake is about, of all threads, and the stacks; `Wl.Ok` says that no byte is in two of them.  `Lc.wr i p`: what thread `i` may write when it is at `p`.  `Lc.ow i p`: what it needs that others leave alone.
- `clash`: no thread writes what another one needs.  For most words that is so because each has its own.  Region 0's frontier and limit are written by the one that gives the flag back and by the first thread when it stops; that they do not do so at the same time is the
  handshake's invariant (`Stw.Inv`), not a matter of addresses.
- `Rl`: what a thread is at.  A piece of D2 (`Sf`, `Tk`), the program, or the collection.  `All`: each is where the model has it, and memory has the model's flag, states and count.

| | |
|---|---|
| `All.piece` | whichever thread in a piece makes a step, `All` holds after it, of the same state of the model or of the next one |
| `All.prog` | so it does when the program makes one, in a safe region or not, if that writes none of the words above and to no other's stack |
| `All.enter`, `.slept`, `.leave`, `.back`, `.come`, `.came`, `.take`, `.begins`, `.give` | from the program into a piece, from piece to piece, and back |
| `All.begins` | when the collection begins the thread has the flag, and no other one's record says RUNNING: what `Stops` (D3) has to be told |
| `Sit.good`, `Sit.piece` | with the model's own theorem: as long as every step is `Calm`, no thread runs with an address that is out of date, none runs while the objects move |
| `Ex16.ok`, `Ex16.all` | sixteen places for which all that is asked holds, and the start of the model there |

A place at the end of a piece is now part of what `Sf.Out` and `Sf.End` say; and that region 0 is the first thread's is asked only where a thread looks whether its region is that one, as it is not so of the piece that gives the flag back.

**The collection among them** (2026-12-31: `Proofs/CollMid.lean`, `MidRun.lean`, `AmidStep.lean`, `AmidColl.lean`, `AmidRest.lean`, `AmidOk.lean`, `AmidEx.lean`).  Above, the one that collects is only at a place.  Here its steps are taken one by one, between those of the others.

- D3 said what a run touches, so that others may write everywhere else.  But the others also read: where the thread table is, the flag, the states and the SPs in the records, and the collector reads those too.  So `Oth` has two sets now: `D`, what the others write, that no step touches;
  and `R`, what they need, that no step changes.  Every step of `Qt` says both; what a piece writes is read off the memory that its run on symbols ends with, a list of stores (`segA`).  In the block there is also no `LDAXR` or `STLXR`: what one of those does hangs on others.
- `coll_mid`: from where the waits are over (word 1585) to where the flag is given back (word 3390) the collection is one such block.
- `Under k`: a block is under way, others have written meanwhile, and `k` steps are left.  `Amid`: one thread is `Under` in the collection's block, and each other one is where it rests: in a safe region, waiting there or in `park` for the flag, or not there at all.

| | |
|---|---|
| `Amid.begin`, `Amid.coll` | the waits are over: the block begins |
| `Amid.own` | the one that collects makes a step: all others are where they were, and one step less is left |
| `Amid.piece`, `Amid.prog`, `Amid.hand` | another one makes a step, in a piece or in the program, or goes from one to the next: the block is as far as it was |
| `Amid.ends` | so whatever the others do, the block is at its end after that many steps of its own |
| `Amid.front`, `Amid.give` | the model's thread goes past its `scan`s, and the flag can be given back; memory is as the collection has left it, but for what the others have written in `D` |
| `rest_sf`, `rest_cm`, `rest_tk`, `rest_prog` | what a thread writes and needs where it rests: a few words, listed in `Wl.frD` and `Wl.frE` |
| `Amid.ready` | all that is asked of memory follows from `ReadyS`, if what others write is none of what the collector looks at (`Rcx.Aw`) |
| `DemoAm.amid` | an example for which all of it holds: thread 1 is in a safe region, with pointers on its stack; it may write below the SP that it has published, and the four words that the handshake has for it |

Two things came out of writing the example.  A thread's words from its published SP on are roots, and the collector writes those that are pointers: so none of them may be among what the thread needs, but for one that waits in `park` before a collection of its own, whose two words there are the table's address and
a small number.  And the count of those who wait for the flag (table, +0xC8) had been asked to stay as it is, which would have kept others from waiting; it is only looked at after the flag is given back.
  (That was not all of it: see "nobody waits" in section 31, 2027-01-02.)

**From the call to the collection** (2026-12-31: `Proofs/Retry.lean`, `Solo.lean`, `WayIn.lean`, `CallNow.lean`, `WayAll.lean`, `WayEx.lean`).  On its way to the flag the thread is beside others that run, too, and may collect themselves before it gets there.

- The count of those who collect goes up with a `LDAXR` and a `STLXR`, and the `STLXR` may fail as often as it likes.  So there is no number of steps that are left, and `Under` does not do.  Others may count themselves at the same time, and store the time in the same word: nothing is known of what is in those words (`Shd`).
  `Flow`: the places where the thread's next step is at such a word, and what each leads to, whatever it finds; `Own1`: what is needed of a thread's own piece, whether it is a block or such a way.
- `Solo`: one thread is in a piece of its own, and to the handshake it is the program, that runs.  The others do whatever they do.
- What the collection starts from is not memory at the call: others have run since, and if one of them has collected, the words in the thread's frame are other addresses now.  So `callNow` is the call as if it were made at that moment, with the registers that the frame has then.  `ReadyS` is asked of it.

| | |
|---|---|
| `way_a`, `way_in` | words 1278 to 1305, and 1374 to 1491, others writing elsewhere or in `Shd` |
| `Solo.own`, `.piece`, `.prog`, `.hand` | the thread, or another one, makes a step |
| `Solo.start`, `Solo.come`, `All.second`, `Solo.take` | from the call to the look at the flag, to the second piece, to where the flag is taken |
| `All.since`, `since_oth` | what the way has written is still there when the waits are over |
| `Tally`, `All.lone` | the count is the sum of the threads' marks, and 1 when the waits are over |
| `Amid.now` | so the collection begins, with `callNow` as its call |
| `DemoAm.way` | the call of the example above: all that is asked of it holds |

What is asked and not proved: that others write only what is in `D` (`Aps`), and that each of them changes the count only as it changes its mark (`Cnt`), which is 0 whenever it does not run.  (At first the count was asked to be 0 here; section 31 says why that would not do.)  The ways from there that do not go straight on to the count are below.

**From the flag's clearing to the program** (2026-12-31: `Proofs/WayOut.lean`, `OutEx.lean`).  When the flag is clear the others run, and may collect, before the thread is back: it has its registers to fetch from its frame, and the count to take down, once more with a `LDAXR` and a `STLXR`.

- `atRel_back`: from where the flag is given back the collector alone would come to a machine `m5`, and for that `SweptS` holds.  Memory there is what it was at that place but for eleven words, that are listed (`Rcx.Gv`): region 0's frontier and limit, the thread's note of its count, the flag, six under SP, and the count of those who collect.
- So `SweptS` is said of memory at the moment when the flag is given back, but for what others have written in `D`.  It cannot be said of memory at the return: the others have run since.
- The registers are the thread's own.  At its return it has those of `m5`, all 31, and SP and the address too (`Solo.home`), if its frame has stayed.

| | |
|---|---|
| `Amid.back` | the block of the collection is at its end: the flag can be given back, and memory is as `SweptS` has it, but for the others' writes |
| `All.keepS` | what the thread does there leaves its frame as it is |
| `All.home`, `way_out` | then it is in the last piece of its own (words 3427 to 3453), a `Flow`; the others do whatever they do |
| `atRel_cnt` | the count is still 1 when the flag is given back, and the time is still a tagged number |
| `Solo.home` | and at the end of that it is the program again, with the registers of `m5` |
| `DemoAm.given`, `DemoAm.home` | all that is asked there holds in the example |

For this `All.piece`, `Solo.piece` and `Amid.piece` now say which piece the thread is in after its step: the same one (`Rl.To`).

**The way back without a collection** (2026-12-31: `Proofs/WayBack.lean`, `BackAll.lean`, `BackEx.lean`).  `bakW` has the words 1376 to 1408, which no theorem had yet.  A thread comes there in two ways, and in both nobody has the flag when it looks.

- It has not waited, and x25 is 0, as a poll makes it.  Then x25 becomes the limit that its space's block has (word 1399).
- It has waited in `park`, and x24 and x25 are new.  Then x16 in its frame, the end of what it wants to allocate, is reckoned from the new x24 (words 1402 to 1405).

If x16 is under x25 now, the registers come back from the frame and it returns; if not, the second piece begins, with the count.  There is no `LDAXR` in it, so the way back is a run of a known length.

| | |
|---|---|
| `way_lim`, `way_wish` | the two ways to the question (word 1406) |
| `way_back`, `way_full` | there is room, and it returns; there is none, and it is at the count |
| `All.room`, `All.full` | the same among the others, not having waited |
| `All.room'`, `All.full'` | and having waited |
| `Solo.none` | at the end it is the program again: SP, the address and all registers are those of a return from the call, but for x16, x24 and x25, and memory is as it was, but for x16's word in the frame and what others have written |
| `DemoAm.room`, `DemoAm.room'` | all that is asked there holds in the example |

The limit is a word that another thread writes, too, when it gives the flag back.  That it does not do so while this one runs is the handshake's invariant (`Stw.Inv.busy`): so `Aps`, what others may write beside a thread in a piece of its own, now leaves that place out.

**What is left of D4:**

- A run of the program and such collections, one after the other.  What is said of each piece is said of a step or of its end; nothing joins them to one theorem about a program's run, as `stopped_returns` does where the others are stopped from the outside.  Section 31 has a design.
- Another thread's collection of its own heap among the others: the first thread's is no longer in its way (section 31, E0), but of the other one's steps it is asked, not proved, that they are such as a program may make.
- Threads that begin and end, memory in more than one order, and what `Calm` leaves out: a3a12c59 needs that condition, as D1 shows.

## 31. One theorem about a whole run.  E0 to E3 done (2026-12-31), F0 to F6 (2027-01-02)

Section 30 ends with pieces: each is said of one step, or of the end of one stretch.  What is wanted is one statement about a run: sixteen threads, any one of which makes the next step, for as long as they like, with as many collections as there are.

**What was looked up for this**

- *Only the first thread takes the flag.*  Word 1491 sends every thread whose region's block is not 0x10000040 past the flag and the waits, and `Wl.Ok.rb` says that only thread 0 has that block.  So there are never two that want the flag.  The model allows it (`Stw`, any thread), which does no harm.
- *Two collect at once all the same*: thread 0 the first region, or any other thread its own heap, stopping nobody.  What they share is the count at 0x10000EE0, the witness at 0x10000EE8, and the times from 0x1000FF00 on.
- *Section 30 asked that the count is 0* when the second piece begins, and that no other thread writes it meanwhile.  Both are false as soon as another thread collects its own heap at that moment, and nothing forbids it to.  A theorem about whole runs on top of that would leave out the usual case.  So this went first (E0, done).
- *During a collection of the first region the count is 1*, and that can be proved: all others are stopped then, and none is stopped between its own `+1` and its own `-1`, for there it neither polls nor sleeps nor looks at the flag.
- *`Runs` has one thread.*  Its rule for a collection (`gcOn`) puts in the whole memory anew, from `E.gc`, whatever that is: there is room in it for what others have written.  Its row for the traps 0x542 and 0x543 (`safe`) holds only while the thread table is not in use.  So a program that starts threads and then makes a
  blocking call had no `Runs`; it has now (E3).
- *A step's touches need no theorem for each template.*  `mtouch` says it of any step.  "The others keep off what this run touches" can be asked of the run itself, and `Qt` follows from the run and that; the templates' theorems stay as they are.

**The statement, in three theorems**

*T1, the threads together* (machine steps only, nothing about bytecode).  Thread 0 is always at one of these, and each has its predicate already:

| where thread 0 is | said by | goes on to |
|---|---|---|
| in the program | `Rl.prog` | the first piece, by its call; or a safe region and back (`Sf`) |
| words 1278 to 1305 | `Solo`, `Q1` | the look at the flag (`Solo.come`) |
| the look, or in `park` | `Sf.On` | the second piece, or the way back (`All.second`, `.room`, `.full`, `.room'`, `.full'`) |
| words 1374 to 1491 | `Solo`, `Q2` | the flag (`Solo.take`) |
| the flag and the waits | `Tk` | the collection (`Amid.now`) |
| the collection | `Amid` | giving the flag back (`Amid.back`) |
| giving it back | `Sf`, `C.u = 2` | the last piece (`All.home`) |
| words 3427 to 3453 | `Solo`, `Q3` | the program (`Solo.home`) |
| the way back, no collection | `Solo`, `Q3` | the program (`Solo.none`) |

`Tour` is that table as one inductive type with what each place has to remember (the call `m0`, memory when a piece began, `m5`).  Every other thread is in the program, in a safe region's piece, or at the entry's look; its collections of its own heap count as steps of its program.  Then:

    theorem Tour.step : Tour … s w R p → (thread k makes a step, w to w') → Fair … → ∃ s' R' p', Tour … s' w' R' p'
    theorem Tour.run  : a run of any length from a Tour ends in one, and every collection in it was as `SweptS` says,
                        of memory as it was when that collection began

`Fair` is what is asked, and it is a list, not an assumption hidden in a name: the step is `Calm`; a step of a program writes none of the handshake's words, no other thread's stack, and nothing that a thread in a piece of its own is at; and when thread 0 calls the collector and no one has the flag, `ReadyS` holds of memory as it is when the waits are over, but for the count of those who wait for the flag.

*T2, thread 0's program among the others.*  `Runs` for thread 0, with `E.gc n` being what its `n`-th collection did in this very run.  Between two collections others write only where thread 0's run does not touch (asked of the run); at a collection memory becomes what it is, their writes in it.
Conclusion: that of `stopped_returns`, with no thread stopped from the outside.

What T2 will not say: that thread 0 sees what another thread writes, other than after a collection.  A program that waits for another one's word is outside `Runs`, and stays so.

*T3, a program of another thread.*  Its words move at a collection that it has not made, while it is stopped.  `Runs` had no rule for that.  It is at the end of this section, and done since (2027-01-02).

**The order**

| | what | about | how sure |
|---|---|---|---|
| E0 | **done**, see below | 11 files changed | |
| E1 | **done**, see below: `Tour`, `Tour.step`, `Tour.run`, and examples that start as one | 1,570 lines | |
| E2 | **done**, see below: T2, for any number of collections | 1,250 lines | |
| E3 | **done**, see below: the traps 0x542 and 0x543 with the table in use, in `Runs` and in T2 | 980 lines | |

For comparison: D4 so far has about 3,650 lines.

**What stays out**: threads that begin and end; memory in more than one order; that a wait ends; and the condition `Calm`, which a3a12c59 needs (section 30) and the repaired handshake does not.

**Where it could fail.**  In E1, `D` is one set for a whole piece.  If what others may write differs between two steps of one piece in a way that matters, as region 0's limit did (`Stw.Inv.busy`), the set has to be made smaller by the model's invariant, not by asking more.  If that is not enough, `D` becomes a function of the model's
state.  That would touch `Under`, `Own1` and `Solo`, some 300 lines, and nothing below them.

**E0: whoever else collects** (2026-12-31: `Proofs/Retry.lean`, `WayIn.lean`, `WayOut.lean`, `CallNow.lean`).  The words that all who collect use are `Shd`: the count, how often it was more than one, and when the last one began.  They are the others' to write now, and what the first thread finds there may be anything.

- `Flow` has taken the place of `Loop`.  It has any number of places, and at each the thread's next step is at a word of `Shd`: a `LDAXR` (`Stp.ldx`), a `STLXR` that stores or fails (`Stp.stx`), or a store (`Stp.str`).
- The way in has five (`Wp`): the pair for the count; the pair for the second word, where it goes if it was not the first (word 1422 has both ways now); and the store of the time.  The way out has two (`Wo`).
- *How the count is known.*  A thread's mark is 1 from its own `+1` to its own `-1`, and 0 else.  `Cnt`: a step changes the count by as much as the mark; for the first thread's own steps in these pieces it is proved (`Solo.own`), and for all steps of the handshake (`All.steady`).  So the count is the sum of the sixteen marks (`Tally.step`).
- `All.lone`: when the first thread has waited for all, nobody else runs, so all other marks are 0, and the count is 1.  With the time, which is a tagged number because all store it so, that is what `Amid.now` wants (`Rcx.Since.of`).
- `Amid.back`: at the end of the collection the count is 1 and the time a tagged number, so that the sum is right again when the others go on.
- `DemoAm.second`: the first thread begins its collection while the count is 1, another one's.

The spin at words 1436 to 1448, for tests only, is not covered: its limit at 0x10000EF0 is asked to be 0, as before.

**E1: a whole run of the threads** (2026-12-31: `Proofs/Tour.lean`, `TourOth.lean`, `TourOwn.lean`, `TourColl.lean`, `TourRun.lean`; the examples `TourEx.lean` and `TourExColl.lean`).  T1 is proved, and is what the design says but for the names:

    theorem Tour.run : (it begins in order) → (all that `Asks` lists is so of each step) →
      ∀ n, ∃ x, Rea … n x ∧ Tour L c0 κ x (r n)

`r n` is memory and the sixteen machines after `n` steps, `k n` the thread that makes the next one: any sequence at all.

- `Tst` is what is said of a moment: where the first thread is (`Pl`, the nine places of the table above), the model's state, what each other thread is at, the marks, and the list `H` of the calls that have returned.
- `Tour` says that all of it is so.  In it are `Stw.Reach`, so that the model's theorem holds at every moment (`Tour.good`), and `Ev.Ok` of every call in `H`: **a call that has returned without a collection has the registers of the call, but for x16, x24 and x25; one that has collected has done what `Rcx.Back`, and so `SweptS`, says, of memory as it was when that collection began.**
  The list only grows (`Nx.hist`), and has the call when the thread is in its program again (`Pl.Tu.over`).
- `Tour.step`: whichever thread makes the next step, all is in order after it.  Before a step the thread may go on from one thing to the next, which costs no step; `Rea` has those states, too, and `Asks` is asked of them.

`Asks` is what the design calls `Fair`, and **is all that is assumed of a step**:

| | |
|---|---|
| `calm` | no thread wakes while another has the flag, which a3a12c59 needs |
| `on` | a program's step writes none of the handshake's words, to no other's stack, nothing that the first thread is at in a piece of its own; it changes the count by as much as its mark; a thread that does not run has no mark |
| `enter`, `leave`, `look`, `call` | a thread that goes into a piece is at its first word, with the registers and the stack that the piece is about (`Cll.Ok`, `Cll.Here` for the collector) |
| `gb` | when the first thread has waited for all: `ReadyS`, room, and apartness (`Gb.Rd`), of memory as it is then; the others rest where the collection leaves them alone; the number of collections has not come near 2^63 |

*The examples found a mistake in a condition.*  `Cll.Ok` asked that the frame be apart from all 26 words of the look at the flag.  That can never be: word 16, the one at SP, is the frame's first.  The look only reads it (`Sf.mayP16`), so now it is left out.  With the condition as it was `Tour.run` was true and said nothing of any run with a call.
*And one was found later* (2026-12-31), in `Asks`.  What it asks of a program's step it asked of the first thread's steps in the collector's entry and way back, too; and there the thread changes the count, which a program's step must not.  So nothing could satisfy it past the first `LDAXR`/`STLXR` pair, and `Tour.run` said nothing of a run that comes to a collection.
Now those are asked only where the thread is in its program (`Tst.Its`), and `Asks.way` says that on the way to a collection and back nothing is asked but `calm` and `gb`.  The two examples, at the call and at the flag, had not come to such a step.
`DemoAm.okX`, `here`: the conditions of a call hold together.  `tour0`, `asks0`: a run begins in order, and what is asked of the first thread's first step holds, whatever it does.  `rd`, `tour1`, `asks1`, `collects`: so it is where the thread has waited for all, and the collection begins.
The examples are those two moments, not a run from one to the other.

**E2: the first thread's program among the others** (2026-12-31: `Proofs/AmongLay.lean`, `AmongDid.lean`, `AmongPath.lean`, `AmongRun.lean`, `Among.lean`, `AmongX.lean`; the example `AmongEx.lean`).  T2 is proved, for any number of collections:

    theorem Pth.returnsX : (what `Asks` and `Pth.Alone` list is so) → (the bytecode's run returns, `Runs`) →
      (at some moment the first thread has returned as `Back` says, but for the bytes that others write)
      ∨ (from some moment on it makes no more steps in its program)

- *The run as one path* (`Pth`, `Tour.path`).  `Tour.run` says that there is some state of affairs at each moment.  Here there is one for each, following on the one before; so it is settled which calls have returned, and what each has done.
- *The run alone* is the one that `goesX` speaks of, in which a call of the collector is one step.  Its collections are `Pth.gc`: what those of this very run have done.  The kernel's answers are `Pth.ans`: those that this thread was given.  Both are found by how long the program's log would be if it ran alone, where a call counts two entries (`Pth.gl`).  `Pth.env` is `Env` with the two.
- `did_gc`, `did_none`: **a call that has come back among the others is a collection as `Gc.Did` has it**, the memory being what is there when it is back, others' writes in it.  One that has come back without a collection is one, too, that moves nothing.
- `Pth.among`: at every moment that the thread is in its program its machine is that of the run alone, but for the bytes `W h` that others write after `h` calls have returned (`Run`).
- `Pth.env_ok`: the collections leave the stack's and the code's addresses alone, which `goesX` asked; here it follows.
- The bytecode's run is in the code without the collector's first word and without word 1278, to which that goes (`Cut`).  `imgcheck` now looks at the code without both: the image is placed there, too, and so are the 576 pages of two libraries that were looked at again.

`Pth.Alone` **is all that is assumed besides `Asks`**, of the moments when the first thread is in its program:

| | |
|---|---|
| `off`, `oth` | its steps look at none of the bytes `W h`, and the others write no others |
| `ex`, `clr`, `svc` | it has no `LDAXR`, `STLXR` or `CLREX` but in the traps of E3, and makes no thread |
| `tr`, `on`, `call` | the collector is at `a`; it calls at word 1278 and nowhere else |
| `trap`, `tvis`, `toth` | those of E3, below |
| `vis`, `gb` | what a program takes to be left alone by a call (its stack from SP up, the words of `Cfg` and `Hw`) is none of the others' to write, then and in the collection, and none of the way's |

*What it does not say.*

- That the thread comes to the end.  It may be given no more steps, or wait for ever in a call; the second case of the theorem is that.
- Anything of a program that uses exclusives, or starts a thread.  (Safe regions: E3, below.)
- Anything of what it reads that another thread writes, but after a call: then memory is what it is, and `W` may be another.
- That the bytecode's run exists: `Runs` is a hypothesis, with the collections of this run.  What `SnapA.okS_lasts` and the like say of one thread's heap is not joined to it.
- T3, a program of another thread: at the end of this section; done since (F0 to F6).

*What the example shows.*  `DemoAm.alone` is a whole run of which `Asks` and `Pth.Alone` are so together: the first thread goes from the collector's first word to word 1278, calls, and makes the first step of the way; then the second one runs for ever.  `vis0`, `gb0`: at a call whose collection can begin (`rd'`) the program's words are left alone.
`DemoCo.back` (`AmongCollT.lean`, `AmongCollA.lean` to `AmongCollF.lean`) is **one that collects and comes back, while the other thread writes**: the same call, and the two threads step in turn.  The first one calls, takes the flag, looks at the 16 records, collects, gives the flag back and returns.  From some step on it is in its program, and the list has one collection, which did what it should (`Ev.Ok`) and came back to the word after the call; and all of `Asks` and `Pth.Alone` is so of the whole run.

- The first 403 of its steps the kernel computes.  The collection has far too many for that (the stack alone is 65536 words); that there are such steps the theorems about the collector's pieces say (`coll_`, `rel_`, `out_`), so how many they are is not known.
- Where the thread is at which step (`Bd`) is not computed but shown: a place is left at the latest where the machine does what none of the place's words does (`no54`, `no118`, `no403`, `noN`).
- When the model says that it has waited for all, memory is `W` but for the second thread's word, and of `W` `rd'` was shown before (`mem_W`, `scan_`, `rd_`).
- *The second thread writes all the while* (2027-01-01).  It is in a safe region, and counts in a word of its stack below the SP that it has published (`u`, three words of code): on the way to the flag, in the collection, on the way back and after.  Every other step of the run is its.  `back` has one such store in the collection (step 805 of the run: the word goes from 133 to 134), and `counts` says that from its first store on the word is one more after any six steps of the run.
- So each thread is where it would be alone, but for the other's bytes in memory (`thr`).  For the first one that is shown step by step: none of its steps looks at that word (`offT` for the computed ones, and `coll_mid` and the other theorems for the rest, which say it of all that others may write), so each is the same step whatever the word says (`Ov`).
- *What a collection asks of memory outlasts what others write* (`Gb.Rd.oth`, `Proofs/RdOth.lean`; 2027-01-01).  `Gb.Rd` is asked of memory at the moment at which the collection begins.  If it was so at `m`, it is at `m'`, where others have written any of the bytes that are theirs to write (`Gb.D`), whatever they have written there.  So it need be shown of one memory only, and here that is `W`.
  For: the collector's words, those that say where the others' roots are, the roots, the heap and its marks are none of those bytes (`Gb.Rd.ow`); `ReadyS` goes by nothing else (`ReadyS.oth`); and the collector's run that begins at `m'` is the one that begins at `m`, but for memory (`rcxS_oth`), and there is as much room for it (`Rcx.oth_fits`).
  Two things are asked besides: that `m` is a call of the collector (`AtGc`), and that a few bytes have stayed of which `Gb.D` does not speak (`Gb.Al`): the word that asks all to stop, the count of the caller's bindings and where they are, and the config words.
- *That nobody waits for the flag was asked, and should not have been* (found 2027-01-02, by the example of F6, and put right).  `ReadyS.wt` says that the count of those who wait for the flag is 0, as it is when the collector is called with nobody else about.  `Gb.Rd` asked `ReadyS` of memory as it was, so a thread that waited in `park`, which has raised that count, was in no run that the theorems spoke of, save in the few steps before it raises it.  T1 and T2 were true, but said nothing of the usual case.
  The count is the others' to write, and where the collector gives the flag back `Sf` says what it does whatever the count is.  So `Gb.Rd` now asks of the same memory with a 0 there (`Gb.wm`), which is what the supposed call finds (`Gb.mz`); `All.now` lets that memory differ from the real one wherever others may write; and that the word is among those is asked instead (`Gb.Rd.ww`).
- Until then the second thread had to rest for eight steps, in which the first one goes from the last record to where the collection begins.  It does not now.

Two conditions were too strong and were found in this way.  A call that has returned kept only what was apart from all words of the last piece, those that it only reads among them, and the thread gate is one of those (`Cll.Wk` now has those that it writes).  And `Pth.Alone` was asked of states that the run does not come to (`Pth.Bt`).

**E3: a program that goes into a safe region, and out of it** (2026-12-31: `Runs.trap` in `Program.lean`; `GoesG.trap` and `Gc.DidT` in `Proofs/Gc.lean`; `Proofs/AmongTrap.lean`; the example `AmongTrapEx.lean`).  The theorems are E2's, `Pth.among`, `goesX` and `returnsX`: they hold now for a program with these traps in it, whatever number, with collections between.

- *One step for the program.*  An instruction `Ins.trap out` is trap 0x542, or 0x543 (`out`), of a thread that others know of.  In `Runs` it is one step, as a call of the collector is: memory is what is there when it is over (`Env.gc` has it), x24 and x25 too, VR is NIL, and every other vreg but the scratch registers' is as it was.  The program's log gets one entry of its own.
  `.x (.safe out)` stays what it was: the trap of a program whose thread table is not in use.
- *What the machine does is the trap's 85 words, or 202*, one at a time among the other threads' steps: that is `Sf`, of section 30.  `Pth.goT`: it goes in with the step that it makes at the first word.  `Pth.outT`: it comes out at the end, with its registers, or never.  `didT`: then it has done what `Gc.DidT` says.
- *The code.*  The bytecode's run is in the code without the first words of these traps, as it is without the collector's (`cut_blank` takes any number of words); so no run goes into one in another way.  `imgcheck` looks at the image, and at the pages, with every such trap as one step and those words out: all 7 of the CLI are placed so.
- `Tour` had to say more of a step in a trap, and says it now (`TrapStep`): nothing is written but the trap's own words (`Sf.Kp`), and the thread is out of it only at its end, without a step.
- `Pth.gl` counts one entry for a trap, two for a call; `Pth.ix`, by which `W` goes, both.  So what others may write can be another set after each safe region, too.

What it asks, in `Pth.Alone`:

| | |
|---|---|
| `trap` | at the first word of such a trap the thread goes into it (`Asks.enter`, `Asks.leave` say with what registers and stack) |
| `tvis` | what the program takes to be left alone is none of the trap's words (they are below SP, in its record, and in the handshake), and none of the others' to write |
| `toth` | nor do others write it while the thread is in the trap |

*What it does not say.*  That it comes out: the way out waits while another has the flag, and the second case of the theorems is that, too.  What the program does between the two traps is not looked at: that a blocking call there keeps off the heap is not asked, and not shown, and a program that does not breaks `Asks` only if others then write what it reads (`off`).

*What the example shows.*  `DemoTr.aloneT`: for either trap a whole run of which `Asks` and `Pth.Alone` are so together.  The first thread is at the trap's first word and goes in; from then on the second one runs.
`DemoRd.roundT` (`AmongRound.lean`) is one that comes out again: the two threads step in turn, the first one goes into 0x542 with step 0, is in its program again when it has made 64 steps, goes into 0x543 at once, and is in its program again when it has made 123.  So `Pth.outT`'s first case is had, twice, of a run in which all is so that is asked; and the bytes that the program takes to be left alone are after each trap what they were before it.
*The second thread writes all the while* (2027-01-02).  It is in a safe region, too, and counts in a word of its stack below the SP that it has published, with the three words of code that it has in `DemoCo.back` (`u`, `Q`).  Every other step is its.  `roundT` names one store while the first thread is in 0x542 (step 7 of the run: the word goes from 0 to 1), and one while it is in 0x543 (step 151: from 24 to 25); `counts` says that from its first store on the word is one more after any six steps.
The first thread comes out of each trap at the step at which it would alone, and with the same registers and memory but for that word.  For none of its steps looks at it (`offA`); and what the model says of a thread in a trap it says of it without the other's bytes, too (`atQ`), for they are in none of the trap's words (`wQ`).  No condition of `Asks` or `Pth.Alone` had to change.

### T3: a program of another thread.  A design, and F0 to F6 (2027-01-02)

T2 is about the first thread, the one whose region's block is 0x10000040.  The others differ from it in three ways: they are stopped, and their words are moved by a collection that they did not ask for; they do not take the flag when they collect; and `Tour` says much less of them.

**What was looked up for this**

- *How one is stopped.*  The first thread writes the flag at 0x10000FC8.  The other one's poll (`yield`) sees it, puts its limit by in its own region's block (+0x38) and has 0 as limit.  Its next heap check then calls the collector, whatever room there is; that looks at the flag and waits in `park`.
- *`Runs` cannot say this now*, for three reasons.  The poll reads the flag in the program's own memory (`Runs.pollS`), and here another thread writes it, which `Pth.Alone.off` forbids.  The rule for a collection (`gcOn`) asks that the limit is not 0, and so does `AtGc`.  And `safepoint`'s poll ends the run where the flag is up.
- *Its registers are moved, too.*  The collector's entry puts 28 of them in the frame, and `park` publishes an SP below that (it has pushed x1 to x4 first).  So they are among the first thread's roots: `SweptS.rt`, with `s_oth`, says that the word at each such place is afterwards what became of it.  The way back takes the registers from there.
- *More than one collection can pass meanwhile.*  The flag can be up again before the thread has looked.  So what it finds is what several collections have made of its words, one after the other.  `Gc` has room for that: it is a map of words and a memory, and says nothing of what is in the objects.
  And each of them falls wholly into the wait: the first thread's collection does not begin while this one runs.
- *Its own collection.*  Word 1491 sends it past the flag and the waits.  Alone, that call is proved (`coll_call`, the second case of `Rcx.Who`), and so is what it touches (`call_touch`).  Among others it is not: the count and the time are the others' to write there.
- *What is there for any thread*: `Solo.start`, `.come`, `.none`; `All.room`, `.full` and the two after `park`; the trap's piece `Sf`.  *What is tied to the first one*: `Cll.Ok` (thread word, processor and block), `Now2.first`, which the way in uses, `Solo.home`, and all of `Amid`.
- *What `Tour` has of another thread* is three places: in its program, in a trap, and at the look at the flag or in `park`.  The way to the look, the way back, and the whole of its own collection count as its program, and that it writes there only what it may is asked (`Asks.on`), not proved.
- *Blocking calls in the image.*  There are 7 traps.  Six are in three functions of `net/hosted-sync.lisp`, in pairs: 0x542, the arguments from the slots, the system call, its result into a slot, 0x543, that slot again, return.  One 0x543 is alone.  Between the two of a pair the code has raw words only; the caller's registers are in the frame, which in a3a12c59 is among the roots.

**The statement.**  For any thread `c` below 16, what `Pth.returnsX` says of the first one:

    theorem (what `Asks` and `Alone c` list is so) → (the bytecode's run of c returns, `Runs`) →
      (at some moment c has returned as `Back` says, but for the bytes that others write)
      ∨ (from some moment on it makes no more steps in its program)

`Runs` is that of `c`, and its collections are of three kinds: one that it makes itself; one in which it has only waited; and a safe region in which others have collected.  In the last two its words have become what the first thread's collections have made of them, and nothing is said of how many those were.

**What `Runs` needs** (F0)

1. *A poll whose answer comes from outside*, as the kernel's answers do: `Env` gives, for each poll, whether the flag was up.  If it was, the limit is put by and is 0.
2. *A heap check with the limit 0 that goes on.*  It is a call of the collector like the others, but the limit that it finds is 0, and the one that it has afterwards is the block's.  It may also come back with nothing moved.  (A `safepoint` that finds the flag up would be the same, but no source uses one, so it has no rule.)
3. *A safe region after which the words have moved.*  Afterwards slots, saved registers and pushed words are the moved ones; of the registers only VN, VA and VL are known.  The image's functions read only a slot then.  The rule of E3 (every other vreg as it was) stays for the first thread, whose words nobody else moves.

The proofs about one thread must go through with these rules as they do now.  Each is a new case in the theorems about `Runs`, as `trap` was in E3.

**F0, done (2027-01-02).**  `Runs` has four new rules (`Program.lean`).  `gcW` is a heap check that finds the limit 0: the collector is called, and afterwards slots, saved registers and words are what `Env` says that the call made of them.
`look0` and `lookS` are a poll that finds the flag down, and one that finds it up, when the flag is the others' to write: `Ins.look` stands for such a poll, and what its load finds comes from `Env` (`Gc.lk`).  `wake` is 0x543 when the words have moved: slots and saved registers are the moved ones, and of the vregs only VN, VA and VL are known.
The machine's side is `GoesG.wait`, `.look` and `.wake` (`Gc.lean`, `Look.lean`, `Call.lean`), for functions with and without homes.  For the first thread `Env` says that none of the three happens (`Gc.Own`), so what was proved of it stays as it was.
`imgcheck` places the image once more with these: the flag's load is left out of all 8,916 polls, and behind each 0x543 no function with homes expects a register to have stayed.  It passes, for the CLI and for both sets of JIT pages.

**F1, done.**  `Proofs/Seat.lean`.  A thread's events are the calls of the collector, the traps and the polls' loads.  `Seat` says with which step each begins, when the thread is back, and what had been done by then.  `Seat.Ok` is all that is asked; `Seat.goesX` and `Seat.returns` say of any thread what `Pth.goesX` and `Pth.returnsX` say of the first.
They do not mention `Tour`.  That a thread among the others is such a `Seat` is F2's and F3's.  `Pth.returnsX` is not proved by way of it; the first thread keeps its own.

**F2 and F3, done.**  `Proofs/SeatWay.lean`, `Proofs/SeatRun.lean`.

- *Where it is* (`Wt`): words 1278 to 1305; at the look at the flag, or in `park`; on its way back; or in a collection of its own heap (F5).  `Wt.turn` and `Wt.go`: with every step, of any thread, it stays in one of these places or goes on to the next.
- *What its words have become* is one map `ρ`, and there is no list of collections: each that ends while it waits puts its own map behind the one before (`Mvd.comp`).  That each place in the frame and on the stack is a root follows from the SP that `park` has published (`parked`, `par_oth`, `coll_word`).
- *`Pth.Usr.ok`*: so a thread that polls, calls the collector and waits is a `Seat`.  `Pth.returnsO`: it returns what its bytecode's run returns; or it makes no more steps; or it is for ever in one call, and then in one of the places above; and for traps see F4.
- *What is asked*: `Pth.Usr`, of its program and of the others while it runs; `Pth.Wat`, of the steps while it waits.  The latter has `Gb.Sees`: that the record of the thread says how far its stack goes, and that the first thread's collection writes neither that stack nor the words that templates read.
- *Still asked, against the plan*: the part of `Asks.on` that is about this thread in the collector's words.
- *The example comes last*, with F6.  F4 and F5 changed what `Usr` and `Wat` say, and an example made before that would have had to be made again.

**F4, done.**  `Proofs/SeatStep.lean`, `Proofs/SeatNap.lean`, and the two above, which changed.

- *What the program knows of memory* (`Seat.V`, `Pth.kn`).  Between the traps the first thread may be in the middle of a collection, and then this one's stack is not as its program has it.  So the program runs in a memory of its own, `V`: its steps change it as they would alone, the others' do not, and when it is back from a call or from 0x543 it is what is there.  Asked is that no step of it loads a byte that differs (`off`).  It may store to one: `stepK_same` says that such a step does the same in both.  This took the place of the set of bytes `W` that others may write, which F1 to F3 had.
- *What its words have become* (`Nm`): each word of the stack, from the SP on that 0x542 published, is `ρ` of what the program has there; while a collection is on that is said of memory as it was before.  `Nm.turn` and `Nm.go` go through everything that any thread may do.  Each collection of the first thread puts its own map behind the one before (`gaveN`).
- *In the traps* (`Ntr`, `Nhm`): `Ntr.enter`, `.turn` and `.go`; `Pth.Wat.walk`: it is in the trap for as long as it is not at its end.
- *`Pth.Wat.pos`*: in its program it runs, or it sleeps and its words are known.  *`Pth.Wat.woke`*: back from 0x543 the program is told of `ρ`, as `Runs.wake` wants it.  `Pth.returnsO` has the traps, too; its last cases are now: for ever in a trap, and then as `Ntr` says; or at a blank word that is neither a poll's nor a trap's.
- *What is asked besides*, in `Pth.Wat`: the first thread's collection sees the stack and leaves the word with the SP alone (`Gb.SeesN`); the others leave both alone while none is on; SP is at 0x543 what it was at 0x542; and between the two each step of this thread leaves every word of that stack alone, or stores one of `Rw` there *while no collection is on* (`own`).  `Rw` are words that no collection takes for an address.
- *That last one is not so in every run of a3a12c59.*  A blocking call puts its result in its slot before 0x543, and nothing keeps a collection from being on then (section 30).  Of such a run the theorem says nothing.

**F5, done.**  `Proofs/OwnStat.lean`, `OwnCore.lean`, `OwnColl.lean`, `OwnReady.lean`, `OwnBegin.lean`; and `SeatWay.lean`, `SeatRun.lean`, which have it as one more place.

- *From where to where.*  A thread that has looked at the flag, or has waited, and finds no room, counts itself in the word for the collectors of their own heaps, collects, counts itself out and returns.  That is one `Flow` (`own_flow`; `Og.Rd.flow`), begun in any of three ways (`Rcx.Beg`): its limit is not 0; the limit is 0, as a poll makes it, and the block's says that there is no room; or it has waited, and there is none either.  Nobody is stopped for it, and it has not the flag.
- *The collector is the same code*, and its proof is the one that the first thread's collection has.  New in that is which words others may be writing meanwhile.  They are of three kinds: what is theirs; the count, the time and the other statistics (`Shd`), which every collector of its own heap writes; and the flag's word.
- *The flag's word.*  The roots' scan reads it when a thread collects its own heap, too, and another thread may set it then.  No harm comes of that, and nothing had to be changed in modus: what the scan does with the answer is to look through the bounds of an arena, and the upper one is 0 but while all others are stopped.  So it finds nothing, whatever the flag is (`Fre`, `CollScan.lean`).  That the bound is 0 is read off the source, and is asked here (`Og.Rd.hi0`), not proved.
- *The statistics* (`stat`): each load may find anything, and each store is one step of the `Flow`.  Two threads that count at once may lose a count; no proof here depends on those words.
- *At its end* (`Og.Rd.swept`) it has done what `Swept` says, as if it had been alone.  `Og.Rd.home`: registers, stack and the words behind the thread's block are then what one `ρ` makes of them; `Wt.home` puts that behind what the collections of the first thread made while it waited before.  So one call may have both in it, and `Pth.returnsO` has it as one.
- *What is asked*, in `Pth.Wat.aks` (`Wt.Aks`): where such a collection begins, that the heap is `Ready` and that what the others write is none of the collector's words (`Og.Ask`); and while it lasts, that the thread's steps count as steps in its program (`own`).
- *What `Pth.returnsO` does not say*: what is in the objects afterwards.  Its `Gc` has a map of words and a memory; `Swept` is there where the collection ends, but is not handed on.

**F6, done: a run in which another thread's cons moves.**  `Proofs/ParkExBase.lean` to `ParkExEnd.lean`, 17 files.

- *The run.*  Two threads, on the code of `AmidEx.lean` with one function put in: a poll, a heap check, VR := V0, return.  The first thread has the flag already, and is about to look at the thread records.  The second one is called with a cons in V0, at 0x50000000.
  Its poll finds the flag up and puts its limit by; so its heap check calls the collector, which looks at the flag and waits in `park`.  Then the first thread finds it waiting, collects, and lets the flag go; and the second one comes back from the call and returns.
- *`DemoWt.moved`*: it returns to its caller, with the caller's SP, and what it returns is the cons where it is now, at 0x50001000, with the two words that it had.  Nothing is assumed.
- *How it is shown.*  Everything that `Pth.returnsO` asks is so of this run (`usr`, `wat`), and the thread is at none of the places where one may stay (`not_stays`): so its bytecode's run (`runs`) is what it does.  Until now it was not known that `Pth.Usr` and `Pth.Wat` can hold at once with a collection in between.
- *Steps that are computed, and steps that are not.*  The second thread's 158 steps up to where it waits, the first one's 273 up to where the scan of the records is over, and the second one's last 98 are evaluated by the kernel.
  The collection in between is not: that it comes to its end, and what memory is then, is taken from the theorems (`Gb.Rd.runs`, `Proofs/GoesOn.lean`, new here).  So it is not known how many steps the run has, and nothing needs it (`T0`).
- *What came out on the way.*  The fourth way in which a thread does not come to its program's end, in `Pth.Stays`, was one that each call of the collector would have met, since the collector's first word is blank in `code'`, too.  It says now that the word is not that one; the proof had that already.
  `Tour` says now with each collection that begins that the first thread has waited for all (`Pl.Tu.coll`).
- *What it does not have*: a collection of the second thread's own heap, and a blocking call.  That all that `Og.Ask` wants can be so at once is not shown by an example.

**The order.**  The sizes are guesses, by E2 (1,250 lines) and E3 (980).  (F6's example has 3,300 lines.)

| | what | about | how sure |
|---|---|---|---|
| F0 | the three rules in `Runs`, and their cases in `Gc.lean` | 400 lines | fairly; E3 did one such rule |
| F1 | E2's theorems for any thread in place of the first: `gl`, `ix`, `gc`, `ans`, `Alone`, `among`, each with its own list of what has returned | 700 lines touched, few new | sure; no new idea |
| F2 | the places of another thread: the entry up to the look, `park`, the way back with no collection of its own; and that the frame has the moved registers then | 900 lines | fairly |
| F3 | several collections as one: a word becomes what the last made of what the one before made of it, and memory is what is there at the end | 200 lines | sure |
| | **first result**: the theorem for a thread that polls, waits and goes on, up to the first collection that it makes itself; with an example in which the first thread moves its cons while it waits, and it returns that cons | 800 lines | fairly; the example is most of it |
| F4 | safe regions in which words move | 700 lines | fairly |
| F5 | its own collection among the others: the way in by the other branch of word 1491, the core without the flag, the way out with the count shared | 1,500 lines | fairly; much of it is E0's and D4's work again |
| F6 | all three kinds together: the statement above, and an example | 500 lines | as the others |

F4 and F5 do not need each other.  After the first result one can stop, and have something that holds.

`Tour` need not change for F2: what it does not say of the other thread's places can be had as something that stays so along `Rea`, as the examples have it (`J`).  Then the part of `Asks.on` that is about that thread in the collector's words is proved, and no longer asked.

**What stays asked, or out**

- `ReadyS` when the first thread's collection begins (`Asks.gb`).  It speaks of this thread's stack, too: that the roots there are words that a collection can take.  That this follows from the thread's own `Runs` is not part of T3.
- `Calm`.  A blocking call whose system call comes back during a collection stores its result while the collector works on that stack; a3a12c59 lets that happen (section 30).
- That the thread looks at all.  One in a loop that takes no memory polls, but never comes to a heap check, and the first thread waits for it.
- Threads that begin and end, signals, memory in more than one order, and that a wait ends, as before.
- What it reads that another thread writes, but after a collection, as in T2.

**Where it could fail**

- *The theorem may say too little to be used.*  That the bytecode's run exists is a hypothesis, as in T2, and after a wait its memory is whatever is there.  To show for a real program that it goes on, one must know that its objects are still what they were: `SweptS` says that of each collection, but between two of them other threads run, and may change an
  object that this one can reach.  The example can ask that they do not.  A general theorem would have to say what each thread leaves alone in the heap, and that is not planned here.
- *F2.*  `s_oth` says it of a place that is one of the first thread's roots.  That each of the 28 places in the frame is one has to come from the SP that `park` has published, and that stays so while the thread waits.
- *F5.*  `Amid` is built on the first region and on all others being stopped.  Here they run.  What they may write has to be apart from this thread's own space, and that is a new thing to ask.
