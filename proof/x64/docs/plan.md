# Plan

## 0. Scope of the first slice

The heap-free core: the opcodes whose meaning is a function of registers, flags and the PC.

- arithmetic on tagged fixnums: `:add :sub :neg :inc :dec`, then `:mul`, then `:div :mod`
  (trap on zero, overflow cases);
- bitwise and shifts: `:band :bor :bxor :shl :shr :sar :shlv :sarv`, `:and-imm :or-imm :xor-imm`,
  `:add-imm`;
- moves and constants: `:mov :li` (immediate classes: 0, imm32, imm64);
- compare and branch: `:cmp :test :cmp-imm :test-imm`, `:br :beq :bne :blt :bge :ble :bgt`,
  `:bnull :bnnull`;
- the overflow pair `:adds`/`:subs` + `:bvs` (the translator relies on the flags surviving
  from one MVM instruction to the next, through spill moves: the spec needs flags as state).

Out of the slice (later, or never): anything touching memory beyond spill slots (`:car`,
`:cons`, `:load`, `:obj-ref`...), allocation and GC checks, calls and returns (the frame and
ABI come with the call opcodes), traps and syscalls, floats, SIMD, atomics.

## 1. The MVM state and spec (Lean)

- State: 23 virtual registers (V0-V15, VR, VA, VL, VN, VSP, VFP, VPC) as 64-bit words, the
  flags the branch opcodes read, the PC; an outcome `ok | trap code | undefined`.
- One definition per opcode, with its precondition explicit.  The tag scheme comes from
  `mvm/target.lisp` and `compiler.lisp` (`+fixnum-shift+` = 1 on x64: a fixnum is `n * 2`,
  tag 0).  `:add` on two tagged fixnums is word addition; say exactly what it is on non-fixnums
  (the native behaviour is just the add: the spec should say so, or call it undefined and make
  it the front end's obligation; record the choice).
- Check the spec by running it: compare it against Modus's interpreter
  (`mvm/interp.lisp`) and native code on generated inputs.  `tests/jit-diff.lisp` is the
  existing JIT-vs-interpreter oracle; its forms are a corpus.

## 2. The x64 model

snpfw's byte-level model (modus-lisp/snpfw, `lean/Snpfw/Fwl/Decode.lean`, `Machine.lean`,
`X64.lean`) is shaped around FWL's own output: few general reg-reg forms, RBP-relative
memory only, ZF/CF flags only (unsigned compares).  The translator's templates need more:

- general ModRM reg-reg and reg-imm forms over all 16 registers with REX (`add/sub/and/or/xor/
  cmp/test`, `mov`, `neg`, `inc/dec`, `shl/shr/sar` by imm and by CL, `imul`, `cqo/idiv`);
- `[rbp + disp8/disp32]` loads and stores for spill slots (V9-V15 at RBP-40 ... RBP-88);
- SF and OF as well as ZF and CF, for the signed branches and `:bvs`;
- the full `jcc` set, rel8 and rel32.

Write it as a new, general decoder + `Exec` in the same style as snpfw's (decode bytes to an
instruction, an inductive step relation, `Reaches`), so the snpfw proofs can later be
replayed on it.  Check the decoder against GNU objdump on every template the translator emits
(snpfw's `test/encoding.sh` does this for FWL's output).

## 3. Enumerate the templates from the real translator

A Lisp script, run in SBCL with modus loaded, calls `translate-single-instruction` for each
slice opcode over all register patterns (each operand: each of V0-V8 physical, VR/VA/VL/VN, a
spilled V9-V15; and the aliasing patterns Vd = Va, Vd = Vb, Va = Vb, all equal) and each
immediate class, and writes the bytes as a Lean data file (`Templates.lean`) plus a hash.
`emit-alu-rrr` is where aliasing and spills are handled: read it first.

This file is generated, never edited.  The build check (step 6) regenerates it and fails if
the hash moved without the proofs being rerun.

## 4. Test before proving

Run every template under the Lean model (it is executable) on random register values and
compare with the spec.  Cheap, and finds the bugs first.  A found bug in the translator: fix
it in modus (own commit; modus's CI gate before pushing to main).

## 5. Prove

Per opcode family, one theorem over all its templates: starting from an x64 state that
represents an MVM state (the register mapping `*vreg-to-x64*`, spill slots at RBP offsets),
every run of the template ends after its last byte in a state that represents the spec's
result, touching nothing else (other registers, other memory).  Templates are short and
straight-line; expect `decide`/`simp`/`omega` proofs over bit-vectors.  No `bv_decide` (snpfw
kept the axioms to the standard three; keep that, check with `#print axioms`).

## 6. The build check

A script that regenerates the templates from the current modus tree and compares with the
proved `Templates.lean`.  Later, modus's own build could run it (the modus plan's "glue
check": each function's native code is the concatenation of verified templates and known
fixups).  Not in this slice.

Done 2026-12-15: `bin/build-check MODUS-DIR` runs `gen/templates.lisp` on the tree, then
`tmpltest` with 0 seeds (bytes only); exit 0 = every template is the proved emitter's.  Main at
c12f3e12 (280 commits past the proved c1aa98b7, 186 changed lines in translate-x64.lisp)
passes; a one-byte change to one template fails it.  ~35 min, nearly all generation.

## Deliverables of the first slice

- `MvmSpec` (state + heap-free opcodes), checked against the interpreter;
- the general x64 decoder/step, checked against objdump;
- `Templates.lean` generated from `translate-x64.lisp`, and the generator;
- per-family theorems, axioms standard;
- a divergence report: every place spec, interpreter and native disagreed, and what was done.

## Slice 2 (done 2026-12-16): heap reads and type tests

`:car :cdr :obj-ref :aref :load :obj-tag :consp :atom :obj-subtag :array-len`.  Memory in the
MVM state; `MemRep`, `Readable`, `ImplM` (`Proofs/Heap.lean`); templates with internal jumps
through `seg_guard2`.  Stores came next (slice 3).

## Slice 3 (done 2026-12-16): heap stores

`:setcar :setcdr :obj-set :aset :store` (`Proofs/Store.lean`, `ImplW`): the model gained
8/16/32-bit stores, the spec `writes`.  Two more latent bugs (13, 14), fixed on modus
main (62b6456c).  Not covered: the card
barrier and the shared-store guard.

## Slice 4 (done 2026-12-16): allocation and GC checks

`:cons :alloc-cons :alloc-obj`, the four run-time-sized vectors, `:gc-check` `-n` `-r`
(`Proofs/Alloc.lean`, `Vec.lean`, `GcCheck.lean`).  The first template with a loop; `Res.gc` for
a check that calls the collector; that a passed check leaves room for the object.  Not covered:
the bitmaps a GC-enabled build maintains at every allocation.

## Slice 5 (done 2026-12-16): what the GC-enabled build adds

With these the proved bytes are the ones the hosted CLI contains (`emitG`, `Proofs/Gc.lean`).

- The model (`decodeX`, tried where `decode` gives nothing, so the older proofs are untouched):
  absolute operands, `bts`, a byte store of an immediate, `cmp dword [abs], imm8`, `call rel32`,
  `ret`.
- The pieces: `mark_seg` (`Proofs/Bitmap.lean`, the object-start bit and the cons-kind routine),
  `callKind` (the call of that routine comes back with every register kept), `seg_cardMark`
  (`Proofs/Card.lean`).
- The setting (`Proofs/Coll.lean`): `C`, the bytes of the collector's tables.  `Coll C m`: the
  tables, the spill slots, the seven config words and the 40 bytes below RSP do not overlap
  (the marks push up to five words, the older proofs needed two).  `MemRepC`: the spec's memory
  is the machine's outside `C` and the scratch.
- `Proofs/GcStore.lean`: `:setcar :setcdr :obj-set :aset` = shared-store guard, card barrier,
  store (`ImplG`).  The guard was then a compare and a jump, for a process with one thread; with
  more, item 26.  `Proofs/GcAlloc.lean`: `:alloc-obj` and the vectors (`ImplA`), `:cons` and `:alloc-cons`
  (`ImplK`: in code that has the cons-kind routine at the call's target).
- What each leaves (`GcPost`): the spec's registers and memory, the setting and the config words
  as they were.  NOT the flags: the guard and the barrier destroy them, where the plain stores
  kept them, so a compiler that put a tagged store between a compare and its branch would
  be wrong in this build only.  It does not: in the x64 CLI build of main d89ca2bb all 385,222
  conditional branches on flags directly follow their compare (`bin/census`, the `flags` lines).

Not covered: the guard with threads live (done since: item 26); that the bits and cards themselves are the right ones for the collector (only
that they land in the tables; the tests check them); the boot-table fillers, which have the guard
but no barrier (`x64-barrier-exempt-fn-p`).

Checked 2026-12-16 on main d89ca2bb: all 130,968 templates generated with the hosted CLI's
settings have the proved bytes, and the 20,701 the collector changes ran right on 4 seeds each,
marks included (vectors over 8,000 bytes are skipped there; the theorem covers them).

## Slice 6 (done 2026-12-16): calls and frames

A function made of proved templates returns to its caller (`function_returns`, `Proofs/Call.lean`).

- The spec (`Frame.lean`, `Program.lean`): `Act`, one activation (registers and heap, pushed words,
  frame slots, the caller's pushed words); `Runs`, a big-step relation over a program's functions,
  with the vregs whose value is unknown carried along.  `Runs` gives a run no meaning when it reads
  an unknown vreg or an unwritten slot, pops too much, touches the stack or the collector's tables
  as memory, or runs out of stack (nor, until item 39, when a check calls the collector).
- The single instructions (`Proofs/Stack.lean`): `push`, `pop`, frame slots, FRAME-ENTER,
  prologue, `ret`.
- Nothing earlier was proved again: `step_local` (`Proofs/Local.lean`: an instruction depends only
  on what it reads) carries the theorems of slices 1-5 into an activation (`Proofs/Lift.lean`).
- `Placed`: the program is in memory, with calls landing on the call pad (two 8-byte no-ops) and
  function objects pointing past it.
- `Proofs/Example.lean`: a two-function program that meets every assumption.
- Checked: the 11,279 `f-` templates are the proved bytes, with the collector off and on.

Not covered: a collection actually happening, the opcodes with no theorem yet (`li-const`, floats,
SAPs, nargs, the MV count, traps ...), threads.

## The whole image (done 2026-12-16)

`bin/dump-image` writes every instruction of a CLI build with its native bytes; `imgcheck` reads
that.

1. **`Placed` holds for the whole hosted CLI** (modus d89ca2bb, collector on): 9,137 functions,
   4,041,166 instructions, 40.9 MB.  The check `Img.placedB` (`Check.lean`) has a proof
   (`placedB_sound`); the run of it is compiled code, not the kernel.  3,573,846 instructions are
   proved templates with their branches and calls reaching the right place; the other 467,320
   (`Ins.other`) have no spec, and `Runs` has no run through them.  The bytes are the translator's,
   before the constant-pool words are patched in.
2. **The bytecode keeps `Runs`' rules** on registers and slots, by a dataflow analysis (a report,
   not a proof), but for one compiler bug it found: `compile-ash` with a constant count called
   BIGNUM-ASH on its cold path without saving the live temps, so a store's index could change
   (`(setf (aref v (+ i 1)) (logand (ash x -8) 255))` with a bignum `x`).
   It also showed that code pushes and stores registers it never set, so the spec's pushed words
   and slots may be unknown.

## Slice 7 (under way, 2026-12-22): the opcodes without a spec

On the CLI image of modus a51b399b (9,190 functions, 4,201,321 instructions):

1. **Instructions that do nothing** (`Ins.skip`, a37dc98c): `:nop`, `:write-barrier` (a stub), the
   frame-alloc and frame-free traps `#x100`-`#x2FF`.  One-byte NOP or no code.  A write barrier
   on a spilled vreg is left out: its template loaded the vreg into RAX, over VR (divergence 21;
   fixed on main b9c1b6d7..c1faeb57, 2026-12-22).  479,228 -> 370,447 without a spec.
2. **The window words** (`Ins.tls`, 8dbd82d4): `:set-nargs`, `:set-mv-count`, `:get-nargs`, which
   the hosted CLI keeps fs:-relative in the thread's window.  The machine has its FS base
   (`X.fs`, kept by every instruction), the environment the window's (`Env.fs`); the spec reads
   and writes its memory there, when those bytes are the program's.  370,447 -> 76,197; 3,547
   functions have every instruction specified.

3. **Window loads and stores** (`TOp.load`, `TOp.store`): `:load`/`:store` with the window bit
   (width code 4-7), the plain template with one `64` byte before the memory instruction.  The
   machine decodes `64` + a memory load/store as the FS-relative form (`decodeFs`: those first,
   then the window words); the spec reads/writes `fs + Va`, when those bytes are the program's
   and `Va` (and `Vs`) are known.  The push/pop wrappers of the store templates now say the FS
   base reaches the body (`seg_wrap1F`, `seg_st1G`, `seg_stDG`; the old lemmas are their
   instances).  76,197 -> 53,358; 3,897 functions have every instruction specified.

4. **`fn-addr`** (`Ins.fnAddr d g`): `lea d, [rip + k]` to the function's object, `or d, 3`,
   the spill store.  The machine has RIP-relative `lea` (`leaRip`); the spec sets `Vd` to the word
   `P.ptr` takes to `g` (as `call-ind` reads it) and forgets the flags.  `InsAt` now has the
   functions' object addresses: the `lea` reaches `obj g`, which is 4-aligned (so the `or` adds 3).
   All 10,289 in the image: 53,358 -> 43,069; 4,069 functions have every instruction specified.

5. **`li-const`**: a 10-byte `movabs` placeholder that `cross.lisp` patches with the constant's
   tagged pool address once the pool is laid out: the same bytes as `li`, so it is `Op.li d w`.
   `gen/dump.lisp` now also writes `OUT.N.pat` (each patch: position, pool index, word, read back
   from the patched image); imgcheck checks each placeholder was zeros in the dump, puts the word
   in, and gives the instruction `li d w`.  All 10,021 in the image (925 pool entries, none 0):
   43,069 -> 33,048; 4,914 functions have every instruction specified.

6. **`yield`** (`Ins.yield`): the hosted stop-the-world poll, `cmp qword [stopFlag], 0`, `je` over
   the clamp.  The machine has the 64-bit absolute compare (`cmpAbs64`, all four flags).  The spec
   asks that the flag word (the program's) be 0, i.e. no thread wants the world stopped; then the
   branch is taken, the clamp never runs, and only the flags change.  `InsAt` fixes the compare and
   the `je`, whose target is the next instruction.  All 8,689 in the image: 33,048 -> 24,359;
   5,409 functions have every instruction specified.  (With the flag held the clamp runs: that is
   the multi-thread story, not in the spec.)

7. **`add-checked`** (`Ins.addChk d a b`): R13 saved, `r13 := Va + Vb`, `jno` over the GENERIC-ADD
   call to `mov Vd, r13 ; pop r13` and the spill store.  The spec's run asks that the sum have no
   signed overflow and then does what `add` does (the call, the bignum, is not in the spec); the
   proof hands the fast path to `lift_next` as `add`'s run.  `InsAt` has both pieces: the bytes to
   the `jno`, and those at its target.  All 8,387 in the image: 24,359 -> 15,972; 5,990 functions
   have every instruction specified.  `sub-checked` is the same with `sub` (`Ins.addChk true`):
   all 1,541, 15,972 -> 14,431; 6,267 functions.

8. **`u8-ref`/`u8-set`** (`Op.u8ref d o i`, `Op.u8set o i v`): real ops now, with `u8a s o i =
   Vo + (Vi >> 1) + 7` (the index is a fixnum).  `u8-ref` sets Vd to the byte, tagged (`B + B`);
   `u8-set` writes the low byte of `Vv >> 1`.  The template builds the address in RAX; an object
   in VR stays in RAX and the halved index comes through R13 (saved), and a value in VR is halved
   into R13 before RAX becomes the address (`Proofs/U8.lean`: `u8ref_impl`, `u8set_impl`).  VR is
   lost (`u8-ref`: unless it is Vd).  The x86 model has `movzx r32, byte [m]` without REX.
   `gen/templates-u8.txt` (16,000, main c1faeb57): no template differs, none wrong at 20 seeds.
   All 6,771 in the image: 14,431 -> 7,660; 7,191 functions have every instruction specified.

9. **`mul-checked`**: the checked ops are one instruction now, `Ins.chk k d a b` with `k` add, sub
   or mul (`chkOp`, `chkVal`, `chkOv`, `chkPreT`; `chk_run` is `addChk_run` over any of them).
   `mul-checked`'s run asks that `(Va >> 1) * Vb` fit the word.  The x86 model's `imul` sets CF
   and OF to that (`mulOv`, Intel's definition; ZF and SF stay undefined).  The image's template
   is the one with GENERIC-MULTIPLY's label: `push r13 ; r13 := Va ; sar r13, 1 ; imul r13, Vb`
   (a spilled Vb through a pushed RAX), the `jno`, and add-checked's tail.  All 987: 7,660 ->
   6,673; 7,466 functions have every instruction specified.

10. **The closure environment**: an activation has `cenv : Option UInt64`, the environment when
   known.  `set-cenv Vq` makes it `Vq` (`mov r13, Vq`, a spilled Vq through RAX); `get-cenv Vd`
   needs it known and writes it to Vd (`mov Vd, r13` and the scratch store).  `ARep.cenv`: a known
   environment is R13.  Every template keeps R13 (`Frame`), a call enters with the caller's
   environment (`call-ind`'s callee gets the one its caller set) and returns with none.  All
   1,472: 6,673 -> 5,201; 8,128 functions have every instruction specified.

11. **COPY-OVERFLOW-ARGS** (`trap #x0530`, `Ins.copyArgs`): the caller's pushed words past the
   fourth to the slots from 4, `copyN` of the nargs dword many (none under 5 as a signed dword,
   else `min n 121 - 4`); R8, RCX, RDX, RAX (V2, V5, V6, VR) and the flags are lost.  The first
   template with a loop: `copy_loop` is an induction on the words left.  The x86 model gained
   `cmp`/`sub r32, imm8`, `test r32, r32`, `dec r32` and `mov r32, imm32` with the 32-bit flags;
   their decode and run match this machine's CPU on 19 edge values each (sign boundary, upper
   garbage).  The flow check counts V2/V5/V6 lost now: no function reads one after the trap; every
   function with it has 128 slots ("copy outside" otherwise).  All 432: 5,201 -> 4,769; 8,508
   functions have every instruction specified.

12. **The handler traps** (`trap #x0510` SETJMP, `#x0511` LONGJMP, `#x0512` CLEAR-HANDLER:
   `Ins.setjmp`, `Ins.longjmp`, `Ins.clearH`), as full non-local exits.  The thread's handler
   stack is in its window (FS): the armed frame (RSP, RBP, resume address, RBX), the depth, the
   longjmp's scratch words and 512 frames of 32 bytes; `__handler_push` and `__handler_pop`
   (104 and 219 bytes) are called helpers, and `InsAt` places them.  The spec: an activation
   counts the handlers armed (`Act.hd`) and the count at its entry (`Act.hd0`); a run ends in
   `ret` (with `hd = hd0`) or in `thr d s Kt B KB`, a longjmp to the handler at depth `d`, with
   the thrower's state `s` and `B`, the handler's owner as it left it (at the longjmp, or at the
   call the longjmp came out of: `callT`, `callIndT`).  `setjmp` has two rules: the way in (VR
   NIL, one more handler) when the body's run does not longjmp to this handler, and `caught`
   when it does, going on from the landing (`Act.land`: V4 lost since item 43, VR T, the spill
   slots, frame slots and words to the setjmp's depth `B`'s, VA, VL, VN the thrower's, the rest
   lost).  `Runs.thr_le`: a run longjmps to no handler deeper than the ones armed at its start.
   The proof (`Proofs/Handler.lean`, `HandlerRun.lean`, `Call.lean`): `Win fs L M` says the
   window holds the handler stack `L`; the frame's `ARep` keeps the window's bytes in `Ctx.HM`
   (they are the tables', outside the stack: `Env.Hw`), and each trap changes memory only in
   the 32 bytes below RSP and the window (`Chg`).  `push_run`, `pop_run`, `setjmp_run`,
   `longjmp_run`, `clear_run` run the bytes; `runs_ok` now ends in `Fin` (`Ret` or `Thrown`,
   with the caller's stack kept or, for the owner's own handler, `Snap`, the stack as `B`'s
   machine had it), and `Fin.prefix` moves it between handler stacks that agree below the depths
   it names.  `function_returns` gains the longjmp case.  The x86 model gained `mov r,
   fs:[disp32]` and its store, `imul r, r, imm8`, `inc`/`dec r` and `jmp r`; imul's CF/OF and
   inc/dec's flags (CF kept) match this machine's CPU on 19 edge values each.  The decoder's
   absolute forms now refuse REX.X (a SIB index of 100 is then R12; own commit).  imgcheck:
   every helper and trap in the image is the proved bytes.  The flow check gives a setjmp its
   landing (from the calls and longjmps of its body, a forward analysis from the way in to the
   clear-handler, VR's NIL test after the setjmp taken the NIL way) and a longjmp no successor;
   the report is as before.  All 3,301: 4,769 -> 1,468; 8,827 functions have every instruction
   specified.

13. **System calls and the serial port** (`trap #x0502` three arguments, `#x050B` six, `#x0504`
   a shared `mmap`, `#x0503` raw: `Ins.sys k`; `#x0300` a character out: `Ins.serial`; `#x0500`
   `exit_group`: `Ins.exit`; `#x0533` and `#x0534`, one-byte no-ops on x64: `Ins.skip`).

   The kernel (`Kernel.lean`): the machine has no rule for `syscall`.  `StepK κ` adds one, `κ i`
   being the answer to the `i`-th call: the word in RAX and the bytes the kernel writes.  The
   answers are settled in advance and the theorem holds for all of them, so it holds for what
   the kernel does.  RCX, R11 and the flags come back as anything; the other registers, FS and
   the rest of memory as they were.  `ReachesK` is `Reaches` with that step and a log of the
   calls (number, six arguments, memory then); a run without calls lifts to it
   (`Reaches.transK`), so the proofs of the other templates did not change.

   The spec: `Act.w` is what the program has asked so far (`Ev.call`, or `Ev.out b` for a
   character).  `Runs.sys` goes on with the result in V0 and VR and the kernel's bytes in the
   heap.  It asks that the call is one that returns here (`nrOk`), that the kernel writes only
   the program's bytes, and for 64 bytes of stack (the other instructions want 40).
   `Runs.exit` and `Runs.sysX` end the run in `Ends.exit`; `callX`, `callIndX` pass it out.
   `function_returns` now also says that the kernel was asked what the spec says, in that order.

   Not covered by the rules: `rt_sigreturn`, `clone`, `vfork`, `clone3`, `exit` (`arch_prctl`: item 21).
   In the image `clone` is called at 2 places and `arch_prctl` at 4; at 11 of the 177 places the
   number is computed.  A signal handler, or another thread writing memory, is not in the model.

   The proof (`Proofs/Syscall.lean`): the traps are straight lines of pushes, moves and pops.
   `slRun` computes such a line's effect on the registers and pushed words, and `sl_run` says
   the machine does it, once for all lines.

   The serial trap overwrites its saved V0's low byte with the character, so V0 is lost after it.
   No function of the image reads V0 there.

   Checked on the CPU and the real kernel: the traps' exact bytes, random registers, 820 checks
   (`pread64`, `mmap`, `close`'s error, all 256 characters, exit codes).  433 instructions:
   1,468 -> 1,035; 9,011 functions have every instruction specified.

14. **Doubles in the FP registers** (`Ins.fp`, `Fp.lean`: `fp-mov`, `fpd-li`, `fpd-itof`,
   `fpd-add` `-sub` `-mul` `-div`, `fpd-lt` `-le`, `fpd-unbox`; no box is made).

   The arithmetic is `Ieee.lean`: binary64 on bit patterns, round to nearest even, NaNs as x64
   makes them, all defined by integer arithmetic (no `Float`, no axiom).  `fptest` checks it
   against the CPU: 4 seeds of 412,696 cases, none wrong.  It assumes the default MXCSR.

   The machine has XMM registers now.  `Exec` has no rule for an SSE instruction, as for
   `syscall`; `StepK` has one (`FI.exec`), so all that `Exec` runs keeps them (`Exec.same`) and
   the proofs of the other templates did not change.  `FSeg` is `Seg` with such steps.

   The spec: `Act.fp` says which of the twelve FP vregs hold a known double, and its bits.
   Arithmetic and compares ask that their operands are known.  A call, a landing, a handler trap
   and a system call lose all twelve, since the callee may use them; YIELD keeps them.  Single
   floats, and doubles written by an instruction without a spec, are unknown.  `fpd-unbox` asks
   that the box's 32 bytes are the program's.

   Checked on the CPU: the translator's bytes for every FP register and vreg, 13,488 templates,
   none different from the Lean emitter's; run on random registers, spill slots and boxes
   (`tools/fptmpl.c`), 1.08 million runs, none wrong.  590 instructions: 1,035 -> 445; 9,015
   functions have every instruction specified.

   **What the flow check found.**  It now follows the FP registers too.  Five reads are of an
   `abs` (`fp-op1`, no spec yet).  Three, in `%TRIG-SMALL-F`, are of a double held across a call,
   and that is a miscompile: the compiler keeps float locals in registers when the scope makes no
   call, but looked only at a LET's body, not at its inits.  `(let* ((a (* x 2d0)) (q (g x)) (r (+
   a 1d0))) ...)` with the types declared gave `g`'s leavings plus one.  In `%TRIG-SMALL-F` itself the
   calls are slow paths its callers do not reach.  Fixed in modus main 997bf9de (2026-12-23), with
   `test/fp-locals-inits.lisp`; the image of that fix has none of the three reads, and every template
   is placed.

15. **Boxed doubles** (more of `FpOp`: `fpd-box`, `fadd` `fsub` `fmul` `fdiv`, `itof`, `ftoi`; and
   the three small FP-register ones left in the image, `fp-op1` 1 (`abs`), `fp-toi` 5 (toward zero)
   and `fpd-scale`).

   A box is 48 bytes at the allocation pointer: a header, a padding word that keeps what it held,
   and the double as four tagged 16-bit chunks (`boxMem`).  `fbits_boxMem`: what goes in is what
   `fbits` reads back.  The rule asks that the operands' boxes and the new box's 48 bytes are the
   program's and, with the collector on, that the box is clear of the words describing the tables
   and its start bit is in them (`BoxOk`).  The templates make no heap check of their own, so
   nothing here says the box is below the limit: that is the GC checks' business.

   `emitFp` takes the collector setting: with it on, a new box gets its start bit.

   The proof (`Proofs/FpBox.lean`, `FpSeg.lean`): `Scr m k m1` is the machine inside such a
   template (RCX and RDX saved, `k` bytes pushed, the rest of `m` kept); `box_seg` is the shared
   last part, proved once, and `ARep.boxed` the activation after it.  `rlRun` now computes lines
   that store, push and pop.

   The new arithmetic: `Ieee.toInt` (`cvttsd2si`, with its indefinite value for a NaN or what does
   not fit) and `Ieee.abs`; 40,051 and 20,046 cases against the CPU, none wrong.

   Checked: every operand of each template (every destination too, but for the arithmetic only four of
   `fsub`'s, `fmul`'s and `fdiv`'s), with the collector on or off, 16,704 templates, none different from the Lean emitter's; run on the CPU with random boxes, a heap and a
   bitmap (`tools/fptmpl.c`), 649,600 runs, none wrong; planted errors in the chunk offsets,
   the operation and the bit index are caught.  238 instructions: 445 -> 207; 9,088 of 9,209 functions
   have every instruction specified (modus main 6091a3af and the float fix), and no FP register is
   read without a known double any more.

   `fcmp` is not in the image and has no spec.

16. **The CPU's own words, the exchange, the fence** (more of `TOp`, `Tls.lean`): `percpu-ref` and
   `percpu-set` (a word at the GS base plus a 16-bit offset), `atomic-xchg`, and `fence` with its
   trap form `#x0302`.  The machine has a GS base, which no instruction here changes; the
   environment has the same one, and a run carries that they agree (`Side`).

   What the rules say and do not: the words are the program's (outside the stack and the tables),
   so a run that reads per-CPU words needs a GS base that points at such words.  A thread sets its
   GS base with `arch_prctl`, a system call the model left out then (item 21 has it): the theorem starts after it.  `atomic-xchg` and
   `fence` are one thread's: the exchange is a load and a store with nothing between, the fence
   nothing.  That other CPUs see it so is not stated.

   Checked: 8,642 templates (every operand of the exchange, every register at 16 offsets), none
   different; 345,680 runs of them on the CPU with a GS base set, none wrong; a wrong opcode byte is
   caught by both.  93 instructions: 207 -> 114; 9,131 of 9,209 functions have every instruction
   specified.

17. **The block operations** (`Ins.blk`, `Block.lean`): `bulk-move` (words, bytes, u32 lanes to raw
   memory, bytes to raw memory, u32 lanes to 3-byte pixels), `bulk-fill` (words, bytes), and the
   three `kernel`s that are plain loops (the run of equal lanes, Adler-32, the rebase of a word
   vector).  The AES-CTR, GHASH and CPUID kernels have no spec: their instructions are not in the
   machine.

   What the rule asks: the operands known, both spans the program's and not over the end of memory
   (so a negative count is outside it), a word move's count a fixnum, and a raw byte copy, which
   only goes up, not into the middle of its source.  With the collector on, a move or fill of words
   also asks that each word has its card, and, once threads or coroutines were started, that the
   shared-store guard lets each word through (item 26).  The code pushes
   up to eleven words, so the rule asks for that room (`room96`).

   The machine has `rep movsb`, `rep stos`, and `std; rep movsb; cld` as one instruction: it has no
   direction flag.

   The proof: Hoare triples over a stack of pushed words (`SAt`, `Blk.lean`); each loop and the
   card-range routine once (`BlkLoop` to `BlkCard`), the templates from them (`BlkTmpl`, `BlkKern`,
   `BlkGc`), `blk_core` for all of them on the machine, `blk_ok` from the program's state to the
   program's state (`BlkRep.lean`).  The routine's call is proved with its body: `RangeAt` says it is
   in the image, and `imgcheck` checks its bytes at every such call's target.

   Checked: 10,244 templates and the routine (each operand over all twenty vregs among a few
   others, VR in every set of places, 300 mixed lists), none different from the Lean emitter's; run on
   the CPU with overlapping objects and a card table (`tools/fptmpl.c`: memory, registers, the exact
   cards, the direction flag), 1.3 million runs, none wrong; planted errors in the constants, the card
   shift and the `cld` are caught.  Lists where one vreg is both a pointer and a number (1,941) are
   compared but not run.  16 instructions: 114 -> 98; 9,147 of 9,209 functions have every
   instruction specified.  No bug found in the translator.

18. **Singles and lanes** (more of `FpOp`, `Fp.lean`): `f32-ref`, `f32-set` (a packed vector's 32
   bits as a fixnum), `f32-load`, `f32-store`, `fround32`, `fsqrt` (boxes), and `fp-unbox`,
   `fp-lane-store`, `fpd-lane-load`, `fpd-lane-store` (FP registers).

   What an activation knows of an FP register is now a double (its 64 bits) or a single (`FV`):
   `cvtsd2ss` leaves the register's other bits as they were, so only the low 32 are a single's.
   Reading one as the other is outside the rules; `imgcheck` keeps the two apart.  A boxed single is
   a double's 64 bits, exact, under the header `#x464`.  A lane's address is what the code computes,
   for any index word, not only a fixnum.

   `Ieee.lean` has double to single, single to double and the square root (bit by bit), and agrees
   with the CPU on 963,644 cases (`tools/fpvec.c`, `lean/FpTest.lean`), ties, denormals, squares and
   their neighbours among them.  The machine has `movd`, `cvtsd2ss`, `cvtss2sd`, `sqrtsd` and the
   lanes' `movsd`/`movss`.

   The proof: an element's address and a store through R13 are proved once for bytes and lanes
   (`seg_addrG`, `seg_setG` in `U8.lean`), the three staged operands of `f32-store` in `Lane.lean`,
   the templates in `FpLane.lean`.

   Checked: 8,090 templates, none different; 1.17 million runs on the CPU, none wrong, vector, boxes and
   new box in one arena so that operands may be the same register; planted errors (scale, header, the
   root, a store's width, a stack slot) are caught.  Lists where the index shares a register with a
   pointer, or the new box goes to VA (790), are compared but not run.  18 instructions: 98 -> 80; 9,160 of 9,209 functions have
   every instruction specified.  No bug found in the translator.

19. **SAPs and the small traps** (`Traps.lean`): `sap-new` (`Op`, a two-word object under the header
   `#x116`, with the collector's start bit), `sap-addr` (`TOp`), `mov` of the frame's address
   (`FOp.frameAddr`: a register gets it, and the rules then know nothing of that register), the clock
   (`trap #x0310`, `Ins.clock`), `#x0532` (call a JIT page: `callInd true`), and `#x0311`, `#x0531`,
   `#x0542`, `#x0543` (`Ins.trap`).

   The counter's value comes from the kernel answers `κ`, as a system call's does (`KEv.tsc`), and is
   an event of the program (`Ev.clock`): nothing is assumed of it, not even that it grows.

   Three traps are specified on one path each, and the rule's premise (`TrOp.fine`) says which:
   the rate of the counter already measured; the code arena there; no other live thread at a safe
   region.  The other paths (measuring with `nanosleep`, `mmap`, telling or waiting for a collector in
   another thread) are bytes of the template, compared with the translator's and not proved.

   Checked: 1,219 templates, none different (this found the Lean `sap-addr` short of the
   `mov rax, rax` the translator writes for a spilled destination; the image has none of those); 3.5
   million runs on the CPU on the paths above, none wrong; 24 planted errors, all caught.
   29 instructions: 80 -> 51; 9,180 of 9,209 functions have every instruction specified.  No bug
   found in the translator.

20. **The context switches** (`save-ctx`, `restore-ctx`: actors and coroutines; `Ins.saveCtx`,
   `Ins.restoreCtx`, `Proofs/Ctx.lean`).  A run is still one stack's.  Switching away is treated as a
   system call is: `restore-ctx` runs for real up to its last instruction, `jmp rax`, and there
   `ReachesK.away` goes to the state right after some other context's `jmp rax` back to a context
   saved on this stack.  What the others left (registers, memory) is one of the kernel's answers
   (`Ans.reg`, `Ans.oth`), and the switch is an event of the log (`KEv.away`, `Ev.away`).  A run with no
   `away` in its log is a run of this machine, step by step.

   A run can end switched away (`Ends.away`): that end passes out through calls and tail calls, as a
   throw does, until the activation whose `save-ctx` the switch back names takes it up (`Runs.resume`)
   and goes on after that `save-ctx` with Vq 2.  The activations inside it are dropped.  A context may be
   gone back to any number of times.  Known then: V4, VA, VL, VN, Vq, the spill slots and frame slots as
   they were left; not the other registers (`kBack2`).  `Prog.lab` ties a saved address to its
   `save-ctx`, and `Placed.lab` to the bytes; imgcheck looks the address up.

   **Assumed in `function_returns`, which is about one stack** (item 22 is about several):
   - that something switches back as described: `Runs.resume`'s premises on the answer (the address,
     RBP and RSP of a context saved in this frame);
   - that the others write nothing of this stack or of its handler window (`Env.aside`).
   `%co-enter`'s own `arch_prctl(SET_FS)` just before its `restore-context` is item 21.

   Checked: 40 templates, none different; 200,000 runs on the CPU (the way in, the way back, the switch
   away), none wrong; 17 planted errors, all caught by both.  The flow check gives each `save-ctx` its
   landing, from every call and `restore-ctx` that can follow it: its report is as before, so no function
   reads after a switch back what the switch loses.  `sw_ok` (`Example.lean`) runs a function that
   switches away, is come back to, and returns.
   37 instructions: 51 -> 14; 9,200 of 9,209 functions have every instruction specified.  No bug found
   in the translator.

21. **FS and GS as they run** (`Kernel.lean`: `Bases`, `Bases.after`, `KCall.ok`; `Act.sb`).  The bases
   were fixed for a whole run.  They are not: `%co-enter` moves FS to the next coroutine's window before it
   leaves; `%ar-set-fs` and `%arch-set-thread-delta` return with FS moved; an actor may be resumed on another
   thread, with another GS.  So the bases are part of an activation's state, a call returns them
   (`Ends.ret`), and a switch back lands with the ones it was made with.  `arch_prctl` with `SET_FS` or
   `SET_GS` sets one when the kernel answers 0 and neither when it does not.

   `E.fs` is now only the window where this stack's handler frames are.  The four handler instructions
   (`setjmp`, its landing, `clear-handler`, `longjmp`) want FS there; everything else goes by where FS is.

   Checked: the full build, the templates and the image as before (no template changed); `tools/systraps.c`
   sets each base through the trap on the real kernel, some of them to an address it refuses: 200 calls,
   none wrong.  `fs_ok` (`Example.lean`) is `%ar-set-fs`'s shape: it returns with FS moved.
   No instruction more has a spec: every instruction of `%co-enter` had one, and no run could go through it.

22. **Several stacks, one machine** (`weave`, `Proofs/Weave.lean`; `Others.lean`, `Path.lean`).  Item 20's
   answers from outside are settled in advance; here they are what the other stacks did.  `Exe` is any run
   of the machine with nothing outside but the kernel and the clock: `jmp rax` goes where RAX says.
   The theorem: such a run gets to a step where the running stack's function is at its end, and that end is
   the one its spec gives (`Post`, the statement of `function_returns`).

   What its user shows is about the specs only (`Weave`).  `Chain` is where the specs' own switches can lead,
   each handing on the registers, memory and bases the last one left.  From there:
   - each function has a run (`runs`);
   - a switch's RSP and address are those of a stack not yet begun, or it is into one that is away (`to`);
   - the stack entered goes on from it (`stays`).

   Not asked, but proved: that nobody wrote on a stack, or in its handler window, while it was away.  A run
   holds whichever bytes are counted as the program's (`Runs.mono_T`), so it holds with another stack's
   counted, and then says they are as they were (`Runs.kept`).

   `pair_ok` (`Pair.lean`) is two stacks that switch to each other, from a start that exists (`pairStart`):
   every run of the bytes returns 2, nothing assumed of the outside.

   **What it does not cover:**
   - threads running at once: it is one CPU, and nothing interrupts it (no signals);
   - making a stack on the way: all of them, and their windows, are there at the start;
   - stacks that share a handler window.  Coroutines and hosted actors have one each; the bare actors
     (`net/actors.lisp`) were not checked;
   - modus's own scheduler: `Weave` has been shown for the example only.

   Changed on the way: `Exec` has no rule for `jmp rax`; an answer keeps the kernel's bytes (`wr`) and the
   others' (`oth`) apart; a `restore-ctx` needs its area to be the program's; a run may stop at a switch it
   does not follow (`Ends.off`).  No template changed.  Checked: the full build, templates, image and CPU runs as before.

23. **What is asked of the outside, and what is refused** (`Ask.lean`; `Proofs/Ask.lean`, `Proofs/AskRun.lean`).
   Eleven instructions:
   - `cpuid`, two `kernel`s (`CpuOp.id`).  The CPU's answer comes from outside, as the clock's does; the
     result is the register asked for, of the leaf asked for.
   - `hlt`, `cli`, `sti` and trap `#x0400` (`Stop`), all in AP-SCHEDULER, which is for bare metal.  A
     program may not execute them: the run ends there.  The machine has no step (`StepK.refused`).
   - `#x0544`, the call of the collector.  The run ends there too: the collector is not proved, so nothing
     is said of what comes after it.
   - `#x0540`, `clone`, as the parent sees it: the flags, the child's stack, the word for its number and
     its window are the ones given, and the parent goes on with the number.
   - `#x0520`, the signal handlers: which four signals, the handler's address, the flags, and a stack of
     64 KiB for them if the `mmap` gave one.

   **What it does not cover:** the collector; what the signal handler does when a signal comes (its 3,101
   bytes are in the template, and only that); the child thread.

   Found on the way: the constant for `clone`'s flags, `#x3D0F00`, had `CLONE_SETTLS` in it, which the
   comment above it said was left out on purpose.  So the `or` of that bit when there is a window did nothing,
   and a thread made with no window got FS base 0, not its parent's.  The AArch64 translator had the same
   constant.  Fixed in both on main 8c5a6fa7 (`#x350F00`); `cloneFl` is the flags now, and `tools/systraps.c`
   sees the parent's FS in a thread with no window.

   Also seen: `clone`'s trap does not save RCX and R11 (V5, V8), as every other system call's does.  The spec
   makes them unknown after it, and the image check shows that neither function reads them there.

   Checked: `gen/templates-ask.txt` against the translator; `cpuid` 124,000 times on this CPU;
   `tools/systraps.c` starts 100 threads through the trap, installs the handlers 20 times and reads them
   back, and sees the four refused.  The image: every instruction but three has a spec.

24. **AES in counter mode and GHASH** (`Xmm.lean`, `Crypt.lean`; `Proofs/VRun.lean`, `XvBytes.lean`, `AesCtr.lean`,
   `Gf.lean`, `Ghash.lean`, `CryptRep.lean`).  The last three instructions with no spec: `kernel` 3, twice, and
   `kernel` 4, on the CPU's AES and carry-less multiply.

   The machine has the vector instructions the two use (`VOp`, `VSh`, and a few on bytes and dwords): `aesenc`
   is FIPS 197's ShiftRows, SubBytes and MixColumns, the S-box computed from the field's inverse, and
   `pclmulqdq` is the product of polynomials.

   The spec (`COp`) is the standards':
   - counter mode: each byte of the output is the input's with a byte of the key stream, which is AES, with the
     rounds asked for, of the counter block with its last four bytes counted up from the one after the state's;
   - GHASH: SP 800-38D's, the product in GF(2^128) bit by bit as it is defined there.

   Both give 0 and keep the FP registers.  A program may ask for them when (`COp.fine`):
   - no operand wraps round the address space, and all of it is the program's;
   - AES has at least two rounds, the output is clear of the counter block and the round keys, and it does not
     start inside the input after its first byte (in place is fine);
   - GHASH has whole blocks, and the state's last 16 bytes are the mask that turns a block's bytes round.

   How GHASH is proved: the kernel's multiply (four carry-less products, a shift by one, a reduction by shifts)
   and the standard's are both linear over GF(2), so they agree when they agree on single bits.  The kernel of Lean
   checks those, 254 of them.

   **What it does not cover:** that the round keys are a key's (the expansion is seal's Lisp), and time: nothing is
   said of how long anything takes.

   Checked: `gen/templates-crypt.txt` against the translator (1,240); the templates on this CPU against plain C,
   150,150 runs; `vectest`, `Xmm.lean` against this CPU on 136,440 cases (`tools/vecvec.c`), and the spec itself on
   FIPS 197's examples (C.1 to C.3) and GCM's test case 4: ciphertext, hash and tag.

25. **What the translator leaves out** (`Opt.lean`, `Proofs/Opt.lean`, `Proofs/OptImg.lean`; modus main 303ff2d0 and
   5d8cb2bc).  Up to here one instruction of the bytecode was one template.  Now the translator looks around it:
   - *A type test asked before.*  After `obj-tag Vt Vs`, `cmp-imm Vt 18`, `bne`, the word in Vs has tag 9, and after
     `obj-subtag Vt Vs`, `cmp-imm Vt i`, `bne` it is an object pointer.  The header reads that follow leave those
     questions out.  12,340 of the image's do.
   - *An idle push.*  `push Vs`, one to three loads into other registers, `pop Vs`: no code for the push nor the pop.
     5,200 of them in the image.

   `optP P` is the program with these changes, made by the translator's own rules.  A short header read is an
   instruction with a precondition, `Ins.var k o`: what `k` says of the word must be so.  `opt_runs`: **a run of `P` is
   a run of `optP P`, from the same state to the same end.**  So the bytecode's meaning is still each instruction's
   own; `function_returns` and `weave` hold of the code through `Runs.opt` and `Weave.opt`.  `opt_placed`: the
   image check, on what the translator makes code of, gives `Placed` for `optP` of the bytecode's program.

   Why it is right, in a line each.  A fact lasts only over instructions that write one register, and is dropped
   when that is Vs, or a branch lands.  In an idle push's reach no branch lands, the loads write other registers and none
   looks at the stack, so the pop would load what is there.

   The other changes of those two commits are to templates: T is NIL + 0x1008, compared with no constant loaded; `li` is
   the shortest move that will do (`li-const` stays the ten bytes that get patched); a bitmap's `bts` and `u8-ref`
   lost an instruction.  An `obj-subtag` with VA (R12) as its base would be encoded wrongly (its byte load has no
   SIB form); the compiler never makes one, and the spec leaves it out.

   Checked at main 8c5a6fa7: every template file made again and compared; the short header reads on this CPU,
   136,800 runs; the image, 3,865,197 instructions in 9,280 functions, all with a spec and all in place.

26. **Stores once threads or coroutines were started** (`Guard.lean`, `Proofs/Guard.lean`).  Starting either sets a
   word (`livesA`), and from then on each store of a word into an object first asks the shared-store guard: one
   routine per image, called with the object and the value.  It refuses to put a pointer into this thread's own two
   semispaces into an object outside them, with a `ud2`.  Up to here a run with a store in it had to have that word 0,
   so nothing of what is proved was about a program with coroutines.

   `guardLets` is what the routine lets through, in terms of four words of the thread's window.  A run (`Runs.op`,
   `Runs.blk`) now goes on past a store when the word is 0, or when the guard lets it through and there is room
   for the call (six words; twelve at a word move).  `callGuard`: with such a store the routine comes back with every
   register and all of memory as they were, but for free words under RSP.  A word move asks about all its words
   before it moves the first (`guards_h`).  `Placed` asks that each of those calls reaches the routine's 197 bytes, and
   `imgcheck` checks it.  A refused store has no run: the program ends there.

   On the main thread every store passes (`guardLets_main`: its self word is 0).  So does every store of a coroutine
   (`guardLets_free`): its self word is not 0, but the size of its own semispaces is.

   Checked at main 8c5a6fa7: the image; the routine from the translator (`gen/templates-guard.txt`) against
   `guardRtT`, and on this CPU against `guardLets`, 3,000,000 stores, 121,224 of them refused (`tools/guard.c`).

27. **An evaluator for bytecode, proved** (`Sym.lean`, `SymElab.lean`, `Proofs/Sym.lean`, `Proofs/SymStep.lean`).
   The first part of the proof that hosted modus's own coroutine code meets the conditions of `weave` (item 22's
   theorem on several stacks).  That code is some thirty small functions, so their runs are not worked out by hand.
   `Sy.summ` runs a function on symbols: registers and memory are terms, and each branch follows a hint that says
   which way it goes.  It ends with a summary: the result, the memory, the stack it needs, and a list of conditions
   (which comparisons came out how, which addresses must be readable or writable).  `SumOk.of_run`: **if the evaluator
   gives a summary, every state that meets the conditions has that run.**  The hints need no trust: a wrong one gives a
   condition nobody can meet.  The kernel does the evaluation (`kernel_rfl`); the elaborator only proposes the
   answer.

   The evaluator covers what those functions use, one path at a time.  It has no loops: a function with one needs a
   proof of its own.

   First two results (`Proofs/CoSum.lean`): `read64_ok`, `write64_ok`.  `%GC-READ64` returns the eight bytes at a
   fixnum address as a fixnum when they are under 2^62, and `%GC-WRITE64` stores a fixnum there.  Each is several paths
   joined into one statement.

   `CoBody.lean` holds 33 functions of the image as Lean terms (made by `tools/cobody.sh`).  `imgcheck` compares each
   with the function in the image and fails if one differs.

   Not done yet when this was written: the summaries of the other helpers (item 28), `coroutine-transfer` and
   `%co-enter` themselves, and `Weave` for them.

28. **The switch's helpers** (`Proofs/CoInv.lean`, `CoGlob.lean`, `CoHelp*.lean`).  `GI` says what a coroutine
   switch needs of memory: where the control page is, the two globals' cells, the words for the current thread and
   its window, and which bytes a step may change (the set W).  `GI.keep`: a step that leaves the other bytes alone
   leaves `GI` true.  It covers three ways of reading a global: the main thread without a binding stack, the main
   thread with one, and a coroutine.

   `s8_ok`: **with `GI`, every function the switch calls has a proved summary**, all but the ones that write a
   global.  They are the control page's readers and writers (save area, scan entry, stack top, state, window, delta),
   `%co-mark-parked` (five words), `%co-running`, and the collector's metadata helpers it uses (thread record,
   region 0, scale).

   `GI` assumes: per-CPU data on and CPU 0, region 0 active, and no dynamic binding of `*co-ctl*` and `*co-value*`.
   The stack bounds in the summaries are safe, not tight.  No memory has been shown to meet `GI` yet: that is
   needed before the final theorem means anything.

   Not done yet when this was written: the write of `*co-value*` on a coroutine, `coroutine-transfer` and
   `%co-enter` (item 30), and `Weave`.

29. **A refused `arch_prctl`** (`Runs.sysOff`, `Grants`).  `%co-enter` moves the window with a system call and does
   not look at its answer.  A run may now end at such a call when the kernel says no, and `weave` takes the
   hypothesis that it never does (`Grants`: each `arch_prctl` returns 0 and changes no memory), or that the runs do
   not end there.

30. **`coroutine-transfer`, whole** (`CoSet.lean`, `CoSeg.lean`, `CoEnter.lean`, `CoTrans.lean`, `CoSwitch.lean`).
   `CoSeg.lean` lets the evaluator of item 27 start in the middle of a function, so the code between two context
   switches is one stretch.  `enter_run` is `%co-enter`: the window moved, the entered computation's words
   written, and off to what its save area says.

   `transfer_run`: **a call of `coroutine-transfer` in a running computation `x`, for a live `y`, parks `x`, enters `y`,
   and, when a later switch comes back to where `x` saved itself (`Home`), returns the value then in flight and
   leaves NIL in `*co-value*`.**  It says what memory is when `y` is entered (`gone`, `enter1`, `enter2`), byte by byte.
   It holds on the main thread, with or without a binding stack, and on a coroutine.

   It assumes what `GI` and `GA` say (item 28).  (That `%gv-cell`, a loop, finds the cell of `*co-value*` was assumed
   too at first; item 32 proves it.)

   Not done yet when this was written: `Home` from the other computations' own runs (item 31), `%co-entry`, and
   a memory that meets the hypotheses.

31. **A contract for each stack** (`Proto.lean`, `CoWords.lean`, `CoProto.lean`).  `Weave` asks about all the
   stacks at once.  `Obeys` is what one stack keeps by itself: when it switches away it enters a live one, with the
   registers from that one's save area; it leaves the other live ones' save areas alone; and memory is as the entered
   one wants it.  In return, it finds its own save area's words in the registers when it is entered again.
   `protoWeave`: **if every stack keeps the contract, `Weave` holds.**

   `coP` is that contract for coroutines, and `transfer_keeps` says a call of `coroutine-transfer` keeps it: the event
   it leaves by is one the contract allows, and entered again it returns the value in flight, with the
   invariant as before.  So a program whose stacks switch only by `coroutine-transfer` meets `Weave` once each stack's own
   code is shown to keep the invariant between the calls.  `left_*` say what the seventeen words the switch writes leave
   in the control page.

   Assumed of the layout (`Sys.Ok`): the control page is apart from the thread page's two words, the scheduler's lock,
   the word at 0x10000058 and the cell of `*co-value*`, and all of them are apart from every window's
   calling-convention words.  `Weave.size` counts the eight bytes above a stack's top as the
   stack's; for a coroutine they are past the end of its mapping, and nothing reads them.

   **As first committed (d103df71) `transfer_keeps` said nothing.**  `Sys.Ok` could not be met by two stacks with windows
   of their own: it put each stack's calling-convention words among the words the others may write, and also said
   that no such word is.  Making the example of item 33 showed it.  Now `Sys` has one set `V`, the words a switch
   writes, and what each stack may see change follows from it.  `Obeys` was too strong as well: it asked the first
   stack to keep the contract from every start, not only from the one it has.

32. **`%gv-cell`** (`CoCell.lean`): `gvCell_ok`.  The loop that finds a global's cell in the hash table ends, and answers the
   cell.  `GI.tab` says what the table has to look like: a chain that has the key.  Nothing about a function
   that the switch calls is assumed any more.

33. **An example that has it all** (`CoDone.lean`, `CoEx.lean`, `CoRunEx.lean`).  `CoEx.lean` gives a memory, byte by byte: the main
   computation, one coroutine made and not yet entered, and the control page as `net/hosted-coroutines.lisp` lays
   it out.  `S_ok` and `all_ok` say it meets `Sys.Ok` and `GI`.

   `ex_weave`: **a program that calls the real `coroutine-transfer` on that memory, with a coroutine that finishes and goes back by the real
   `%co-enter`, is a `Weave`.**  So the hypotheses can all be met at once.  `finish_keeps` is the last step of a coroutine:
   once its state word says finished, it may leave for good.

   What is a stand-in there: the main function, and in `%co-entry` the user's function with what is around it (item 36).  The example
   is about MVM code; it does not give a machine memory with that code `Placed`.

   Also assumed throughout: no dynamic binding of the two globals, per-CPU data on with CPU 0, region 0 active, and
   that the kernel grants `arch_prctl`; and the stacks and windows are there from the start (nothing is proved about
   `mmap` of a new one).

34. **`%co-entry`, its beginning and its end** (`CoEntry.lean`, `CoStart.lean`).  A coroutine starts in `%co-entry`, a function of
   32,274 instructions; nearly all of them are in the middle: the 56 bindings of `%with-computation-state`, `progv`,
   `handler-case` and the call of the user's function.  `CoEntryBody.lean` holds the other two parts at their places,
   0–106 and 29932–30029 (made by `tools/coentry.sh`), and `imgcheck` compares them with the image's.
   `EntryFn F` says a function has them there.

   `entry_begin`: the beginning marks the coroutine running and takes its first value.  `entry_end`: the end marks it finished,
   leaves its result in `*co-value*`, and calls `%co-enter` with whoever resumed it last, or with main if that one
   has finished.  `start_keeps`: **a coroutine that starts in `%co-entry` keeps the contract of item 31, if the middle does.**

   `MidOk` is what is asked of the middle: every switch away in it is one the contract
   allows; it ends the run, or comes to the end with the frame's id slot intact, a result, and main able to go on.
   Item 36 proves it, but for the user's function.

35. **Moved to modus main 160d7a6b** (2026-12-24; before, 8c5a6fa7).  The translator's templates are the same bytes, with the
   collector on and off, and every instruction of the new image is placed.  The coroutine functions have the same instructions; what
   moved is their numbers, main's binding block (0x10020000), and where the parts of `%co-entry` are.  The translator has two new
   instructions, `fp-spill` and `fp-reload` (float locals kept across a call).  This image has neither, and **they have no spec
   and no proof here**: code compiled at run time, or another image, may use them.

36. **The middle of `%co-entry`** (2026-12-24; `CoBind*.lean`, `CoSave.lean`, `CoStk.lean`, `CoRow*.lean`, `CoLoop.lean`, `CoMidA.lean`,
   `CoMid.lean`).  `mid_ok`: **`MidOk` holds if the user's function does what `BodyOk` asks.**  Proved on the way:

   - `save_all`: the 56 specials' values are saved in the frame, each found by `%gv-save-fill` in the globals table.
   - `bind_all`, `unbind_all`: `%dynbind-c` puts the 56 on the coroutine's own binding stack, `%dynunbind-c` takes them off
     again, in the opposite order; the stack, its depth and the filter's counters are as before.  They write
     only the bytes `Zb`.
   - `head_run`, `arm_run`, `out_run`, `mvs_run`, `fns_run`: the first values, the handler armed and disarmed, the multiple values kept
     over the unbindings, and the coroutine's element of `*co-fns*` cleared.

   3,585 instructions in 567 stretches, those that a coroutine runs when nobody logs bindings; `imgcheck` compares them, and the
   bodies of the 20 binding functions (`CoBindBody.lean`), with the image's.  The tools are `tools/corows.py`, `cobind.sh`, `comid.sh`.

   **Asked for, not proved in this item** (`BodyOk`; items 38 and 40 prove it but for the user's function): instructions 13770 to 14551, which are the user's function with `progv` and `handler-case` around it.
   They are to end the run, or leave the binding stack as they found it, each switch away one the contract allows, and **never longjmp to `%co-entry`'s own
   handler**.  What is there (6847, then 21901 to 29838) is the compiler's way of an error out of a LET of specials: it undoes the 56 bindings,
   puts the seven words of the throw in flight into the globals' cells, and longjmps again.  A coroutine has no handler further out, so in modus 160d7a6b that jump
   goes to address 0 and ends the process (divergence 23); since 154407be the function runs in `%co-run`, which lets no exit out (item 37).  Asked of memory when a coroutine starts (`Fresh`): its binding stack is made and empty,
   each of the 56 can be looked up, and the cells of `*handler-clusters*` and `*co-fns*` are in the globals cache.

   `CoMidEx.lean` shows the memory of `CoEx.lean` has all of that, and the coroutine of `ex_weave` now runs the real saves, bindings and unbindings; at first
   instructions 13770 to 14551 were a branch there; since item 40 all of it is real.  **As first committed (7066b424) `mid_ok` said nothing**:
   it wanted the multiple-value count, a word of the calling convention, to be the coroutine's own.  Making the example showed it.

37. **Moved to modus main 154407be** (2026-12-24; before, 160d7a6b), which has the correction of divergence 23.  The translator is the same file.  The image has
   3,892,392 instructions, all with a spec and all in place.  `%co-entry` is the same up to instruction 13770; what is after the user's function is 303 lower, and
   the frame has 176 slots.  The function is now called through `%co-run` (306 instructions), which catches every exit from it.  The numbers in items 34 to 36
   are the new ones.

   `tools/fnlit.py` had two mistakes that this image showed, neither in a proof: it took a dump's instructions to be in the order of their addresses (a closure can be
   translated before its function), and it could take the operand of a call for a distance.  `imgcheck` refused both tables.

38. **The `progv` around the call of `%co-run`** (2026-12-24; `CoProgv.lean`, tables `CoProgvBody.lean` by `tools/coprogv.sh`).  `body_ok`: **`BodyOk` holds if
   `%co-run` does what `RunOk` asks.**  So `progv` with its handler (13770 to 13923) is transparent: it finds `*per-computation-specials*` NIL, saves, sets and
   restores nothing, and keeps the function's value and the multiple values.  `%co-run` is to end the run, switch away for good, or return a value with its
   bindings undone, and **not to longjmp to either handler over it**.  Proved with it: the calls of LENGTH, MAKE-LIST (whose argument count is 255: a list), `%PROGV-SAVE`,
   `%PROGV-SET` and `%PROGV-RESTORE` for an empty list.

   New in the evaluator (`Sym.lean`): a summary says what the argument-count word holds at the call (`na`), and a slot can be set from a register nobody knows.

   Not followed: the way of an error (13924 to 14551), which `%co-run` never takes by `RunOk`; and a `*per-computation-specials*` that is not NIL.
   `imgcheck` compares the stretches and the eight new bodies too.  It refused four of them at first: `tools/fnlit.py` wrote `.other` for four instructions it did not know, and an
   indexed read of the frame as one of an array, all on ways no proof takes.

   In the example (`CoRunEx.lean`) all of this is the image's code (`%co-run` was a stand-in until item 40).

39. **Heap checks and new objects in the protocol; a special that is bound** (2026-12-24).  Preparation for `%co-run`, which conses.
   - A new rule of `Runs`, `gcEnd`: a heap check that finds no room ends the run at its `call` of the collector, as the trap `#x0544` does (`gcEnd_ok`, `Proofs/GcEnd.lean`; the check of
     the image now also says that the five bytes are a call).  Before, such a run had no meaning, so a theorem about code that conses had to assume there was room.
   - The coroutines' protocol (`Proto.lean`, `CoProto.lean`) carries VL beside VA, and `Sys.Room`: new objects go to bytes nobody counts on, the limit leaves 4096 bytes, the collector's
     tables have a bit for each.  The example meets it, with the collector on and off.
   - The way `%gv-ref-fill`, `%gv-set` and `%gv-set-c` take to a special that the coroutine has bound: `%dynb-find`'s walk, the index cache, the filter
     (`CoLook.lean`, `CoVal.lean`), and that a key the stack has once is found (`Stk.ent`, `CoEnt.lean`).

40. **`%co-run`** (2026-12-24; `CoCons.lean`, `CoFrame.lean`, `CoRunP.lean`, `CoRun.lean`).  `run_ok`: **`RunOk` holds if the user's function does what `UserOk` asks.**  Proved in it:
   - `push_ok`: `%hc-frame-push` conses a frame on `*handler-bind-stack*`, a special the coroutine has bound, or its heap check calls the collector and the run ends there.
     `popS_ok`: `%hc-barrier-pop` puts the old list back.
   - The function is read from the coroutine's element of `*co-fns*` and called, a closure (with its environment set) or a function's address, with the first value.
   - After it the handler is disarmed and the list put back, the count of values kept over that; the value is `%co-run`'s.

   **`UserOk`, the assumption that is left**: entered with the first value in V0, NIL in V1 to V3 and three handlers over it, the function ends the run, or switches away for good, or
   returns a value with its bindings undone, each switch away one the contract allows; or it ends in an error it does not handle, which is item 41.  A function given as a symbol, a generic function,
   an interpreter's closure, and a closure among the objects made since the start are in item 42.  Asked of memory at each entry (`FnAt`): the element has the function.  Here the ends at a collection were ends of the run; item 45 goes on after one.

   The example (`CoRunEx.lean`) has no stand-in left in the coroutine: main, `coroutine-transfer`, `%co-entry`, `progv`, `%co-run` are the image's code, and the user's function is a closure
   of a few instructions (since item 42 named by a symbol).

41. **The way of an error in `%co-run`** (2026-12-24; `CoFault.lean`, `CoErr.lean`, `CoClos.lean`, `CoCont.lean`).  `UserOk` now lets the function end in a longjmp to `%co-run`'s handler
   (`Throws`), its bindings undone, and `run_ok` holds with that: the error is reported, and the coroutine's value is NIL.  Proved for it:
   - `catch_run`: what a `handler-case` that catches does, one proof for the two bodies that have it (`CatchF`; `coCatch`, `ctCatch`): the list of handlers put back,
     `%take-pending-fault` called, `*current-condition*` read, `*catch-active*` set to NIL.  `take_ok`: with no machine fault pending `%take-pending-fault` returns NIL and changes nothing.
   - `clo_run`: the list `(id condition)` and the closure over it, two conses and an object, 64 bytes in all, with three heap checks; at each the collector may be called (since item 45 the run goes on then).
   - `contained_ok`: `%contained` finds the closure's code and environment, calls it under a handler of its own, and returns whether the closure returns or ends in an error itself.
   - `exitF_run`: the way out of a `handler-case` with a value, again one proof for both (`coExit`, `ctExit`).

   **Assumed besides `UserOk`**: `RepOk`, of the closure's body (function 5146, which reports the error): it ends the run, switches away for good, returns, or longjmps to `%contained`'s handler, its bindings
   undone.  `TakeOk`, of `%take-pending-fault` when a machine fault *is* pending, which makes a condition of the fault; it is only asked for where a function throws with one pending.  The closure's code address is
   some word the program knows as 5146's.  New objects do not go to `0xDEAD0000` or `0xDEAD1000`, where the words NIL and T point.  An exit past `%co-run`'s handler is no way out by `UserOk`.

   In the example the user's function ends in an error with 84, the value main sends, and returns its environment with any other; the report is a stand-in that returns NIL.

42. **The other kinds of function `%co-run` can find; closures made since the start** (2026-12-24; `CoDisp.lean`, `CoSym.lean`, `CoFn.lean`, `CoWrap.lean`; table `CoSymBody.lean` by `tools/cosym.sh`).
   Item 40 followed only closures and functions' addresses, and only those older than every object the coroutine system counts as new.
   - **New closures.**  What `run_ok` counts on at an entry may now be anything but what can have changed since that entry (now `Sys.Wm`): the words of a switch, the binding stack, and what is at or past the allocation
     pointer as it was then.  Objects made before the entry are below it.
   - **The look at the function** (`CoDisp.lean`): `FnC` has the four kinds `%co-run` tells apart, each with its call: a closure, a function's address, a cons (a closure the interpreter made: `%funcall-ic-1`),
     a generic function (`%funcall-gf-1`).
   - **A symbol** goes to `%native-sym-resolve` first, and what comes back is looked at the same way.  `hit_res`: for a symbol that is in the cache (`*native-sym-cache*`, by the symbol's hash) it returns the cached
     function and writes nothing.
   - **`gf_ok`, `ic_ok`**: `%funcall-gf-1` and `%funcall-ic-1` do what `UserOk` asks if the one function each calls does: `%gf-dispatch-1g` (2508) with the function, its name and the value;
     `%call-interp-closure` (8623) with the closure and a new list of the value.  The tests `%gf-p`, `%gf-name` and `%interp-closure-p` they start with are proved.

   **Assumed, still**: `UserOk` of the function that runs in the end; for a generic function that is the dispatch and the method, for an interpreter's closure the interpreter.  `ResOk` for a symbol that is not in the cache:
   the resolver then looks the name up, and nothing is proved of that.  In `%funcall-gf-1` and `%funcall-ic-1` only the way of an object that passes the test is followed.

   `UserOk` says for which arguments, and how many argument registers are known (`AtU`, `n`): past a call of a helper the registers after the arguments are not NIL but unknown.

   In the example `*co-fns*` now has a symbol, its cached function is a closure among the new objects, and the resolver is the image's code.  `gen_ok`, `icl_ok`: in the same memory a generic function and an interpreter's
   closure meet what `run_ok` asks too, with functions that return NIL in the place of the dispatch and of the interpreter.

43. **What a collection is allowed to do, and that every function goes on after one** (2026-12-24; `Kernel.lean`, `Program.lean`, `Sweep.lean`, `Call.lean`, `ExampleGc.lean`).
   Until now a heap check that found no room ended the run (`gcEnd`).  The collector is still not proved: it is outside, like the kernel, and what it did is in the answer (`Ans`).
   - **What the collector does to the machine** (`X.swept`), read off `emit-gc-trampoline`.  It pushes every register but RSP, R12, R14 and R15, scans each 8-byte word from there to the
     stack's top in place, and pops them.  So there is one function `ρ` on words (`Ans.mv`); each of those registers and every stack word `w` is `ρ w` afterwards, the
     callers' frames included.  RSP and R15 (NIL) stay, R12 and R14 are the new allocation pointer and limit.  The flags and the FP registers may be anything.
     Memory off the stack is what the answer says (`Ans.oth`): the heap the program finds.
   - **What is asked of it** (`Env.Swept`): it scanned this stack up to its top; `ρ` leaves addresses in the stack alone (the saved RBPs); it does not write the handler frames; and, for the
     whole program (`hmv` of `function_returns`), `ρ` leaves the return addresses in the code alone.
   - **In the spec** `gcGo` goes on after a check that found no room, if there is room after the collection.  A run with collections ends in `moved ρ R`, `ρ` what they all made of a word.  A
     caller goes on with `ρ` of what it had: its spill slots, its frame, its pushed words, V4 and the closure environment (`Act.mv`; `callG`, `caughtG`, `resumeG` and the others).
   - **Proved**: `sweep_ok` (the check, the collection, and the check again); and `runs_ok` and `function_returns` with all of these rules, so what the bytes do is what the spec says,
     however many collections there are and however deep they come.
   - **V4 after a longjmp is unknown.**  The collector leaves the handler frames of the running thread alone, but does scan those of a stack that waits, so the RBX a `setjmp` saved is the word from before a
     collection or from after it.  The spec says nothing of V4 where a longjmp lands (`caughtG`).  A liveness pass over the image found V4 live on the caught path at none of the 612 `setjmp` sites.

   `gc_ok` (`ExampleGc.lean`) has the bytes of a caller and of a callee that finds no room; `gcAns_swept` is a collection that moves an object and meets what is asked.

   **Not covered.**  Whether the collector does this is stage 2.  `Swept` says nothing of the heap; that is item 45.

44. **A call of the collector is an event of its own** (2026-12-25; `X64.lean`, `Kernel.lean`, `Program.lean`, `Check.lean`, `ImgCheck.lean`).
   `X64.lean` now knows the collector's entry address (`gcA`, the class `Gca`).  The machine has no step at a `call` of it (`Exec.call`), as it has none at a `syscall`, and `CallAt` is
   true there only.  `InsAt` says of each GC check that its call goes to the collector, and of every other call and trap that its target is elsewhere.  `imgcheck` takes the address
   from the first check of the image (0x1f0683c in the current one) and finds that all of it holds.  Before this a run could pass any `call` as a collection, which is no use when one run of the machine has
   to be read as the runs of several stacks.

45. **The coroutine code goes on after a collection** (2026-12-25; `CoHeap.lean`, `CoMove.lean`, `CoEpoch.lean`, `CoPast.lean`, `CoStep.lean`, `CoPush.lean`, `CoGot.lean`, `CoCollEx.lean`, and the files of items 40 to 42).
   Before, a run on one of several stacks ended at the first heap check that found no room.  Now `run_ok`, and all of items 40 to 42 under it, hold with a collection at any heap check of the code, any number of them.
   - **What is asked of a collection** (`Moved`, `CoHeap.lean`).  `ρ` is what it makes of a word.  It keeps a word that points to no object, and the tag of a pointer.  Every word of an object that can be reached
     is at the object's new place, is `ρ` of what it was, and shares that place with no other.  The three roots in low memory (`Rts`: the globals table, the vector of cached cells, the vector of constants) are updated.
     Memory elsewhere stays, but for the collector's own bytes (`Ch`), which the layout names.  The new free part is where objects may live, aligned, inside the region the collector's words describe, with room for a check that passed.
     What can be reached (`Live`): from the registers and stack words the spec knows at the call, and the roots.
   - **Epochs** (`Ep`).  Between two collections the words of the globals, the vector of `*co-fns*` and the range of new objects stay; a collection starts a new epoch.  What each function of the coroutine system
     counts on (`Sys.Ok`, `Sys.All`, the binding stack `Bs`) holds in the next one (`CoMove.lean`, `CoEpoch.lean`, `CoPast.lean`).
   - **A stretch of code** (`Stp`, `Go`; `CoStep.lean`, `CoPush.lean`) goes from one place to a later one, collections perhaps between.  `Cur` is what the running coroutine keeps; `Cor` says that the objects known at the
     first place are known at the second, at `ρ`.  Stretches compose.  `cons_S`, `push_S`, `clo_run`: a cons, `%hc-frame-push` and the closure over a list, each with its checks.
   - **`Got`** (`CoGot.lean`): a time in the coroutine's first run and a later one.  The function `%co-run` found, a symbol, its cache entry, the coroutine's element of `*co-fns*` are carried over by it.
   - `UserOk` is now asked of the function in whatever epoch it is entered, with `ρ` of the words it was to get.  It may collect too: the epoch it ends in is its own to name.

   **The example** (`CoEx.lean`, `CoRunEx.lean`) holds for every collection that meets `Moved`, at each check.  `coll_ex` (`CoCollEx.lean`): in the example's memory a collection that moves nothing meets it, so the condition is not empty.

   **What this presumes or leaves out**, besides that the collector does it (stage 2):
   - A reached word with a pointer's tag whose address is where objects live is a reference to an object there.  Objects of raw data (strings, numbers) are not described, only conses, vectors, symbols and closures.
   - What only a waiting coroutine's stack or bindings hold is not promised to it across a collection.  `Moved` speaks of the running stack; the coroutine code proved here needs no object of its own from before a switch.
   - A check that asks for more than there is after a collection ends the run (`Sys.Full`).
   - A closure's code address has neither pointer tag, so the collector leaves it (`FnC.clo`, `run_ok`'s `lcw`).

46. **The collector read against what is asked of it** (2026-12-25; `docs/collector.md`).  Stage 2, first step: a reading, no proof.  The conditions hold, given an invariant `Moved` does not mention (each reached object has its
   start and cons bits) and a larger `Ch` than the example's.  Three bugs in modus, all outside what the coroutine theorems cover.

47. **`copy_object` and `scan_word`** (2026-12-25).  Stage 2, first proof: the collector's two subroutines, the 1154 bytes at 0x1f08d79, as they are in the image.
   - **Running machine code on symbols** (`Cx.lean`; sound: `Proofs/Cx.lean`, `CxIns.lean`, `CxRun.lean`).  The collector does not come from bytecode, so there is no spec to run.  `Cs.run` follows the bytes from one offset to
     another, for given answers to what they ask; it gives registers, stack and memory as expressions and lists what must be so (`Cn`).  `run_ok`: the machine goes that way.  `rt_lit%` makes a routine's table from its bytes and
     `Rt.Ok` says that it is what they decode to; `goes_def` runs a piece, and the kernel checks the run (`CollRuns.lean`, 50 pieces, a few seconds).
     The model of the machine got the instructions that only the collector uses (`GI` in `X64.lean`: `bt`, `rep movsq`, memory to memory arithmetic, `cmpxchg` ...).
   - **The marks** (`CollMark.lean`).  A mark is a bit of a byte (`bitAt`); what the collector does to read and to set one is that, and setting one changes no other.
   - **Copying** (`CollCpd.lean`, `CollObj.lean`).  `Cpd`: the words are at the new place, the old one's first word says where, the new one has its marks, nothing else has changed.
   - **`sw_ok`** (`CollScan.lean`): for the word at `c`, one of three (`Scan`): it is no pointer (`Isp`) and stays; its object has been copied and it becomes the new address; its object is copied to the end of the copies.
   - **The example** (`CollEx.lean`) has the layout of a running CLI, read from its low memory: a root with a cons; the machine moves it.

   **Asked for**: one thread (no gate at 0x10000FF8), no old space (R12 = R14 = 0), where the heap, the bitmaps, the low words and the stack are apart (`Geo.Ok`, `Geo.At`, `Geo.Stk`).  A pointer's object ends in its space,
   and a first word that looks like a forward is one: both are the business of the invariant of the loop, which is next, with the scan of the copies.
48. **The scan of the copies** (2026-12-25).  Stage 2, second proof: the loop at 0x1f07e46, 401 bytes (`CollLoop.lean`, `tools/collbody.py DUMP BASE loop`), with its calls of `scan_word`.
   - **A round** (`CollLoopRun.lean`, `CollWalkRun.lean`).  At an object of plain bytes (`Lfa`: a multiple of 16, a start mark, no cons mark, one of 14 last bytes) the loop steps over the whole of it;
     the size it works out is `copy_object`'s, and another copy starts behind it or the copies end there.  For any other word it calls `scan_word`.
   - **The start** (`Wf`, `CollInv.lean`): each start mark has an object, of the size its first word says, in one of the two places objects are taken from; none is in another; no first word looks like a forward; the space to be
     filled has no marks; what is there fits.
   - **The invariant** (`Inv`): the list of the objects copied, one after the other from the start of the new space (`Lay`); each one's first word says where it went; the marks are the old ones and the copies'; the rest of the old
     space is as it was; each word of a copy is the old one or, if it has been looked at, what that becomes (`Sc`: a pointer to an object of the list its new address, any other word itself).  That there is room (`p <= te`) is
     proved: objects apart from each other cannot be longer than the place they are in (`fits`).  `Inv.scan`: a call of `scan_word` keeps it (`CollStep.lean`).
   - **`lp_ok`** (`CollLoopAll.lean`): the loop ends, and then all copies have been looked at, those it made on the way too; `Inv.done` says what each word is.  **`root_ok`** (`CollRoot.lean`): the same for a word outside, a root.
   - **The example** (`CollLoopEx.lean`): a root, a cons, a vector that points back to the cons, a string with a word that looks like a pointer.  The machine makes the same graph in the new space; the string's word stays.

   **Asked for**: `Wf`, besides item 47's.
49. **The roots** (2026-12-25).  Stage 2, third proof: 0x1f06e1d to the scan loop, in five pieces (`CollRoots.lean`, `tools/collbody.py DUMP BASE roots`), with their calls of `scan_word`.
   - **While it runs** (`CollRs.lean`).  `Rcx` says which words are what: the roots (`D`), those the collector reads and that stay (`K`), those it writes for itself (`W`).  `Rs`: the loop's invariant with no copy looked at yet,
     each root as it was or what it becomes, and what it becomes if it has been looked at (`T`), the rest of memory as it was.  `On.scan`: a call of `scan_word` for a root adds it to `T`.  A root that is met twice is no trouble:
     its new value is no pointer into the old space (`Sc.again`).
   - **The loops** (`CollRsRun.lean`): over a range (`On.up`), with a count (`On.cnt`).
   - **This thread** (`CollRootA.lean`, `RA`): its stack, eight fixed words, its extra values, its handlers' frames.
   - **Other threads and the slices** (`CollRootB.lean`): the loops go by, there being nothing to look at (`BOk`).
   - **The waiting coroutines** (`CollRootD.lean`, `RD`): for each of the 64 places of the table that is in use its stack, its second stack, what its bindings hide, in the window and in the block for more, one word of its window,
     its handlers' frames.
   - **`roots_ok`** (`CollRootsAll.lean`): from the first root to the end of the scan loop.  `Ended`: each root is what it becomes, all copies have been looked at, and the rest of memory is as it was.
   - **The example** (`CollAllEx.lean`): the cons, vector and string of item 48, pointed to by eight roots, five of them a coroutine's; others are numbers and stay.  Each points to the one copy.  It is run in item 50.

   **Asked for** (`Rcx.All`): no other thread runs or waits, no slice in use has anything in it, there is no old space (0x10000CC8 is 0), and roots, words read, words written, heap and marks are apart.  A collection with several
   threads is not covered.

50. **The marks, the swap and the return** (2026-12-25).  Stage 2, fourth proof: the end of the scan loop to the `ret`, in five pieces (`CollSwap.lean`, `tools/collbody.py DUMP BASE swap`).
   - **What is written** (`CollSwapSt.lean`).  `Rcx.wd`: 44 words, numbered.  `Geo.Qz`: the marks of the space that is left and of the lock arena, and the arena.  `Mm`: memory differs from what it was at the end of the loop in
     these only, what has been cleared is 0, and what is in each of the 44 is known.
   - **The pieces** (`CollSwapRun.lean`, `CollSwapWds.lean`): the marks are cleared; the two spaces change places; the allocation pointer is the end of the copies and the limit leaves 1/16 of the space free, 16 MB at most; bytes used
     and collections are counted; the arena is cleared and starts again; the pointer, the limit and the count are put where other threads look for them.
   - **`coll_ok`** (`CollSwapAll.lean`): from the first root to the return, one theorem.  `Ended` says what memory was at the end of the loop, `Ret` what has changed since, that the 12 registers are what the scan made of their words
     in the collector's frame, and where the machine returns to: the return address's word, which the scan has looked at too.
   - **The example** (`CollAllRun.lean`, `whole`): that of item 49, with a lock arena.  Back at the caller R11 points to the copied cons, the spaces have changed places, the old marks are 0.

   **Asked for** (`Rcx.Fin`): no space is being set up, the lock arena is in use, the spaces and the arena begin and end at multiples of 128 bytes from the page base, what was live leaves the reserve free, no thread sleeps until
   the collection is over (+0xC8 of the thread table is 0), and the 44 words are apart from each other and from what is read.  R15 stays (item 52).

51. **`Moved`, from a collection** (2026-12-25).  Stage 2, fifth proof (`CollMoved.lean`): what the coroutine theorems ask of a collection (item 43) follows from what `coll_ok` says of the machine.
   - **What becomes of a word** (`mvL`): the new address if it points to an object of the list of copies, itself if not.  Each root and each word of a copy is that (`Sc.mv`), as an object has one copy.
   - **What is reached is copied** (`Ended.live`): by induction over `Live`; a root has been looked at, and so has each word of a copy that is not one of plain bytes.  `Ended.slot`: a word of a reached object is a word of an
     object of the list, and where it is now.
   - **`moved_ok`**, and **`coll_moved`**: from the first root to the return, with the answer `ansC` that tells of the machine at the return.  The free part is from the end of the copies to the end of the space.
   - **The example** (`CollMovedEx.lean`, `Ex3.moved`): the collection of item 50, with what the program knows in it: R11, a word of the waiting coroutine's stack, the fixed roots.  The stack's other word looks like a pointer to an
     object that is not marked; the program must not count it among its own.

   **Asked for** (`Bef`), of the program: each pointer that can be reached points to an object with its start mark, and its cons mark exactly if the pointer says it is a cons; the words it knows are among the roots; `Ch` has the
   roots, the bitmaps and the collector's words.  Of the size: at least 64 KB, as the reserve is a 16th and a passed check allows 4096 bytes.  `Coll` (the waiting stacks and windows) is item 52.

52. **`Coll`, and the step itself** (2026-12-25).  Stage 2, sixth proof (`CollSwept.lean`).  The coroutine theorems count a collection as one step, from `m0` at the call to `m0.swept a`, `a` an answer that is as `Coll` asks.
   - **`swept_ok`**, and **`coll_swept`**: from the first root to the return, the machine that comes back *is* `m0.swept a`: RIP, all registers, the bases and every byte of memory; and `a` meets `Coll`.  So the program's registers
     and stack are what the scan made of them, each waiting stack from the RSP its switch saved is too (`Ended.range`), no byte of the running stack's handler frames has changed and of the others' only saved RBXs, stack and code
     addresses stay, and `Moved` holds for whatever the program may know at the call.
   - **R15** and the bases: the symbolic run refuses an instruction that names R15, and carries along that it stays (`Sgs`).  `X.swept` now says of the numbers from 16 on, which are no registers, that they stay, as it says of R15.
   - **The example** (`CollSweptEx.lean`, `Ex3.swept`): that of item 50, called with two words of the caller's on the stack, one a pointer; `known`: there is something the program may know.

   **Asked for** (`Call`): the layout is apart (`Y.Ok`) and no object is on a stack; the frame has the return address and the 12 registers, and where the entry code has written is none of what is looked at here; R12, R14 and R15 point
   to no object; the words of the running stack from RSP up, and of each waiting one from its saved RSP up, are roots; no word the collector writes is in a handler frame, but for the waiting ones' saved RBXs; and the marks, as in
   item 51.  The code from the entry to the first root gives the first half of that: item 53.  That the templates make the marks: item 54.

53. **The entry: from the call to the return** (2026-12-26).  Stage 2, seventh proof: the 1505 bytes from the collector's entry to the first root (`CollEntry.lean`, `tools/collbody.py DUMP BASE entry`; `Proofs/CollEntry.lean`,
    `CollEntryRun.lean`, `CollEntryAll.lean`, `CollCall.lean`).
   - The way that is proved: the return address and 12 registers are pushed; this thread counts itself among those that collect, and is the only one; nobody holds the flag, so it takes it (`lock cmpxchg`); no slot of the threads' block is
     that of another running thread, so it waits for none; the arena's bounds are copied, the bytes consed added up, the spaces' bounds put in registers.
   - **`Em`**: 24 words are written, and nothing else but where the collector pushes; what is in each is known.  `cs_ok` settles what a run asks about addresses from a list of names for them, which leaves the questions about values.
   - **`entry_ok`**: from the call to the first root, with registers, stack and memory as `coll_ok` asks.
   - **`called_swept`** (`CollCall.lean`): from the call to the return, the machine that comes back is `m0.swept a`, and `a` meets `Coll`.  `Call` of item 52 is no longer asked for but follows from `Called` (what is said of the caller and the
     layout) and `Ent`.
   - **The example** (`CollSweptEx.lean`): `Ex3.swept` now starts at the call, with other values in the 24 words.

   **Asked for** (`Ent`): the words are apart and not where the collector pushes; threads are in use (the threads' block is there and armed), but no other thread runs and nobody collects; R14 is not 0 (since item 71 it may be); objects are taken from the arena, which
   is not empty; no debug delay, and no block of another region.  Not proved: the entry's other ways, which wait for a thread, come back because another thread has just collected, or serve a process that has not used threads.

54. **The marks a program makes** (2026-12-26).  Stage 2, eighth proof (`Marks.lean`; since item 57 what is left of it is in `Obs.lean`): what `Called.ptr` and `Bef.ptr` ask of the marks, from the program's own allocations.
   - **The marks in the spec's memory.**  Until now the bitmaps counted among the collector's tables, of which the spec says nothing but that a template writes only there.  The allocation theorems now say what is in the tables, too
     (`Exact`: the bits set, nothing else).  Two new rules of `Runs`, `opM` for the allocations and `fpM` for new float boxes, are for a program that counts the bitmaps among its own bytes: its memory then has the bits.  The old
     rules are as they were, and so is every theorem about a program that uses them.  `runs_ok` has both cases.
   - **`Obs B Ob M`**: in `M` the marks are those of the objects `Ob`, no more and no fewer.  **`Obs.op`**: an allocation where no object is adds the one it makes, with a cons mark exactly if it is a cons (`Obs.obj` for a box).
     `Obs.keep`, with `step_in`: an instruction whose writes are off the bitmaps changes none.
   - **`Aims`**: a word that looks like a pointer to an object is one, of the kind its tag says.  `live_aims`: so is each word that can be reached, if the roots are and the words in the objects (`Full`).
   - **`called_ptr`**: from those, at the call, what `Called.ptr` asks.  **`called_after`**: after the collection it is all so again, of the copies: `Obs`, `Full`, and what each reached word has become aims at a copy; the copies lie below
     the allocation pointer, so what comes next is made where no mark is.  `Ended.marks` has the bitmaps at the return.
   - **The example** (`MarksEx.lean`): `made`, a program that makes a cons beside two objects and finds no room at the next check; `swept_after`, the collection of item 53 with `ptr` from the marks and the marks after it.  The two are not one
     run: the second does not start from the memory the first ends with.

   **Asked for**: the program makes no pointers out of numbers (`Aims`), which no theorem about the templates could give (`docs/divergence.md`, "Words that look like pointers"); objects are made at multiples of 16 in the space being filled, and apart; the bitmaps are not in the collector's low
   words (that they are not is asked of a collection anyway).  Not done: the rest of what a collection asks of the heap (`Wf`: sizes, and no
   two objects in one place) is asked for still.  The coroutine proofs' own allocations: item 55.

55. **The coroutines keep the marks right** (2026-12-26).  Stage 2, ninth proof: the proofs of item 45 with the allocation rules of item 54, so that what they say of `%co-entry`, `%co-run` and the rest includes the marks.
   - **The bitmaps are among the program's bytes**: a field of `Gc` (`Gc.bm`), and `Sys.Bb` the bytes.  Anyone may write there, a switch does not.  In a process that collects, the conses (`cons_op`) and the closures go by `opM`; in
     one that does not, by the old rule.
   - **`Mks B M a b`** (`Obs.lean`): the marks in `M` are right (`Obs`, for the objects the marks themselves say there are, `Mo`), and there are none from `a` up to `b`.  It is part of what holds whenever a coroutine is entered or
     left (`Room.mks`), with the allocation pointer and the end of the space.  `Mks.op`: an allocation keeps it.
   - **Over a collection**: `Sys.Ok.col` asks of one, besides `Moved`, that marks that were right are right after it, and none where the next objects go.  `After.mks` (`Marks.lean`) says so of the proved collector.
   - **The examples** (`CoEx.lean`, `CoRunEx.lean`): the same runs, now with bitmaps that have a byte for each 128 bytes of the space.

   **What it does not give**: the marks are right, but the proof does not say that each word the program can reach *aims* at one of them (`Aims`, and `Full` for the words in objects).  So `Sys.Ok.col` still asks for `Moved` of every
   collection, without a condition, and `coll_moved` gives it only with `Aims` at the call.  Item 57 does away with that.

56. **Moved to modus main 068ec4f0** (2026-12-27; before, 154407be).  What changed in the translator, and what the proofs say now:
   - **A sap takes 32 bytes** (0afbcb49): header, address, two words of 0.  The spec's `sap-new` allocates 32 and says that the two are 0 (`sapMem`); the template has two stores more (`sapBodyT`), and the check of the limit is
     an instruction of its own (22517a06).
   - **The collector looks at every extra value that can be stored** (cd33de71): the count is cut to 20 where it was not looked at above 16 (`Rcx.mn`), 20 bytes more in this thread's part (`CollRootA.lean`).
   - **A thread's slot is passed over if it has published no stack** (788fc779), not by its state: `BOk.sl` asks for that word to be 0.  Entering a system call publishes RBP - 8 instead of RSP (`safeRest`).
   - **The image's functions**: every number of a function, of a place in the globals cache and of a literal is another.  `%co-entry` binds 67 specials instead of 56, its frame has 208 slots instead of 176, and it is 38,217 instructions
     long instead of 32,274.  The body of its LET has one value, and since a1206bdc and da4be2f8 the compiler knows it: the five words of the multiple values are no longer pushed over the unbindings, nor in `progv`.  So what the
     proofs asked of those words (`MvFix`: the coroutine's own, and no binding writes there) is asked no more.
   - **The template files**: all made again (`gen/regen.sh`).  Only `sapnew`, `gc-sapnew` and `f-gcenter` differ.
   - **Checked**: every template's bytes (`tmpltest`), the sap on the CPU against the new spec (`tools/fptmpl.c`), and the image: 3,974,369 instructions, all with a spec and all in place.

57. **A pointer is a word that matches a mark** (2026-12-27).  Stage 2, tenth proof: the collector's theorems and the coroutines' now mean the same by a pointer, and neither asks of the program that it makes none out of numbers.
   - **`Moved`** speaks of the objects that are marked (`mkO gc H B M`), not of every address where one may be.  A word that points to no such object stays (`fix`), whatever its tag; a pointer keeps its tag and points to an object that is
     marked after the collection (`ptc`, `pto`).  `coll_moved` and `coll_swept` give this without a premise about words: `Bef.ptr` and `Called.ptr` are gone, `Bef.ptr` is a theorem now, and so are gone `Aims`, `Full` and `Marks.lean`.
     What stays from there: `Mks`, that the marks are right.
   - **The coroutines' side**: each stretch of time between two collections (an epoch, `Ep`) has a set `ob` of objects known to be marked, and what the code counts on (`Cell`, `Car`, `Vc`, `Tab` and so on) says of each object it goes through that it
     is one of them.  `Mkd`: the marks are right, and the objects known are marked; it is part of `Room`.  After a collection `ob` is all that is marked then.
   - **New objects**: an allocation marks its object (`Mkd.op`), but `ob` belongs to an epoch.  So after one the epoch changes with no code run (`Cur.mark`, `Cur.goK`): the same globals and the same heap, more objects known.  What a program wants
     of memory when it is entered must stand that (`Sys.Ok.Qob`).
   - **The examples**: `CoEx.lean` has the marks of its 30 objects in its bitmaps (`obs0`).  `coll_all`: a collection that moves nothing meets `Moved` whatever words the callers hold; before, their pointers had to be real ones.  In the collector's example (`CollSweptEx.lean`) a
     word on the stack has a pointer's tag and an address among the objects where none is marked, and it stays.

   **What is left between the two**: `Sys.Ok.col` asks for `Moved` and the marks of every collection the layout allows, and `called_swept` gives them for a collection that starts as `Called` and `Ent` say.  That each check in the coroutines' runs is
   such a start is not proved: one thread, the heap's layout (`Wf`), and where the stacks are.

58. **The coroutines with the real collector** (2026-12-27).  Stage 2, eleventh proof: `co_real` (`Join.lean`) is the coroutine theorem for a machine that has the collector's code in memory and goes through its instructions.  No collection is assumed to
   move anything right any more.  What is assumed instead is about memory at each call of the collector (`Held`, below).
   - **The gate.**  The collector's proof had the word at 0x10000FF8 as 0.  `coroutines-start` sets it, so no collection of a process with coroutines was one the proof spoke of.  `Geo.At.gate` now has it as 0 or the CPU number as 0; both ways the from-space is
     the same.
   - **A run with calls in it** (`Real.lean`).  `Weave` takes a collection as one step.  `ExeR` is a run in which it is a call and as many instructions as it takes.  `contract`: leave out what is between each call and its return (`kept` is the steps that stay),
     and it is a run as `Weave` has them, if each call comes back as asked.  `weave_real` is the coroutine theorem with that.
   - **What is known at a call** (`Proto.lean`, `CoProto.lean`).  A protocol has a field more, `G`: what is so when `j` calls the collector.  For the coroutines (`Sys.Chk`) that is all their invariant, that the thread's word for its stack's top is `j`'s top, and
     which registers hold the allocation pointer, its limit and NIL.  `Sys.par` asks of a waiting stack's entry also that its word for the top is right: the collector scans up to there.
   - **`Held.called`**: from `Sys.Chk` and `Held`, all that `Called` asks: the marks, that no register the collector does not save points to an object, that every word of the running stack and of each waiting one is a root or no pointer, that the three words in low
     memory are roots.  **`Held.swept`**: so the collector's code comes back, and the collection is one as `Sys.Ok.col` describes.
   - **The word that stops the threads** (0x10000FC8).  A first version of `Held` could not be met: the coroutines count on that word being 0, and it said that the collector writes none they count on.  It does write that one, and clears it before it
     returns.  `Bef.rest`, `Called.rest` and `Held.rest` except it (`Flag`), and `moved_ok` shows that it is 0 before and after.  This came out when the concrete case was planned, not in the proof.
   - **The example** (`JoinEx.lean`): the memory of `CoEx.lean`, with the collector's words in it and the two spaces, the arena, stacks and tables apart from each other.  Main calls the collector; `held` is all of `Held` there, and `swept` the result.  In the example `Y` has
     a parameter now, whether the marks count: what it says of a collection is what the collector's proof gives.

   **What `Held` asks, at each call**: what the coroutines' invariant does not speak of.  One thread runs, none waits or collects, and the slices and the region's word for a stack pointer are empty; the collector's words say where the spaces, the bitmaps and the table are; the heap can be gone
   through (`Wf`: sizes, no two objects in one place), and there is room for the copies; on each stack the word from its top on, where a coroutine's return address would be, is no pointer; no return address looks like one.
   That these stay so from one call to the next is not proved: it takes an invariant over allocations and collections, with the spaces changing places.  `JoinEx.lean` shows that they can be so, for one call.

   **Stricter than need be** (mended in 59): `Wf.room` asked that everything from the space's start to the allocation pointer, live or not, fits in the other space together with the arena.

59. **What can be reached fits.**  The first step to an invariant over collections was to see which of the conditions a second collection could meet.
   - **One could not be met at all in ordinary use.**  `Fin.room` asked that what is in use, live or not, and the arena, end below the *new limit*, that is, below the space's size less the reserve.  A collection is called because the allocation pointer has come to that very
     limit.  So the theorem was true, and its examples were real, but it did not speak of the usual case.
   - **Now it is what the collector needs**: `Geo.P` is a set of objects that has those the roots point to (`Rcx.Ok.rp`) and, with an object, those its words point to (`Wf.cl`).  `Cps`: copies of different objects of that set, one after the other from the space's start.  `Wf.room`: however many there
     are, they end in the space; `Fin.room`: below the limit.  The loop's invariant has that only such objects are copied (`Inv.ins`).
   - `Wf0` is the old form, all that is marked fits; `Wf0.live` and `Wf0.wf` go from it to the new one with every object in the set.  The examples use it.
   - `Rt` can hold bytes that are no code (`Ri.raw`): a run that comes to one stops there.  A later modus has two words of data in the collector's entry.

60. **An empty arena.**  The proof had the word 0x10000FC8 other than 0 and the arena's end other than 0 when the marks and the arena are cleared, so something had to be in the lock arena.  But a collection empties it, and the next one finds nothing there.
   - The collector writes the arena's bounds to the thread table only if its start is below its end (`CollEntry.lean`); else the end stays 0, and three places look at that: the scan of the arena as a root (`CollRootB.lean`, runs `bZ1`, `bZ2`), the test
     whether an address is in it (`Geo.At.ar`, `At.arE`), and the clearing (`CollSwapRun.lean`, run `sDz`; `CollSwapWds.lean`).  Each is proved both ways.
   - `Ent.ar` asks for a start other than 0 that is not above the end; `BOk.on` and `Fin.lb` say that the end is not 0 or the arena is empty.  With nothing in it `la = lb`.
   - The result, `Ret`, is the same.

61. **From one collection to the next: the heap and the collector's words** (2026-12-27).  Stage 2, twelfth proof.  What `co_real` asks at each call has two parts that change from call to call: the heap's shape and the collector's own words.  Both are now kept.
   - **The heap.**  `Mks` said that the marks are those of objects.  Now it says what the collector needs of the heap too: each object is whole, in the space in use or in the arena; no two are in one place; none is where new ones go; none is in the bitmaps; and
     the first word of one that is no cons does not look as if the object had been copied, nor, if it has pointers, like a pointer (`Hdr`).  Where objects are (`Dm`) is part of the epoch.  Every program step keeps that: an allocation adds an
     object at the pointer (`Mks.add`), and a write is to no first word (`Fst`, `Sys.Nb`).  `mks_ok`: the collector leaves the heap so, with the spaces changed over and the arena empty.
   - **The words.**  `Cwd` (`CoCg.lean`): which space is in use and which is not, where the arena's objects end, that no slice is in use then, that nobody collects or stops the threads.  The coroutine proofs know it as a predicate, `Sys.Cg`, that stays when none of its bytes is written.
     `aft_ok`: what the collector has in each of its 44 words when it returns.  `Cwd.aft` (`Carry.lean`): so they are as the next collection needs them.
   - **`Sys.Ok.col`** asks this only of a collection at which the heap and the words were so; before, it asked it of every collection the layout allows.
   - **The examples**: `CoEx.lean` and `JoinEx.lean` meet all of it.

   **What was left**: `co_real` still takes `Held` at each call.  Item 62 makes it from this, from where things are (which does not change), and from as little as can be about the call.

62. **`Held` from what is kept** (2026-12-27).  Stage 2, thirteenth proof.  `co_real'` (`SiteJoin.lean`) says what `co_real` says, and asks of each call of the collector only `Need`.
   - **`Site`** (`Site.lean`) is asked once, of the memory the program starts in: the spaces, the arena, the bitmaps, the stacks, the 65 words the collector goes by and the others it reads are apart; the words that never change say that threads are used, that this one is the first and
     no other runs, that there is no old space and no slice is in use; the program counts on none of the bytes the collector may write but those that `Sys.Ch` names.  `Tie`: what the coroutines are told of a collection is that it is one, and that the collector's words are right.
   - **The collection** (`Fxd.coll`) is made from the machine at the call: memory when the first root is looked at is that at the call with the entry's 24 words written; the roots are those the collector's own words lead to; what can be reached is what those lead to (`Reach`).
   - **`Now.held`**: all of `Held`, from `Site`, the heap's shape and the words (item 61), and `Need`.  `SiteHeld.lean` to `SiteFin.lean`, a file for each part of what the collector's proof asks.
   - **`Now.of`**: what the coroutines keep (`Sys.Chk`) and that the machine is where the spec says (`EvOk`) give the rest.  That FS and GS are the computation's own is part of the protocol now (`Leaves`), and that the limit in R14 is not 0 of `Sys.Room`.  **`cols`**: after the collection it is so again.
   - **What `Need` still asks at each call**, by computation `i`:
     - RSP is a multiple of 8 (known since item 64), with 280 bytes of its stack below it (asked once since item 65);
     - the coroutines' table is in order (kept since item 63), and no other computation has more than 512 handler frames (known since item 64);
     - what each computation has bound is in the places set aside for it (`Zb`);
     - the word above a stack's top points to nothing;
     - no cons that is marked has a CAR that looks as if the cons had been copied (low four bits all 1, and an address in one of the spaces; kept since item 72);
     - what can be reached is less than the new space without its reserve (not asked since item 73: it is one of the two ends).
     The first four are about what the program does.  The last two cannot be had from the program's spec: a heap can be too full, and a word may look like that.
   - **The other hypotheses** `h` of `Called`, `Held` and `Bef` are weaker: that the collector's objects are where the program's may be, not the other way round.  With an empty arena the arena's bytes are no objects of the collector's.
   - **The examples**: the memory of `CoEx.lean` meets `Site` (`SiteEx.lean`), and at the call of `JoinEx.lean` `Need` is so (`SiteCallEx.lean`), with something in the arena and with nothing, as after a collection.  Its `chl`, what the collector may write, now has the values beyond the first and
     the coroutine's own words, and no longer 0x10000050, which nothing writes.  A call by the coroutine is item 69.

63. **The coroutines' table is kept** (2026-12-27).  Stage 2, fourteenth proof.  The collector finds the stacks of the computations that wait by a table of 64 places.  `Need` asked at each call that it is in order; now the coroutine theorem keeps it so, and asks it of the memory the program starts in.
   - **`Sys.Tab`** (`CoProto.lean`), while computation `j` runs: each place is free, or it is that of another computation that waits, with that one's window, and no block of regions.  It is part of what the running computation knows (`Sys.Cur`).
   - **The program's own steps** do not touch it: the words of the table (`Gc.Tw`, `CoWords.lean`) are among those a computation counts on (`Sys.Tab.keep`).
   - **A switch** writes the place of the one that leaves, and frees that of the one that goes on (`transfer_keeps`); **an end** only frees (`finish_keeps`); **a start** leaves the table alone, and what a computation writes at its own end is a 0 in its own place (`own_fl`, `CoStart.lean`).  `CoTab.lean` has what the switch leaves in the place.
   - **The examples**: in the memory of `CoEx.lean` the coroutine waits and has its place, and the 63 others are free (`tab0`).

64. **The others' handler frames, and RSP** (2026-12-27).  Stage 2, fifteenth proof.  The collector goes through the handler frames of each computation that waits.  A window has places for 512; any more would be in another block, which the proof does not cover.  `Need` asked at each call that there are no more.
   - The proof of the calls knows how many frames a computation has when it leaves its stack (`Win`).  Now it says so to who reads the machine's log: `EvOk` has, at a switch away, that the depth in the window is at most 512 (`Kernel.lean`, `Win.dep`, `Call.lean`).
   - **`Lay.Low`** (`Weave.lean`): of a stack that waits this is still so, as its window's bytes are kept; of one not begun it is so at the start.  `Starved` says it, and from there `weave_real`, `co_real` and `Now`.
   - The collector does not look at the running computation's own frames.
   - At a collection `EvOk` also has that RSP is a multiple of 8, which the proof of the check knows (`ARep.gcR`).
   - Left in `Need`: 280 bytes below RSP, the bindings, the word above a stack's top, the CAR that looks copied, and that what can be reached fits.

65. **Room for the collector's pushes** (2026-12-27).  Stage 2, sixteenth proof.  The collector pushes on the stack of the computation that calls it: 280 bytes.  `Need` asked at each call that they fit.  Now 280 bytes below each stack are set aside, and that is asked once.
   - **`Site.low`**: the 280 bytes below a stack's `lo` are nobody's (`Lay.tab`): not the program's, and on no other stack.  `Sys.lz` is where they begin; the rest of `Site` keeps the collector's things away from there on.
   - RSP is on its stack at each call (`EvOk`), so what is pushed is above `lz`.  The program's own room (`Runs`, `Fits`) is counted from `lo`, as before: who uses the theorem gives a stack that begins 280 bytes higher than its memory does.
   - **`fr`** of `Called`, `Call` and `Held` is weaker: the frame is not the program's and on no other stack, not that it is on this one (`frame_on` when it is).
   - **The example**: the main computation's stack begins 280 bytes higher, as the first space ends where its memory begins; the coroutine's has free memory below it.
   - Left in `Need`: the bindings, the word above a stack's top, the CAR that looks copied, and that what can be reached fits.
66. **The word above a stack's top** (2026-12-27).  Stage 2, seventeenth proof.  The collector goes through a stack up to its top and, where the memory is not a multiple of 16, one word more.  `Need` asked at each call that this word points to nothing.  Now it is asked once, of the memory the program starts in.
   - **`Lay.tp`, `Lay.V`**: from `tp j` on, up to `hi j`, stack `j` has words that no frame has.  `V j` says that each is a word a collection leaves alone (`Lay.ra`): a code address, NIL, or none with a pointer's tag.
   - **Who keeps it**: the call proof (`Here`, `Call.lean`): every frame ends below those words, so the code does not write them, and what a collection does to a stack word it does not do to these (`hkr`).  `EvOk` says it of the running stack at each switch away and each collection; `Weave.Inv` (`tops`) of the others.
   - **Of the collector** (`Call.tw`): such a word of a stack that waits is read as after the collection as before it.
   - `co_real'` asks for it at the start (`tw`), and that no frame's room goes above `tp`.
   - Left in `Need`: the bindings, the CAR that looks copied, and that what can be reached fits.
67. **The bindings are where they were** (2026-12-27).  Stage 2, eighteenth proof.  The collector goes through the binding stack of every computation, as many entries as a word in its window says, where another word says it is.  `Need` asked at each call that all of them are in the computation's own area.  Now the coroutines keep it.
   - **`Sys.Bd`, `Sys.Bz`**: `Bd j` is what is so of those two words of `j`'s whenever the collector may look, `Bz j` their bytes.  A switch does not write them, nor does a collection (`Sys.Ok`: `sz`, `bz`, `bd`).
   - **Who keeps it**: a computation that is entered finds it so for all (`Sys.In`), and while it runs it leaves the others' alone (`Runs1.bd`).  Its own changes as it binds: at a collection and at a switch it is so again, as the bindings are then known (`BdOk`: up to 100 on its stack).  `Sys.Chk` says it of all at each collection.
   - **`Tie.bd`**: that `Bd` puts what is bound where `K` says is asked once.
   - What a coroutine writes when it binds is apart from the others' two words (`BcOk.bz`), and the user's function leaves them alone too: that is in what is asked of it (`Past`).
   - **The example**: the coroutine's stack is its block, with at most 100 bound; the main computation has none.
   - Left in `Need`: the CAR that looks copied, and that what can be reached fits.
68. **Moved to modus main fbc7a4ca** (2026-12-28; before, 068ec4f0).  What changed, and what the proofs say now:
   - **The templates**: all made again (`gen/regen.sh`), and every file is the same.
   - **A full slice of the lock arena is given a new chunk** (7c0fd63b): the collector's entry is 2007 bytes instead of 1505, with the text of a message among the code (a routine's table can now have bytes that are no code).  An
     ordinary collection asks two more questions on its way: which thread's space this is, and whether it is one that is copied into itself.  The proof takes that way (`Ent.pushes`): a space that is copied elsewhere is no slice.  What is done for a
     slice is not proved: `Rcx` has none that is being used.  The rest of the collector is the same bytes in another place.
   - **A closure's environment and the cells of bound specials are read without a check** (5b23ad59): `%co-entry` is 34,289 instructions instead of 38,217.  Its 67 bindings have the three stretches they had, each a little shorter
     between them, so the rows of `CoRowsBody.lean` are new and the theorems about a row are not.
   - **The image's functions**: numbers of functions, places in the globals cache and in the vector of constants, and addresses of literals are others; no other instruction of the followed functions changed.
   - **Checked**: the image: 3,944,509 instructions, all with a spec and all in place.  The template files being the same, their checks stand.
     `gen/interp-vectors.txt` is made again with the interpreter of this image: the spec and it differ in 19 of 4,000 cases, each a `cmp-imm` with an odd immediate (I1 of `divergence.md`).
69. **A collection that the coroutine sets off, in the example** (2026-12-28).  Until now main made the call of the collector in every example, and the coroutine waited.  Now it is the other way round.
   - **The memory** (`SiteCoEx.lean`): what the real `coroutine-transfer` leaves of that of `CoEx.lean` when main calls it as in `ex_weave` (`mt_left`: byte for byte, but for three words on the stacks).  So main has its place in the collector's table, the coroutine's is free,
     and the thread's word for the stack's top is the coroutine's.  `entered`: all is so that `%co-entry` counts on when it is entered.
   - **The call**: the coroutine on its own stack and in its own window, with a closure in RBX and on its stack, and a cons there.  On main's stack is the same closure.  `now_co`: all is known that the collector needs, from what the coroutines keep and `Need`; `swept_co`: the collector's code comes back, with an answer as the coroutines ask.
   - **What that says there** (`kept_co`, `SiteCoKept.lean`), of the machine at the return: RBX, the word on the coroutine's stack and the word on main's are one and the same, still with the tag of an object, and the closure there has the code and the environment it had.
   - **`need_`** (`SiteCallEx.lean`): `Need` for any call with the heap of `CoEx.lean`, whatever is in the value a switch hands over; main's calls and the coroutine's are both by it.
   - **What it is not**: the call is put right after the switch, not after the instructions of `%co-entry` that come before its first heap check, and what is on the stacks is made up.  It is one collection, out of the first space.
70. **Two ways through the collector's entry that collect nothing** (2026-12-28).  The entry was proved for the way that leads to a collection.  Two others come back to the program at once.
   - **A full slice of the lock arena** (`refill_ok`, `CollRefillAll.lean`).  Asked at the call (`Full`): threads are in use and none collects; the block of the region the thread allocates from has one space for both, and it is in the arena; the arena has room for
     the chunk.  Said of the return (`Refilled`): the arena's frontier is after the chunk, the block has the chunk's start, size and limit, R12 and R14 are the chunk's, and an end in RAX is as far from R12 as it was.  The other registers are as before, and so is all
     other memory but the 104 bytes below the stack's top.
   - **There is always room** (`lim_nat`): the limit is a 16th before the chunk's end, and the chunk is 1 MB, or for 896 KB and more at least 9/8 of the bytes wanted and 128 KB.  So the comparison before the call, made again, does not come to the call a second time (`refill_past`).
   - **A limit that was taken away** (`limit_ok`, `limit_past`).  A poll puts 0 in R14 when a thread must stop; when nobody collects any more, the entry takes the limit from the region's block (`Taken`).  Nothing else changes (`Again`).  If R12 is not below that limit, it
     goes on to a collection (item 71).
   - **Used** (`CollRefillEx.lean`): a second thread that wants 2 MB in a full slice, and the main thread with its limit gone; both go on after the call.
   - **What it is not**: an arena with no room left ends the process with a message, which is not proved.  In the theorems about coroutines a call of the collector is still always a collection: one thread that uses no slice comes to neither way.  The words of the
     arena and of the block are taken to be apart from each other, from the stack and from the code, as they are in the image.
71. **A collection from R14 = 0** (2026-12-28).  A poll, or a thread that has collected, puts 0 in R14, and the next comparison comes to the entry.  If the limit in the region's block does not let the program go on, the entry collects.
   - **`Ent.r14`** now has three cases: R14 is not 0; or R12 is not below the limit in region 0's block; or the call did not come from a comparison (the bytes before the call say so).  `Ent.pushes` runs the entry in each, and all that is built on it holds
     as before: `called_swept` is not changed.
   - **There is no third way** (`zero_or`, `CollZeroEx.lean`): with R14 = 0 a thread that allocates from region 0 either gets its limit back (`Taken`, item 70) or fulfils `Ent.r14`.
   - **Used** (`Ex3.swept0`): the worked collection once more, with R14 = 0.  `Ent.zero` and `Called.zero` say that nothing else asked at a call depends on it.
   - **What it is not**: the coroutine theorems keep R14 from being 0 at a call (`Chk`), so they do not come here.
72. **No cons looks as if it had been copied** (2026-12-28).  The collector marks a cons it has copied by its CAR: the new address with the low four bits all 1.  `Need` asked at each call that no CAR is such a word before the collection.  Now it is kept.
   - **`Nf`** (`Obs.lean`): the low four bits are not all 1, or the bitmaps have no bit for that address.  `Mks.cr`: so is the CAR of each marked cons.
   - **Who keeps it**: a program that conses shows it of the word it puts in the CAR (`cons_op`, `alloc_run`); after a collection it is so of the copies, as what a word becomes is one if the word was (`Ended.car`).
   - **The words that `%co-entry` and `%co-run` cons**: constants, the coroutine's id, the value that is handed over, and the condition that was signalled.  The first two are what they are.  `Sys.Vg` says it of a value that is handed over: it is asked of what main sends and of what the user's function
     returns.  Of the condition it is asked at the longjmp out of the user's function, and of `%take-pending-fault` when a machine fault is pending (`CcN`, `Flc`, `RetsC`).
   - **The example**: the user's function now sets `*current-condition*` before its longjmp, as code that signals does.
   - Left in `Need`: that what can be reached fits.
73. **The heap is too full, or it is not** (2026-12-28).  `Need` asked at each call that what can be reached fits below the new limit.  That is not for the program to know, and the collector looks: if it does not fit, it writes a message and ends the process.  So it is no longer asked; it is one of
   two ends the theorem has.
   - **`full_ok`** (`CollFull.lean`): from the comparison to `write(2, ...)` with the text "Modus: heap exhausted ..." (`heapMsg_`), and, whatever the answer, on to `exit_group(137)`.  These are the 121 bytes at `swX`; the table has their instructions, and the bytes of the text.
   - **The collector** (`fin_ok` to `Held.swept`): it returns as before, or `C.Over` and `Spent`: objects that can be reached are too much for the space, and the machine is at that `write`.  `Ret.lt`: if it returns, the free pointer is below the limit.
   - **The coroutines** (`co_real`, `co_real'`): they come to the end their spec has, or `Sys.Out`: at one of the calls the heap was too full, and the machine comes from there to the `write` and to the `exit_group`.
   - **What `Need` still asks** (`room`): the collector does not look for the end of the space *while* it copies.  So the copies must not run past it.  An object that is marked is copied at most once, so with an empty lock arena they cannot.  Until the first collection there may be objects in the arena as well; then
     as many bytes as those take must be free at the end of the space.  A collection leaves the arena empty, so after the first one `Need` says nothing.
   - **The examples**: `fits_`, `over_`: what is there fits, so of the two ends it is the first (`Reaches.sure`).


74. **Nothing is asked of a call of the collector** (2026-12-28).  `Need` still asked, until the first collection, that what is in the lock arena fits at the end of the space.  Now it is gone, and `co_real'` asks one thing more of the layout, once.
   - **`Site.room`**: above each of the two spaces `xt` bytes are nobody's, and the arena is no larger than that.  They are covered by the bitmaps and apart from everything else, as the spaces are.
   - **Why that is enough**: an object that is marked is copied at most once, so all copies together take at most what a space and the arena hold.  They may run past the end of the space, into the bytes above it, and nothing there is lost.  Then the collector compares, and either
     what it copied is below the limit, or the process ends (item 73).
   - **In the collector's proofs** `Geo.te` is now how far copies may go, and `C.tn` the end of the space itself, `ts + (hi - lo)`.  The limit, the words written to the region's record and what `Moved` says of the new space go by `tn`; where the copies are, by `te`.  `CollFull.lean` to `SiteFin.lean`.
   - **Modus had no such room.**  A process with threads and a nearly full heap could copy past the end of the space, over what is there, before it compared: at 256 MB it ended with a fault, or went on with a float overwritten.  Since bdb707f6 the arena has its own 64 MB past the second space, and
     `%RT-ARENA-SLACK` keeps as many bytes as it holds free above each space.  The collector's code is the same.
   - **The example** has spaces of 1 GB less 64 KB, with 64 KB above each, as much as its arena has.  At main's first collection the arena is full and is emptied into the other space (`SiteCallEx.lean`).
75. **Moved to modus main bdb707f6** (2026-12-28; before, fbc7a4ca).  What changed, and what the proofs say now:
   - **The templates**: all made again, and every file is the same.
   - **Two more opcodes are in the image**, `:shlv` and `:sarv`, at 459 places: `ASH` by a count that is not a constant.  They have a spec (the count is untagged, mod 64), a theorem for every register pattern (`ShVar.lean`), and a file of
     16,000 templates, `templates-shv.txt`.
   - **A lookup that finds nothing is noted** (247db869): `%DYNB-LOOKUP` puts 65535 in the symbol's place in the block's cache of slots, and the symbol in one of 64 words behind the cache; the next lookup that finds both does not search.  That is right only while no
     symbol that is bound is noted.  `Stk` says so now (`nm`), and every step keeps it: a binding made writes its slot over the 65535, and a lookup notes only what is not on the stack.  The note's words are the
     coroutine's own, as its cache is (`w4`), and what the user's function is asked to leave alone has them in it.
   - **`%AREF-SLOW` is two functions**: a test for one kind of header, then the function that was there.  Both are followed.
   - **The rest of the image**: numbers of functions, places in the globals cache and in the vector of constants, and addresses of literals; the collector is the same bytes.
   - **Checked**: the image: 3,976,907 instructions, all with a spec and all in place.  The old template files being the same, their checks stand; `tmpltest` passes the new one.
76. **Moved to modus main 02410688** (2026-12-30; before, bdb707f6).  What changed, and what the proofs say now:
   - **The templates**: all made again, and one file differs, `templates-trap.txt`.  A thread that leaves a safe region and has to wait again no longer looks at region 0's block in between (0c65c5d9).  The theorem is about the path without other threads, which does not reach those bytes.
   - **A thread looks for its own binding of a special in place** (5c316bea, ca7e952c): with a window block above 4 GB, `%GV-REF-FILL` asks the filter itself, and `%DYNB-VALUE-ADDR` the cache of slots.  A coroutine has such a block, so this is the way its reads go: `ref_core` for a special
     that is not bound, where nothing is called any more, and `dynbV_ok` for one that is, in four cases as before.  `GCo.near` has the block's address, which now comes from one load.  The invariants are the same.
   - **A symbol's function** is found without `%AREF-SLOW`: the symbol's first word is read in place.  The two functions are not followed any more.
   - **The collector**: a tenured heap collects a second time and keeps a gap between its young halves (bc2c3168).  All of that is on the ways of a heap with an old space, which are not proved.  The pieces that are proved are the same instructions, at other distances from each other; the entry is 10 bytes
     longer, a comparison on a way that is not taken.
   - **The rest of the image**: numbers of functions, places in the globals cache, and addresses of literals.
   - **Checked**: the image: 4,016,282 instructions, all with a spec and all in place.  The template files that are the same keep their checks; `tmpltest` and `tools/fptmpl.c` pass the changed one.
77. **Moved to modus main 48c73fd2** (2026-12-31; before, 02410688).  What changed, and what the proofs say now:
   - **The templates**: all made again, and every file is the same.
   - **A global that no thread binds** (`*NEVER-BOUND-GLOBALS*`, 4da2347d) is read without the question whether threads are there.  One of the followed functions has such a read, `%NATIVE-SYM-RESOLVE` of `*native-sym-cache*`: the word in the globals cache, its key and the value's test are left.
     `Symb.hit_ok` and `hit_res` ask less for it: no longer that the coroutine has not bound the special, nor anything about its block of bindings.
   - **One guard for a chain of `car`s and `cdr`s** (94c34fe5): `%GV-CELL` is 434 instructions, was 601, and `MAKE-LIST` 630, was 745.  The ways followed are the same.
   - **One more special is kept for a coroutine**, `*%GF-OWN-CELLS*` (cafa48df): 68 rows in `%CO-ENTRY`, and its frame has 216 slots, was 208.  The needs of stack are 64 bytes more, inside the bounds the theorems had, but for the entry's own (6,872 bytes, was 6,808).
   - **The rest of the image**: numbers of functions, places in the globals cache, and addresses of literals; the collector is the same bytes.
   - **Checked**: the image: 3,814,859 instructions, all with a spec and all in place.  The template files being the same, their checks stand.
78. **The handshake that stops the other threads, as a model** (2026-12-31).  Everything about the collector so far is for one thread that runs.  With more, a collection of the first space waits until the others stand still.  This is the first of the steps to that: the protocol alone, not yet the code.
   - **The machine** (`Stw.lean`): one step is one access to a shared word, any thread may be next, and there may be any number of them.  It is that of `proof/a64` with x64's order in two places: `%GC-SAFE-ENTER` publishes SP and frontier before it notes the count of collections, and `park` does not write the
     frontier into region 0's block.
   - **`now_good`** (`Proofs/Stw.lean`): no thread runs with an address that is out of date, none runs while the objects move, none reads a frontier that is not there.  `Inv.aside`: from when a thread has been waited for until the flag is given back, a step of it changes its place (and the state in its record) and nothing else.
   - **Four points are needed** (`Proofs/StwRuns.lean`), each with a run that goes wrong without it: who leaves a park looks at the flag again; the collector takes the stack of a thread that says RUNNING too; region 0's block is looked at only when running; a new thread's limit is 0 until it has a heap.  All four are in the source.
   - **Read, not proved**: that the code does these steps in this order (`emit-x64-stw-entry`, `-park`, `-collector-begin`, `-extra-roots`, `-release`, `emit-x64-gc-safe-trap`, and in Lisp `%THR-TRAMPOLINE`).
   - **Not in the machine**: whether a wait ends.  Memory in more than one order (each store of a state is followed by an `mfence` before the flag is read, and the flag is taken with a locked instruction).  The lock arena's slices, and the frontiers of the other threads' own regions.
     A new thread's first look at region 0's block, which is its active region until it has its own: it takes that frontier and limit, and `%HA-THREAD-ADOPT-REGION` replaces both without writing them back.  A thread that is started without a heap keeps them, and must not allocate.
     What the collector reads while a stopped thread turns back.
79. **`park` does the model's steps** (2026-12-31).  The first routine of the handshake whose code is proved to be item 78's machine: `emit-x64-stw-park`, 378 bytes, in which a thread waits for another's collection (`Park.lean`, `tools/collbody.py DUMP BASE park`).
   - **The method** (`Thr.lean`): `Cx.lean` runs code that has the memory to itself; here others write between any two instructions.  So there is a table, with a line for each place in the code: what the registers are, which words of memory are known, whether ZF is.  A line rests on words that others leave alone
     while the thread is there; any other word is read afresh each time, and the run goes on in two ways, for 0 and for not 0.  `Env.chk` says whether the table is closed: each instruction, from each line, comes out at a line of the table, and touches only the words that are named.  `chk_ok`
     (`Proofs/ThrStep.lean`): then the thread never leaves it, whatever the others write to the words that are theirs.  The table is made by a program that nothing rests on.  A further routine needs a table, not another proof of its instructions.
   - **The table of `park`** has 75 lines if the thread's region is region 0 and 76 if not; the kernel checks both (`park_chk`).
   - **`Pk.did`**: one step of the thread leaves it where the model has it, or is a step of the model's, or returns.  When it says PARKED it has published its SP, RDI, RSI, RDX and R10, and its frontier if its region is not region 0.  Between saying PARKED and having seen the flag clear after RUNNING, nothing is asked
     of what it pushed, for the collector may change that.  It asks the kernel for two things, to wake the collector and to sleep on the flag for 20 ms.  `Pk.At.oth`: the others may write anything but the words that are its own at that place.  `Pk.At.goes`: it is never stuck.
     `Pk.next_ok`: the steps are `Stw.next now`'s.  `Proofs/ParkEx.lean`: calls that meet what is asked, of both kinds.
   - **The order of stores.**  The machine has one memory, in one order.  A CPU may let a load pass an earlier store to another word.  The check has a mark for that: no word of the others' is read after a plain store to a word they look at without an `mfence` or a locked instruction in between.  That this is enough for the one order is not proved.
   - **Tried**: with an instruction taken out or changed, ten ways (either `mfence`, the second look at the flag, a store of SP, frontier, PARKED or RUNNING, the wait itself, the order of the `pop`s, RUNNING said too early), no table made the same way passes.
   - **`imgcheck`** now compares the bytes of the collector's pieces, and of `park`, with the image's.  Until now only the script that takes them from there did.
   - **Asked, not proved**: that the kernel writes nothing for these calls; that a thread's calls and the others' instructions come one after the other, a word at a time (each word is 8 bytes at a multiple of 8); that the others leave a thread's own words alone, which is the next steps' to show.
   - **Left**: the collector's side (taking the flag, the waits, the release), going into a safe region and out of it, and the entry's way into `park` and back.
80. **Going into a safe region and out of it does the model's steps** (2026-12-31).  `trap #x0542` and `#x0543` (`emit-x64-gc-safe-trap`, 281 and 500 bytes: `safeT`, which item 19 had proved only where there are no other threads), by item 79's method: `Safe.lean`, `Proofs/Safe.lean`.
   - **Four tables**: in or out, region 0 or not: 86, 86, 119 and 99 lines (`safe_chk`).  `Sf.did`, `Sf.At.oth`, `Sf.At.goes`, `Sf.next_ok`: as for `park`.
   - **In**: when it says SAFE it has published RBP - 8 and its frontier and has noted region 0's count (`Sf.Pub`).  The registers that it pushes are below RBP - 8 and stay its own.
   - **Out**: at the end all registers are as they were but RSI, which is NIL; or, if the count is not the one it had noted, R12 and R14 are what region 0's block has, and the count is noted (`Sf.At.done`).
   - **Region 0's block is the thread's to read** while it says RUNNING and has seen the flag clear since: a collector would have to wait for it.  That is asked here as part of its own words; in the model it is `Inv.aside`.  The link to the model's count, which has no bound, is that it has changed since the thread noted it if and only if the word has (`Sf.Ct`).
   - **New in `Thr.lean`**: a comparison of two words of memory; code that ends without a return; `add` of two registers, `sub`, and the window's words (FS).
   - **Tried**: seventeen changes to the code, eight in and nine out (a store of a state left out, or of the SP, the frontier or the count; an `mfence` before a look at the flag; the count noted after SAFE; the wait's way back to the look and not to RUNNING; the frontier or the limit not taken; the look at a block that is not region 0's).
     Each is refused.  Four of those out are refused for one kind of region only: three change what only region 0's thread comes to, one what only the others do.
   - **Left**: the collector's side (taking the flag, the waits, the release), and the entry's way into `park` and back.
81. **The collector takes the flag as the model does** (2026-12-31).  `emit-x64-stw-collector-begin` up to 0x50c of the collector's entry, by items 79's and 80's method: `Take.lean`, `Proofs/Take.lean`, `Proofs/ThrOn.lean`.
   - **The call of `park` is part of the table** (119 lines, `take_chk`): a routine that finds the flag taken calls `park`, comes back and tries again.  `Thr.lean` has calls now (the way back is a word of the stack, known as long as the thread owns it) and `lock cmpxchg`.
   - `Tk.next_ok`: each step is the model's `cas`, one of `park`'s, or none.  `Tk.At.done`: at 0x50c the flag has the token (twice the thread's number, and 2), the frame has where the table, the token and the record are, and the registers that go on are as they were.  `Tk.At.goes`, `Tk.At.oth`: as before.
   - **Tried**: thirteen changes to the code; all are refused.  The first table took one of them, a jump to the end though the flag was another's: nothing had said that the end is reached with the flag only.  Now `takeEn` says so, and `Tk.At.done` has it.
82. **The collector waits for the others as the model does** (2026-12-31).  From 0x50c to 0x5ff: `Wait.lean`, `Proofs/Wait.lean`; two tables, 77 lines if the thread table does not say how many records there are (16 then) and 76 if it does (`wait_chk`).
   - **A loop**: `.x 30` in what is known is the number of the record, and a step may make it the next (`Env.chkL`).  So one table is for any number of records below 2^32.
   - `Wt.next_ok`: past a record is a step of the model's `wait j`: it is the thread's own, or its state was not RUNNING when it was read; after the last, `scan 0`.  The model's threads are the records.  `Wt.Start.of`: it starts where item 81 ends.  `Wt.At.done`: at 0x5ff the flag still has the token.
   - **Asked**: the number of records stays as it is while the collector waits.
   - **Tried**: twenty-three changes to the code.  Twenty are refused, one of them only where it matters (the 16, if the table does not say).  Three are not, and need not be: the store that says that the collector sleeps, the look after it, and the store that says that it does not.  They are for being woken early; without them it wakes after its 10 ms, and looks again.
   - **Left**: the release, and the entry's way into `park` and back.
83. **The collector gives the flag back as the model does** (2026-12-31).  `emit-x64-stw-release` from where it writes region 0's block to its end, 0xd5 to 0x13c of `swD`: `Release.lean`, `Proofs/Release.lean`; 20 lines (`rel_chk`).
   - `Rl.next_ok`: `front`, `clear`, or no step of the model's.  `Rl.At.pub`: before the flag is clear, region 0's block has the frontier and the limit, and the thread has noted the count.  `puts0`: what clears the flag puts 0 there.
   - **Tried**: sixteen changes to the code.  Thirteen are refused, one of them by `puts0`.  Three are not, and need not be: whether it looks if any wait, and whether it wakes them.  They wake after their 20 ms.
84. **The entry does the model's steps** (2026-12-31).  `emit-x64-stw-entry`, the collector's first 0x101 bytes, and `park` as it is called from there: `Entry.lean`, `Proofs/Entry.lean`; 150 lines for region 0's thread, 142 for another (`ent_chk`).
   - `En.next_ok`: from `run` to `pSnap`, through `park`'s places to `rCnt`, and to `run` again, by `rFr` if region 0's count is another.  `En.At.done`: at 0x101 the frontier and the limit are the ones that the thread came with; at 0x161 they are what region 0's block has, and its count is noted.  `En.Pub`: what is on the stack when it says PARKED.
   - **The model was changed for it**: a thread may park whether or not the flag is set (`next`, `.park`).  The code reads the flag, compares what it read with its own token, and only then is on its way to park; the flag may be clear again by then.  The model lets more happen now, and `now_good` holds as before.
   - **Tried**: twenty-two changes to the code.  Nineteen are refused, ten of them for the one kind of region that they matter to.  Three are not: they change when it parks, which is free in the model.  That it does not park when the flag has its own token, which would be for ever, rests on this: a thread that has the flag is at none of these places (`Inv.hold`).
   - **So the handshake's code is done**, routine by routine: items 79 to 84.  **Left**: the machines side by side, and the collector's body among them.
85. **The roots of threads that are stopped** (2026-12-31).  The collector's scan of the other threads' records was proved only for records that nobody uses, or that have no stack published.  Now a record may be a stopped thread's: `Proofs/CollStop.lean`, `Proofs/CollRootB.lean`, and through them all that is said of a whole collection.
   - **Its roots** (`Rcx.TR`): its stack from the pointer that it published up to the end in its record, or, if it runs a coroutine and the pointer is in that one's stack, up to the end of that; its extra values; its dynamic bindings.  Each is copied and points to its copy, like the collecting thread's own.
   - **In the proof**: the loop over the records keeps its count and the window's address in two words of the collector's frame, while objects are copied.  What the collector writes in its own frame had been left open after a scan; a scan now also keeps such words, if they are named (`Rcx.Xb`, `Rs.xk`).
   - **Used**: the example (`CollAllEx.lean`) has a stopped thread that runs a coroutine, with a word of its stack, a value and a binding that point to the three objects.  `Ex3.whole` and `Ex3.swept` are about that memory.
   - **Still asked**: that nothing is in the other threads' own regions or in the arena when it is not emptied (item 86), and that the stopped threads write nothing meanwhile.
86. **The regions of the other threads, and the lock arena** (2026-12-31).  A thread that is stopped has objects in a region of its own, which a collection of the first space leaves where they are.  The collector goes through them (`emit-x64-flat-walk`) and looks at each word, but not at those of plain bytes.
   The same code goes over the copies (item 48), over each region and, if it is not emptied, over the lock arena.
   - **One proof for the three** (`CollWalk.lean`, `Proofs/CollWalkRun.lean`): `Walk` says that a table has the code at an offset, with the end in some register; `walk_loop`, `walk_reg`, `walk_arena`.  The scan loop's proof is now made from it.  It also covers what the loop never comes to: an object of plain bytes that does not end where another starts is not stepped over.
   - **Which words are roots** (`Wlk`): the marks and headers before the collection say so.  `On.walk`: the walk looks at those, while objects are copied and other roots change.
   - **Asked of a region** (`Rcx.GOk`): it is in what the bitmaps cover and is none of the spaces, the bitmaps or the collector's own words; the first word of an object that is no cons does not look like a pointer to an object.  With what `Rcx.All` asks of all roots: what its words point to is where it should be.
   - **The marks there** (`Bm.rg`): that every marked object is in the space being left is false with such a region.  So the layout names the addresses of the regions, and nothing is said of the marks in them; the program's own objects are at none of these addresses.
   - **Used**: the stopped thread of item 85's example has a region with a string and a cons.  The cons's word points to the copy afterwards; a word of the string that looks like a pointer is as it was.
   - **The table `rtB`** has 392 bytes more, the walk over the arena; `imgcheck` compares them.
   - **Left**: that the stopped threads write nothing meanwhile: what the collection touches, and the machines side by side.
87. **The collection among threads that write** (2026-12-31).  A stopped thread is not idle: it goes on in the loop where it waits, and writes its record's state, the time it gives the kernel (on its own stack), and the counts of those that wait.  So far the memory was the collector's alone.
   - **What is others'** (`Oth`, `Touch.lean`): the bytes that they write (`D`), those that they read (`R`), and words that they write but of which something is known (`Z`: a state is never 0, and below 4).  An instruction is `Tame` if it reads nothing of `D`, or only whether a word of `Z` is 0, and writes nothing of `D` or `R`.
     `Rch.among`: a run of such instructions comes to the same place, with the same memory but for what the others wrote, whatever they write before each step.
   - **The symbolic runs ask it** (`CxTame.lean`): each place that a run of `Cx.lean` reads or writes comes with what is known of it, and that now says whose it is.  With nobody else (`Oth.none`) nothing more is asked than before, and the old theorems are as they were.
   - **`body_ok`** (`CollAmong.lean`): from 0x5ff of the entry, where the wait ends (`Wt.next_ok`), through the roots, the copying, the clearing of the marks and the swap, to 0xd5 of `swD`, where the release starts (`Rl.next_ok`), or to the start of the message that the heap is full.  `body_among`: the same with others writing.
   - **What it asks beyond items 73 to 86**: of the words that the collector reads only a record's state is one that others write, and it asks of it only whether it is 0; what it writes is none of theirs and nothing that they look at.
     A root may be a word that its thread reads while it waits, as the way back from `park` is, if it is no pointer: the collector writes no such root (`Rcx.Ok.rR`).
     The words that it asked to be 0 with nobody waiting (`Rcx.Fin.thr`, the count at 0x130c8) are asked for the release only: `Rcx.Fin0`, `EntR` are what the body needs.
   - **Used** (`CollAmongEx.lean`): in the memory of items 85's and 86's example the stopped thread writes its state, its stack below what it published, and the counts, and reads the flag and a word above the SP.
   - **Left**: the machines side by side, so that what the others write is these words because their code says so.
88. **The threads side by side** (2026-12-31).  Each routine of the handshake was proved with a memory of its own that others change (`At.oth`); the model has all threads at once.  Now there is one memory and as many threads as one likes, each at a place of one routine or in its program.
   - **`Side.lean`**: where the words of all threads are (`Wl`: the shared words, each thread's records and its stack; no two in one place, `Wl.Ok`), and for each routine, by the place it is at: which words it may write, which it needs as they are, and that no step of another thread writes these (`Lets`, `At.side`).
   - **`Together.lean`**: `All`: the memory is as the model's state says, and each thread is where the model has it.  `All.piece`: any step of a thread in a routine is a step of the model or leaves the model where it is, and `All` holds again.  `All.prog`: so does whatever the program of a thread writes, if it is none of these words.
     Where a routine ends the next begins (`enter`, `slept`, `leave`, `woke`, `come`, `came`, `take`, `waits`, `begins`, `give`, `gave`).  `Sit` joins this to a state that the model can reach, so `now_good` holds of the machines (`Sit.good`).
   - **Used** (`TogetherEx.lean`): sixteen threads, the real bytes of the five routines in one code.
   - **Not in it**: threads that begin or end.  A thread that has not begun is one whose state is 0 and stays so.
89. **A collection among these machines** (2026-12-31).  Items 87 and 88 joined: the first thread collects, step by step, and before each of its steps the others do what they do.
   - **`Amid`** (`Amid.lean`): the first thread is somewhere in the collection; every other one is in a safe region, on the way out of one, in `park`, or has not begun.  Where such a thread can be follows from the model (`Sit.qt`): it has been waited for.
     `Amid.piece`, `Amid.prog`, `Amid.slept`, `Amid.leave`: whatever one of them does, a step in its routine, in its program or from one into the other, leaves it so, and memory as it was but for what is others' to write.
   - **`Amid.ends`**: a stretch of tame steps (`Rch`, item 87) is there to be taken step by step among them, and comes to its end.  `Ends` says so: after anything the others do the collector has a step, and after each of its steps so again.
   - **`Amid.coll`** (`AmidColl.lean`): from the end of the wait (0x5ff of the entry) to where the release starts (`Rl.Start`), with region 0's count one higher, and all threads where the model has them; or to the message that the heap is full.
     The model's thread takes its own steps through the others' stacks (`scan`) at once, at the end (`Amid.front`).
   - **Which words the others write and need** (`AmidRest.lean`): `Wl.oth`, from where things are and the SPs that the threads have published.  `rest_prog`, `rest_sf`, `rest_en`: no more than these.
   - **Used** (`AmidEx.lean`): the memory of item 87's example and two threads, the second on its way out of a safe region, by the bytes in the code.  The example's regions are switched on for that.
   - **Asked**: of a program in a safe region that it writes only what is below the SP that it has published, its state, and the counts (`Amid.prog`).  Of the memory at the start: what item 87 asks, of the memory as it is but for the others' words.
   - **Left**: from the call to the return as one run, the entry, the wait and the release included (item 90); threads that begin or end while one collects.
90. **From the call to the return, among threads that run** (2026-12-31).  Item 89 began where the wait for the others ends.  Now the first thread calls the collector while others run, and comes back.
   - **What the others do** (`Alt`, `Way.lean`): a step in a routine of the handshake, in their program, or from one into the other.  A program that runs writes its stack and the bytes that one names (`Om.W`), but none of the handshake's words; one in a safe region, its stack below the SP that it has published.
     `Om` is a choice of such steps: what is asked of the heap has to be so only for what they do.  `Om.all` is all of them.
   - **What is said** (`Wk`): until the end the first thread always has a step to take, and whatever any thread does next leads to such a state again.  A wait may be without an end, so nothing is said of how long.
   - **In pieces**: the call to where the flag is taken (`to_flag`; the entry's proof is now one of tame steps, `CollEntryRun.lean`); the flag, or `park` and another try (`to_wait`); the wait (`to_halt`); the collection (`to_give`); the release (`to_run`) and the way back (`to_ret`).
     Between them: `As0`, that memory is as at the call but for the others' bytes and the words that the first thread writes in the handshake; `Halt`, what is in its frame when the others have stopped.
   - **`call_ret`** (`WayAll.lean`): the thread runs again, the model's count is one higher, memory and registers are what the collector leaves (`Ended`, `Ret`), but for what is others' to write; or the message that the heap is full.
     The heap is named when the others have stopped, not at the call: until then they may change it.  What is asked of it then is `Cld`.
   - **R15**: the collector does not touch it, but the machine's state in the proofs had it, and all from 15 up, in one part with FS and GS (`Rcx.z`), so that a heap was one for one value of R15.  `hiR` (`WayHi.lean`): nothing that is asked of the heap depends on it.
   - **Used** (`WayEx.lean`): item 87's memory as it is before the call, by the bytes there, with those of `park` where they belong.  The second thread is asleep in a safe region and writes what it likes on its stack below its SP, before any step of the first.  All that `call_ret` asks is shown; the heap fits, so the collector comes back.
   - **Asked**: `docs/divergence.md`.
   - **Left**: an example in which the second thread runs at the call and is waited for: item 94; threads that begin or end meanwhile; collections by other threads than the first.
91. **Moved to modus main 486a5fd9** (2026-12-31; before, 48c73fd2).  The templates are the same, file by file; the collector is not.
   - **Lists are copied cell after cell** (3daf911e).  `copy_object`, once it has copied a cons, goes along the CDRs: each cons that is not copied yet goes right behind, and the CDR of the copy before is set at once.  `ch_ok` (`CollChain.lean`) says what that loop does: `Chn`, some number of such copies, and it may stop at any.
     `Scan.list` is the new outcome of `scan_word`.
   - **What is so of a word that the scan has not reached** (`Inv.wd`) was: it is as in the object.  Now, in a cons: or it is already what it is to become.  `Inv.again`: the scan makes the same of either, for what a word becomes points to nothing that is still to be copied (`Inv.new_`).
     `Inv.link` is one more cons, `Inv.chain` the list.  What the collection as a whole does (`Ended`, `Moved`) reads as before.
   - **The limit is budgeted** (3e8db547): `Rcx.lm`, no more is given out before the next collection than twice what was copied and 512 MB.  The collector's comparison comes out as before (`Rcx.lm_lt`), so "heap exhausted" is written in the same case.  It asks that the spaces end below 2^61 (`Fin0.tm`), which `Site` asked already.
   - **One word more of stack**: `scan_word` uses eight, the collector 15, and 288 bytes below each stack are set aside, were 280.
   - **Not followed**: the start of the heap-exhausted routine, which moves the limit when only the budget stops an allocation; it was read (`docs/collector.md`).  Followed since: item 92.
   - **The runtime's functions that the coroutines go through** have the same instructions.  Only numbers differ: those of the functions, the places in the image's table of globals (by at most 8), and the addresses of the quoted objects.
   - **Checked**: the image: 3,834,794 instructions, all with a spec and all in place; the 77 bodies, `%co-entry`'s two parts and the collector's 15 pieces are the image's.  The template files being the same, their checks stand.
92. **When only the budget is in the way** (2026-12-31).  A check that finds no room collects and asks again; if there is still none it calls the heap-exhausted routine (`emit-x64-raise-limit` and the message).  Since 3e8db547 that may come back.
   - **`raise_ok`** (`Raise.lean`, the routine's 289 bytes; `Proofs/Raise.lean`): called with the place where the free pointer would be in RAX, it returns if that is below the end of the space (`gEnd`: what is kept for the collector left out).
     The limit in R14 is then 512 MB past that place, or the end of the space if that is less; the other registers and memory are as they were, but for three words below RSP.  If the place is not below the end, the message and `exit_group(137)`.
     The region is the thread's own, by the gate word and the thread's number, with 0 for the first.
   - **`again_ok`, `againN_ok`, `againR_ok`, `againV_ok`** (`Proofs/Again.lean`): the second question with its call, for a size that is known, a count in a register, and a count in VR, which is on the stack.
   - **`Site.n`, `Site.r`, `Site.v`** (`Proofs/AgainAll.lean`): from the collector's call at the first question to the end of the check.  After a collection an allocation goes ahead exactly if it ends below the end of the space, wherever the budget has put the limit.
     `Ret.rgd`: what the routine reads of the region is as the collector left it.
   - **Used** (`Proofs/AgainEx.lean`): the collection of item 73's example, called by a check whose bytes are in the code with the collector's and the routine's.  576 MB: more than the budget leaves, and the run goes on with the limit at the end of the space.  1 GB: the process ends.
   - **`imgcheck`** compares the routine's bytes, and finds that the second call of every check goes there.  Until now any five bytes would have done for that call.
   - **Asked**: of a count that it does not wrap, as it is after the collection.
   - **Left**: `Runs` does not know of it (`docs/divergence.md`); the same among other threads that run: item 93.
93. **A check that collects, among threads that run** (2026-12-31).  Item 90 ended with the collector's return, item 92 had nobody else about.  Now the first thread's check goes to its end while the others run, before, during and after the collection.
   - **The check's code among others** (`Proofs/CheckT.lean`): `SegT` is `Seg` by tame steps (item 87's `Tame`).  Of memory the question reads only the count, if that is in the frame or was pushed.  `again_ok` and the three forms are now said with others about (`Rch`); with none they are what they were.
   - **`CallT.n`, `CallT.r`, `CallT.v`** (`Proofs/WayCheck.lean`), after `Site.n`, `Site.r`, `Site.v`: from the call at the first question, whatever the others do, the first thread has a step to take until one of three things.
     It is after the check, with room for what is asked for and the limit where `lim2` says; or that does not fit and the message of the heap-exhausted routine comes; or what can be reached did not fit already.  In the first two one collection more is counted, and each thread is where the handshake's model has it.
   - **`BackT`**: how the collector leaves the thread.  It is back where it was called from, RSP and R15 are as they were, and no other thread has to do with the 13 words that its registers were in.
   - **Used** (`Proofs/WayCheckEx.lean`): the two threads of item 90's example, with the check for 576 MB of item 92's.  The second writes on its stack at any time; the first comes to the end of the check with the limit at the end of the space.
     `WayEx.lean` has this code now, so `Ex18.back` is about it too.
   - **Asked**: what item 90 asks; that nobody else writes the word with the region's size (`rdA`); that the return address does not look like a pointer; and of a count that no other thread writes it and that it does not wrap.
   - **Left**: `Runs` does not know of it; an example whose second thread runs at the call: item 94; threads that begin or end meanwhile; collections by other threads than the first.
94. **A thread that has to be waited for** (2026-12-31).  In the examples of items 90 and 93 the second thread was asleep in a safe region at the call, and stayed there.  Now it runs, and what it published at an earlier time is old.
   - **What had to be said besides** (`Mid`, `Way.lean`): on the way from the call until the others have stopped, each thread is where the handshake's model has it, and the first thread's next step, whatever it is, leaves the others' own words and their stacks alone.
     `to_flag`, `to_wait` and `to_halt` show it (`Wg`), and `call_ret` hands it on to the one who has to say what the heap is like when all have stopped (`Stq`, `Hp`).  Without it nothing could be said there of a word that another thread writes while it is waited for.
   - **`Io.om`** (`Proofs/WayIo.lean`): one other thread (any further ones do nothing) that goes in and out of safe regions as often as it likes, by the traps' code, and writes on its stack in between and there.  `Io.inv_fro`, `Io.Inv.rest`: when the first has waited, this one is in a safe region or waits on its way out,
     and the SP, the frontier and region 0's count that it has published are the ones of now.
   - **Used** (`Proofs/WayEx.lean`, `Proofs/WayCheckEx.lean`): `Ex18.back` and `Ex18.more` are now about such a thread, which says RUNNING at the call.  Its state word, SP, frontier and count in memory at the call are other ones than those that the collection needs.  `goes_in`: it may go in at once; the trap's bytes are in the code too.
     In the example's memory the stopped thread has the count noted, 6, where there was 0; the collector does not read that word.
   - **Asked** of the thread: when it goes in, its frame's top and its region's frontier are always the same, and what is on its stack above does not change.  Then one heap can be named in advance that the collection takes.  Since item 97 none of this is asked by `Io.om`, and of the example's thread only the first two.
   - **Not said**: that it comes to a safe region.  If it does not, the first waits for ever.
   - **Left**: one that stops because it comes to the collector's entry itself, and parks there: item 95; the frames and the heap of the second changing while it runs: item 97; threads that begin or end meanwhile; collections by other threads than the first.
95. **A thread that parks** (2026-12-31).  The other way to stop: a thread that allocates comes to the collector's entry when its limit is reached or taken away, finds that another collects, and waits there.  Until now an example had such a thread only as one that is stopped already.
   - **`Prk.om`** (`Proofs/WayPk.lean`): one other thread that writes on its stack below `tp`, and comes to the entry as often as it likes, by the entry's and `park`'s code, called with RSP at `tp` and the registers `rg`.  If the flag is not taken it is through with that code at once.  If it is, it notes the count, publishes its SP and its frontier, says PARKED,
     and waits until the flag is given back.
   - **`Prk.inv_fro`, `Prk.Inv.rest`**: when the first has waited, this one is in `park`.  The 17 words from the SP that it has published are its registers and the way back into the entry; the SP, the frontier and region 0's count in memory are the ones of now.
     It is known at the step that says PARKED, from what the entry's table says there of the words (`p1_tab`), and nothing of it is written until the thread has seen the flag clear.  Whether it is before or after that is told by the instruction, and at one instruction by the zero flag (`same_pc`).
   - **Used** (`Proofs/WayPkEx.lean`): `Ex19.back` and `Ex19.more`, as item 94's but with this thread.  `comes`: it may come to the entry at once.  `pub`: the 17 words that `park` leaves are those that the example's memory has, so the collector goes through its registers.
     For that the stopped thread's stack in `CollAllEx.lean` is now one as the entry and `park` leave it, 19 words where there were 2, and the examples from there on are about it.
   - **`Sec`** (`Proofs/WayEx.lean`) is what the two examples ask of a second thread: what it writes, and that it has published when it has been waited for.  `Sec.back` and `Sec.more` are for any such thread.
   - **Asked** of the thread: each time it comes, it does so with the same RSP and the same registers, and its stack above does not change.
   - **Not said**: what comes after that code.  It ends at 0x101, from where the collector's own code goes on to take the flag and collect, or at 0x161, where the allocation is tried again; here the thread counts as in its program from then on, which only writes on its stack.  So a second thread that collects itself is not covered.
     Nor is it said what this one's registers are when it comes back.
   - **Left**: the frames and the heap of this thread changing while it runs (for the other kind: item 97); threads that begin or end meanwhile; collections by other threads than the first.
96. **Moved to modus main 5d3306ff** (2027-01-01; before, 486a5fd9).  What changed, and what the proofs say now:
   - **The templates and the collector**: the translator is the same file.  All template files were made again, and every one is the same; the collector's 16 pieces are the same bytes.
   - **A form of one value says so** (d1a83f5e): `%DYNBIND` has three `set-mv-count` more, `%DYNB-VALUE-ADDR` one.  The ways followed are the same.
   - **`%HT-HASH`** hashes every kind of key (1,211 instructions, was 1,084).  For a fixnum, which is what the coroutines' specials have as keys, the way is the same one and so is the hash.
   - **The rest of the image**: numbers of functions, places in the tables of globals and of constants, and addresses of literals.
   - **The report on registers and slots** has 16 reads of a new kind and 4 moves, all in `%MVM-INTERPRET-1`: bug 28 of `docs/divergence.md`.
   - **Checked**: the image: 3,886,928 instructions, all with a spec and all in place; the 77 bodies, `%co-entry`'s two parts and the collector's pieces are the image's.  The template files being the same, their checks stand.
97. **A thread that stores while it is waited for** (2027-01-02).  In item 94 the second thread wrote only where the collector does not look, so the heap to be collected was known at the call.  Now it stores what it likes in its frames and in an object of its region until it stops, and the heap is what it is by then.
   - **One proof for all such heaps** (`Proofs/CollVary.lean`): `Rcx.Vary C V M'` says that the memory `M'` is the heap's but for the bytes `V`, and that in `V` is nothing that the collection asks about: no byte that it keeps, none of the shared space, no start bit, no header of an object that is there.  What the roots and the slots hold may be anything, if each object that a root points to then is one that counts as reachable (`rp`); in the example all do.
     `Rcx.Vary.all`, `.fin`, `.stk`: what the collection asks of the heap (`Rcx.All`, `Rcx.Fin0`) holds with `M'` if it does without.  `.over`: and what fits, fits.  `Rcx.Nea.ent`: the same for the memory at the entry.
     `Rcx.All.less` and its like: what is shown with others that read much holds with others that read less (`Oth.Le`).
   - **`Io.om`** takes any SP and frontier each time that the thread goes in, and any set `W` of words of the heap that the thread may write while it runs, on its stack wherever it likes.  In a safe region it writes only below the SP that it has published.  `Q sp fr M` is what the user wants to know of the memory when it goes in; `Io.Inv.rest` gives it when the first has waited.
     `Mid` says for that besides that the first thread's next step leaves `W` alone, and `Om.inc` that `W` is among the bytes that are the others' to write.
   - **Used** (`Proofs/WayEx.lean`, `Proofs/WayCheckEx.lean`): `Ex18.back` and `Ex18.more`.  The second thread stores any word in any slot of its stack, and in the CAR and the CDR of a cons in its region (`stores`), goes into a safe region at any time, comes out, and so on.  The heap that is collected is `C4 M`, for the memory `M` of some time that the run comes to.
   - **`Sec`** takes the heaps that there may be (`Pr`); `Ex19`, the thread that parks, still has the one of item 95.
   - **Asked** of the example's thread: that its frames end at the same place each time that it goes in, and that its region's frontier is the same.  So it makes no new object.
   - **Left**: a second thread that allocates while it runs (new objects, their start bits, another frontier) or goes in at another depth, in the heap's part: `Io.om` lets it; the same for the thread that parks; threads that begin or end meanwhile; collections by other threads than the first.
98. **The kernel for SEV-SNP: the instructions** (2027-01-02).  Until now everything was about the hosted CLI.  The image that matters most is the attested builder's kernel (`mvm/build-uefi-builder.lisp`), which runs under SEV-SNP with nothing under it.  This item is the first of four: its instructions.  The collector of that build, the way from the firmware into it, and what the program does are the others.
   - **One flag**, `bareM` (beside `gcA`, in the class `Gca`): the templates, the spec and the theorem about a function (`function_returns`) are for either build.  What only holds for the hosted one asks for `Hosted`: the coroutines, and the collector's proof.
   - **What is other on bare metal**: the per-thread words are at fixed addresses (FS is 0), a handler's frame is laid out in another way, a store has no barrier and a cons no guard, no thread gives way at a yield, `trap #x0311` is 0, the clock is read by `rdtsc`, pages come from a region of the image (`TrOp.pageB`), and a function that the image does not have is NIL's word.
   - **The frame cleared** (`zeroT`, `Proofs/Zero.lean`): a function with 64 slots or more that may collect sets its frame to 0 first, since a collection reads all of it.  `ProAt` allows the prologue with this or without.  The spec still says that such a slot is unknown until it is written.
   - **A check that finds no room after the collection** calls one stub, which calls `%HEAP-EXHAUSTED`; `imgcheck` compares the stub and where it goes.
   - **Checked**: `imgcheck DUMP bare 1048992` on the kernel made from 5d3306ff: 4,402,739 instructions in 10,339 functions, all in place, and 51 without a spec, in 41 functions.  Eight copies with one byte changed each (in the clearing of the frame, the page allocator, the stub, the clock) are refused.  The hosted image is as it was.
   - **The 51**: 42 are Linux system calls or what is made of them (opening files, signals, the end of the process), which the kernel has no use for, since there is no Linux to answer; 3 read the serial line; 6 are in `%HEAP-FULL-STOP`, which writes that the heap is full and stops.  A run that comes to one of them is not covered.  That no run does is not shown.
   - **Not said here**: anything of this build's collector, of interrupts, of the devices and the page tables, or that the memory the theorems ask for is what the boot code leaves.  The builder compiles the release's scripts while it runs, and that code is not in the image: for it, this says only that the same translator makes it.
   - **To do it again**: `bin/dump-builder`.
99. **The kernel for SEV-SNP: the collector** (2027-01-02).  The second of the four: a collection in the attested builder's kernel, from the call to the return.
   - **Its code** is the hosted collector with pieces left out: no other threads, no regions, no lock arena, no barrier against the mark words, one limit; 6,730 bytes.  `colB` (`CollBare.lean`) is all of it, and `phi` says where in it an instruction of the hosted collector is.
   - **One proof for both.**  The pieces were proved by running their code on symbols (`Cs.goes`).  `SmD.Ok` checks of each such run that it is one of the kernel's too: the kernel's code, started at the place that `phi` gives, comes to the same registers, stack and memory and asks nothing more; or the run cannot be there, since it reads a word other than 0 that only the hosted build writes.  `SmD.Ok.run` is what that check means.
     So the loop over the roots, the copying, the scan and the swap have one proof, about a `Pt`, which says where the machine is in either build (`loc`).  The kernel's entry and its end are its own (`Proofs/CollEntryB.lean`, `nW`: 4 words written at the end, not 44).
   - **The theorem** (`calledB_swept`, `calledB_fits`): the collector comes back, and what it did is what the theorems about a program ask of a collection (`Lay.Coll`, `Moved`), the same as for the hosted build; what the program reaches has been copied and is as it was.
   - **Asked at the call**: the layout of the heap, as for the hosted build; that no fault has been caught since the start (the word at 0x10000C30 is 0) and nothing tenured (the builder does not); that the word at 0x10000D28 is 0; and that the objects reach up to less than the limit.  The kernel's collector does not look whether the copies do, where the hosted one stops: without that `calledB_swept` has the case `Over`, of which it says nothing.
   - **A word with two uses.**  0x10000D28 says that a collection is under way, and the same word says that a handler's frame is being taken or given back.  The theorem first asked that the collector leave all words of the handlers alone, which here it does not; the example below could not be made, and showed it.  Now it says that this word is 0 at the call and 0 again at the return (`Trn`).
   - **Used** (`Proofs/CollBareEx.lean`): `ExB.swept`, a collection with the spaces, the bitmaps and the stack where the builder has them (1,112 MB each, from 0x10001000), and three objects reached from a register, the stack, an extra value and a fixed root.
   - **Checked**: `imgcheck DUMP bare 1048992` compares the whole collector too; of copies of the kernel with one byte of it changed, at its beginning, in the middle and at its end, each is refused.  The hosted image is as it was.
   - **Left**: that the heap is as the theorem asks at each call, from the kernel's start and then from one collection to the next, and with that a theorem about a program in the kernel (`Site` and `co_real'` are for the hosted build); tenuring; a collection after a caught fault; interrupts.

The hosted image has no instruction left without a spec.

## Open decisions

- Undefined vs defined behaviour of arithmetic opcodes on non-fixnum words.
- Whether the snpfw machine should be replaced by the general one (port snpfw's proofs) or
  the two kept separate.
