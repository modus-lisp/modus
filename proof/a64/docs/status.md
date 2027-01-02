# What was proved, slice by slice

The long account, in the order the work was done.  Paths are from `proof/a64/`; the template files it names are made by `gen/templates.lisp` (`gen/README.md`).

Lean 4 proofs that Modus's AArch64 translator templates (`mvm/translate-aarch64.lisp`)
implement the MVM opcodes they translate.  This is the sibling of `../x64`, which does the
same for the x64 translator.  It uses mvmproof's MVM spec (`Mvmproof.Spec`) unchanged: one spec,
two targets.

Method (translation validation, as in mvmproof):

1. `gen/templates.lisp` loads the real translator under SBCL with the hosted AArch64 CLI's
   build settings.  It translates one MVM instruction at a time over every register pattern and
   the immediate classes, and writes the native words (`gen/templates.txt`).
2. `lean/A64proof/Emit.lean` is a Lean copy of the template emitter.  `tmpltest` checks that
   it produces those words exactly, word for word.
3. `lean/A64proof/A64.lean` is an AArch64 model: a decoder plus semantics for the instructions
   the templates use.  The proofs show that running the emitted words on a state that represents
   an MVM state gives one that represents `Mvmproof.step`'s result.

Status: **slice 1 (the heap-free core) is proved.**  `A64proof.slice1` (in
`lean/A64proof/Proofs/Slice1.lean`) covers every well-formed op of the slice, and it depends on
the standard axioms only (propext, Classical.choice, Quot.sound).  The emitter matches all
70,388 generated templates word for word.  The decoder agrees with objdump on all 48,279
distinct words.

**Slice 2 (heap reads and type tests) is proved.**  `A64proof.slice2` (`Proofs/Slice2.lean`)
covers `car cdr obj-ref aref load obj-tag consp atom obj-subtag array-len`, with the same axioms.
The emitter matches all 15,200 generated templates (`gen/templates2.txt`), and the decoder agrees
with objdump on their 4,146 distinct words.  The theorems are about reads that do not fault, and
whose addresses are outside the frame's two spill slots (`Readable`).

**Slice 3 (heap stores) is proved, without the barriers.**  `A64proof.slice3` (`Proofs/Stores.lean`)
covers `setcar setcdr obj-set aset store`, with the same axioms: the word lands, every vreg and
all other memory stay.  13,200 templates match (`gen/templates3.txt`), and their 3,318 distinct
words decode as objdump says.

**Slice 4 (the write barriers) is proved** (at first for one thread; the guard's routine came later, see below).  Builds with threads put
a shared-store guard before each tagged store and a card mark after it.  `A64proof.barrier_impl`
(`Proofs/BarrierOps.lean`) covers `setcar setcdr obj-set aset` with both, same axioms:

- card table off: neither call is made, and the flags stay;
- card table on: the mark calls the card-marking routine (all 136 words of it, proved in
  `Proofs/Card.lean`), which zeroes exactly the cards of the range it is given and returns.

`slot_marked` says the stored slot's own card is among them.  12,000 templates and the routine
match word for word (`gen/templates4.txt`), and their 2,501 distinct words decode as objdump says.
Assumed there, not proved: the guard's gate word is 0 (no longer: below); the call
offsets the fixup pass fills in point at the routine; and nothing after a tagged store relies on
the flags or x30 (the spec keeps the flags, the routine does not).

**Slice 5 (allocation and the GC checks) is proved.**  Same axioms.

- `alloc_impl` (`Proofs/AllocOps.lean`): `cons alloc-cons alloc-obj` and the four `alloc-vec` kinds.  The
  result, the moved allocation pointer, the object's words, the other vregs and all other memory are
  right, with the collector's mark routine included.  `start_bit_set` and `cons_bit_set` say that the
  object's bit is set in the bitmaps.
- `check_impl` (`Proofs/GcCheck.lean`): `gc-check gc-check-n gc-check-r`.  With room, on to the next word;
  without, the machine is at x28, the collector's trampoline, with every vreg and all memory intact.

9,801 templates match (`gen/templates5.txt`), and their 616 distinct words decode as objdump says.
Assumed, not proved: the mark sites point at the routines; the bitmaps are apart from the program's
memory; what the trampoline does; and addresses are below 2^63 in the checks.  Some words of a new
object differ from the spec's (`docs/divergence.md`).

**Slice 6 (calls and frames) is proved: a function returns.**  `A64proof.function_returns`
(`Proofs/Call.lean`), same axioms.  If a program is in memory as the translator lays it out (`Placed`),
and the spec has a run of a function to its `:ret` (`Runs`, `Program.lean`), then the machine comes back
to the address in x30 with SP and the callee-saved registers as they were, the result in VR and the heap,
and the caller's stack untouched.  Runs go through every proved op, branches, direct and indirect calls,
recursion, pushes, pops and frame slots.  10,771 templates match (`gen/templates6.txt`).

**Slice 7 (the opcodes with one more template each) is proved, its first two parts.**  `A64proof.emitX_ok`
(`Proofs/Ext.lean`), same axioms, one theorem for a family of opcodes (`XOp`, `Ext.lean`): `set-nargs`
`get-nargs` `set-mv-count` `fence`, loads and stores in the thread's window, `li-const` `fn-addr`,
`and-imm` `or-imm` `xor-imm`, `yield`, `add-checked` `sub-checked`, `u8-ref` `u8-set`, and the opcodes with no
words of their own.  `Runs` goes through them, so `function_returns` covers them.  79,400 templates
match (`gen/templates7.txt`), and their 30,873 distinct words decode as objdump says.  The second part adds `mul` `div`
`mod`, `mul-checked`, `add-imm`, and the closure environment, `set-cenv` and `get-cenv` (x27, which is now part of a
function's activation): 44,040 templates (`gen/templates8.txt`), 13,759 distinct words, no difference.  Not covered:
`div` or `mod` by zero or of words that are not fixnums.  (The slow ways of `yield` and of the checked arithmetic: below.)

**The shared cold calls are proved** (`Proofs/Cold.lean`, a case of `function_returns`, same axioms).  The translator
puts a cold call's instructions (pushes, moves, `set-nargs`, the call, pops) once behind the program, in a stub, and
leaves `adr x15, back; b stub` at each place.  A cold call means its instructions one by one, except that the callee finds one
more word, unknown to it, under the caller's own pushes: the stub keeps x15 there.

**The handler traps are proved**: `setjmp`, `longjmp` and `clear-handler` (traps 0x510 to 0x512; `Handler.lean`, `Proofs/Win.lean`,
`Handler`, `Trap`, `Jump`), same axioms, with the two routines they call.  A run now ends in one of two ways: at its `:ret`, or by a
longjmp to a handler armed before it.  `function_returns` also says that a function that returns leaves the handler stack as it was.
`function_throws` says where a longjmp out of a function lands: at the handler's address, with its SP and x29, T as the value, that
handler and those above it gone, and the stack of the function's caller as it was.  Not covered: a 171st handler, a longjmp to a
handler armed before the program's own, and a longjmp made by the signal handler (a memory fault).

**The copy of an `&rest` function's arguments is proved** (trap 0x530; `Proofs/Copy.lean`, a case of `function_returns`), same axioms.
Its loop puts the arguments past the fourth, which the caller pushed, in the slots from 4 on, up to 121 arguments in all.

**The system call traps are proved** (0x502 three arguments, 0x50B six, 0x300 one byte to fd 1, 0x500 exit; `Kernel.lean`, `Sys.lean`,
`Proofs/Kernel.lean`, `Proofs/Sys.lean`), same axioms.  The kernel is mvmproof's: a list of answers settled in advance, any list.
`function_runs`, `function_returns` and `function_throws` now also say that the machine asked the kernel exactly what the program
asked, in the same order, with the program's memory at each call.  `function_exits` is the third way a run ends: the machine is at an
`svc` with `exit_group` in x8 and the program's code in x0.  Assumed of the kernel: it comes back to the next instruction with every
register but x0 as it was, and it writes only the program's own bytes.  The other traps that make one call are proved the same way
(`Proofs/SysA.lean`: 0x503 to 0x50A but 0x505, and 0x534: `mmap` `openat` `unlinkat` `newfstatat` `mkdirat` `renameat` `munmap`, and the raw
call).  The log compares the arguments that a call takes (`arity`), not what lies in the registers past them.  The raw call does not go
through the table of numbers, so it has a meaning only for a number that the table keeps (`docs/divergence.md` 9).  Not covered: a
`rt_sigreturn` made by hand.

**The clock, the flush, new pages, `%JIT-CALL` and the "safe" traps are proved** (`Proofs/Safe.lean`, `Proofs/Page.lean`, `jit_in` and `jit_out` in
`Proofs/Call.lean`), same axioms.  What each says:

- The clock (0x310, 0x311): an answer from outside the program, any answer, in the same log as the system calls.
- The barrier and the flush of the instruction cache (0x302, 0x533) do nothing.  The machine has no caches, so the proof says that the flush
  ends and harms nothing, not that it is needed or enough.
- `%MMAP-EXEC-PAGE` (0x531): both ways, the boot stub's arena and the kernel.
- `%JIT-CALL` (0x532): a call of a function of the program.  Code that was made after the program started is not in the description.
- `%GC-SAFE-ENTER`, `%GC-SAFE-LEAVE` (0x542, 0x543): here only when no thread has armed stop-the-world.  With threads armed, `Proofs/SafsAll.lean` has them one step at a time (`docs/plan.md`, section 30), and for the first thread's program each is one step of its run among the others (section 31, E3).

**The small integer opcodes are proved** (`Proofs/Small.lean`, more of `XOp`), same axioms: `percpu-ref`, `percpu-set`, `atomic-xchg`,
`sap-addr`, `f32-ref`, `f32-set`.  24,760 templates match (`gen/templates9.txt`), and their 1,733 distinct words decode as objdump says.
Assumed for `atomic-xchg`: the store-exclusive succeeds.  On a CPU it may fail with nothing written, and the loop goes round again.

**Doubles in the FP vregs are proved** (`Fp.lean`, `Proofs/Fp.lean`, a case of `function_returns`), same axioms: `fp-mov` `fpd-li`
`fpd-itof` `fpd-add` `fpd-sub` `fpd-mul` `fpd-div` `fpd-lt` `fpd-le` `fpd-unbox` `ftoi` `fp-toi` (truncate, double) `fp-op1` (FABS) `fpd-scale`.
The arithmetic is mvmproof's `Ieee`, with ARM's own rules for NaNs and for a double that does not fit an integer (`docs/divergence.md`);
`arA_eq` and `toIntA_eq` say when they are x86's.  These rules are written from the manual, so they were run against qemu's:
320,000 pairs of operands, eleven results each, no difference (`fptest`; not run on a real CPU).  14,428 templates match
(`gen/templates10.txt`), and their 7,522 distinct words decode as objdump says.  A call, a system call, a `setjmp` and a landing forget the
FP vregs.

**New boxes are proved** (`Box.lean`, `Proofs/Box.lean`: `box_ok`, a case of `function_returns`), same axioms: `fpd-box`, `fadd` `fsub` `fmul`
`fdiv` on boxed doubles, `itof`, and `sap-new`.  Each gets its word ready, sets the object's bit in the collector's start bitmap, and stores
the object at VA; the collector itself stays outside.  31,388 templates match (one in four of the arithmetic ones is kept, `gen/templates11.txt`).

**The root, singles and packed arrays' lanes are proved** (`Single.lean`, `Lane.lean`, more of `Box.lean`), same axioms: `fsqrt`, `fround32`,
`f32-load`, `f32-store`, `fp-unbox`, `fp-lane-store`, `fpd-lane-load`, `fpd-lane-store`.  With them every floating-point instruction of
the CLI has a theorem.  31,000 templates match (`gen/templates12.txt`), and their 1,477 distinct words decode as objdump says.  The rules
for FSQRT and FCVT are among the ones run against qemu's.  The CLI does not use, and nothing here covers, the packed `f32x4` operations,
`fp-box`, `fp-lane-load` and the arithmetic on singles in FP vregs.

**The block operations are proved** (`Block.lean`, `Proofs/BlkLoops.lean`, `Proofs/Block.lean`: `blk_ok`, a case of `function_returns`), same
axioms: `bulk-move` and `bulk-fill` of words and of bytes.  What they do is mvmproof's spec: a move is right whichever way the spans overlap.
The word kinds pass the shared-store guard and mark the cards of what they wrote.  Conditions of `Runs.blk`: both
spans are the program's own and do not run over the end of memory, and a word move's count is a fixnum.  4,800 templates match
(`gen/templates13.txt`), and their 352 distinct words decode as objdump says; 4,164 of them were also run on the model against the spec.

**The last 39 instructions have a meaning and a theorem** (`Proofs/Switch.lean`, `Proofs/Signal.lean`, cases of `function_returns`), same axioms.
Not all of them the meaning one might expect:

- `save-ctx` and `restore-ctx` (29 places): a context switch leaves this stack, and what runs then is not followed.  How the machine is
  when something switches back is one more answer from outside, any answer.  If it comes back to a `save-ctx` of the program on this stack, the
  run goes on there (`Runs.resume`).  `function_away` says how things are when it comes back to a caller further out.
- Trap 0x541 moves the thread's window; the log says where it is.  What reads the window has a meaning only while it is where it was.
- Trap 0x540 (`clone`) as the thread that asked sees it: the call, its arguments, the result.  Of the new thread nothing is said.  Its words are
  compared.
- Trap 0x520 installs the signal handler: the log has the four `rt_sigaction`, the `mmap` and the `sigaltstack`, with the words of the structures
  they are given.  The handler's 877 words are compared; what they do is not said, and no run here has a signal come.
- Traps 0x544 (the collector's call) and 0x400, and `halt`, `cli`, `sti`: the run ends there, and `function_stops` says that the machine is at that
  word with the program's registers and memory.  A hosted program's CPU refuses the last three.

Assumed: other threads and other stacks write only the program's bytes, so nothing of this stack or its handlers; nobody writes x18 and x28;
and the word that counts the threads stays as it is during a run, so a run ends where the program changes it.

**The slow ways of the checked arithmetic and of `yield` are proved** (`Proofs/Slow.lean`, cases of `function_returns`), same axioms.
A sum, difference or product that does not fit goes to a tail behind the function, which calls one function of the program's (`GENERIC-ADD`,
`GENERIC-SUBTRACT`, `GENERIC-MULTIPLY`) and puts its result in Vd (`Runs.slow`).  A `yield` that finds a stop asked for puts the allocation limit by and
makes it 0 (`Runs.pollS`), so the next allocation calls the collector, where a run ends.  All tails of the image are compared (10,133 and 8,916 in the newest).  Their 269
different texts are in `gen/templates15.txt`, 309 distinct words, which decode as objdump says.  That the callee's result is the right number is the
program's doing, not the translator's; it is proved too, next.

**A sum, difference or product that overflows is the right number, from the image's bytecode** (`Sym.lean`, `Proofs/Sym*.lean`, `Proofs/Gen*.lean`), same axioms.
`generic_add`: `GENERIC-ADD`, called with two fixnums whose sum is no fixnum, returns a new bignum (`IsBig`) that is the sum; `generic_sub`: `GENERIC-SUBTRACT` the difference.  VL and VN
stay, VA is past the new objects, and nothing else in memory changes but the argument count and the count of values.  `add_slow`, `sub_slow`: the function that added goes on
with that bignum in Vd.  The theorems are about any program that has the 501 instructions of 8 functions, or 1,382 of 21, that such a call goes through (`SymTbl.lean`,
`SymTblSub.lean`); `imgcheck` finds them in the image.  Assumed: 32 bytes of room below the allocation limit for a sum, 64 for a difference, 96 when the least
fixnum is subtracted (with less, the collector is called, which is not described); no patched pad among the functions; NIL's tag is not that of an object (it is 1: NIL is #xDEAD0001). 
`Proofs/Instance11.lean`: 2^62 - 1 plus 1, 0 minus -2^62, and -2^62 minus 1, with nothing assumed.
`generic_mul_any`, `mul_slow_any`: the same of `GENERIC-MULTIPLY` and the product, for any two fixnums (1,874 instructions of 22 functions, `SymTblMul.lean`, and with -2^62 among the
operands 3,969 of 42, `SymTblLeast.lean`; the tables overlap).  A product needs from 224 to 576 bytes of room (`prodN`) and 3,056 of stack; it also writes 32 bytes from the count of
values on, not 8, and polls: no stop may be asked for.  -2^62 times itself is the one product of three limbs (`IsBig3`, an object with an array).  There a pointer is stored in an object, so
the shared-store guard must let it pass: assumed is one thread, or the main one, for that product only.  `Proofs/Instance12.lean`, `Instance13.lean`: 2^31 times 2^31, 2^62 - 1 times itself
and times its negative, -2^62 times 5, times -1 and times itself, and 2^40 times -2^62, with nothing assumed.

**The shared-store guard is proved for any number of threads** (`Guard.lean`, `Proofs/Guard.lean`, `Proofs/BlkPass.lean`, cases of
`function_returns`), same axioms.  Once a second thread has started, the program calls the guard's routine (41 words) before each tagged store, and before a block move
or fill of words.  `Pass` says when it lets a store through: always in the main thread; in another, not when the value is an object of the
thread's own heap and the target is not in that heap.  Let through, the instruction does what it did with one thread (`Runs.op`, `Runs.blk`).  Refused (`Runs.opR`, `Runs.blkR`),
the run ends at the routine's word 0, which the CPU refuses: nothing has been stored, and the thread's window has the address behind the call and a 1
(`refMem`).  A block move asks about every word before it stores the first, and wants 32 free bytes of stack for it, not 16.  `imgcheck` compares the
routine's words where each guard call goes.  The routine's 34 distinct words are in `gen/templates16.txt` and decode as objdump says, its `udf` as nothing.

**The theorems have instances**: `Proofs/Instance.lean` gives a program, a state and a run that meet all the hypotheses of `function_returns`, so they can
be met (`demo_runs` has none left).  `Proofs/Instance2.lean` does the same with the window, the signals, a thread, a switch away and the way back, `Proofs/Instance3.lean` with a stop asked for and a sum that does not fit,
`Proofs/Instance4.lean` with two threads: stores and a move let through, a move refused, a store refused,
`Proofs/Instance5.lean` with slots in registers, 6 to 8 with the other things that code made at run time has.

**Frame slots that live in registers, as the JIT has them, are proved** (`Homes.lean`, `HomeCheck.lean`, `Proofs/Homes.lean`, `Proofs/HomeRuns.lean`), same axioms.  Code made at run
time keeps a function's busiest slots in those of V9-V13 that it does not name.  `function_returns_homes`: with such code in memory, the machine returns what the
bytecode says, whose slots are in the frame.  `HImg.homesB_sound`: the program that checks this for given code may be believed.  The image has no such
code; pages the JIT made have (below).
The words are the translator's (`gen/templates17.txt`, 9,840 templates, none different; 300 with one bit changed, all caught).  In the example, every bit changed in a
word of a function is refused, and so are a wrong register, one register for two slots, and a slot-cache copy that is not one.

**Calls through linkage cells, as the JIT makes them, are proved** (`Ins.callC`, `Late`, `callC_ok`), same axioms.  The call reads the callee's address from a cell, which is
memory of the program's.  So `Runs` says: the function called is the one whose address the cell holds at that moment, and a redefinition, which stores another address there, is
a store like any other.  `Proofs/Instance6.lean` runs such a program: two calls through one cell, a store between them, two functions.  The words are the translator's
as the page patcher fills them in (`gen/templates18.txt`, 3,360 call sites, none different; 300 with one bit changed, all caught; 3,515 distinct words decode as objdump says).

**Constants through the vector are proved** (`XOp.constV`, `constV_ok`), same axioms.  Code made at run time reads a constant from a vector whose address is in a word
the collector knows.  Both are read when the instruction runs, so a collection that moves the constants changes what is loaded.  That the vector holds the right constants, and has
that many, is not said.  `Proofs/Instance7.lean` is a run with one.  Words: `gen/templates19.txt`, 1,360 templates, none different; 300 with one bit changed, all caught.

**Addresses by value are proved** (`GenAdr`, `CallH`, `callH_ok`), same axioms.  A page made at run time is far from the image, so the tail behind an overflow loads its
function's own address, in one to four words, and `setjmp`, `longjmp` and `clear-handler` call their routines through two words, `0x10000F90` and `0x10000F98`.  The proofs
of the tails and of the handler traps are now for either way.  The rules of such a `setjmp` want the word to hold the routine's address (`Via`): a program that overwrites
it is not described.  `Proofs/Instance8.lean` runs both: a handler thrown to and one cleared, an overflow.  Words: `gen/templates20.txt`, 12,771 templates, none different; 300 with one bit
changed, all caught; 2,672 distinct words decode as objdump says.  In the two examples every bit changed in a function, routine or tail is refused, and so is an address that is not the routine's.

**Pages that the JIT made are laid out as the theorem asks.**  `gen/pages.lisp`, loaded into the running CLI, writes down every page the CLI's own compiler makes: the
words as they are in memory, the bytecode, the slots in registers, and what the image's own tables say of each outside function (its linkage cell, its `#'NAME` word).
`imgcheck OUT.1 --elf OUT.modus --pages PAGES` checks image and pages together (`homesB` and `placedB`).  Three libraries were loaded (json-simple, alexandria-1, cl-ppcre),
the CLI under qemu-user, on the build of modus main a3a12c59: 604 pages, 1,322,668 words, 1,552 functions, 542,323 instructions, 814 slots in registers in 398 functions.  All `PLACED`, no
instruction without a theorem, no page given up.  The 46,551 distinct words decode as objdump says.  Three things were missing and are proved now: the shifts by a register (`XOp.shv`), the
`safepoint` that stops at the collector's trap (`Runs.pollP`), and cold calls through a cell (`Callee`).  Words of the first two: `gen/templates21.txt`, 16,001 templates, none different; 301 with one bit
changed, all caught.  With one bit of a page changed and its functions read again from the changed words, 2,150 times:
2,145 refused; the other five were in the `nop`s between two functions, which nothing runs.  A wrong cell, a wrong `#'NAME` word, two homes exchanged, another callee in the bytecode: 8 of 8 refused.
The pages are placed in the code without the collector's first word, too, as `settled_returns_homes` asks (json-simple and cl-ppcre, 576 pages, 2026-12-27).

**And two of the JIT's hand-written thunks.**  `#'NAME` of a name with no native code is the address of a thunk: it jumps to the function if its cache has one, and otherwise puts the
name's number where `%jit-bridge-any` looks for it and goes there.  A kernel function with `&rest` gets one without a cache, to `%KREST-N`.  `Thunk.lean` has their words; `miss_ok`, `hit_ok` and
`empty_ok` (`Proofs/Thunk.lean`) say what they do, and in `Runs` a late, cold or linkage-cell call may go through a chain of them (`Thru`), the number being in memory when the callee starts.
`Proofs/Instance9.lean` runs a chain of two, no hypothesis left.  `gen/pages.lisp` writes the thunks down too, and `imgcheck --pages` checks each against the image's tables: 138 in the three
libraries (with three functions of the kernel redefined on top), 10 in a small program where one cache was filled; all `PLACED`.  Every bit of 139 of them changed, one at a time: all 84,224 changes
in their code noticed, and none of the 22,528 in the cache or the padding, which are no code.  A wrong target, number, pad, kind, and the `%KREST`s exchanged: 5 of 5 refused.  Their words decode as objdump says.
**And the call pads it patches.**  When a function of the kernel is defined again, the four words in front of the old one become `ldr x17, #8; br x17` and the address of its name's thunk, so that the
kernel's own direct calls find the new one.  `patch_ok` says what the two words do, `Prog.pad` says which functions have such a pad, and `Red` is a call through one: the address is data, read when the call is made.
`Proofs/Instance10.lean` runs one, no hypothesis left: the program patches the pad, calls, and gets the new definition's 42, not the old one's 7.  In each of the four runs 8 pads were patched; all `PLACED`, each
to its name's thunk.  Another first or second word, another target, another place: 4 of 4 refused.
What the bridges themselves do (`%jit-bridge-any`, `%KREST-N`) is a run of the image's functions like any other; the interpreter behind them is code too, but no run of it was built.

**The garbage collector** is machine code of its own, 3,454 words that no bytecode describes.  `coll_call` (`Proofs/CollMoved.lean`) runs it, for one thread that has made no old space, or for one of several that collects its own heap, from
the call to the return: everything the program can get at from its registers and roots is copied to the other space, word for word, each pointer now to the copy; what are two objects stay two; and the heap is
as the next collection asks.  `Proofs/CollEx.lean` has two machines for which all its conditions hold, one without threads and one that is a thread among others.  `settled_returns` (`Proofs/Settled.lean`) is about runs with collections in them, with
nothing assumed of the collector, and `Proofs/Instance15.lean` is a program that collects and goes on, no hypothesis left.
`settled_returns_homes` (`Proofs/SettledHomes.lean`) is the same for the JIT's code with slots in registers, and in `Proofs/Instance16.lean` such a register is the only holder of the object that is moved.
Every word that the function or a caller holds at the check, in a register, a slot or pushed, is one that the collection reached (`settled_gc`); in `Proofs/Instance17.lean` only the caller's frame has the object.
That the request fits afterwards is not proved.  Sections 27 to 29 of `docs/plan.md`.
`call_stopped` (`Proofs/CollStopMoved.lean`) is the other collection that threads bring: the first thread collects its space while the others are stopped, and what they hold is moved as its own is.  It assumes that the others are
stopped.  `Proofs/CollStopEx.lean` has a machine for which its conditions hold, with a space that is full: there must be room for the objects that can
be got at, not for all that there are (`Rcx.gt_fits`, `Proofs/CollMoved.lean`).  In the real CLI the space is full at the first such collection (section 29 of `docs/plan.md`).
`stopped_returns` and `stopped_gc` (`Proofs/SettledStop.lean`) are about runs of the first thread with such collections in them, and `Proofs/Instance20.lean` is one, no hypothesis left.  What they ask (`ReadyS`) lasts
from one such collection to the next, and through the program's allocations and stores (`st_alv`, `stopped_alv`, `Proofs/SettledOn.lean`); `Proofs/Instance22.lean` collects twice.  Room is asked for what counts, of the machine as it comes to the collection (`FitS`, `Proofs/ReadyStopFit.lean`): it need be no more than what can be got at from the registers, the stack and the
other roots.  In `Proofs/Instance21.lean` the space is full and all objects together would not fit.  Room is asked for at the first only.  The real CLI's memory at its first such collection is as `ReadyS` and `FitS` ask (`readycheck --all`), and so it stays (`SnapA.okS_lasts`).
The other runs may be of a program without threads, or of one of several threads that collects its own heap; `twice_thread` (`Proofs/Instance18.lean`) is such a thread.  Assumed is that the other threads write none of its words and
none that the collector goes by, and that nobody else collects at the time.

**The whole hosted AArch64 CLI is laid out as the theorem asks.**  `bin/dump-image MODUS-DIR OUT` builds the
CLI and writes down everything the translator did; `imgcheck OUT.1 --elf OUT.modus` rebuilds each function's words from
the proved emitters and compares them with the words of the finished file.  `Img.placedB_sound` (`Check.lean`, same axioms)
says that the answer `PLACED` means `Placed`.  On modus main a3a12c59 (2026-12-24) it is `PLACED` for all 9,511 functions, 7,641,163 words, in
about 16 seconds; so it was on the image before, 10d157ca with the two system call fixes below (9,448 functions).  Numbers of places elsewhere in this file are
the older image's.  The slot cache, the padding before loop heads and the merged bounds checks are
modelled and proved.  Each of 85 single-bit changes to the words was caught: one per kind of instruction, eight in a cold call's site and stub, twelve in the
handler traps and their routines, six in the argument copy, sixteen in
the system call traps, and six in the small integer opcodes.  Of the words for doubles, 138 more were changed, one bit in each of the 23
functions that have them, six times over: each time those 23 functions and no others were reported.  The same with the boxes' words,
three times over: 57 functions of 57 each time; and with those of the root, singles and lanes, four times over: 8 of 8.  With one bit changed in
each of the ten block operations, eight times over, all ten were reported each time; and in the 45 places of the clock,
flush, page, call and "safe" traps, twice over, all 45 each time.  And in each of the last 39 instructions, three times over: all 39.
With one bit changed in a tail, or in the branch to it, in each of 400 functions, three times over: all 400 each time.
With one bit changed at a call of the guard in each of 300 functions, three times over: all 300 each time.  With one changed in the guard's routine,
four times: each time all 2,096 functions that call it.  All of these were on the older image; on the new one 400 tails, 300 guard calls
and the guard's routine were done again, once each, with the same result, and the older image is refused, at its two `clone`s.

What that does not say:

- Each of the 3,725,393 instructions has a theorem.  It does not follow that every run has one: `Runs` gives no meaning to some ways through an
  instruction, listed at the head of `Program.lean`.  The larger ones: a signal,
  and a change of the number of threads.  A guard's refusal ends the run; on a real system the signal handler goes on from there.
- A function that has a theorem for each instruction still calls others.  `function_returns` is about a run, so it needs
  a run whose whole call tree keeps to the proved ones.
- `li-const` says that the register gets the word in the file, not that the word is the address of the right constant.
  `imgcheck` compares each `fn-addr`'s word with its function's entry (10,033 right, 0 wrong); 16 name no function
  (`docs/divergence.md` 6).
- The numbers are for one build.  Tail calls have no proof and need none: nothing turns them on.
- The pages are those of three libraries, as they were when the page builder was done with them; another program makes others, and the check has to be run on those.  The image's own
  words are the file's, but for the pads that `gen/pages.lisp` names: a word that the program changed elsewhere in memory, or a patched pad that is not named, would not be seen.
  What `gen/pages.lisp` says of cells and `#'NAME` words is the image's own account.  That a cell holds the right function is a condition of the run (`Runs`), not checked.
- That the check returned `PLACED` is a run of a compiled Lean program, not a theorem in the kernel.

The program's allocations keep the marks as a collection asks (`Kept.opM`, `Kept.bM`, `Proofs/Kept.lean`; an example with nothing assumed: `Proofs/Instance14.lean`), saps left out.  A run that
finds no room comes to the collector and through it (`function_collected`, `Proofs/Joined.lean`).  A run may also go on after it (`Runs.gcOn`): the function and its callers have in their
registers, slots and pushed words what the collection made of them, and `function_returns` and `function_returns_homes` say so of the machine.  There the collections are given
from outside; `settled_returns` and `settled_returns_homes` have them from the collector's own code, for a heap that is ready at each check (`Ready`).
If it is so at the start, it is so after every collection (`st_alive`, `Proofs/ReadyOn.lean`), and the program's allocations and stores keep it so; `Proofs/Instance18.lean` collects twice and shows it once.
For the CLI's own memory where it is about to make its first objects, `readycheck` says that it is ready (`Snap.ok_sound`, `Snap.alive`, `Proofs/Start.lean`),
and that it stays so while the CLI binds variables (`Snap.bind_alive`).
Where the CLI first collects with other threads stopped, `readycheck --all` says that what such a collection asks holds (`SnapA.okS_sound`, `Proofs/StartAll.lean`).
How the others come to be stopped is proved of a model (`now_good`, `calm_good`, `Proofs/Stw.lean`), and that the code of each thread does the model's steps, sixteen threads side by side in one memory (`All.piece`, `Sit.piece`, `Proofs/Together.lean`; `docs/plan.md` 30).
While one of them collects, the others may go on with what they do where they rest, and the collection ends as it would alone, but for what they have written (`Amid.ends`, `Amid.give`, `Proofs/AmidStep.lean`, `Proofs/AmidColl.lean`); `Proofs/AmidEx.lean` has an example.
From its call to there the thread comes step by step among the others, too (`Solo.start` to `Solo.take`, `Amid.now`, `Proofs/WayAll.lean`, `Proofs/CallNow.lean`), and others may be collecting their own heaps meanwhile and count themselves in the same word (`way_in`, `All.lone`).  When it has given the flag back it returns beside the others that run, with the registers that the collection made, and memory was then as such a collection leaves it, but for what the others have written (`Amid.back`, `Solo.home`, `Proofs/WayOut.lean`).
If there is room after all, for its limit was 0 only because of a poll or another thread has collected while it waited, it returns without a collection, and only x16, x24 and x25 are others than at the call (`Solo.none`, `Proofs/BackAll.lean`).
All of this is one theorem about a whole run of the threads (`Tour.run`, `Proofs/TourRun.lean`): sixteen threads, any one of which makes the next step, for as long as they like and with as many collections of the first heap as there are.  At every moment each thread is where the model has it, and every call of the collector that has returned has done what `SweptS` says, of memory as it was when that collection began.  What is asked of the steps is listed in one place (`Asks`; `docs/plan.md` 31), and `Proofs/TourEx.lean` and `TourExColl.lean` show that it can be had where a call begins and where its collection does.  What a collection asks of memory (`Gb.Rd`) need not be shown of every memory that the others may make: it outlasts whatever they write in the bytes that are theirs (`Gb.Rd.oth`, `Proofs/RdOth.lean`).
It may begin while others wait for the flag in `park`; until 2027-01-02 what was asked left that out, and the theorem said nothing of such a run.

The first thread's program is joined to that (`Pth.returnsX`, `Proofs/AmongX.lean`).  If its bytecode's run returns (`Runs`, with the collections that this run of the threads has made and the answers that the kernel has given it), then the machine returns as `Back` says, but for the bytes that the others write; or from some moment on the thread makes no more steps in its program, because it is given none, or a call or a trap does not come back.
What is asked besides `Asks` is `Pth.Alone`: it looks at none of the bytes that others write until a call has returned or a safe region is over, uses no exclusives and starts no thread; and what it takes to be left alone by the traps 0x542 and 0x543 others leave alone, too.  `DemoAm.alone`, `DemoTr.aloneT`, `DemoRd.roundT` and `DemoCo.back` are runs of which all of it is so: one calls the collector and makes no more steps then, two go into a trap, one into either, the third goes into a safe region, comes back, goes out of it and comes back, and the last calls the collector, collects and comes back.  In the last two another thread writes on its own stack all the while.  `docs/plan.md` 31 says what is left.
`Runs` also has rules for a thread that others stop (`gcW`, `look0`, `lookS`, `wake`; `docs/plan.md` 31, F0), and `Seat.returns` (`Proofs/Seat.lean`) says of any thread what `Pth.returnsX` says of the first, given what its calls and polls find.  `Pth.returnsO` (`Proofs/SeatRun.lean`) is the same of a thread that polls, finds the flag up, calls the collector and waits while the first thread collects, once or several times: its words are then what those collections made of them.  The same holds of one that makes blocking calls, and sleeps in them while the first thread collects (`Proofs/SeatNap.lean`, `Pth.Wat.woke`), if no collection is on when such a call stores its result; a3a12c59 does not see to that itself.  It may also collect its own heap, beside others that run and may do the same; such a collection ends as it would alone, but for what others write (`Og.Rd.flow`, `Og.Rd.swept`, `Proofs/OwnReady.lean`).  That its heap is ready where that begins is asked (`Og.Ask`).  `DemoWt.moved` (`Proofs/ParkExEnd.lean`) is a run of two threads of which all that `Pth.returnsO` asks is so: the second one is called with a cons, its poll finds the flag up, and it waits while the first thread collects; it returns the cons where it is then, with its two words.  A collection of its own heap and a blocking call are not in it, and that all that `Og.Ask` wants can be so at once is not shown.
A thread's beginning and end is not proved, nor is this joined to a theorem about a program's run (`Runs`), which still has the collections of the first heap given with the others stopped from outside.
`docs/plan.md` 28.

`imgcheck DUMP --flow` also reports, per function, reads that `Runs` gives no meaning.  It is a report, not a
proof.  See `docs/divergence.md` for what it found.

The work found seven bugs (`docs/divergence.md`).  All are fixed on modus main: shifts by 64 or more
(84b71a4a), `array-len` without a tag check (6091a3af), `alloc-cons` without the tag (nothing emits it;
32c4b5f3), and frames of 121 to 128 slots, whose last slots lay on the spill words and the saved registers
(a14c5b98; 80c5cfd5 is the same change before its rebase).  The fifth is `#'name` of an undefined
name, which was 0 instead of NIL (10d157ca).  The last two: every
thread's `write-char-serial` byte went through one shared address (7fa7ab42), and `fsync`, `fdatasync`, `ftruncate` and
`block-open` made other system calls than they meant on the ports that are not x64 (2046f151).  The proofs are about the fixed templates.  See
`docs/plan.md`.
