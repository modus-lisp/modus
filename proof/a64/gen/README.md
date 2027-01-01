# gen

The template files (`templates*.txt`, 29 MB) are not in the repo.  `templates.lisp` makes them, and `templates.sha256` has the sums of
the ones the proofs were checked against (`cd gen && sha256sum -c templates.sha256`).  The command is

    MODUS_VESSEL=VESSEL-DIR sbcl --script templates.lisp MODUS-DIR FILE OPS

with these OPS.  With modus a3a12c59 as MODUS-DIR it writes all 18 files of the table with these sums (done for each of them on 2026-12-27).
Many were first made from an earlier modus, named below the table; the words are the same.  Since then `templates2.txt` and `templates3.txt` have
got 1,600 more `load` and `store` templates each, the widths with bit 3 set that `templates7.txt` has too, so the counts below are smaller than the files.  `templates14.txt`, `15` and `16` are taken from the output of `dump.lisp`.

| file | OPS |
|---|---|
| `templates.txt` | `add,adds,band,beq,bge,bgt,ble,blt,bne,bnnull,bnull,bor,br,bvs,bxor,cmp,cmpimm,dec,inc,li,mov,neg,sar,shl,shr,sub,subs,test,testimm` |
| `templates2.txt` | `aref,arraylen,atom,car,cdr,consp,load,objref,objsubtag,objtag` |
| `templates3.txt` | `aset,objset,setcar,setcdr,store` |
| `templates4.txt` | `cardsub,gaset,gobjset,gsetcar,gsetcdr` |
| `templates5.txt` | `alloccons,allocobj,allocvec,bitsub,cons,gccheck,gccheckn,gccheckr` |
| `templates6.txt` | `fadd,fcall,fcallind,fenter,fmov,fpop,fpush,fret,fslotaref,fslotref,fslotset,ftail` |
| `templates7.txt` | `load,store,xchk,xfence,xgetnargs,xlic,xload,xlogi,xpoll,xsetmv,xsetnargs,xskip,xstore,xu8ref,xu8set` |
| `templates8.txt` | `xaddi,xarith,xgetcenv,xmulc,xsetcenv` |
| `templates9.txt` | `xcpuref,xcpuset,xf32ref,xf32set,xsapaddr,xxchg` |
| `templates10.txt` | `fpabs,fpar,fpcmp,fpftoi,fpitof,fpli,fpmov,fpscale,fptoi,fpunbox` |
| `templates11.txt` | `bar,bbox,bitof,bsap` |
| `templates12.txt` | `bf32load,bfround,bsqrt,lf32store,lloadd,lstored,lstores,lunboxs` |
| `templates13.txt` | `kfill,kmove` |
| `templates17.txt` | `fhenter,fhmov` |
| `templates18.txt` | `fcallc` |
| `templates19.txt` | `xconstv` |
| `templates20.txt` | `fclearv,fgenabs,flongjmpv,fsetjmpv` |
| `templates21.txt` | `xsafepoint,xshv` |

- `templates.lisp`: `sbcl --script templates.lisp MODUS-DIR templates.txt [OPS]`.  It loads the
  AArch64 translator (`lib/load-mvm.lisp`) with the hosted CLI's settings and writes one line
  per (opcode, operands): `<op> <operands> : <words>`.  A branch's own target is left
  unresolved, so its offset field is 0.  The slot cache is flushed before each template.
- `templates.txt`: its output from modus branch `a64-shift-counts` (main cc9aba5c + the shift fix; 70,388 templates, 48,279 distinct words).  The shift fix is on main since 84b71a4a.
- `dec-check.py`: `python3 -I dec-check.py templates.txt ../lean/.lake/build/bin/dectest DIR`.
  It decodes every distinct word with `A64.lean`'s decoder (`dectest`) and with
  `aarch64-linux-gnu-objdump`, and compares normal forms.  Result: 0 mismatches.
- `templates2.txt`: slice 2, 15,200 templates, 4,146 distinct words, from modus with the
  `array-len` tag check (`docs/divergence.md` 2; on main since 6091a3af).
- `mkcore.sh MODUS-DIR CORE`: saves an SBCL core with the translator loaded (loading it is most
  of the time).  Then `sbcl --core CORE --script templates.lisp MODUS-DIR OUT OPS`.
- `templates3.txt`: slice 3, 13,200 templates, 3,318 distinct words, from modus main 6091a3af's
  translator with `*a64-card-barrier*` NIL.
- `templates4.txt`: slice 4, the tagged stores with both barriers (`gsetcar gsetcdr gobjset gaset`, TLS
  window on, 12,000 templates) and the card-marking routine (`cardsub`); 2,501 distinct words, same
  translator.  Both calls are unresolved (offset 0); a template's last operand is the word of the
  routine its mark calls.
- `templates5.txt`: slice 5, the allocators, the GC checks and the two mark routines (`bitsub`), TLS window on;
  9,801 templates, 616 distinct words, from modus with the `alloc-cons` tag (on main since 32c4b5f3).
  The mark sites' `B`s are unresolved (offset 0).
- `templates6.txt`: slice 6, frames, calls, pushes, pops and frame slots, 10,771 templates, from modus
  branch `a64-frame-128` (80c5cfd5).  The slot cache is flushed before each.
- `templates7.txt`: slice 7, 79,400 templates, 30,873 distinct words, from modus main a14c5b98, TLS window on; `load` and
  `store` again with width bit 3 set.  The branches to the slow ways are unresolved, and so are `li-const`'s and
  `fn-addr`'s half-words (0).
- `templates8.txt`: slice 7, second part, 44,040 templates (`xarith`: `mul` `div` `mod`; `xmulc`; `xaddi`; `xsetcenv` `xgetcenv`),
  13,759 distinct words, from the same translator.  `mul-checked`'s branch to its slow way is unresolved.
- `templates9.txt`: the small integer opcodes, 24,760 templates (`xcpuref` `xcpuset` `xxchg` `xsapaddr` `xf32ref` `xf32set`), 1,733 distinct
  words, from modus 10d157ca with the two system call fixes (the image's source).
- `templates10.txt`: doubles in the FP vregs (`fpmov` `fpli` `fpitof` `fpar` `fpcmp` `fpunbox` `fpftoi` `fptoi` `fpabs` `fpscale`), 14,428
  templates, 7,522 distinct words, from the same source as `templates9.txt`.
- `templates11.txt`: new boxes (`bbox` `bar` `bitof` `bsap`), 8,588 templates, from the same source.  Each operand triple of `bar` has one of
  its four operations; all 31,388 were compared once.  The branch to the mark's routine is unresolved.
- `templates12.txt`: the root, singles and lanes (`bsqrt` `bfround` `bf32load` `lunboxs` `lloadd` `lstored` `lstores` `lf32store`), 31,000
  templates, 1,477 distinct words, from the same source.
- `templates13.txt`: block operations (`kmove` `kfill`, words and bytes, TLS window on), 4,800 templates, 352 distinct words, from the same
  source.  Not every operand tuple: every pair of registers in the first two places, three ways to fill the others.  The calls have offset 0.
  Run with 16 seeds, 636 of them never get a state to run from, all with one register in two places: their words are compared, no more.
  When running parts in parallel give each its own log; one shared log garbles the counts.
- `templates14.txt`: the words of `save-ctx`, `restore-ctx`, traps 0x400, 0x520 (without the handler's own), 0x540, 0x541, 0x544, `halt`, `cli`, `sti` as the
  image has them (`dump.lisp`'s output, not `templates.lisp`'s): 11 templates, 106 distinct words, for `dec-check.py`; `tmpltest` does not read it.
- `templates15.txt`: the tails behind `add-checked`, `sub-checked`, `mul-checked` and `yield` as the finished image (modus a3a12c59) has them: 269 different ones (the way back is
  one of many), 309 distinct words, for `dec-check.py`; `tmpltest` does not read it.
- `templates16.txt`: the shared-store guard's routine, 41 words, 34 distinct, for `dec-check.py`; `tmpltest` does not read it.
- `templates17.txt`: frame slots in registers, as the JIT has them (`fhmov` `fhenter`), 9,840 templates, 776 distinct words, from modus a3a12c59: every home with every register,
  with the slot cache knowing another copy or not, and the entry with seven frame sizes.  560 have no words (the value is there already).
- `templates18.txt`: a call through a linkage cell (`fcallc`: slots, the call's address, the cell's), 3,360 templates, from modus a3a12c59: the translator's words with the page and
  the offset filled in by the page patcher's own function, read from `mvm-eval.lisp`.  It refuses a cell out of `adrp`'s reach or not 8-aligned; those are not in the file.
- `templates19.txt`: a constant through the vector (`xconstv`: Vd, the root word's address, the index), 1,360 templates, 434 distinct words, from modus a3a12c59.
- `templates20.txt`: what a page has where the image has a `bl` or an address filled in: `fgenabs` (slots, Va, Vb, the address: the tails of the checked arithmetic, their function
  called by its address) and `fsetjmpv` `flongjmpv` `fclearv` (slots: the handler traps, their routines called through the words that hold their addresses), 12,771 templates,
  2,672 distinct words, from modus a3a12c59.  The three checked operations have the same tail, so each `fgenabs` line is there three times.
- `templates21.txt`: shifts by a register (`xshv`: 0 left or 1 right, Vd, Vs, Vc) and the way into a `safepoint` (`xsafepoint`), 16,001 templates, 676 distinct words, from modus a3a12c59.
- `fpin.py`, `fprun.s`: operands of every kind of double, and an AArch64 program that puts them through the CPU's instructions.
  `python3 -I fpin.py SEED COUNT > IN; qemu-aarch64-static fprun < IN > OUT; ../lean/.lake/build/bin/fptest IN OUT` compares them with `Fp.lean`'s rules.
- `dump.lisp`: loaded into a build by `../bin/dump-image MODUS-DIR OUT` (about 3 minutes).  It writes `OUT.1.txt`
  (each instruction with its native words' place, the shared cold calls, the functions, the shared
  routines), `OUT.1.bin` (the words, branches resolved), `OUT.modus` (the CLI) and `OUT.log`.
  Then `../lean/.lake/build/bin/imgcheck OUT.1 --elf OUT.modus [--flow]`; `--elf` takes the
  finished file's words, `--flow` writes `OUT.1.flow`.
- `pages.lisp`: loaded into the running CLI, it writes each page the JIT makes to a file (format at its head):
  `OUT.modus --non-interactive --eval '(defvar cl-user::*pg-file* "PAGES")' --load gen/pages.lisp --load YOUR.lisp ... --eval '(cl-user::pg-end)'`.  `pg-end` writes the thunks
  and the linkage cells as they are then, and closes the file.  Then `imgcheck OUT.1 --elf OUT.modus --pages PAGES [--flips N]`; `--flips` changes every bit of the thunks, then one bit of the pages N times, reads the page's functions again from the
  words as they are then, and says what was not noticed.  The CLI must be the one that `OUT.1` describes.
- `switches.py CLI`: the functions of the CLI that leave their stack by a context switch, and those that lead there by direct calls (plan, 29).
- `thread-gc.sh CLI DIR [LISP]`: runs the CLI with a thread that makes garbage, stops it with gdb at its first three collections of its own heap, and says of each whether it starts as the theorem
  asks (`Rcx.Who`, `Ent`) and which of the collector's pieces it comes by (about 30 seconds; plan, 29).
- `first-gc.sh CLI DIR [LISP]`: the same for the first thread's space while another thread is stopped: two collections, against what `call_stopped` asks.  At a3a12c59 the space is full at the first (section 29
  of `docs/plan.md`).
- `first-snap.sh CLI DIR [LISP]`: runs the CLI as `first-gc.sh` does and writes its registers and memory at the first two such collections to DIR/1 and DIR/2 (about 30 seconds, 0.6 GB each: delete them afterwards).
  Then `../lean/.lake/build/bin/readycheck --all DIR/1` says whether `ReadyS` and `FitS` hold there (half a minute; 2 to 4 minutes with 28 MB in three threads).
- `snap.sh CLI DIR [ARG...]`: runs the CLI under qemu-user, stops it with gdb where it is about to make its first objects, and writes its registers, low memory and the two mark bitmaps to DIR,
  then where the bindings are at its first four collections (about 10 seconds, 30 MB).  Then `../lean/.lake/build/bin/readycheck DIR [--stack N] [--flips]` says whether the heap is ready there; `--flips` (1 minute) changes each word it goes by and says which
  changes it did not notice.  At a3a12c59 those are 7 of 69: the stack's end or a bitmap a few bytes further on, and the bindings elsewhere, and with each the heap is still ready, of a program that has them there.
- `stw-model.py [THREADS COLLECTIONS]`: every interleaving of the handshake that stops the other threads, in a model written from the source by hand, for a3a12c59, for main at 788fc779, and for that with one repair; prints a run that goes wrong where
  there is one (a second for 2 threads and 3 collections; a minute for `3 2`; plan, 30).  `Proofs/Stw.lean` has the same in Lean, with a proof for any number; new threads are only there.
