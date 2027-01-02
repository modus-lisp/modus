# gen/

The template files (`templates*.txt`, 30 MB) are not in the repo: `templates.lisp` makes them, and
`templates.sha256` has the sums of the ones the proofs were checked against (`cd gen && sha256sum -c templates.sha256`).
What each holds, and the modus commit it is made from:

- `templates.lisp` — `sbcl --script templates.lisp MODUS-DIR OUT` (needs `MODUS_VESSEL=~/vessel`):
  every slice opcode × register pattern (operands 0-19) × immediate class through
  `translate-single-instruction`; one line `name operands : hex`.  ~15 min.  An optional
  third argument is a comma list of opcodes to generate (`mul,div,mod`).
- `templates.txt` — its output (130,967: 94,168 slice 1 + 14,400 slice 2 + 12,400 slice 3 +
  9,999 slice 4) for modus main 5d3306ff.  Never edit.  The collector's bitmaps and
  card barrier are off in it.
- `GC=1 sbcl --script templates.lisp MODUS-DIR OUT` — the same with the hosted CLI's settings
  (collector, bitmaps, card barrier, shared-store guard).  The templates these change are named
  `gc-<op>` and checked against `emitG`; the others must be the same as in `templates.txt`.
- `templates-u8.txt` — `u8ref,u8set` (16,000) for modus main 5d3306ff (slice 7).
- `templates-shv.txt` — `shlv,sarv` (16,000; the shifts by a register) for modus main 5d3306ff.
- `templates-fp.txt` — the ten `f-fp...` names (13,488: doubles in FP registers) for modus main
  5d3306ff; `tmpltest FILE 0` for the bytes, `tools/fptmpl.c` to run them on the CPU.
- `templates-box.txt` — the boxed floats and the small ones (7,904; slice 7p) for modus main 5d3306ff:
  `f-box,f-itof,f-fadd,f-fsub,f-fmul,f-fdiv,f-ftoi,f-fptoi,f-fpscale,f-fpabs`, then with `GC=1`
  `f-gbox,f-gitof,f-gfadd,f-gfsub,f-gfmul,f-gfdiv`.  The same two checks.
- `templates-mem.txt` — `f-xchg,f-cpuref,f-cpuset,f-fence` (8,642; slice 7q) for modus main
  5d3306ff.  The same two checks.
- `templates-blk.txt` — `f-move,f-fill,f-kern`, then with `GC=1` `f-gmove,f-gfill,f-cardrange`
  (10,245; slice 7r) for modus main 5d3306ff.  The same two checks.
- `templates-lane.txt` — `f-f32ref,f-f32set,f-f32load,f-f32store,f-fround32,f-fsqrt,f-fpunbox,f-fplanest,f-fpdlaneld,f-fpdlanest`,
  then with `GC=1` `f-gf32load,f-gfround32,f-gfsqrt` (8,090; slice 7s) for modus main 5d3306ff.  The same two checks.
- `templates-trap.txt` — `sapnew,f-sapaddr`, then with `GC=1`
  `sapnew,f-frameaddr,f-jitcall,f-hz,f-page,f-gcenter,f-gcleave,f-clock` (1,219; slice 7t) for modus main
  5d3306ff.  The same two checks; `tools/fptmpl.c` runs the traps on the paths the spec has.
- `templates-ctx.txt` — with `GC=1` `f-savectx,f-restorectx` (40; slice 7u) for modus main 5d3306ff.  The same two
  checks; `tools/fptmpl.c` runs a `save-ctx` both ways, and a `restore-ctx` to a place of its own.
- `templates-ask.txt` — `f-cpuid`, then with `GC=1` `f-clone,f-signals,f-hlt,f-cli,f-sti,f-badtrap,f-collect`
  (1,247; slice 7x) for modus main 5d3306ff.  `tmpltest FILE 0`; `tools/fptmpl.c` runs the `cpuid`s,
  `tools/systraps.c FILE` the others but the collector's call.
- `templates-hdr.txt` — `f-hdr k len d s` (1,600; `Opt.lean`): the header reads with what is known of the word
  (`k` 1: tag 9, 2: an object; `len` 0 `obj-subtag`, 1 `array-len`) for modus main 5d3306ff.  The same two checks.
- `templates-crypt.txt` — `f-crypt` (1,240; slice 7y) for modus main 5d3306ff.  The same two checks.
- `templates-guard.txt` — with `GC=1` `f-guardrt` (1): the shared-store guard's routine, for modus main 5d3306ff.
  `tmpltest FILE 0`; `tools/guard.c` runs it on the CPU against what the spec says it lets through.
- `templates-gc.txt` — its 20,701 `gc-` lines for modus main 5d3306ff (at d89ca2bb the other 110,267 were
  identical to `templates.txt`'s).
- The `f-` lines (11,279, the same in both settings) are the frame and call templates, compared with
  `emitF`, `prologueT`, `retT`, `callIndT`; regenerate with the third argument
  `f-push,f-pop,f-slotref,f-slotset,f-slotaref,f-enter,f-prologue,f-ret,f-callind,f-call,f-tailcall`.
  Not in `templates.txt` or `templates-gc.txt`.
- `dump.lisp` + `../bin/dump-image MODUS-DIR OUT` — every instruction of a CLI build and its native
  code (200 MB).  Check: `cd ../lean && lake build imgcheck && .lake/build/bin/imgcheck OUT.1`
  (a minute; exit 0 when every instruction is the proved template in its place; the registers and
  slots read without a known value go to `OUT.1.flow`).
- `../bin/dump-builder MODUS-DIR OUT` — the same for the attested builder's kernel (bare metal; 250 MB).  Check:
  `imgcheck OUT.1 bare 1048992`; the number is where the kernel's native code begins.  It changes a file of MODUS-DIR while it
  runs and puts it back.
- `census.txt` — slice opcodes the x64 CLI build translates, and the aliasing pattern's sites (c1aa98b7).
- `census.lisp` + `../bin/census MODUS-DIR OUT` — redo the census on a modus tree: builds the x64
  CLI with a hook on `translate-instruction` and writes opcode counts and every site of the bug
  patterns to OUT (`gen/check/census-c12f3e12.txt` for main c12f3e12; gitignored).

- `regen.sh MODUS-DIR [OUT-DIR]` — makes all of the files above again, 16 runs at once (3 minutes on 128 cores), and compares the sums.
  A file that differs is where the translator changed.

Check: `cd ../lean && lake build && .lake/build/bin/tmpltest ../gen/templates.txt 20 [SHARD NSHARDS]`
(16 shards in parallel: a few minutes; `tools/forms.py templates.txt` lists the x86 forms via objdump).

- `interp.lisp` — runs inside a modus CLI (`modus --script`; a header sets `*out*`, `*n*`,
  `*seed*`): generated programs through `mvm-interpret`.  `interp-vectors.txt` is seeds 1-4,
  1000 each, at fbc7a4ca (each `modus --script`).  Check: `.lake/build/bin/inttest ../gen/interp-vectors.txt`.
- `../bin/build-check MODUS-DIR` — the build check: regenerate into `gen/check/`, compare bytes.
