# gen/

- `templates.lisp` — `sbcl --script templates.lisp MODUS-DIR OUT` (needs `MODUS_VESSEL=~/vessel`):
  every slice opcode × register pattern (operands 0-19) × immediate class through
  `translate-single-instruction`; one line `name operands : hex`.  ~15 min.  An optional
  third argument is a comma list of opcodes to generate (`mul,div,mod`).
- `templates.txt` — its output (120,968: 94,168 slice 1 + 14,400 slice 2 + 12,400 slice 3) for
  modus e0e4a784 (main bd838172 plus the store fix, branch `x64-store-vr`).  Generated; never edit.
  Slice 4's 9,999 (allocation, GC checks) are enumerated by `templates.lisp` but not in this
  file yet: it is regenerated whole once the `:cons` fix is on modus main.
- `census.txt` — slice opcodes the x64 CLI build translates, and the aliasing pattern's sites (c1aa98b7).
- `census.lisp` + `../bin/census MODUS-DIR OUT` — redo the census on a modus tree: builds the x64
  CLI with a hook on `translate-instruction` and writes opcode counts and every site of the bug
  patterns to OUT (`gen/check/census-c12f3e12.txt` for main c12f3e12; gitignored).

Check: `cd ../lean && lake build && .lake/build/bin/tmpltest ../gen/templates.txt 20 [SHARD NSHARDS]`
(16 shards in parallel: a few minutes; `tools/forms.py templates.txt` lists the x86 forms via objdump).

- `interp.lisp` — runs inside a modus CLI (`modus --script`; a header sets `*out*`, `*n*`,
  `*seed*`): generated programs through `mvm-interpret`.  `interp-vectors.txt` is seeds 1-4,
  1000 each, at c1aa98b7.  Check: `.lake/build/bin/inttest ../gen/interp-vectors.txt`.
- `../bin/build-check MODUS-DIR` — the build check: regenerate into `gen/check/`, compare bytes.
