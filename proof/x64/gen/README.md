# gen/

- `templates.lisp` — `sbcl --script templates.lisp MODUS-DIR OUT` (needs `MODUS_VESSEL=~/vessel`):
  every slice opcode × register pattern (operands 0-19) × immediate class through
  `translate-single-instruction`; one line `name operands : hex`.  ~15 min.
- `templates.txt` — its output for modus c1aa98b7.  Generated; never edit.
- `census.txt` — slice opcodes the x64 CLI build translates, and the aliasing pattern's sites.

Check: `cd ../lean && lake build && .lake/build/bin/tmpltest ../gen/templates.txt 20 [SHARD NSHARDS]`
(16 shards in parallel: a few minutes; `tools/forms.py templates.txt` lists the x86 forms via objdump).

- `interp.lisp` — runs inside a modus CLI (`modus --script`; a header sets `*out*`, `*n*`,
  `*seed*`): generated programs through `mvm-interpret`.  `interp-vectors.txt` is seeds 1-4,
  1000 each, at c1aa98b7.  Check: `.lake/build/bin/inttest ../gen/interp-vectors.txt`.
- `../bin/build-check MODUS-DIR` — the build check: regenerate into `gen/check/`, compare bytes.
