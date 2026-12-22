# Working in the modus-lisp workspace

This file is for anyone, person or agent, writing code in a `kiln sync` workspace:
one directory holding a checkout of every repo in the org. It lives in modus, at
`modus/org/AGENTS.md`, with the rest of the org-wide notes in `modus/org/`, and
`kiln sync` links it in as `AGENTS.md` and `CLAUDE.md` at the workspace root. Each
repo's own `CLAUDE.md` / `AGENTS.md` covers that repo; this one covers what is shared
between them.

**The rule this file exists for: before you write an algorithm, find out whether the
org already has it.** An inventory in November 2026 found about 30 hex codecs,
22 base64 codecs, 20 UTF-8 codecs, 6 CRC-32s, 5 SHA-256s, 5 SHA-512s, 5 HKDFs,
5 bech32s, 4 SHA-1s, 4 AESs, 7 HTTP clients and 6 JSON readers. Most were written
on the spot, the slowest are up to 100x slower than the fastest, and they keep
being written because each one looked too small to look for.

## 1. Search, then delegate

**`modus/org/CATALOG.md`** lists every repo: what its systems say they are, what they
depend on, and every symbol each package exports. It opens with an index of names
exported by more than one repo. Grep it first, then grep the source:

```sh
# from the workspace root
grep -n "base64" modus/org/CATALOG.md
grep -rn "(defun sha256\b" --include=*.lisp */src
```

The catalog is generated, so don't edit it by hand. After adding or renaming exports, run
`$LISP --script modus/org/catalog/build.lisp` (about 2 s; nothing is loaded) and commit
the result to modus.

- **If the canonical home below has it, depend on that system and call it.** Don't
  copy its code into your repo. A copy misses every later fix, and that is how there
  came to be six CRC-32s.
- **If the canonical home lacks what you need, add it there**, with a test, and
  depend on it. A small dependency is fine; the systems below are leaf libraries.
- **If you really must keep a local copy** (a bare-metal image that can't load
  the dependency, say), say so in a comment naming the canonical version. Keep the
  same name and the same results, and add a test that checks the copy against the
  canonical version.

## 2. Canonical homes

| what | system | entry points |
|---|---|---|
| SHA-1, SHA-256, SHA-384, SHA-512, SHA3-256, SHAKE256, Keccak-256, RIPEMD-160, MD5 | `natrium` | `sha256`, `sha256-into`, `with-sha256` / `sha256-update` / `sha256-final-into` (secrets, fixed memory); `make-sha256-state` / `sha256-copy-state` (public data, midstates); `sha1`, `sha1-init` / `-update` / `-final` / `-copy-state`; `make-sha3-256-state`, `sha3-update`, `sha3-final`, `sha3-copy-state`, `shake256`; `keccak256` (the pre-FIPS padding: Ethereum, OpenTimestamps); `md5` (legacy protocols only) |
| HMAC, HKDF, PBKDF2 | `natrium` | `hmac-sha256`, `hmac-sha1`, `hmac-into` (kinds `:sha1` `:sha256` `:sha384` `:sha512`), `hkdf`, `hkdf-expand-into`, `pbkdf2-into` |
| AES, ChaCha20-Poly1305, X25519, Ed25519, random bytes | `natrium` | `make-aes-key` (key in fixed memory: `gossamer:fixed-copy`), `aes-cbc-*`, `aes-ctr-xor-into`, `make-aes-ctr-stream` / `make-aes-cfb-stream` + `aes-stream-xor` (position carries across calls); `x25519`, `ed25519-verify`; `random-bytes` -- never `(random 256)` for anything secret |
| secp256k1, BIP340 Schnorr | `secp256k1-fast` | |
| OpenTimestamps proofs (.ots): read, write, stamp, upgrade, verify against block headers | `cl-consensus/ots` | `parse-ots`, `serialize-ots`, `stamp`, `upgrade`, `verify`, `info`; the command `bin/ots` |
| Remote attestation: AMD SEV-SNP reports (the ARK -> ASK -> VCEK chain, policy, TCB), SEV-SNP launch measurements, Tinfoil bundles, AWS Nitro documents | `cl-sev-snp` | `parse-snp-report`, `verify-snp-report`, `snp-launch-measurement`, `verify-tinfoil-bundle`, `verify-nitro-doc` |
| SEV-SNP guest firmware: measured direct boot of a Linux kernel, with a Lean 4 proof about the ROM's bytes (not a Lisp system) | `snpfw` (github.com/modus-lisp/snpfw) | `rom/build.sh` writes the ROM; `rom/verify.lisp` checks a guest's report with `cl-sev-snp` |
| CRC-32, CRC-32C, Adler-32, CRC-16 | `cram` | `crc32`, `crc32-update` (streaming register), `crc32c`, `adler32`; `crc16`, `crc16-update` (XMODEM by default, `:init` / `:poly` for the other variants) |
| LZMA, Apple ADC | `cram` | `lzma-compress`, `lzma-decompress`; `adc-decompress` (NDIF image chunks) |
| DEFLATE / zlib / gzip, compress and decompress | `cram` | `zlib-compress`, `zlib-decompress`, `zlib-inflate-stream` (READ/SINK, never holds the stream), `make-zstream` |
| tar | `cram` | `tar-extract`, `tar-do-entries` |
| HTTP(S) client | `seal` (`seal/http`) | `request`, `open-body-reader` (pull), `request-into` (push to a sink) |
| TLS | `seal` | |
| HTTP server (HTTP/1.1, routes, static files, server-sent events) | `cl-transport` (`cl-transport/http-server`) | `start-server`, `add-route`, `add-static`, `stop-server`; `request-*`, `respond`, `respond-file`, `start-event-stream` / `send-event` |
| TCP sockets | `cl-transport` (`cl-transport/sockets`) | `tcp-connect`, `tcp-listen`, `tcp-accept`, `tcp-socket-stream`, `tcp-shutdown` (wakes another thread's blocked read), `wait-readable` |
| JSON | `json-simple` | |
| threads, actors, message channels between threads (copying, plain data; one design on SBCL and modus) | `bobbin` | `spawn` / `spawn-link` / `spawn-monitor`, `send`, `receive` (`:timeout`), `receive-if`, `self`, `link`, `monitor` (`(:exit actor reason)`); `make-channel`, `channel-send`, `channel-receive`, `channel-try-receive`, `channel-drain` (was cl-transport/chan). modus's actor runtime where it exists, else a thread per actor; never a shared queue of your own |
| regular expressions (Perl / cl-ppcre syntax, and JS RegExp) | `comb` | cl-ppcre's API: `scan`, `scan-to-strings`, `register-groups-bind`, `all-matches(-as-strings)`, `split`, `regex-replace(-all)`, `create-scanner`, `do-matches`; `regex-compile` / `regex-exec` for JS RegExp (shuttle) |
| git (clone, fetch, packs, objects) | `cairn` | `fetch-pack-into`, `stream-object` |
| FAT32 | `fs-fat` | `fat32-open-output` / `-write-output` / `-close-output`, `fat32-read-into` |
| Apple disk and file formats: the partition map, HFS, resource forks, MacBinary, AppleDouble, DiskCopy 4.2 and NDIF images, PackBits, Mac Roman (BinHex still to come) | `fs-apple` | `apm-read`, `apm-write-ddm`, `apm-write-map`, `apm-boot-checksum`; `hfs-read`, `hfs-write` (volumes as `hfs-folder` / `hfs-file` trees; `hfs-ref`, `hfs-set`, `hfs-paths`); `resource-fork-read` / `-write`; `macbinary-read` / `-write`; `appledouble-read` / `-write`; `diskcopy42-read`, `ndif-read`; `packbits`, `unpackbits`; `mac-roman-encode` / `-decode` |
| ext2, ext3, ext4: read (journal replayed in memory), write through the journal (each operation one transaction, crash-safe), format, shrink, mount on modus | `fs-ext4` | `ext4-open`, `ext4-read-file`, `ext4-write-file`, `ext4-write-range`, `ext4-mkdir`, `ext4-delete`, `ext4-rename`, `ext4-format`, `ext4-replay-journal`, `ext4-shrink`; `ext4-filesystem` (a function for `cab-mount`); `tools/disk.lisp` |
| 3D: vectors, quaternions, matrices, rays and bounds; scenes of game objects and components; rigid-body physics, raycasts; a software rasterizer; glTF 2.0 and OBJ import | `stage` | `vec3`, `quat-*`, `mat4-*`, `make-scene`, `make-game-object`, `add-component`, `defcomponent`, `rigidbody`, `raycast`, `make-raster-backend`, `render-scene`, `load-gltf`, `load-obj`; on a screen through kiln's GPU with `stage/kiln` |
| hex, base64, UTF-8 | **moving to `natrium`** | until that lands, check `natrium/src/util.lisp` and say which copy you used |

**Not ironclad, not chipz.** No repo in the org depends on either since November 2026:
ironclad's speed on SBCL is x86-64 assembly, and both are dependencies from outside the
org for things natrium and cram do. If you need a primitive they lack, add it to them,
with published test vectors.

**Nor cl-ppcre, usocket, hunchentoot or McCLIM** (since 2026-11-25): comb, cl-transport's
sockets and cl-transport/http-server do the first three, and glass's own window manager
replaced the McCLIM desktop.  The outside libraries still appear only as test oracles
(cl-ppcre in comb/test, chipz in cram/test) and inside third-party libraries a repo uses
(skep's websocket-driver-client loads usocket).

When you are about to write something that isn't in this table, check `*/src` across
the workspace for it first. If it turns out to exist in two places, add a row here.

## 3. Measure on both Lisps, with a reference check

Everything here runs on SBCL and on Modus, which has its own compiler and runtime, and
**the fastest shape is not the same on both**. Measured November 2026, MB/s:

| algorithm | implementation | SBCL | Modus |
|---|---|---|---|
| CRC-32 | slicing-by-8, beacon's copy | 1272 | 33 |
| CRC-32 | one typed table lookup per byte (cram before) | 338 | 244 |
| CRC-32 | **slicing-by-8 (cram now)** | 1311 | 384 |
| CRC-32 | bit at a time (scribe) | 7 | 0.9 |
| Adler-32 | modulo per byte (old cram) | 29 | 29 |
| Adler-32 | **deferred modulo, NMAX 5552 (cram)** | 1498 | 447 |
| inflate | bit-at-a-time Huffman (old cram) | 8.5 | 4.1 |
| inflate | **10-bit lookup table (cram)** | 12.0 | 5.2 |
| SHA-1 | natrium, before | 20 | 6.8 |
| SHA-1 | seal | 100 | 9.7 |
| SHA-1 | beacon | 67 | 26 |
| SHA-1 | **natrium, now** (seal's, unrolled, ROL on SBCL) | 181 | 11 |
| SHA-256 | natrium, before | 35 | 9.4 |
| SHA-256 | beacon (`ldb (byte 32 0)` modular arithmetic) | 75 | 5.1 |
| SHA-256 | folio | 11 | 10.8 |
| SHA-256 | cl-sev-snp | 23 | 11.7 |
| SHA-256 | **natrium, now** (beacon's compression function, ROL on SBCL) | 90 | 18.6 |
| SHA-512 | **natrium** | 133 | 11.6 |
| SHA-512 | folio | 2.8 | 0.04 |
| SHA-512 | cl-sev-snp | 5.4 | 0.04 |

ironclad, outside the org, is faster on SBCL: SHA-1 364, SHA-256 120, SHA-512 121.
That speed comes from x86-64 assembly in SBCL VOPs, which is exactly the opaque layer
this org avoids. Among Lisp implementations the bold rows are the fastest we have.

Every row above was checked against the others for the same output. **The rule when
the two Lisps disagree: take the SBCL winner.** Modus is being made comparably fast,
and its slow spots are bugs to fix in Modus, not reasons to ship a slower algorithm.
natrium now carries the SBCL winner for each hash, so call natrium.

The scripts that produced these are in `modus/org/bench/`. Run them from the
workspace root, for example `SYSTEMS="natrium seal" LISP=sbcl $LISP --script modus/org/bench/hash.lisp`,
and again with `LISP=modus`.

So:

- **Benchmark a candidate on SBCL and on Modus**, and record both numbers in the
  commit message. Choose by SBCL. When the Modus number is much worse, note it:
  that is a Modus performance bug, and a measured case to fix it with.
- **Check results against an independent implementation**: SBCL's own, or another
  library (chipz for inflate, GNU tar for tar, a known test vector). Otherwise a fast
  implementation can be wrong without anyone noticing.
- Warm up before timing on Modus. A function goes native after 64 calls or 10 ms
  of interpretation, and a single long call finishes interpreted.

## 4. What makes code slow (or wrong) on Modus

- **Declare octet vectors.** `(make-array n :element-type '(unsigned-byte 8))`. A
  generic vector costs 8 bytes per element and every access is generic.
- **No `(concatenate 'vector ...)` or `subseq` to accumulate a buffer.** Both make a
  generic vector and copy everything each time. Keep one octet buffer, with a fill
  index, and `replace` into it.
- **Type-dispatch on simple octet vectors with `typep`** (as cram's `adler-step` does),
  and keep a generic arm for everything else. `(simple-array (unsigned-byte 8) (*))`
  does not match an adjustable or fill-pointered vector. Before Modus commit 1b31f6ca
  it wrongly did, and a `(safety 0)` fast arm then read the array header as data.
  At `(safety 0)` a wrong declaration is memory corruption, not an error.
- **No per-byte generic-function dispatch.** A `defmethod` called once per byte
  costs far more on Modus than on SBCL. Dispatch once per buffer.
- **Prefer streaming.** A board has ~88 MB of semispace with ~35 MB live, and a
  copying collector needs the live set to fit in one semispace. Read with a pull
  function returning `(values buf end)` or write through a sink. Don't build the
  whole thing in memory. When writing a file in pieces, write `NAME.partial` and
  rename it over `NAME` when complete.

## 5. Before you call something slow

Compare it with a sibling first: the same algorithm in another repo, or the same code
on the other Lisp. A primitive that is slow everywhere is a fact about the primitive.
A primitive that is slow in one place is usually a fact about how it was called there.

## 6. Every repo: commands, tests, CI

The org's code is meant to run on a Lisp machine, with no shell and no Python. So the
things people and CI run are Lisp files, and every repo looks the same from outside.
cl-nostr is the worked example: `bin/cl-nostr`, `bin/test`, `src/cli.lisp`,
`inspect/cli-test.lisp`, `.github/workflows/gates.yml`.

**Each repo has:**

- `README.md`: what it is, a quick start, `bin/test`, and its commands.
- `LICENSE`: MIT. A port of copyleft code gets rewritten from the published algorithm instead.
- `bin/test`: every offline test, in about a minute or less; exits 0 only if all pass.
- `.github/workflows/gates.yml`: runs `bin/test` and each command's `--help`.

**Commands are `bin/NAME`, written in Lisp,** with no `.lisp` or `.sh` suffix. The
first line runs the file on `$LISP`, and to Lisp it is a string and a comment, so the
same file is also plain Lisp that a running image can `LOAD`:

```lisp
":" ; exec "${LISP:-sbcl}" --script "$0" "$@"
```

Never `#!`: neither SBCL's nor Modus's `LOAD` accepts it. Never a bare `sbcl`
anywhere, in scripts, CI or docs. Use `$LISP`, which defaults to `sbcl`.

Then `(require :asdf)`, load `~/quicklisp/setup.lisp` if it exists (`--script` skips
init files), and point ASDF at the repo's parent directory, which holds the workspace,
or CI's checkouts:

```lisp
(asdf:initialize-source-registry
 `(:source-registry (:tree ,(uiop:pathname-parent-directory-pathname repo))
                    (:exclude "vendor" "deps" ".claude" ".git") :inherit-configuration))
```

**The command's body lives in the system, not in `bin/`:** a `main` function that
takes the argument list and *returns* an exit code. It never quits. `bin/NAME` ends
with `(uiop:quit (main (uiop:command-line-arguments)))`. So tests, and a Lisp machine,
call `(main '("--help"))` in the image without starting a process.

**Usage text and exit codes are the same everywhere:**

- `-h` / `--help` prints usage on stdout and exits 0. Usage starts with
  `usage: NAME ...`, says what the command does in a sentence or two, then lists
  options and the environment variables it reads, `LISP` among them.
- A bad argument prints a one-line error and the usage on stderr, and exits 2.
- A failure at run time prints a message, not a backtrace, and exits 1.

**Tests:** `bin/test` runs `(asdf:test-system "REPO")`. A failure must *signal an
error*, because `test-op` ignores what `perform` returns. A `run` that returns NIL on
failure passes the suite. Include a test that calls each command's `main` with
`--help` and with a bad argument. Anything that needs the network, a display or
hardware stays out of `bin/test`. Leave it as a program somebody runs by hand, and say
so in the README.

**CI:** keep `gates.yml`'s shape (sibling checkouts, SBCL, Quicklisp with retries),
with `env: LISP: sbcl` and `timeout-minutes: 15` on the job. Its steps are `bin/test`,
then `bin/NAME --help` for each command. A suite that needs more than a few minutes
on a runner is too slow for the gate: split off the slow part and run it by hand.

**GitHub runs Linux only** (`ubuntu-latest`; a Linux arm64 leg is fine).  macOS minutes cost
ten times Linux's and Windows' twice, and the org's free minutes run out; a check that needs a
Mac runs here instead -- kiln's fresh-Mac check is `kiln/bin/ci --full`.

**The same files run on other Lisps.**  kiln's `bin/test` passes with `LISP` set to SBCL,
Modus (the hosted macOS CLI), CCL and ABCL.  CCL and ABCL have no `--script`, so pointing
`LISP` at them takes a small launcher that does what SBCL's `--script` does.  Code that
needs SBCL's own packages (`sb-ext`, `sb-thread`, `sb-posix`) is not portable; reach for
UIOP first, and for parallel work start processes rather than threads.
