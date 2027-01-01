# arm32: 32-bit ARM, hosted and bare

Modus runs on 32-bit ARM in two forms, both from the same translator
(`mvm/translate-arm32.lisp`):

- **Hosted**: a Linux/ARM EABI ELF (ARMv7), run under `qemu-arm-static` or on any 32-bit
  ARM Linux: a Raspberry Pi in 32-bit mode, a jailbroken Kindle.
- **Bare**: the CL image as a raw kernel with its own boot stub, MMU setup, UART console
  and clock, for a table of boards (QEMU virt, versatilepb, Psion, Nokia 105, iPhone 3G,
  Kindles).

```bash
# hosted
sbcl --dynamic-space-size 12288 --script mvm/build-arm32-cli.lisp     # -> /tmp/modus-arm32-cli
qemu-arm-static /tmp/modus-arm32-cli

# bare, QEMU virt (Cortex-A15)
./scripts/run.sh arm32-cl-repl                # builds mvm/build-arm32-cl-repl.lisp if stale
MODUS_ARM32_BOARD=versatilepb sbcl --dynamic-space-size 12288 --script mvm/build-arm32-cl-repl.lisp
```

The hosted build carries the native tier (below); `MODUS_ARM32_JIT=0` leaves it out. A bare
build carries it with `MODUS_ARM32_JIT=1`. Without it, code defined at run time is interpreted.

## Memory layout

Hosted and bare share one layout, so the translated code and the collector are the same:

| VA | What |
|----|------|
| `#x00010000` | the image (hosted: the ELF's load address; bare: PA R+`#x10000`) |
| `#x02400000` | the native tier's code area, 16 MB (`+ARM32-NATIVE-AREA-ADDR+`), in an image with the tier |
| `#x03800000` | bare network builds: the net block, 4 MB, kept out of the page pool |
| `#x10000000` | the low block, then the two semispaces (up to 248 MB) |
| `#x1FC00000` | the collector's kind map, a byte per 16-byte granule |
| `#x30000000` | bare: the board's device section (UART, timer) |
| `#xDEAD0000` | NIL's page: `(car nil)` is a plain load |

The bare stub maps RAM from R (the board's `:ram-pa`) so that these VAs hold. When R falls
inside the layout itself (the sabrelite's RAM is at `#x10000000`), the switch to the MMU
runs in a trampoline at PA `#x2F000000`. RAM above 1 GB is not used: the stub's arithmetic
is signed. `:low-maps` adds a board's 1 MB device or frame-buffer sections below
`#x20000000`.

## The fixnum wall

Fixnums are 31 bits, and `MEM-REF` addresses are fixnums, so nothing Lisp addresses may sit
at or above `#x20000000`. Device windows are therefore mapped low (`:low-maps`), not at
their physical addresses. Hosted code calling Linux works around the same wall:

- an ioctl number above it is passed halved to `SYSCALL3-RAW`;
- `mmap` asks for fixed low addresses.

## Device registers

On 32-bit targets `(setf (mem-ref a :u32) v)` compiles to two 16-bit stores
(`%mem-width-promotes-p`). Memory doesn't mind, but a device register does: a GIC, a
timer or a display controller sees two half-writes. Device code uses
`%MMIO-READ32`/`%MMIO-WRITE32` (bare arm32), which do one 32-bit access through the
MMIO-DO-READ32/WRITE32 traps.

## The translator

`translate-arm32.lisp` emits A32 code from MVM bytecode for two cores:

- `INSTALL-ARMV7-TRANSLATOR` (`:v7 t`): MOVW/MOVT.
- `INSTALL-ARM32-TRANSLATOR` (`:v7 nil`): ARMv5TE, also run on ARMv4T (the Psion's
  ARM710T).

Each board sets these switches:

| Switch | Values |
|--------|--------|
| `:idiv` | `nil` on cores without SDIV (the Cortex-A9): `*ARM32-HW-DIVIDE*` falls back to the software divide. `MODUS_ARM32_IDIV=0/1` overrides it. |
| `:vfp` | hard float (the iPhone 3G); otherwise soft float |
| `:uart` | `:pl011` (default), `:imx`, `:samsung`, `:pxa` (a 16550 with a register a word; the stub turns it on): where the TX register sits and how to wait on it |
| `:clock` | `:generic` (the ARMv7 generic timer), `(:sp804 PA HZ)`, `(:up-counter PA HZ)`, `(:gpt PA HZ)` (an i.MX GPT the stub starts), `(:s5l-ticks PA SHIFT HZ HIGH-OFF LOW-OFF)` (Samsung/Apple 64-bit tick counter), `(:oscr PA SHIFT HZ RTC-PA)` (the PXA's 32-bit OS timer, which wraps every 19.4 minutes: each read works out its wraps from the 1 Hz RTC, so an idle machine loses no time) |
| `:jit-area` | `(VA BYTES)`: the native tier's code area, when the default 16 MB at `#x02400000` does not fit the board's RAM |

## The native tier (`MODUS_ARM32_JIT`)

`mvm/jit-arm32-native.lisp` uses the PowerPC tier's design. It bakes `translate-arm32.lisp`
into the image, and a function defined at run time is translated by the image's own copy
into the code area:

- a `DEFUN` at its first call;
- `(compile 'f)` at once;
- a top-level form that builds closures, as it runs.

What it can't translate stays interpreted, with the reason in `*NARM-REFUSED*`. Unboxed
float operations are one such case today: a float-heavy function is refused, and runs,
correctly, in the interpreter.

How the image finds things:

- **Image routines:** found through the export table the build writes in front of
  `%NARM-EXPORT-TABLE`.
- **Constants:** reached through a vector rooted at `#x10000FBC`.
- **Other names:** any name not in this module or the image is late-bound through a cell
  that every `DEFUN` of the name refreshes.

The code area differs by form:

- **Bare:** the stub keeps the code area out of its page pool, and trap `#x0533` cleans
  the D-cache and invalidates the I-cache.
- **Hosted:** the entry stub (`boot-linux-arm32.lisp`) maps the area read/write/execute at
  the same fixed address, and `#x0533` is Linux's `cacheflush` syscall.

| `(fib 20)` (or 22) | Interpreted | Native |
|---|---|---|
| versatilepb, `(fib 22)` | 5.9 s | 5.9 ms |
| QEMU sabrelite (Kindle KT3 board) | 2.4 s | 4 ms, including the first call's translation |
| hosted, qemu-arm-static | 966 ms | 1 ms |

Forms typed at the REPL that build no closures are still interpreted: a typed 10,000-step
`dotimes` takes the same time either way. Put the loop in a `DEFUN`.

## Boards and where they're used

`*ARM32-CL-BOARDS*` in `boot/boot-arm32-cl.lisp`, chosen by `MODUS_ARM32_BOARD`:

| Board | Core | Notes |
|-------|------|-------|
| `virt` (default) | Cortex-A15, v7 | PL011, generic timer, RAM at `#x40000000`; `MODUS_NET_BUILD=1 MODUS_SSH_BUILD=1` adds the E1000 and the SSH server (vessel `kernel/net/arch-arm32-cl.lisp`) |
| `versatilepb` | ARM926EJ-S, v5 | soft float, SP804 timer, RAM at 0 |
| `psion5mxp` | ARM710T, v4T | under MAME; vessel `kernel/psion/` |
| `nokia105` | SC6531E (ARM926) | vessel `kernel/nokia/`, `tools/nokia/` |
| `iphone3g` | S5L8900 (ARM1176), VFP | under qemu-ios; vessel `kernel/iphone/`, `tools/iphone/` |
| `iphone4` | Apple A4 (Cortex-A8), v7, VFP | no SDIV; under qemu-ios's iPhone4 machine; vessel `kernel/iphone4/` |
| `kindle` | i.MX6SLL (Cortex-A9) | Kindle Paperwhite 4; no SDIV; GPT clock, GIC, EPDC |
| `kindle-kt3` | i.MX6SL (Cortex-A9) | Kindle 8th gen, 600 × 800 |
| `kindle-sabrelite` | i.MX6Q (Cortex-A9) | QEMU sabrelite, the Kindles' simulator: booted as Linux is (`-kernel`, `-dtb`) |
| `palmte2` | PXA255 (XScale), v5, soft float | Palm Tungsten E2: 320 × 320 RGB565 LCD, FFUART, OS timer + RTC; 16 MB, started from Palm OS by `boot-arm32-palm-prc.lisp` on tested models only; its own QEMU machine is a patch in vessel. Building, testing, other models: vessel `tools/palm/README.md`; vessel `kernel/palm/` |

The hosted Kindle desk is in vessel `host/kindle/`; the bare one is in vessel
`kernel/kindle/` and `tools/kindle/`. Both builds turn the native tier on by default.

## Key files

| File | What |
|------|------|
| `mvm/translate-arm32.lisp` | MVM → A32, traps, the native tier's export table and coinit |
| `mvm/jit-arm32-native.lisp` | the native tier |
| `boot/boot-linux-arm32.lisp` | hosted ELF entry: mmaps, argv staging |
| `boot/boot-arm32-cl.lisp` | bare stub and the board table |
| `mvm/build-arm32-cli.lisp` | hosted CLI build |
| `mvm/build-arm32-cl-repl.lisp` | bare CL image build (via `build-cl-repl-common.lisp`) |
| `scripts/arm32-core.py` | saved cores for bare images, including the code area |
| `docs/arm32-fixpoint-plan.md` | historical: arm32 as the fixpoint's 4th architecture |
