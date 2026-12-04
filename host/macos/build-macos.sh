#!/bin/sh
# build-macos.sh IMAGE.elf OUT [cli] — wrap a Darwin-layout modus image in a native,
# signed macOS executable (docs/macos-hosting.md, M0): the modus REPL on the terminal.  No AppKit.
#
# The window (an .app bundle) is mvm/build-mac-app.lisp's, made with no Apple tool: host/apple/shim-app.lisp and
# host/macos/shim-mac.lisp, with vessel's mac-host.lisp and mac-ui*.lisp making the window and its components.
#
# Build the image first, e.g.:
#   MODUS_DARWIN=1 MODUS_CODE_BASE=7000010000 MODUS_CONV_DELTA=7040000000 \
#   MODUS_HEAP_BASE=7080000000 MODUS_JIT_ARENA_BASE=7100000000 \
#   MODUS_CLI_OUT=/tmp/modus-darwin.elf \
#   sbcl --dynamic-space-size 16384 --script mvm/build-aarch64-cli.lisp
# (MODUS_NO_JIT=1 also works; the JIT build is the default and is what the runner was tested with.)
#
# The cli executable can also be made on Linux with no Apple toolchain, by SBCL or a modus
# builder: mvm/build-macos-cli.lisp (host/macos/shim.lisp is this directory's C and
# assembly for the cli case, in Lisp).  docs/macos-hosting.md, "built without Apple's toolchain".
set -eu
IMAGE=$1
OUT=$2
KIND=${3:-cli}
HERE=$(cd "$(dirname "$0")" && pwd)
# The image goes into __TEXT (r-x, covered by the code signature) on a 16 KB
# boundary, so the shim can mach_vm_remap it page for page.  ld signs arm64
# executables ad hoc.
# MODUS_IN_PLACE=1: a PC-relative image (MODUS_PCREL=1) instead gets its own
# segments and runs where the loader put it (image-segments.sh).
# THE LAYOUT'S SPAN, when the image names it (MODUS-LAYOUT-* symbols): the shim checks it is free at the slide
# and reserves it before the boot stub maps it (modus-shim.c, "THE LAYOUT MUST BE WHOLE").
LAYOUT_DEFS=""
lsym() { xcrun nm "$IMAGE" 2>/dev/null | awk -v n="$1" '$3 == n { print $1 }'; }
if [ -n "$(lsym MODUS-LAYOUT-REGION-LO)" ]; then
  LAYOUT_DEFS="-DMODUS_LAYOUT_LO=0x$(lsym MODUS-LAYOUT-REGION-LO)ull -DMODUS_LAYOUT_HI=0x$(lsym MODUS-LAYOUT-ARENA-HI)ull"
fi
if [ "${MODUS_IN_PLACE:-0}" != 0 ]; then
  WHERE=$("$HERE/image-segments.sh" "$IMAGE" "$OUT.segs")
else
  WHERE="-Wl,-sectcreate,__TEXT,__modus,$IMAGE -Wl,-sectalign,__TEXT,__modus,0x4000"
fi

if [ "$KIND" != cli ]; then
  echo "build-macos.sh: kind must be cli (the window is mvm/build-mac-app.lisp's), not $KIND" >&2
  exit 2
fi
BIN=$OUT
# shellcheck disable=SC2086  # LAYOUT_DEFS and WHERE are flag lists
cc -O2 -Wall -fobjc-arc $LAYOUT_DEFS -o "$BIN" "$HERE/modus-shim.c" "$HERE/modus-audio.c" "$HERE/modus-keychain.m" \
  "$HERE/syscall-stub.S" -framework AudioToolbox -framework Security -framework Foundation $WHERE
# THE SIGNATURE: MODUS_MAC_SIGN, a codesigning identity ("-": ad hoc); by default this Mac's Apple Development
# identity if it has one.  Signed by a team, the app is the same app to macOS from one build to the next, and a
# permission given to it (the microphone, the camera) is kept; signed ad hoc, it is asked again after every build.
SIGN=${MODUS_MAC_SIGN:-$(security find-identity -v -p codesigning 2>/dev/null | awk '/Apple Development/ { print $2; exit }')}
SIGN=${SIGN:--}
codesign --force --sign "$SIGN" "$BIN" >/dev/null 2>&1 || codesign --force --sign - "$BIN" >/dev/null 2>&1 || true
echo "wrote $OUT ($KIND, $(wc -c < "$BIN" | tr -d ' ') bytes in the executable)"
