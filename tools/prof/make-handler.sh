#!/bin/sh
# Assemble handler-ARCH.s (ARCH x64, the default, or aarch64); print what
# prof.lisp embeds for it: the handler's hex, the offset of the 0x7EADBEEF fd
# placeholder, and the restorer's offset.  AS/OBJCOPY/NM override the tools
# (an x86-64 host assembling aarch64 finds aarch64-linux-gnu-* by itself).
set -e
arch=${1:-x64}
d=$(dirname "$0"); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
case $arch in
  x64) : "${AS:=as --64}" "${OBJCOPY:=objcopy}" "${NM:=nm}" ;;
  aarch64)
    if [ "$(uname -m)" = aarch64 ]; then p=; else p=aarch64-linux-gnu-; fi
    : "${AS:=${p}as}" "${OBJCOPY:=${p}objcopy}" "${NM:=${p}nm}" ;;
  *) echo "usage: $0 [x64|aarch64]" >&2; exit 2 ;;
esac
$AS -o "$t/h.o" "$d/handler-$arch.s"
$OBJCOPY -O binary -j .text "$t/h.o" "$t/h.bin"
hex=$(od -An -v -tx1 "$t/h.bin" | tr -d ' \n')
fd=$(printf '%s' "$hex" | awk '{print (index($0, "efbead7e") - 1) / 2}')
rs=$($NM "$t/h.o" | awk '$3=="restorer"{print $1}')
echo "hex      $hex"
echo "bytes    $(($(printf '%s' "$hex" | wc -c) / 2))"
echo "fd       $fd"
echo "restorer #x$(printf '%x' 0x$rs)"
