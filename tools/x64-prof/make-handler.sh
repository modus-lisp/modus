#!/bin/sh
# Assemble handler.s; print what x64-prof.lisp embeds: *PROF-HANDLER-HEX*,
# *PROF-FD-OFFSET* (the 0x7EADBEEF placeholder) and *PROF-RESTORER-OFFSET*.
set -e
d=$(dirname "$0"); t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
as --64 -o "$t/h.o" "$d/handler.s"
objcopy -O binary -j .text "$t/h.o" "$t/h.bin"
hex=$(od -An -v -tx1 "$t/h.bin" | tr -d ' \n')
fd=$(printf '%s' "$hex" | awk '{print (index($0, "efbead7e") - 1) / 2}')
rs=$(nm "$t/h.o" | awk '$3=="restorer"{print $1}')
echo "hex      $hex"
echo "bytes    $(($(printf '%s' "$hex" | wc -c) / 2))"
echo "fd       $fd"
echo "restorer #x$(printf '%x' 0x$rs)"
