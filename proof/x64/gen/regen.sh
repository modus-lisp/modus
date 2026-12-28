#!/bin/bash
# regen.sh MODUS-DIR [OUT-DIR]: every template file of this directory, made anew from a modus tree, all at once (3 minutes on 128 cores, 8 GB of heap allowed to each), and
# compared with templates.sha256.  A file that differs is not an error by itself: the translator changed there, and the proofs have to follow.
set -u
here=$(cd "$(dirname "$0")" && pwd); modus=$(cd "$1" && pwd); out=${2:-$here/check}; mkdir -p "$out"
: "${MODUS_VESSEL:=$HOME/vessel}"; export MODUS_VESSEL
g() { # GC FILE [OPS]
  local gc=$1 f=$2; shift 2
  if [ "$gc" = 1 ]; then export GC=1; else unset GC; fi
  nice sbcl --dynamic-space-size 8192 --script "$here/templates.lisp" "$modus" "$out/$f" "$@" > "$out/$f.log" 2>&1 || echo "FAILED $f"
}
two() { # FILE OPS GC-OPS: both settings, one after the other in one file
  g 0 "$1.0" "$2" & g 1 "$1.1" "$3" & wait; cat "$out/$1.0" "$out/$1.1" > "$out/$1"; rm -f "$out/$1.0" "$out/$1.1"
}
{ g 0 all.txt; awk '$1 !~ /^(f-|sapnew|u8|shlv|sarv)/' "$out/all.txt" > "$out/templates.txt"; } &
{ g 1 all-gc.txt; grep '^gc-' "$out/all-gc.txt" | grep -v '^gc-sapnew' > "$out/templates-gc.txt"; } &
g 0 templates-u8.txt u8ref,u8set &
g 0 templates-shv.txt shlv,sarv &
two templates-box.txt f-box,f-itof,f-fadd,f-fsub,f-fmul,f-fdiv,f-ftoi,f-fptoi,f-fpscale,f-fpabs f-gbox,f-gitof,f-gfadd,f-gfsub,f-gfmul,f-gfdiv &
g 0 templates-fp.txt f-fpmov,f-fpdli,f-fpditof,f-fpdunbox,f-fpdadd,f-fpdsub,f-fpdmul,f-fpddiv,f-fpdlt,f-fpdle &
g 0 templates-mem.txt f-xchg,f-cpuref,f-cpuset,f-fence &
two templates-blk.txt f-move,f-fill,f-kern f-gmove,f-gfill,f-cardrange &
two templates-lane.txt f-f32ref,f-f32set,f-f32load,f-f32store,f-fround32,f-fsqrt,f-fpunbox,f-fplanest,f-fpdlaneld,f-fpdlanest f-gf32load,f-gfround32,f-gfsqrt &
two templates-trap.txt sapnew,f-sapaddr sapnew,f-frameaddr,f-jitcall,f-hz,f-page,f-gcenter,f-gcleave,f-clock &
g 1 templates-ctx.txt f-savectx,f-restorectx &
two templates-ask.txt f-cpuid f-clone,f-signals,f-hlt,f-cli,f-sti,f-badtrap,f-collect &
g 0 templates-hdr.txt f-hdr &
g 0 templates-crypt.txt f-crypt &
g 1 templates-guard.txt f-guardrt &
wait
cd "$out" && sha256sum -c "$here/templates.sha256" 2>&1 | grep -v ": OK$"
echo done
