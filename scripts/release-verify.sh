#!/bin/sh
# release-verify.sh DIR NAME -- check a modus release's attestations; scripts/release-verify.py says
# what is checked.  Run it from a modus checkout, never a copy that came with a release:
#   git clone https://github.com/modus-lisp/modus; modus/scripts/release-verify.sh DIR 20261224
exec python3 "$(cd -- "$(dirname -- "$0")" && pwd)/release-verify.py" "$@"
