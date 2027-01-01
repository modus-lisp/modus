#!/bin/sh
# mkcore.sh MODUS-DIR CORE -- an SBCL core with MODUS-DIR's translator loaded, so that
#   sbcl --core CORE --script templates.lisp MODUS-DIR OUT [OPS]
# starts at once.  The core is a snapshot: remake it when the translator changes.
exec sbcl --non-interactive --no-userinit --no-sysinit \
  --eval "(let ((*standard-output* (make-broadcast-stream)) (*error-output* (make-broadcast-stream))) (load \"$1/lib/load-mvm.lisp\"))" \
  --eval "(save-lisp-and-die \"$2\")"
