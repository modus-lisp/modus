;;;; build-mac68k-cl-repl.lisp — the CL REPL on a bare 68k Macintosh.
;;;;
;;;;   sbcl --dynamic-space-size 12288 --script mvm/build-mac68k-cl-repl.lisp
;;;;   scripts/mac68k-disk.lisp /tmp/modus-mac68k-cl-repl.bin /tmp/modus-mac68k.dsk
;;;;
;;;; then boot the disk on a Mac (Basilisk II with 384 MB) with serial port A as
;;;; the console.  Everything else is build-cl-repl-common.lisp's :MAC68K arms
;;;; and boot/boot-mac68k.lisp.
;;;; THE 4 MB FLOPPY MAP (MODUS_MAC68K_MACHINE=floppy4) defaults the switches a
;;;; DEFUN needs to fit its 1.26 MB code area -- measured (MAME SE/30, an area
;;;; nothing is evicted from): one DEFUN's cold working set 2.73 MB without
;;;; them, and !COLD-FULL at 4 MB.  With them, DEFUN / DEFMACRO / LOOP /
;;;; HANDLER-CASE run at a true 4 MB (Basilisk II):
;;;;   MODUS_SMALL_ACCESS=1      a global read is one call: -13% code, +7% compile time
;;;;   MODUS_SPLIT_COMPOUND=1    COMPILE-COMPOUND a search over small handlers ...
;;;;   MODUS_SPLIT_INLINE_MAX=120  ... with only short clauses in its leaves
;;;;   MODUS_TOPLEVEL_WALK=1     a REPL form of special forms and calls runs without the compiler
;;;;   MODUS_68K_SHARED=cons,alloc-obj,array-len,subtag  those sequences one shared copy
;;;;                             (unset: every one, CAR and CDR too; without subtag: +4.7% cold code)
;;;;   MODUS_68K_COLD_KEEP       mvm/68k-keep-floppy4.txt: the interpreter and the compiler's
;;;;                             giants resident (no sticky list: see that file)
;;;;   MODUS_HOT_ORDER           mvm/68k-hotorder-floppy4.txt: a measured session's load order
;;;; Either variable set by the caller wins.  (SETENV through FIND-SYMBOL: the
;;;; source-parses gate reads this file without SB-POSIX loaded.)
(when (equalp (sb-ext:posix-getenv "MODUS_MAC68K_MACHINE") "floppy4")
  (require :sb-posix)
  (flet ((default (var value)
           (unless (sb-ext:posix-getenv var)
             (funcall (find-symbol "SETENV" "SB-POSIX") var value 1))))
    (default "MODUS_SMALL_ACCESS" "1")
    (default "MODUS_SPLIT_COMPOUND" "1")
    (default "MODUS_SPLIT_INLINE_MAX" "120")
    (default "MODUS_TOPLEVEL_WALK" "1")
    (default "MODUS_68K_SHARED" "cons,alloc-obj,array-len,subtag")
    ;; nearly every function cold; the interpreter and the compiler's giants resident
    (let ((dir (directory-namestring (truename *load-truename*))))
      (default "MODUS_68K_COLD_KEEP" (concatenate 'string dir "68k-keep-floppy4.txt"))
      ;; a session's cold code in load order, so it shares disk 2's blocks
      (default "MODUS_HOT_ORDER" (concatenate 'string dir "68k-hotorder-floppy4.txt")))))
;;;; THE THREADED FLOPPY (MODUS_MAC68K_MACHINE=floppyt) defaults the image to
;;;; threaded and paged (boot-mac68k :FLOPPY-T), with the runtime threaded JIT:
;;;;   MODUS_68K_THREADED=1 MODUS_68K_PAGED=1 MODUS_68K_JIT=1
;;;;   MODUS_68K_HOT             mvm/68k-hot-mac.txt: the natives kept resident
;;;;   MODUS_HOT_ORDER           mvm/68k-hotorder-floppyt.txt: a measured session's load order
;;;;   MODUS_SHAKE=1 MODUS_SHAKE_DROP=mvm/68k-drop-floppyt.txt: without what nothing reaches
;;;; floppyt4, its 4 MB map (boot-mac68k :FLOPPY-T4), takes the same.
(when (member (sb-ext:posix-getenv "MODUS_MAC68K_MACHINE") '("floppyt" "floppyt4") :test (function equalp))
  (require :sb-posix)
  (flet ((default (var value)
           (unless (sb-ext:posix-getenv var)
             (funcall (find-symbol "SETENV" "SB-POSIX") var value 1))))
    (default "MODUS_68K_THREADED" "1")
    (default "MODUS_68K_PAGED" "1")
    (default "MODUS_68K_JIT" "1")
    (let ((dir (directory-namestring (truename *load-truename*))))
      (default "MODUS_68K_HOT" (concatenate 'string dir "68k-hot-mac.txt"))
      ;; a session's streams in load order, so they share the floppy's blocks
      (default "MODUS_HOT_ORDER" (concatenate 'string dir "68k-hotorder-floppyt.txt"))
      (default "MODUS_SHAKE" "1")
      (default "MODUS_SHAKE_DROP" (concatenate 'string dir "68k-drop-floppyt.txt")))))
(defvar *cl-repl-platform* :mac68k)
(load (merge-pathnames "build-cl-repl-common.lisp"
                       (directory-namestring (truename *load-truename*))))
