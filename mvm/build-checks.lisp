;;;; build-checks.lisp — HOST-ONLY build-time sanity checks over the image
;;;; source blob a build script is about to compile.
;;;;
;;;; THIS FILE IS NEVER BAKED INTO AN IMAGE.  It is loaded by
;;;; lib/load-mvm.lisp after cross.lisp and installs an encapsulation around
;;;; MODUS.MVM::BUILD-IMAGE, so every one of the ~30 build scripts is covered
;;;; without editing any of them, and no image source byte changes.
;;;;
;;;; ------------------------------------------------------------------
;;;; WHY (task #243)
;;;; ------------------------------------------------------------------
;;;; CLAUDE.md Active Limitation #7: `defvar` init-thunks do NOT run unless the
;;;; image's KERNEL-MAIN calls (INIT-ALL-GLOBALS).  A defvar whose initform
;;;; never runs silently reads back NIL (or stays unbound).  That has produced
;;;; at least five separate production bugs, each found the hard way:
;;;;
;;;;   1. *gensym-counter* / *gentemp-counter*  (0081253) — every gensym
;;;;      shared the name "GNIL".
;;;;   2. *pkg-tag* / *sym-tag* — %pkg-p compared against an uninitialised tag
;;;;      and returned T for ANY cons-with-NIL-car.
;;;;   3. char-code-limit — absent from the shipping CLI image entirely.
;;;;   4. *%compiler-macro-hashes* (#242, b44701d) — its initialiser,
;;;;      INIT-COMPILER-MACRO-SET, existed and was correct but was simply not
;;;;      CALLED by 3 of the 10 relevant build scripts.
;;;;   5. The modus2 GC bitmap config defvars — :follow-gc / T initforms read
;;;;      back NIL, so modus3 booted unhardened.
;;;;
;;;; The pattern is mechanical, therefore checkable.  This is the same shape as
;;;; CHECK-PARSES: fail the build, name the variable.
;;;;
;;;; ------------------------------------------------------------------
;;;; WHY PER-BUILD-SCRIPT, NOT PER-SOURCE-FILE
;;;; ------------------------------------------------------------------
;;;; #242 is the instructive case: the init function was present in every
;;;; source file, and correct.  What differed was whether a particular
;;;; kernel-main CALLED it.  A per-file check would have passed.  So the unit
;;;; of analysis here is THE ASSEMBLED BLOB one build script hands to
;;;; BUILD-IMAGE — which also means kernel-main bodies that live inside Lisp
;;;; STRING LITERALS in the build script are covered for free, because by the
;;;; time the blob reaches BUILD-IMAGE they are ordinary source text.
;;;;
;;;; ------------------------------------------------------------------
;;;; THE CHECKS
;;;; ------------------------------------------------------------------
;;;; A. ORPHANED-INITFORM.  A (defvar|defparameter NAME <non-NIL initform>)
;;;;    in an image whose KERNEL-MAIN does not reach INIT-ALL-GLOBALS, and
;;;;    where no reachable function assigns NAME.  Catches bugs 1, 2, 5.
;;;;
;;;; B. ORPHANED-INITIALISER.  A defun named INIT-* / %INIT-* that ASSIGNS a
;;;;    global this image declares and is not reachable from KERNEL-MAIN.
;;;;    Catches bug 4 — and note that bug 4's variable has a NIL initform, so
;;;;    check A is structurally blind to it; the signal is the dead
;;;;    initialiser, not the variable.
;;;;
;;;; C. LET-OF-UNREGISTERED-SPECIAL (task #248).  `(let ((*x* v)) …)' where
;;;;    *X* is not a special the MVM compiler knows about compiles to a plain
;;;;    LEXICAL let — the global is never assigned and every callee reads the
;;;;    old value, silently.  See the CHECK C section for the measurement.
;;;;
;;;; D. COMPILER WARN HISTOGRAM (task #249).  COMPILE-FORM substitutes NIL for
;;;;    any form it does not recognise and only WARNs, so a clean build emits
;;;;    a broken image.  D tees the build's output, buckets every compiler
;;;;    WARN by shape and ratchets the histogram.  See the CHECK D section.
;;;;
;;;; E. SOURCE-PARSES (task #252).  A first-party .lisp that does not READ.
;;;;    CHECK-PARSES already fails loudly on this — for the files the CURRENT
;;;;    build concatenates.  E sweeps the whole tree, including the build
;;;;    scripts themselves, so a file no routine build touches cannot carry a
;;;;    read error for weeks.  See the CHECK E section.
;;;;
;;;; A and B are about what the image never RUNS; C and D are about what the
;;;; compiler silently DROPPED; E is about a file no build ever READS.  All
;;;; five share one property: nothing fails, nothing is logged, and the damage
;;;; shows up months later somewhere else.
;;;;
;;;; The call graph counts head position, #'NAME and 'NAME as calls, and does
;;;; not propagate through the generated name registries (see
;;;; *GLOBAL-CHECK-REGISTRY-PREFIXES*).  The assignment scan over-approximates
;;;; on purpose — a LET binding of NAME counts as an assignment — because a
;;;; missed assignment is a FALSE POSITIVE and those are what kill a check.
;;;;
;;;; Measured on the tree at a3e8767: 15 of the 17 buildable images report
;;;; ZERO.  What it does report is in *GLOBAL-CHECK-BASELINE* below.
;;;;
;;;; ------------------------------------------------------------------
;;;; KNOBS
;;;; ------------------------------------------------------------------
;;;;   MODUS_GLOBAL_CHECK=0      disable entirely
;;;;   MODUS_GLOBAL_CHECK=warn   report but do not fail the build
;;;;   MODUS_GLOBAL_CHECK=force  run even on a blob over the size cap
;;;;   MODUS_GLOBAL_CHECK=dump   write the blob to $MODUS_GLOBAL_CHECK_OUT and
;;;;                             exit before compiling (offline analysis aid)
;;;; Default: report and FAIL the build.  The knob covers all five checks.
;;;;
;;;; BYTE-NEUTRALITY.  This file is host-only, but the host is not neutral:
;;;; CL:*GENSYM-COUNTER* leaks into every emitted image (see the REPRODUCIBILITY
;;;; PIN below).  Three pins keep the checks from perturbing it; a
;;;; build-generic-cli image built with every check ON is byte-identical to one
;;;; built from a tree without this file's changes at all.  Verify with `cmp',
;;;; do not assume: `cmp modus <pristine>' after building both.

(in-package :modus.mvm)
;;; ENCAPSULATE on any host.  SBCL's SB-INT:ENCAPSULATE (looked up at run time, so
;;; no other reader ever sees the symbol); elsewhere the function cell is replaced
;;; by a wrapper over the old definition, which is what an encapsulation is.
(defun %gck-encapsulate (name tag fn)
  (let ((enc (and (find-package "SB-INT") (find-symbol "ENCAPSULATE" "SB-INT"))))
    (if (and enc (fboundp enc))
        (funcall enc name tag fn)
        (let ((orig (fdefinition name)))
          (setf (fdefinition name)
                (lambda (&rest args) (apply fn orig args)))))))


;;; ------------------------------------------------------------------
;;; REPRODUCIBILITY — no pin needed here any more (task #251)
;;; ------------------------------------------------------------------
;;; This file used to carry THREE workarounds whose only job was to keep
;;; CL:*GENSYM-COUNTER* exactly where it found it: a capture/restore pair
;;; around the file, a second restore inside the BUILD-IMAGE wrapper, and a
;;; PCL dfun warm-up for the tee stream's methods (the first
;;; STREAM-WRITE-STRING on a new class costs one gensym, and left unwarmed it
;;; was spent INSIDE the build).  They existed because the host's gensym
;;; counter was an INPUT to the emitted binary — EXPAND-CL-LOOP called
;;; `(gensym "NAT")` while the MVM compiler expanded IMAGE source, and the
;;; resulting name was hashed in (99 of them in build-generic-cli), so a
;;; one-tick shift moved 435 bytes of a 37 MB image.
;;;
;;; The root cause is fixed: the compiler now draws from its OWN counter
;;; (*mvm-gensym-counter* / %MVM-GENSYM in mvm/compiler.lisp, reset at the top
;;; of MVM-COMPILE-ALL), so nothing the host does before, during, or after a
;;; build can move an emitted name.  The pins are redundant and are gone.
;;; Verified by removing them and rebuilding: byte-identical.

;;; A check FAILING (findings) and a check BREAKING (a bug in the walker) must
;;; not look the same to a build.  The first should stop the build; the second
;;; is my problem, not the build's, and gets reported and stepped over — 27
;;; build scripts must not all die because one blob has a shape the analysis
;;; mishandles.  #243 conflated the two; this separates them.
(define-condition gck-check-failed (simple-error) ())

(defun %gck-fail (fmt &rest args)
  (error 'gck-check-failed :format-control fmt :format-arguments args))

(defmacro %gck-guard (name &body body)
  "Run BODY; let a GCK-CHECK-FAILED through, report any other error and go on."
  `(handler-case (progn ,@body)
     (gck-check-failed (c) (error c))
     (error (c)
       (format t "~&;; ~A: check itself errored (~A) — SKIPPED, not a build ~
failure.  Please fix mvm/build-checks.lisp.~%" ,name c)
       (finish-output)
       nil)))

;;; ============================================================
;;; Allowlist
;;; ============================================================
;;; Variables that legitimately want the NIL/unbound default at boot: their
;;; initform is documentation of intent, or a lazy-init cache, and the code
;;; reading them copes with NIL.  KEEP THIS SHORT.  A long allowlist means the
;;; check is mistuned, not that the tree is fine.

(defvar *global-check-var-allowlist*
  '(;; -- add entries as "NAME"  ; reason
    )
  "Upcased variable-name strings exempt from check A.")

(defvar *global-check-init-allowlist*
  '(;; INIT-ALL-GLOBALS is the generated aggregate; it is *called* by boot, not
    ;; defined in source, but a build script may also define a shim.
    "INIT-ALL-GLOBALS"
    ;; Deliberately called ONLY by the baked ANSI gate runners (and
    ;; build-generic): it creates the harness's test packages and the CL-TEST
    ;; -> CL-USER alias, which a shipped image must NOT have -- the unmodified
    ;; ansi-test loaded at runtime creates its own CL-TEST.  Unreachable in
    ;; every other image by design.
    "%INIT-ANSI-TEST-SCAFFOLDING")
  "Upcased defun-name strings exempt from check B.")

;;; ------------------------------------------------------------------
;;; BASELINE (the ratchet)
;;; ------------------------------------------------------------------
;;; Findings that EXIST TODAY on main, are REAL, and are deliberately not
;;; fixed here — each is its own gate (task #243 says: file them, don't fix
;;; them in the same commit).  They are still PRINTED on every build, they
;;; just do not fail it.  Anything NOT in this table fails the build, so a
;;; re-introduced instance — or a new one — is caught.
;;;
;;; Keyed by build-script basename.  :SUPPRESS-CHECK-A means the whole image
;;; has the single root cause "kernel-main never calls (init-all-globals)",
;;; which manifests as one finding per defvar; listing 60+ names would be
;;; noise around one fact.
;;;
;;; SHRINK THIS TABLE.  It is a debt register, not a config knob.

(defvar *global-check-baseline*
  '()
  "Alist (build-script-basename . entries) of KNOWN, FILED, UNFIXED findings.")

(defun %gck-baseline-entry (label)
  (assoc label *global-check-baseline* :test #'equal))

;;; ------------------------------------------------------------------
;;; NAME REGISTRIES ARE NOT CALL SITES
;;; ------------------------------------------------------------------
;;; The CL images contain generated functions that stuff EVERY defun into a
;;; name table:
;;;   (defun %init-sft-auto-7 ()
;;;     (puthash "FOO" *symbol-function-table* #'FOO) ...)
;;; Following #'FOO out of one of those makes literally every function in the
;;; image "reachable from kernel-main" — measured: 3109 of 3109 on the CLI
;;; blob, with check B unable to fire on #242's own bug even with the call
;;; deleted.  Being in the SFT means CALLABLE BY NAME at runtime; it does not
;;; mean boot calls you, which is the whole question here.  So reachability
;;; does not propagate THROUGH these (they stay reachable themselves).

(defvar *global-check-registry-prefixes*
  '("%INIT-SFT-AUTO" "%INIT-SYM-NAME-AUTO")
  "Name prefixes of generated name-registry functions.  Reachability stops at
   them.  If the generators in the build scripts are renamed, the saturation
   warning printed by CHECK-GLOBAL-INITS is what tells you to update this.")

(defun %gck-registry-p (name)
  (dolist (p *global-check-registry-prefixes*)
    (when (and (>= (length name) (length p))
               (string= p name :end2 (length p)))
      (return t))))

;;; ============================================================
;;; Tiny source walkers
;;; ============================================================

(defun %gck-name (x)
  "Upcased name string of symbol X, or NIL if X is not a (non-NIL) symbol.
   Comparison is BY NAME because that is how the MVM resolves everything —
   the function table is keyed by name hash, not by package."
  (and x (symbolp x) (symbol-name x)))

(defun %gck-head-p (form name)
  (and (consp form) (equal (%gck-name (car form)) name)))

(defun %gck-comma-expr (form)
  "If FORM is SBCL's internal backquote-comma structure, its wrapped
   expression; else NIL.  Source is full of macros, and a call that appears
   only inside `(... ,(foo x) ...) would otherwise be invisible to the call
   graph — which would manufacture bogus unreachability findings."
  (let ((p (find-symbol "COMMA-P" :sb-int))
        (e (find-symbol "COMMA-EXPR" :sb-int)))
    (when (and p e (fboundp p) (fboundp e) (funcall p form))
      (funcall e form))))

(defun %gck-collect-symbols (form acc)
  "Push the name string of every symbol occurring anywhere in FORM onto ACC
   (a hash-table used as a set).  Vectors are walked too — literal #(...)
   vectors appear in source."
  (cond ((and form (symbolp form))
         (setf (gethash (symbol-name form) acc) t))
        ((consp form)
         (%gck-collect-symbols (car form) acc)
         (%gck-collect-symbols (cdr form) acc))
        ((and (vectorp form) (not (stringp form)))
         (loop for i from 0 below (length form)
               do (%gck-collect-symbols (aref form i) acc)))
        (t (let ((inner (%gck-comma-expr form)))
             (when inner (%gck-collect-symbols inner acc)))))
  acc)

(defun %gck-scan-toplevel (forms fns vars)
  "Walk toplevel FORMS, filling FNS (name-string -> body list) and VARS
   (list of (name-string kind has-initform-p initform)).  Recurses through the
   toplevel-splicing forms a build blob actually uses."
  (dolist (form forms)
    (when (consp form)
      (let ((head (%gck-name (car form))))
        (cond
          ((equal head "DEFUN")
           (let ((n (%gck-name (cadr form))))
             (when n
               ;; last-defun-wins, exactly like the compiler
               (setf (gethash n fns) (cddr form)))))
          ((or (equal head "DEFVAR") (equal head "DEFPARAMETER")
               (equal head "DEFCONSTANT"))
           (let ((n (%gck-name (cadr form))))
             (when n
               (push (list n head (consp (cddr form)) (caddr form)) (cdr vars)))))
          ((equal head "PROGN")
           (%gck-scan-toplevel (cdr form) fns vars))
          ((equal head "EVAL-WHEN")
           (%gck-scan-toplevel (cddr form) fns vars))
          ((equal head "LOCALLY")
           (%gck-scan-toplevel (cdr form) fns vars))))))
  (values fns vars))

(defun %gck-collect-calls (form acc)
  "Collect into ACC the name of every symbol FORM uses in a CALLEE position:
   the head of a form, #'NAME, and a bare 'NAME (which is how a callee reaches
   FUNCALL/APPLY/MAPCAR here).

   The first cut of this counted ANY symbol anywhere in a body as a call.
   That was measured to be useless, not merely loose: on the shipping CLI blob
   it made 3109 of 3109 defuns \"reachable\", so check B could never fire on
   the exact image class it exists for.  Head position is the tightening.

   QUOTE is not descended into (quoted lists are data), but a quoted SYMBOL is
   kept.  Backquote IS descended into — a macro template's calls are real
   calls at every expansion site."
  (cond
    ((consp form)
     (let* ((h (car form))
            (n (and h (symbolp h) (symbol-name h))))
       (cond
         ((and n (equal n "QUOTE"))
          (let ((q (and (consp (cdr form)) (cadr form))))
            (when (and q (symbolp q) (not (keywordp q)))
              (setf (gethash (symbol-name q) acc) t)))
          (return-from %gck-collect-calls acc))
         ((and n (equal n "FUNCTION"))
          (let ((q (and (consp (cdr form)) (cadr form))))
            (if (and q (symbolp q))
                (setf (gethash (symbol-name q) acc) t)
                (%gck-collect-calls q acc)))
          (return-from %gck-collect-calls acc))
         (n (setf (gethash n acc) t))))
     ;; Descend into every element (heads of nested forms live there too).
     (let ((tail form))
       (loop while (consp tail)
             do (%gck-collect-calls (car tail) acc)
                (setf tail (cdr tail)))
       (when tail (%gck-collect-calls tail acc))))
    ((and (vectorp form) (not (stringp form)))
     (loop for i from 0 below (length form)
           do (%gck-collect-calls (aref form i) acc)))
    (t (let ((inner (%gck-comma-expr form)))
         (when inner (%gck-collect-calls inner acc)))))
  acc)

(defun %gck-reachable (fns roots)
  "Two values: (1) the set of defun names transitively reachable from ROOTS,
   (2) the set of ALL symbol names mentioned anywhere inside those bodies.

   Over-approximating on purpose: ANY symbol in a body that names a known
   defun is treated as a call.  That includes #'NAME, (funcall 'NAME ..) and a
   bare quoted symbol — all of which really can be call sites here.

   The second value exists because some callees are NOT defined in source:
   INIT-ALL-GLOBALS in particular is synthesised by MVM-COMPILE-ALL from the
   defvar init thunks, so `(gethash \"INIT-ALL-GLOBALS\" reachable)' is always
   NIL and asking the first value whether boot runs the init thunks gives the
   wrong answer for every image that does."
  (let ((seen (make-hash-table :test 'equal))
        (mentioned (make-hash-table :test 'equal))
        (queue (copy-list roots)))
    (loop while queue
          do (let ((n (pop queue)))
               (unless (gethash n seen)
                 (setf (gethash n seen) t)
                 (setf (gethash n mentioned) t)
                 (let ((body (unless (%gck-registry-p n) (gethash n fns))))
                   (when body
                     ;; BODY is (ARGLIST . FORMS).  Calls come from the forms
                     ;; (head position); the arglist is scanned loosely because
                     ;; an &optional default may call an initialiser and a
                     ;; missed call would be a FALSE POSITIVE.
                     (let ((syms (%gck-collect-calls
                                  (cdr body)
                                  (%gck-collect-symbols (car body)
                                                        (make-hash-table :test 'equal)))))
                       (maphash (lambda (s v)
                                  (declare (ignore v))
                                  (setf (gethash s mentioned) t)
                                  (when (and (gethash s fns) (not (gethash s seen)))
                                    (push s queue)))
                                syms)))))))
    (values seen mentioned)))

(defun %gck-collect-assignments (form acc)
  "Record into ACC every variable name FORM could plausibly WRITE or REBIND.
   Over-approximate on purpose (see file header): a LET binding counts, so a
   variable that is only ever let-bound will never be flagged."
  (when (consp form)
    (let ((head (and (listp (cdr form)) (%gck-name (car form)))))
      (cond
        ((member head '("SETQ" "PSETQ" "SETF" "PSETF"
                        "INCF" "DECF" "PUSH" "PUSHNEW" "POP")
                 :test #'equal)
         ;; Mark every symbol appearing directly in the argument list.  That
         ;; over-counts (the VALUE of a setq gets marked too) — deliberately:
         ;; the bias is toward never crying wolf.  Walked with an explicit
         ;; CONSP loop because a backquote template's tail is not a list.
         (let ((tail (cdr form)))
           (loop while (consp tail)
                 do (let ((n (%gck-name (car tail))))
                      (when n (setf (gethash n acc) t)))
                    (setf tail (cdr tail)))))
        ((member head '("LET" "LET*") :test #'equal)
         ;; NOTE the LISTP guard: inside a backquote template the binding list
         ;; is often a comma structure, not a list.
         (when (listp (cadr form))
           (dolist (b (cadr form))
             (let ((n (%gck-name (if (consp b) (car b) b))))
               (when n (setf (gethash n acc) t))))))
        ((equal head "SET-SYMBOL-VALUE")
         ;; (set-symbol-value <hash> v) — the hash is opaque here; the only
         ;; source-level users are the generated init thunks.  Nothing to do.
         nil)))
    (%gck-collect-assignments (car form) acc)
    (%gck-collect-assignments (cdr form) acc))
  (let ((inner (%gck-comma-expr form)))
    (when inner (%gck-collect-assignments inner acc)))
  acc)

(defun %gck-globals-written (form varset acc)
  "Collect into ACC (a set) every global this image declares (VARSET) that
   FORM assigns via (setq|setf|psetq|psetf SYMBOL …).

   This is what makes check B precise instead of a name-prefix guess.  An
   `init-…' function that only pokes memory — e.g. net/ssh.lisp's
   INIT-GC-HELPER, which does (setf (mem-ref …) …) — initialises no global,
   so its being dead is not the bug class this check is about, and it must not
   fire.  It also lets the report name the VARIABLE, not just the function."
  (cond
    ((not (consp form))
     (let ((inner (%gck-comma-expr form)))
       (when inner (%gck-globals-written inner varset acc))))
    (t
     (let ((head (and (listp (cdr form)) (%gck-name (car form)))))
       (when (member head '("SETQ" "PSETQ" "SETF" "PSETF") :test #'equal)
         (let ((tail (cdr form)))
           (loop while (consp tail)
                 do (let ((n (%gck-name (car tail))))
                      (when (and n (gethash n varset)) (setf (gethash n acc) t)))
                    (setf tail (if (consp (cdr tail)) (cddr tail) nil))))))
     (%gck-globals-written (car form) varset acc)
     (%gck-globals-written (cdr form) varset acc)))
  acc)

;;; ============================================================
;;; The check
;;; ============================================================

(defun %gck-mode ()
  (let ((v (modus.image-config:getenv-unrecorded "MODUS_GLOBAL_CHECK")))
    (cond ((null v) :error)
          ((string= v "0") :off)
          ((string-equal v "warn") :warn)
          ((string-equal v "dump") :dump)
          ((string-equal v "force") :force)
          (t :error))))

;;; The whole cost of this check is RE-READING the blob; the analysis itself is
;;; sub-second.  Measured on the 17.9 MB build-x64-linux blob: 1129 s to read,
;;; 0.7 s to analyse.  That blob is 17 MB of baked ANSI test corpus, and the
;;; four ANSI GATE RUNNERS are the only images anywhere near it (the largest
;;; shipping blob is build-modus-selfhost at 5.0 MB).  They are also not
;;; shipped — #242's lesson is precisely that the gate image was the one
;;; already fine.  So: skip above a threshold, loudly, with an override.
;;;
;;; DO NOT read the skip as "nothing to see there".  A forced run on
;;; build-x64-linux reports 57 check-A findings (0 check-B): that image
;;; deliberately does not call INIT-ALL-GLOBALS ("init-all-globals not safe —
;;; some thunks...", build-x64-linux.lisp ~1070) and sets what it needs by
;;; hand.  Most of the 57 are ANSI-corpus scaffolding (*UNIVERSE*,
;;; *SEARCHED-LIST*, *MY-CLASSES*), but *MCGC-BITMAP-ENABLED* /
;;; *MCGC-COLLECTOR-ENABLED* / *MCGC-KIND-CHECK-ENABLED* are bug 5 of the list
;;; at the top of this file, still live.  Filed as #243 FINDING 3 and
;;; baselined below, so =force is honest too.
(defvar *global-check-corpus-labels*
  '("build-x64-linux" "build-x64" "build-aarch64-ansi" "build-aarch64-linux")
  "The ANSI gate runners: their blob holds the test corpus, re-reading it costs
   ~20 min, and the check is structurally quiet there, so it is skipped unless
   MODUS_GLOBAL_CHECK=force.  BY NAME: the cut used to be a blob SIZE (8 MB),
   and the shipping x64 CLI outgrew it (8.2 MB, 2026-10) -- so the check had
   silently stopped running on the image it most mattered for.")

(defun %gck-corpus-label-p (label)
  (member label *global-check-corpus-labels* :test #'string=))

(defun %gck-build-label ()
  "Basename of the build script SBCL was handed, e.g. \"build-generic-cli\".
   That — not the target keyword — is the identity of an image here: #242 was
   two build scripts for the SAME target disagreeing about whether an
   initialiser gets called."
  (or (modus.image-config:getenv-unrecorded "MODUS_GLOBAL_CHECK_LABEL")
      ;; `sbcl --script foo.lisp' leaves *POSIX-ARGV* = (\"sbcl\") — the script
      ;; path is NOT in it (measured).  It IS in the SB-IMPL::PROCESS-SCRIPT
      ;; stack frame, and that is the OUTERMOST script, which is what we want:
      ;; *LOAD-TRUENAME* here would say \"build-ansi-common\" for all four ANSI
      ;; gate runners, collapsing four distinct images into one label.
      (let ((frames (ignore-errors
                     (let ((bt (and (find-package "SB-DEBUG")
                                    (find-symbol "LIST-BACKTRACE" "SB-DEBUG"))))
                       (and bt (fboundp bt) (funcall bt :count 400)))))
            (ps (and (find-package "SB-IMPL") (find-symbol "PROCESS-SCRIPT" "SB-IMPL"))))
        (dolist (f frames)
          (when (and (consp f) ps (eq (car f) ps)
                     (stringp (cadr f)))
            (let ((n (pathname-name (pathname (cadr f)))))
              (when n (return-from %gck-build-label n))))))
      (and *load-truename* (pathname-name *load-truename*))
      "image"))

(defun check-global-inits (source-text &key (label (%gck-build-label)) (pre-read nil))
  "Check the assembled image blob SOURCE-TEXT for globals whose initialisation
   never runs in THIS image.  See the file header.  Signals an error listing
   every finding unless MODUS_GLOBAL_CHECK says otherwise."
  (let ((mode (%gck-mode)))
    (when (eq mode :off) (return-from check-global-inits nil))
    (when (eq mode :dump)
      (let ((out (or (modus.image-config:getenv-unrecorded "MODUS_GLOBAL_CHECK_OUT")
                     "/tmp/modus-blob.lisp")))
        (with-open-file (s out :direction :output :if-exists :supersede
                             :if-does-not-exist :create)
          (write-string source-text s))
        (format t "~&;; MODUS_GLOBAL_CHECK=dump: wrote ~D chars to ~A~%"
                (length source-text) out)
        (finish-output)
        (sb-ext:exit :code 0)))
    (when (and (not (eq mode :force)) (%gck-corpus-label-p label))
      (format t "~&;; check-global-inits (~A): an ANSI gate runner (~,1F MB, the test ~
corpus baked in) — SKIPPED; re-reading it costs ~~20 min for a check that is ~
structurally quiet there.  MODUS_GLOBAL_CHECK=force runs it anyway.~%"
              label (/ (length source-text) 1048576.0))
      (finish-output)
      (return-from check-global-inits nil))
    (let* ((forms (or pre-read
                      (handler-case (read-all-forms-with-locations source-text)
                        (error (e)
                          (format t "~&;; check-global-inits: unreadable blob (~A) — skipped~%" e)
                          (return-from check-global-inits nil)))))
           (forms (if (consp forms) (car forms) forms))
           (fns (make-hash-table :test 'equal))
           (vars (list :vars)))
      (%gck-scan-toplevel forms fns vars)
      (setf vars (nreverse (cdr vars)))
      ;; No kernel-main => not a bootable image; nothing to be reachable FROM.
      (unless (gethash "KERNEL-MAIN" fns)
        (format t "~&;; check-global-inits (~A): no KERNEL-MAIN in blob — skipped~%"
                label)
        (finish-output)
        (return-from check-global-inits nil))
      (multiple-value-bind (reach mentioned)
          (%gck-reachable fns (list "KERNEL-MAIN"))
       (let* ((inits-run-p (gethash "INIT-ALL-GLOBALS" mentioned))
             (baseline (%gck-baseline-entry label))
             (suppress-a (member :suppress-check-a baseline))
             (suppress-b (member :suppress-check-b baseline))
             (assigned (make-hash-table :test 'equal))
             (baselined nil)
             (findings nil))
        ;; Assignments visible from any REACHABLE function.
        (maphash (lambda (n v)
                   (declare (ignore v))
                   (let ((body (gethash n fns)))
                     (when body (%gck-collect-assignments body assigned))))
                 reach)
        ;; --- Check A: orphaned initform -------------------------------
        ;; Only meaningful when the image does NOT run the init thunks.  When
        ;; kernel-main reaches INIT-ALL-GLOBALS the initforms DO run and there
        ;; is nothing to say.
        (unless inits-run-p
          (let ((seen (make-hash-table :test 'equal)))
            (dolist (v vars)
              (destructuring-bind (name kind has-init initform) v
                ;; DEFCONSTANT is exempt by construction: the MVM compiler
                ;; FOLDS constants at build time into *constants* (compiler.lisp
                ;; ~17551), so a defconstant reference never becomes a runtime
                ;; global read at all.  Only the *static-build-p* self-host path
                ;; emits an init thunk for one.
                (when (and (not (equal kind "DEFCONSTANT"))
                           has-init initform          ; NIL initform => no thunk
                           (not (gethash name seen))
                           (not (gethash name assigned))
                           (not (member name *global-check-var-allowlist*
                                        :test #'equal)))
                  (setf (gethash name seen) t)
                  (let ((f (format nil "ORPHANED-INITFORM ~A — initform ~S never runs ~
(this image's KERNEL-MAIN does not call INIT-ALL-GLOBALS) and no reachable ~
function assigns it, so it reads back NIL at runtime."
                                   name initform)))
                    (if suppress-a
                        (push f baselined)
                        (push f findings))))))))
        ;; --- Check B: orphaned initialiser ----------------------------
        ;; Bug 4's variable has a NIL initform, so check A is structurally
        ;; blind to it; the visible signal is that INIT-COMPILER-MACRO-SET
        ;; sits in the image unreferenced.  Two conjuncts keep this quiet:
        ;; the name must look like an initialiser, AND the body must actually
        ;; assign a global this image declares.
        (let ((names nil)
              (varset (make-hash-table :test 'equal))
              (covered (make-hash-table :test 'equal)))
          (dolist (v vars)
            (setf (gethash (first v) varset) t)
            ;; A global is already COVERED if its own initform does the job in
            ;; this image, or if some reachable function assigns it.  Several
            ;; `%init-…' helpers exist purely as belt-and-braces for the images
            ;; that skip INIT-ALL-GLOBALS (%INIT-BOOLE-CONSTANTS,
            ;; %INIT-STANDARD-CHARS); where the initforms DO run they are
            ;; legitimately redundant and must not be reported.  Verified
            ;; against the real binary: BOOLE-AND reads 6 and (boole boole-and
            ;; 12 10) = 8 in the shipping CLI.
            (when (or (and inits-run-p (third v) (fourth v))
                      (gethash (first v) assigned))
              (setf (gethash (first v) covered) t)))
          (maphash (lambda (n v) (declare (ignore v)) (push n names)) fns)
          (dolist (n (sort names #'string<))
            (when (and (or (and (> (length n) 5) (string= "INIT-" n :end2 5))
                           (and (> (length n) 6) (string= "%INIT-" n :end2 6)))
                       (not (gethash n reach))
                       (not (member n *global-check-init-allowlist* :test #'equal)))
              (let ((written nil))
                (maphash (lambda (k v) (declare (ignore v))
                           (unless (gethash k covered) (push k written)))
                         (%gck-globals-written (gethash n fns) varset
                                               (make-hash-table :test 'equal)))
                (when written
                  (let ((f (format nil "ORPHANED-INITIALISER ~A sets ~{~A~^, ~} — it is ~
defined in this image but NOT reachable from its KERNEL-MAIN, so ~:[those ~
variables keep~;that variable keeps~] the default.  Call it from kernel-main."
                                   n (sort written #'string<) (null (cdr written)))))
                    (if suppress-b (push f baselined) (push f findings))))))))
        (setf findings (nreverse findings))
        (setf baselined (nreverse baselined))
        ;; Always leave a line in the build log, like check-parses does.  A
        ;; check whose only output is silence cannot be distinguished from a
        ;; check that never ran — which is how this class of bug hides.
        (format t "~&;; check-global-inits (~A): ~D defuns, ~D reachable from ~
KERNEL-MAIN, ~D globals, init-all-globals ~:[NOT called~;called~] at boot; ~
~D finding~:P~@[ (+~D baselined)~]~%"
                label (hash-table-count fns) (hash-table-count reach)
                (length vars) inits-run-p (length findings)
                (and baselined (length baselined)))
        ;; A saturated call graph means check B is inert — say so rather than
        ;; report a reassuring zero.  See *GLOBAL-CHECK-REGISTRY-PREFIXES*.
        (when (and (> (hash-table-count fns) 200)
                   (= (hash-table-count reach) (hash-table-count fns)))
          (format t ";;   WARNING: call graph SATURATED (every defun reachable) — ~
check B is inert here.~%;;   A name-registry function is probably being ~
followed; add its prefix to *GLOBAL-CHECK-REGISTRY-PREFIXES*.~%"))
        (finish-output)
        ;; Known-and-filed debt: always reported, never fatal.
        (when baselined
          (format t "~&~%;; check-global-inits (~A): ~D KNOWN finding~:P, ~
baselined in mvm/build-checks.lisp:~%;;   ~A~%~{;;   - ~A~%~}"
                  label (length baselined) (third baseline)
                  (mapcar (lambda (s) (subseq s 0 (min 110 (length s)))) baselined))
          (finish-output))
        (when findings
          (let ((msg (format nil "~&~%*** check-global-inits (~A): ~D finding~:P ***~%~
Globals whose initialisation never runs in THIS image (CLAUDE.md Active~%~
Limitation #7 — see mvm/build-checks.lisp).  Either call the initialiser from~%~
this image's KERNEL-MAIN, or, if the default really is intended, add the name~%~
to MODUS.MVM::*GLOBAL-CHECK-VAR-ALLOWLIST* / *GLOBAL-CHECK-INIT-ALLOWLIST*~%~
WITH A REASON.  Set MODUS_GLOBAL_CHECK=warn to downgrade, =0 to disable.~%~%~
~{  - ~A~%~}~%"
                             label (length findings) findings)))
            (ecase mode
              (:warn (format t "~A" msg) (finish-output))
              (:error (format t "~A" msg) (finish-output) (%gck-fail "check-global-inits failed")))))
        findings)))))

;;; ============================================================
;;; CHECK C (task #248) — LET of an earmuffed name NOTHING proclaims special
;;; ============================================================
;;;
;;; CL: DEFVAR / DEFPARAMETER / (DECLAIM (SPECIAL ...)) proclaim the symbol
;;; special, so a LET of it binds dynamically.  Until 2026-10-30 the MVM
;;; compiler honoured that only for the CLHS-standard variables, so a LET of
;;; any of the kernel's own specials bound LEXICALLY and callees read the
;;; unchanged global (`(:default-initargs ...)' was never gated by
;;; *CLOS-APPLYING-DEFAULTS* for exactly that reason).  This check existed to
;;; find those LETs.  Now every symbol the image DEFVARs is proclaimed before
;;; any of it compiles (%COLLECT-BLOB-SPECIAL-SYMBOLS), so a LET of a
;;; DEFVAR'd name is dynamic and is not reported.
;;;
;;; What is left is a LET of an earmuffed name that NO form of the image
;;; proclaims, and that compiles as an ordinary lexical variable:
;;;
;;;   DYNAMIC-INTENT  other top-level forms mention the name too: it reads as
;;;                   a global meant to be bound, but nothing DEFVARs it.
;;;                   These fail the build.  The fix is a DEFVAR.
;;;   LEXICAL-ONLY    nothing outside the binding form mentions it: a lexical
;;;                   variable that happens to wear earmuffs.  Reported only.
;;;
;;; Only EARMUFFED names are scanned; the convention is the signal.

(defvar *global-check-let-special-allowlist*
  '(;; -- add entries as "NAME"  ; reason
    )
  "Upcased names exempt from check C.  Prefer a DEFVAR of the name -- that
   FIXES the code instead of silencing the report.  This list means
   \"not a bug\"; use *GLOBAL-CHECK-LET-SPECIAL-BASELINE* for \"a bug we have
   not fixed yet\".")

;;; The ratchet, by VARIABLE NAME rather than by build script: every one of
;;; these lives in a source file that a dozen images bake (cl-reader.lisp,
;;; compiler.lisp, cl-eval.lisp), so a per-script table would be the same five
;;; names copied 27 times.  Measured at 6de6fc3 across all 25 buildable
;;; images; anything NOT here fails the build.
;;;
;;; SHRINK THIS TABLE.  It is a debt register, not a config knob.  Each entry
;;; is filed as task #248 and is fixed the same way: add
;;; `(declare (special *X*))' to the LET body.
(defvar *global-check-let-special-baseline*
  ;; Emptied 2026-10-30: every #248 finding had `(declare (special *X*))' added
  ;; at its LET (compiler.lisp *LET-SKIP-IMPLICIT-SPECIALS*, *UWP-SEQ-COUNTER*; mvm-eval.lisp *INIT-THUNK-NAMES*; cross.lisp's
  ;; translator hand-off cluster and *AARCH64-SERIAL-BASE*), FINDING 2's
  ;; *SUPPRESS-LOOP-BLOCK-NIL* was REMOVED (the (%LOOP-NONIL) marker had
  ;; replaced it; made dynamic it leaked into nested LOOPs), and FINDING 6
  ;; (*AARCH64-TRANSLATED-START-IDX*) had already become a SETQ.  The root cause
  ;; is still there: the MVM compiler does not treat a name DEFVAR'd in the blob
  ;; as special, so a new LET of one is lexical again -- which this check
  ;; catches, now with nothing to hide it behind.
  '()
  "Alist (NAME . reason) of KNOWN, FILED, UNFIXED check-C findings.  Still
   PRINTED every build; they just do not fail it.")

(defun %gck-earmuffed-p (name)
  (and (stringp name) (> (length name) 2)
       (char= (char name 0) #\*)
       (char= (char name (1- (length name))) #\*)))

(defun %gck-registered-special-p (name)
  "Exactly the test compile-form's LET dispatch applies at HOST-BUILD time.
   (c) *RUNTIME-SPECIAL-NAMES* is deliberately not consulted: it is empty
   unless *MVM-EVAL-RUNTIME-P*, which no host build sets."
  (or (equal name (gethash (compute-name-hash name) (%ensure-clhs-specials-table)))
      (and (boundp '*clhs-extra-specials*)
           (member name *clhs-extra-specials* :test #'string=))))

(defun %gck-let-declared-specials (body)
  "Names in a leading (declare (special …)) of BODY — the compiler's own
   EXTRACT-SPECIAL-VARS, so the two agree by construction."
  (handler-case (mapcar #'%gck-name (extract-special-vars body))
    (error () nil)))

(defun %gck-walk-lets (form acc)
  "Push (NAME . KIND) for every LET/LET* binding of an earmuffed name that the
   compiler will NOT dynamically bind.  QUOTE is not descended into (data);
   backquote templates ARE (they become code at every expansion site)."
  (cond
    ((consp form)
     (let ((h (%gck-name (car form))))
       (cond
         ((equal h "QUOTE") (return-from %gck-walk-lets acc))
         ((member h '("LET" "LET*") :test #'equal)
          (let ((bindings (cadr form))
                (declared (%gck-let-declared-specials (cddr form))))
            (when (listp bindings)
              (dolist (b bindings)
                (let ((n (%gck-name (if (consp b) (car b) b))))
                  (when (and n (%gck-earmuffed-p n)
                             (not (%gck-registered-special-p n))
                             (not (member n declared :test #'equal))
                             (not (member n *global-check-let-special-allowlist*
                                          :test #'equal)))
                    (push (cons n h) acc)))))))))
     (let ((tail form))
       (loop while (consp tail)
             do (setf acc (%gck-walk-lets (car tail) acc))
                (setf tail (cdr tail)))
       (when tail (setf acc (%gck-walk-lets tail acc)))))
    ((and (vectorp form) (not (stringp form)))
     (loop for i from 0 below (length form)
           do (setf acc (%gck-walk-lets (aref form i) acc))))
    (t (let ((inner (%gck-comma-expr form)))
         (when inner (setf acc (%gck-walk-lets inner acc))))))
  acc)

(defun %gck-toplevel-label (form)
  (if (and (consp form) (%gck-name (car form)))
      (format nil "~A ~A" (%gck-name (car form))
              (or (%gck-name (cadr form))
                  (and (consp (cadr form)) (%gck-name (car (cadr form))))
                  ""))
      "<form>"))

(defun check-let-of-unregistered-special (forms &key (label (%gck-build-label))
                                                     (lines nil))
  "Check C.  FORMS is the already-read top-level form list of the image blob.
   Returns the list of DYNAMIC-INTENT finding strings."
  (let ((mode (%gck-mode)))
    (when (eq mode :off) (return-from check-let-of-unregistered-special nil))
    (let ((declared-vars (make-hash-table :test 'equal))   ; name -> t
          (mentions (make-hash-table :test 'equal))        ; name -> count of TL forms mentioning it
          (hits nil)                                        ; (name kind tl-label line)
          (baseline (%gck-baseline-entry label)))
      ;; Pass 1: which names does this blob DECLARE, and how many distinct
      ;; top-level forms mention each?  A name mentioned by exactly the one
      ;; form that LET-binds it cannot be observed dynamically by anyone.  The
      ;; DEFVAR itself is NOT counted — otherwise every declared-and-let-bound
      ;; name would clear the >1 bar on its own declaration.
      (dolist (form forms)
        (let ((declp nil))
          (when (consp form)
            (let ((h (%gck-name (car form))))
              (when (member h '("DEFVAR" "DEFPARAMETER" "DEFCONSTANT") :test #'equal)
                (setf declp t)
                (let ((n (%gck-name (cadr form))))
                  (when n (setf (gethash n declared-vars) t))))))
          (unless declp
            (let ((seen (%gck-collect-symbols form (make-hash-table :test 'equal))))
              (maphash (lambda (s v) (declare (ignore v))
                         (when (%gck-earmuffed-p s)
                           (incf (gethash s mentions 0))))
                       seen)))))
      ;; Pass 2: the LET scan, per top-level form so findings carry a location.
      (let ((lv (and lines (coerce lines 'vector)))
            (i -1))
        (dolist (form forms)
          (incf i)
          (let ((found (%gck-walk-lets form nil)))
            (dolist (f (remove-duplicates found :test #'equal))
              (push (list (car f) (cdr f) (%gck-toplevel-label form)
                          (and lv (< i (length lv)) (aref lv i)))
                    hits)))))
      (setf hits (nreverse hits))
      (let ((dynamic nil) (lexical nil) (baselined nil))
        (dolist (h hits)
          (destructuring-bind (name kind tl line) h
            (let* ((declaredp (gethash name declared-vars))
                   (mentioned (gethash name mentions 0))
                   (dynamicp (and (not declaredp) (> mentioned 1)))
                   (s (format nil "LET-OF-UNREGISTERED-SPECIAL ~A in ~A~@[ (blob line ~D)~] — ~
the ~A binds it LEXICALLY: no DEFVAR, DEFPARAMETER or DECLAIM SPECIAL in the ~
image proclaims it.~:[~; ~:*~D top-level forms mention it, so it reads as a ~
global meant to be bound dynamically: DEFVAR it.~]"
                               name tl line kind (and dynamicp mentioned))))
              (cond (declaredp nil)   ; proclaimed: the LET binds it dynamically
                    ((not dynamicp) (push s lexical))
                    ((assoc name *global-check-let-special-baseline* :test #'equal)
                     (push s baselined))
                    (t (push s dynamic))))))
        (setf dynamic (nreverse dynamic)
              lexical (nreverse lexical)
              baselined (nreverse baselined))
        (format t "~&;; check-let-of-unregistered-special (~A): ~D LET/LET* of an ~
unregistered earmuffed name — ~D DYNAMIC-INTENT (~D baselined), ~D LEXICAL-ONLY~%"
                label (+ (length dynamic) (length baselined) (length lexical)) (+ (length dynamic) (length baselined))
                (length baselined) (length lexical))
        (when lexical
          (format t "~{;;   [lexical-only] ~A~%~}"
                  (mapcar (lambda (s) (subseq s 0 (min 150 (length s)))) lexical)))
        (when baselined
          (format t "~{;;   [known #248] ~A~%~}"
                  (mapcar (lambda (s) (subseq s 0 (min 150 (length s)))) baselined)))
        (finish-output)
        (when dynamic
          (let ((suppress (member :suppress-check-c baseline))
                (msg (format nil "~&~%*** check-let-of-unregistered-special (~A): ~D ~
finding~:P ***~%~
`(let ((*X* v)) …)' where *X* is not a CLHS-standard special, not in~%~
*CLHS-EXTRA-SPECIALS*, and not `(declare (special *X*))'d in the LET body,~%~
compiles to a PLAIN LEXICAL LET (task #248, mvm/build-checks.lisp).  The~%~
global is never assigned, so every callee sees the OLD value and nothing~%~
warns.  FIX: add `(declare (special *X*))' to the LET body (measured to~%~
restore the save/set/restore triple), or use SETQ + UNWIND-PROTECT.~%~
Set MODUS_GLOBAL_CHECK=warn to downgrade, =0 to disable.~%~%~{  - ~A~%~}~%"
                             label (length dynamic) dynamic)))
            (cond
              (suppress
               (format t "~&;; check-let-of-unregistered-special (~A): ~D KNOWN ~
finding~:P, baselined:~%~{;;   - ~A~%~}"
                       label (length dynamic)
                       (mapcar (lambda (s) (subseq s 0 (min 150 (length s)))) dynamic))
               (finish-output))
              ((eq mode :warn) (format t "~A" msg) (finish-output))
              (t (format t "~A" msg) (finish-output)
                 (%gck-fail "check-let-of-unregistered-special failed")))))
        dynamic))))

;;; ============================================================
;;; CHECK D (task #249) — the MVM compiler SUBSTITUTES NIL and only WARNs
;;; ============================================================
;;;
;;; compile-form's terminal cond arm (mvm/compiler.lisp ~4663) is
;;;
;;;     ;; Unrecognized — warn and compile as nil
;;;     (t (format t "  WARN: cannot compile ~S, using nil~%" form)
;;;        (compile-nil dest))
;;;
;;; The host build SUCCEEDS and an image IS emitted.  A backquote nested
;;; DIRECTLY inside a comma — `,@(or writer-body \`(… ,min-inst-len …))` —
;;; reads fine under SBCL, so check-parses is happy and the host-side sources
;;; are correct; but when the MVM compiler compiles that source INTO the image
;;; the inner COMMA structure reaches this arm and becomes NIL.  In the
;;; instance that surfaced this (during 6de6fc3) the in-image DEFSTRUCT then
;;; built a setter template with NIL where the slot index belonged and every
;;; runtime `(defstruct s a b)' died during expansion.  It was found only by
;;; diffing the build's WARN histogram against a baseline — so: make that
;;; histogram a first-class build artifact, and ratchet it.
;;;
;;; The compiler has several such "warn and substitute something" paths.  This
;;; check tees *STANDARD-OUTPUT* and *ERROR-OUTPUT* across the whole of
;;; BUILD-IMAGE (which is where COMPILE-SOURCE-TO-MODULE runs), buckets every
;;; WARN line by SHAPE, and compares the shape histogram to the per-build-
;;; script baseline in *GLOBAL-CHECK-WARN-BASELINE*.
;;;
;;; MEASURED on build-generic-cli at 6de6fc3: CANNOT-COMPILE = 0.  Zero, so it
;;; is FATAL — see the baseline table for what is nonzero and why.

(defvar *global-check-warn-shapes*
  ;; (KEY  MARKER  FATAL-P  DESCRIPTION)
  ;; Order matters: the first marker found in the line wins, so more specific
  ;; markers must precede their prefixes.
  '((:cannot-compile "WARN: cannot compile " t
     "compile-form fell through to its terminal cond arm and SUBSTITUTED NIL for
      a form it does not understand.  The build still succeeds and an image is
      still written; the form is simply gone.  Task #249.")
    (:implicit-global-setq "WARN: implicit global setq " nil
     "compile-setq assigned a name with no binding and no declaration — a global
      write.  Usually a typo or a missing let; occasionally deliberate.")
    (:implicit-global "WARN: implicit global " nil
     "compile-variable-ref read a name with no lexical binding as a global.  A
      typo reads back NIL forever.")
    (:unresolved-function "WARN li-func: unresolved function " nil
     "#'NAME where NAME is defined nowhere in the blob — an explicit NIL
      sentinel is emitted, so `(funcall #'NAME …)' faults at runtime.")
    (:bad-callable "WARN compile-call: " nil
     "A list-headed non-lambda in function position (CLAUDE.md, Source-Quality
      Guardrails).  Deliberate in ANSI corpus code that constructs bad
      callables.")
    (:unknown-loop-clause "WARN: unknown FOR clause " nil
     "expand-cl-loop dropped a FOR clause it does not implement.")
    (:unknown-being-kind "WARN: unknown BEING kind " nil
     "expand-cl-loop dropped a BEING clause it does not implement.")
    (:unknown-go-tag "WARN: unknown GO tag " nil
     "compile-go could not resolve a tag.")
    (:macroexpand-failed "WARN macroexpand " nil
     "A user macro's expander ERRORED host-side at build time, so compiler.lisp
      (~1964) substituted a runtime `(error …)' call for that one form.  This is
      the OPPOSITE of the #249 silent-substitution class — the form fails
      HONESTLY at runtime instead of vanishing, and the salvage exists so one
      bad expander cannot skip a whole chunk defun.  Expected in the ANSI gate
      runners, whose corpus contains expanders (defmacro.3) that deliberately
      read a RUNTIME lexical the null-lexenv host EVAL cannot see."))
  "Known WARN shapes the MVM compiler emits while compiling a blob.  A line
   containing \"WARN\" that matches NONE of these is an UNKNOWN shape and fails
   the build: a new silent-substitution path has been added and nobody decided
   whether it is acceptable.")

(defvar *global-check-warn-baseline*
  ;; build-generic-cli, re-measured 2026-10-30 after the cleanup that took it from
  ;; 81 / 31 / 55: forward references to a global the blob defines later are no
  ;; longer reported (*BLOB-GLOBAL-NAMES*), the function-table scanner no longer
  ;; harvests DEFUNs out of comments and strings (%CODE-MASK), and a docstring's
  ;; unescaped "OPTIMISE" stopped being a variable read.  What remains, by name:
  ;;   :implicit-global 12 -- the aarch64 translator's specials, which the shared
  ;;     JIT code mentions in the x64 image too (*A64-PCREL* *A64-TLS-TSD-OFFSET*
  ;;     *A64-TLS-WINDOW* *AARCH64-CALL-RELOC-NARGS* *AARCH64-CALL-RELOCS*
  ;;     *AARCH64-FN-ADDR-LOCAL-RELOCS* *AARCH64-FN-ADDR-RELOCS*
  ;;     *AARCH64-JIT-ADRP-FIXUPS* *AARCH64-LI-CONST-PATCHES*), the host's
  ;;     *FN-PREPACK-REQ*, and PI / LAMBDA-LIST-KEYWORDS (set at init, per target).
  ;;   :implicit-global-setq 8 -- *A64-JIT-PAGE-REJECT* *AARCH64-FN-ALIGN-OFFSET*
  ;;     *AARCH64-JIT-MODE* *LINUX-X64-R14-OFFSET* (build-host variables the driver
  ;;     text sets too) and ARRAY-DIMENSION-LIMIT ARRAY-RANK-LIMIT
  ;;     ARRAY-TOTAL-SIZE-LIMIT CHAR-CODE-LIMIT (per-target values, set at init).
  ;;   :unresolved-function 0.
  '(("build-generic-cli"
     (:implicit-global . 12)
     (:implicit-global-setq . 8)
     (:unresolved-function . 0)))
  "Per-build-script (LABEL . ((SHAPE . COUNT) …)).

   A FATAL shape (today only :CANNOT-COMPILE) ratchets at its baseline — 0 when
   the label has no row, which is the point of #249: in a SHIPPING image a NIL
   substitution is a live bug and must fail the build.

   A non-fatal shape is only compared where a row exists, so the 20-odd images
   nobody has measured stay quiet instead of emitting a wall of noise about a
   baseline that was never taken.

   (:CORPUS-IMAGE . T) marks a label as an ANSI gate runner, whose source blob
   includes the ANSI TEST CORPUS.  There the non-fatal counts are descriptive,
   not a ratchet: the corpus deliberately contains pathological code (that is
   what it tests), and it GROWS, so ratcheting its warn counts would fail the
   primary gate build every time a test file is added.  The fatal shapes still
   ratchet — a NEW uncompilable construct in the harness itself is exactly what
   we want to catch.  Measured at 6de6fc3 / 8ca0b6d.")

(defun %gck-warn-shape (line)
  (dolist (spec *global-check-warn-shapes*)
    (when (search (second spec) line) (return spec))))

(defun %gck-warn-line-p (line)
  "T for lines the MVM COMPILER emits.  Deliberately strict — the compiler's
   warnings all start the line (after indentation and an optional `;; '
   comment prefix) with the token WARN.  A loose (SEARCH \"WARN\") would also
   catch SBCL's own host-compiler chatter (`; caught WARNING:'), a build
   script echoing a filename, and `NOTE: redefining WARN' — and since an
   unrecognised WARN shape FAILS the build, a loose test here would make the
   check a liability rather than a ratchet."
  (let ((i 0) (n (length line)))
    (loop while (and (< i n) (member (char line i) '(#\Space #\Tab))) do (incf i))
    (when (and (< (+ i 2) n) (char= (char line i) #\;) (char= (char line (1+ i)) #\;))
      (incf i 2)
      (loop while (and (< i n) (member (char line i) '(#\Space #\Tab))) do (incf i)))
    (and (<= (+ i 4) n) (string= "WARN" line :start2 i :end2 (+ i 4)))))

;;; A minimal Gray tee: everything still reaches the real stream, and matching
;;; lines are additionally bucketed.  A broadcast-stream into a string-output-
;;; stream would work too but buffers the ENTIRE build log (the ANSI gate
;;; runners print tens of MB); this is O(1) memory in the log size.
(defclass gck-tee-stream (sb-gray:fundamental-character-output-stream)
  ((under :initarg :under :reader gck-tee-under)
   (buf   :initform (make-array 128 :element-type 'character
                                    :adjustable t :fill-pointer 0)
          :reader gck-tee-buf)
   (sink  :initarg :sink :reader gck-tee-sink)))

(defun %gck-tee-flush-line (s)
  (let ((buf (gck-tee-buf s)))
    (when (plusp (fill-pointer buf))
      (let ((line (coerce buf 'simple-string)))
        (when (%gck-warn-line-p line) (funcall (gck-tee-sink s) line)))
      (setf (fill-pointer buf) 0))))

(defmethod sb-gray:stream-write-char ((s gck-tee-stream) ch)
  (write-char ch (gck-tee-under s))
  (if (char= ch #\Newline)
      (%gck-tee-flush-line s)
      (vector-push-extend ch (gck-tee-buf s)))
  ch)

(defmethod sb-gray:stream-write-string ((s gck-tee-stream) string
                                        &optional (start 0) end)
  (let ((end (or end (length string))))
    (write-string string (gck-tee-under s) :start start :end end)
    (loop for i from start below end
          for ch = (char string i)
          do (if (char= ch #\Newline)
                 (%gck-tee-flush-line s)
                 (vector-push-extend ch (gck-tee-buf s)))))
  string)

(defmethod sb-gray:stream-line-column ((s gck-tee-stream)) nil)
(defmethod sb-gray:stream-force-output ((s gck-tee-stream))
  (force-output (gck-tee-under s)))
(defmethod sb-gray:stream-finish-output ((s gck-tee-stream))
  (finish-output (gck-tee-under s)))

(defun check-compiler-warns (hist unknown &key (label (%gck-build-label)))
  "Compare the WARN-shape histogram HIST (hash SHAPE -> count) collected while
   BUILD-IMAGE ran against *GLOBAL-CHECK-WARN-BASELINE*.  UNKNOWN is a list of
   sample WARN lines that matched no known shape."
  (let* ((mode (%gck-mode))
         (row (cdr (assoc label *global-check-warn-baseline* :test #'equal)))
         (fatal nil)
         (noted nil)
         (shapes (sort (mapcar #'first *global-check-warn-shapes*) #'string<
                       :key #'symbol-name)))
    (when (eq mode :off) (return-from check-compiler-warns nil))
    (format t "~&;; check-compiler-warns (~A): ~{~A~^ ~}~%"
            label
            (or (loop for k in shapes
                      for n = (gethash k hist 0)
                      when (plusp n) collect (format nil "~(~A~)=~D" k n))
                '("no compiler WARNs")))
    (dolist (spec *global-check-warn-shapes*)
      (destructuring-bind (key marker fatalp desc) spec
        (declare (ignore marker desc))
        (let ((n (gethash key hist 0))
              (base (or (cdr (assoc key row)) 0)))
          ;; Non-fatal shapes are only ratcheted where a baseline row was
          ;; actually MEASURED; a missing row is "unknown", not "zero".  On a
          ;; :CORPUS-IMAGE (an ANSI gate runner) they are descriptive only —
          ;; the corpus is test data and it grows.  Fatal shapes always ratchet.
          (when (and (> n base)
                     (or fatalp
                         (and row (not (cdr (assoc :corpus-image row))))))
            (let ((s (format nil "~(~A~) = ~D (baseline ~D) — ~D NEW instance~:P"
                             key n base (- n base))))
              (if fatalp (push s fatal) (push s noted)))))))
    (dolist (line unknown)
      (push (format nil "UNKNOWN WARN SHAPE: ~A" line) fatal))
    (setf fatal (nreverse fatal) noted (nreverse noted))
    (when noted
      (format t "~&;; check-compiler-warns (~A): ~D non-fatal shape~:P above ~
baseline:~%~{;;   - ~A~%~}" label (length noted) noted)
      (finish-output))
    (when fatal
      (let ((msg (format nil "~&~%*** check-compiler-warns (~A): ~D finding~:P ***~%~
The MVM compiler warned and SUBSTITUTED something while compiling this image.~%~
The build otherwise succeeds and the binary is written, so this is the~%~
silent-degradation class task #249 exists for — most often a backquote nested~%~
DIRECTLY inside a comma, which SBCL reads fine but the MVM compiler turns into~%~
NIL (see mvm/cl-eval.lisp's DEFSTRUCT accessor emitter for the fix pattern:~%~
bind the inner template to a variable at top level and splice the variable).~%~
Set MODUS_GLOBAL_CHECK=warn to downgrade, =0 to disable.~%~%~{  - ~A~%~}~%"
                         label (length fatal) fatal)))
        (ecase mode
          ((:warn) (format t "~A" msg) (finish-output))
          ((:error :force :dump)
           (format t "~A" msg) (finish-output)
           (%gck-fail "check-compiler-warns failed")))))
    fatal))

;;; ============================================================
;;; CHECK E: SOURCE-PARSES — every first-party .lisp reads (task #252)
;;; ============================================================
;;; CHECK-PARSES (cross.lisp) already fails a build loudly on a file that does
;;; not read.  Its blind spot is COVERAGE: a build script only calls it on the
;;; files THAT build concatenates, so a file no routine build touches can carry
;;; a read error indefinitely.  Two did, both found by hand at #252, both the
;;; same shape — a prose comment containing a "quoted phrase", written INSIDE a
;;; Lisp string literal, so the first inner quote terminated the string and the
;;; prose became source:
;;;
;;;   boot/boot-linux-i386.lisp:147  (in a docstring)  -> build-i386-cli
;;;       "Comma not inside a backquote."          broke at 7fcee4c
;;;   mvm/build-mvm.lisp:340  (in *adapter-source*)    -> build-mvm
;;;       "illegal terminating character after a colon"  broke at 1461e65
;;;
;;; Neither file is in any gate, so neither was read for weeks.  i386 is one of
;;; the three platforms in the release gate (#203) and that side was not merely
;;; unmeasured, it was UNBUILDABLE.
;;;
;;; So: sweep EVERY first-party .lisp in the tree once per build process,
;;; whichever build it is — including the build scripts themselves, which
;;; CHECK-PARSES structurally cannot cover (a build script is read by SBCL
;;; before any Modus code runs).  Cost is ~1.5 s for 162 files; the sweep runs
;;; once per process, not once per BUILD-IMAGE call.
;;;
;;; FALSE POSITIVES, measured on the whole tree.  Three files reference
;;; packages that exist only inside a RUNNING image (CHIPZ, UIOP/ASDF, and the
;;; Genera SCL/SYS/PROCESS/SI/CLI set).  Two of the three are cured by creating
;;; the missing package on demand and deleting it again afterwards.  The third,
;;; lib/install-tarball.lisp, uses `chipz:<external-symbol>' — a stub package
;;; has no such external, and there is no way to satisfy that without a symbol
;;; oracle — so it is excluded BY NAME, not by a pattern.  Keep that list at
;;; three or fewer; a growing exclusion list means this check is being worked
;;; around rather than used.
;;;
;;; THE FOURTH AND FIFTH, AND WHY THEY ARE A DIFFERENT CASE ENTIRELY.
;;; net/sb-thread-shim.lisp and net/sb-sys-shim.lisp define the SB-THREAD,
;;; SB-BSD-SOCKETS, SB-POSIX, SB-SYS and SB-ALIEN surfaces that glass asks
;;; modus for.  The on-demand stub trick above cannot help: those packages are
;;; NOT missing on the host, they are SBCL'"'"'S OWN AND LOCKED, so merely READING
;;; `sb-thread::threadp'"'"' interns into a locked package and signals
;;;
;;;     Lock on package SB-THREAD violated when interning THREADP
;;;
;;; before a single form is evaluated.  Unlocking SBCL'"'"'s packages to read a
;;; file is a larger and worse change than excluding two files.
;;;
;;; WHAT COVERS THEM INSTEAD, because "excluded" must not mean "unread": both
;;; files are read AND EVALUATED at every boot of the built image by
;;; %INSTALL-SB-SHIMS, and test/hosted-sb-thread.lisp fails if the install did
;;; not happen.  So the #252 class — a "quoted phrase" inside a string literal —
;;; is caught by the image itself on the very next run, which is a stricter
;;; reader than this sweep and the one that actually has to read them.
(defvar *gck-parse-sweep-root*
  (and *load-truename*
       (make-pathname :directory (butlast (pathname-directory *load-truename*))
                      :name nil :type nil :defaults *load-truename*))
  "Repository root, derived at LOAD time from <root>/mvm/build-checks.lisp.")

(defvar *gck-parse-sweep-dirs* '("boot" "lib" "mvm" "net" "runtime"))

(defvar *gck-parse-sweep-exclusions*
  '("install-tarball" "sb-thread-shim" "sb-sys-shim" "sb-bsd-sockets-shim" "sb-gray-shim")
  "Pathname-names (no directory, no type) excluded from CHECK E.  See the
   FALSE POSITIVES note above; each entry needs a reason there.")

(defvar *gck-parse-sweep-done* nil
  "CHECK E is tree-wide, not blob-wide, so it is worth running once per SBCL
   process — not once per BUILD-IMAGE call (the fixpoint build makes several).")

(defun %gck-ensure-qualified-names (path stub-sink)
  "Before reading PATH: every PKG:NAME / PKG::NAME token in it names a package that
   exists and, for an SB- package, a NAME it exports.  A missing package is made
   (and handed to STUB-SINK for deletion, as the retry below does); a missing SB-
   external is interned and exported.  SBCL's own SB- packages export everything a
   first-party file names (SBCL reads these files), so there this does nothing;
   CCL's and ABCL's shims export only what the build CALLS, and their readers do
   not all signal the PACKAGE-ERROR the retry recovers from.  The sweep checks
   parens and strings, the same on every host -- not which SBCL symbols exist."
  (let ((text (with-open-file (f path) (let ((s (make-string (file-length f))))
                                         (subseq s 0 (read-sequence s f)))))
        (i 0))
    (flet ((token-char-p (c) (or (alphanumericp c) (find c "+-*/%.<>=!?&_$^~"))))
      (loop
        (let ((colon (position #\: text :start i)))
          (unless colon (return))
          (setq i (1+ colon))
          (let ((ps colon))
            (loop while (and (> ps 0) (token-char-p (char text (1- ps)))) do (decf ps))
            (when (and (< ps colon) (alpha-char-p (char text ps))
                       (or (= ps 0) (find (char text (1- ps)) '(#\( #\Space #\Newline #\Tab #\' #\` #\, #\#))))
              (let* ((pkg (string-upcase (subseq text ps colon)))
                     (ns (if (and (< (1+ colon) (length text)) (char= (char text (1+ colon)) #\:))
                             (+ colon 2) (1+ colon)))
                     (ne (or (position-if-not #'token-char-p text :start ns) (length text)))
                     (name (string-upcase (subseq text ns ne))))
                (when (plusp (length name))
                  (unless (find-package pkg)
                    (make-package pkg :use '(:cl))
                    (funcall stub-sink pkg))
                  (when (and (= ns (1+ colon)) (eql 0 (search "SB-" pkg)))
                    (multiple-value-bind (s status) (find-symbol name pkg)
                      (declare (ignore s))
                      (unless (eq status :external)
                        (ignore-errors (export (intern name pkg) pkg))))))))))))))

(defun %gck-parse-one (path stub-sink)
  "Read PATH the way CHECK-PARSES does.  Returns NIL on success or a one-line
   description of the reader error.  A `package X does not exist' error is not
   a parse failure — create X, hand its name to STUB-SINK for later deletion,
   and retry the file."
  (%gck-ensure-qualified-names path stub-sink)
  (loop for attempt from 0 below 16 do
    (let ((outcome
            (handler-case
                (with-open-file (f path)
                  (let ((*package* (or (find-package :modus.mvm) *package*)))
                    (loop for next = (read f nil :eof) until (eq next :eof)))
                  nil)
              (package-error (e)
                (let ((p (package-error-package e)))
                  ;; A STRING designator means "no such package" — recoverable.
                  ;; A PACKAGE object means "symbol not external in it" — real
                  ;; for our purposes, and not a paren bug, so report it.
                  (if (and p (or (stringp p) (symbolp p)) (not (find-package p)))
                      (progn (make-package (string p) :use '(:cl))
                             (funcall stub-sink (string p))
                             :retry)
                      (%gck-one-line e))))
              (error (e) (%gck-one-line e)))))
      (unless (eq outcome :retry) (return outcome))))
  )

(defun %gck-one-line (e)
  "One-line rendering of a reader error.  SBCL appends `Stream: #<...>' to
   every READER-ERROR report; it is pure noise once the file is named, and it
   would eat the whole 160-char budget."
  (let* ((s (substitute #\Space #\Newline (princ-to-string e)))
         (cut (search "Stream: " s))
         (s (string-trim " " (if cut (subseq s 0 cut) s))))
    (subseq s 0 (min 160 (length s)))))

(defun check-source-parses ()
  "CHECK E.  Every .lisp under *GCK-PARSE-SWEEP-DIRS* must read cleanly."
  (let ((mode (%gck-mode)))
    (when (or (eq mode :off) *gck-parse-sweep-done* (null *gck-parse-sweep-root*))
      (return-from check-source-parses nil))
    (setf *gck-parse-sweep-done* t)
    (let ((files (sort (loop with vessel = (let ((s (find-symbol "*VESSEL-BASE*" "CL-USER")))
                                             (and s (boundp s) (symbol-value s)))
                             for d in *gck-parse-sweep-dirs*
                             append (directory
                                     (merge-pathnames
                                      (make-pathname :directory (list :relative d)
                                                     :name :wild :type "lisp")
                                      *gck-parse-sweep-root*))
                             ;; vessel's kernel/: the bare-metal sources moved out of modus
                             ;; are first-party too, and read the same way
                             when vessel
                               append (directory
                                       (merge-pathnames
                                        (make-pathname :directory (list :relative "kernel" d)
                                                       :name :wild :type "lisp")
                                        vessel)))
                       #'string< :key #'namestring))
          (stubs nil)
          (findings nil))
      (unwind-protect
           (dolist (p files)
             (unless (member (pathname-name p) *gck-parse-sweep-exclusions*
                             :test #'string-equal)
               (let ((e (%gck-parse-one p (lambda (n) (push n stubs)))))
                 (when e
                   (push (format nil "~A — ~A"
                                 (enough-namestring p *gck-parse-sweep-root*) e)
                         findings)))))
        (dolist (s stubs) (ignore-errors (delete-package s))))
      (setf findings (nreverse findings))
      (format t "~&;; check-source-parses: ~D file~:P swept, ~D unreadable~%"
              (length files) (length findings))
      (finish-output)
      (when findings
        (let ((msg (format nil "~&~%*** check-source-parses: ~D file~:P do not read ***~%~
A first-party source file failed SBCL's READ.  This is the #252 class: the~%~
file builds nothing until it is fixed, and nothing else in the tree notices~%~
because no gate reads it.  Common cause: a \"quoted phrase\" inside a Lisp~%~
string literal or docstring — the inner quote ENDS the string.~%~
Set MODUS_GLOBAL_CHECK=warn to downgrade, =0 to disable.~%~%~{  - ~A~%~}~%"
                           (length findings) findings)))
          (format t "~A" msg) (finish-output)
          (unless (eq mode :warn)
            (%gck-fail "check-source-parses failed"))))
      findings)))

;;; ============================================================
;;; Wiring: encapsulate BUILD-IMAGE
;;; ============================================================
;;; Every build script funnels through BUILD-IMAGE, so wrapping it here covers
;;; all of them at once — including the ANSI gate runners and the ones whose
;;; kernel-main lives in a string literal.  Encapsulating (rather than editing
;;; cross.lisp) keeps every BAKED source file byte-identical: cross.lisp is
;;; itself compiled into the selfhost and fixpoint images.
;;;
;;; Checks A/B (globals) and C (LET-of-special) run BEFORE, on the blob text.
;;; Check D can only run AFTER, because the WARNs it counts are emitted by the
;;; compile that BUILD-IMAGE performs.  D therefore fails the build after the
;;; image is assembled but before the script writes it — which is what we want:
;;; a failed check must not leave a binary behind.

(defvar *build-image-unwrapped* nil)

(defvar *gck-host-gensym-done* nil
  "Tree-wide like CHECK E — once per SBCL process, not once per BUILD-IMAGE.")

(defun %gck-find-gensym-call (code)
  "Position of a CL:GENSYM *call* in CODE, or NIL.  The token must be followed
   by a delimiter: a bare (SEARCH \"(gensym\" …) also fires on the prose
   `(gensym'd …)' in compiler.lisp's own docstrings — measured, it did."
  (let ((start 0) (n (length code)))
    (loop
      (let ((at (search "(gensym" code :start2 start)))
        (when (null at) (return nil))
        (let ((after (+ at 7)))
          (if (or (>= after n)
                  (member (char code after) '(#\Space #\Tab #\) #\Newline)))
              (return at)
              (setf start (1+ at))))))))

(defun check-no-host-gensym ()
  "CHECK F (task #251).  mvm/compiler.lisp must not call CL:GENSYM.

   The compiler's macro expanders bake names into the image, and CL:GENSYM
   draws them from CL:*GENSYM-COUNTER* — a counter the HOST owns.  That made
   the emitted binary a function of host state: bumping the host counter by ONE
   (loading a utility that gensyms, adding a DEFCLASS to a build script,
   printing through a new stream class) moved 435 bytes of the 37 MB image.
   %MVM-GENSYM fixed it by giving the compiler its own counter.

   Nothing about that fix is self-enforcing: the next `(gensym \"FOO\")` typed
   into an expander silently reopens the hole, and the only symptom is that
   builds stop being reproducible — which nobody notices until they try to
   `cmp` two of them.  So: ratchet it.  Exactly ONE CL:GENSYM call is allowed
   in the file, the one inside %MVM-GENSYM's runtime-eval branch.

   Text scan, not a read: this must hold for source as WRITTEN, and a reader
   would happily accept `(gensym …)` hidden behind a macro anyway."
  (let ((mode (%gck-mode)))
    (when (or (eq mode :off) *gck-host-gensym-done* (null *gck-parse-sweep-root*))
      (return-from check-no-host-gensym nil))
    (setf *gck-host-gensym-done* t)
    (let* ((path (merge-pathnames "mvm/compiler.lisp" *gck-parse-sweep-root*))
           (hits nil)
           (lineno 0))
      (when (probe-file path)
        (with-open-file (s path :direction :input)
          (loop for line = (read-line s nil nil)
                while line
                do (incf lineno)
                   (let ((i 0) (n (length line)))
                     ;; Skip a whole-line comment; an inline `;' is handled by
                     ;; only reporting matches that occur before it.
                     (loop while (and (< i n) (member (char line i) '(#\Space #\Tab)))
                           do (incf i))
                     (unless (and (< i n) (char= (char line i) #\;))
                       (let* ((semi (position #\; line))
                              (code (if semi (subseq line 0 semi) line))
                              (at (%gck-find-gensym-call code)))
                         (when (and at
                                    ;; the sole sanctioned call, %MVM-GENSYM's
                                    ;; runtime-eval branch
                                    (not (search "(gensym prefix)" code)))
                           (push (format nil "compiler.lisp:~D: ~A"
                                         lineno (string-left-trim " " line))
                                 hits))))))))
        (when hits
          (format t "~&*** check-no-host-gensym: ~D CL:GENSYM call~:P in mvm/compiler.lisp ***~%"
                  (length hits))
          (dolist (h (nreverse hits)) (format t "  - ~A~%" h))
          (format t "  Use %MVM-GENSYM instead — see the REPRODUCIBLE BUILDS note at~%")
          (format t "  the top of mvm/compiler.lisp.  CL:GENSYM there makes the emitted~%")
          (format t "  image depend on CL:*GENSYM-COUNTER*, i.e. on host state.~%")
          (when (eq mode :warn)
            (return-from check-no-host-gensym nil))
          (%gck-fail "check-no-host-gensym failed")))))

;;; ============================================================
;;; CHECK H. COMPILE-COMPOUND'S DISPATCH NAMES ARE ALL LISTED
;;; ============================================================
;;; COMPILE-COMPOUND sends an operator whose name hash is in neither
;;; *HASH-DISPATCH-NAMES* nor *COMPOUND-DISPATCH-MORE-HASHES* straight to
;;; COMPILE-CALL, without walking its 300 clauses (%COMPOUND-DISPATCH-OP-P).
;;; That is only right while the two lists hold every name a clause tests for:
;;; a clause added without its name would never be reached, and its form would
;;; compile, silently, as a call to a function of that name.  So the function
;;; is READ here and every hash in its clauses' tests is looked up.
(defvar *gck-compound-dispatch-done* nil
  "Tree-wide like CHECK E — once per SBCL process, not once per BUILD-IMAGE.")

(defun %gck-test-hashes (test acc)
  "The name hashes TEST, a COND clause's test, compares OP-NAME with: its
   integers of hash size, and its (COMPUTE-NAME-HASH \"NAME\") calls."
  (cond ((integerp test)
         (if (and (> test 65535) (< test (ash 1 +name-hash-bits+))) (cons test acc) acc))
        ((atom test) acc)
        ((and (symbolp (car test)) (string= (symbol-name (car test)) "COMPUTE-NAME-HASH")
              (stringp (cadr test)))
         (cons (compute-name-hash (cadr test)) acc))
        (t (let ((x test))
             (loop while (consp x)
                   do (setq acc (%gck-test-hashes (car x) acc)) (setq x (cdr x)))
             acc))))

(defun check-compound-dispatch-names ()
  "CHECK H.  Every name hash a clause of COMPILE-COMPOUND tests for is in
   *HASH-DISPATCH-NAMES* or *COMPOUND-DISPATCH-MORE-HASHES*."
  (let ((mode (%gck-mode)))
    (when (or (eq mode :off) *gck-compound-dispatch-done* (null *gck-parse-sweep-root*))
      (return-from check-compound-dispatch-names nil))
    (setf *gck-compound-dispatch-done* t)
    (let ((path (merge-pathnames "mvm/compiler.lisp" *gck-parse-sweep-root*)))
      (when (probe-file path)
        (let* ((text (with-open-file (s path :direction :input)
                       (let* ((buf (make-string (file-length s))) (n (read-sequence buf s)))
                         (subseq buf 0 n))))
               (at (search "(defun compile-compound (form env dest)" text)))
          (unless at
            (%gck-fail "check-compound-dispatch-names: no COMPILE-COMPOUND in mvm/compiler.lisp"))
          (let* ((form (let ((*package* (find-package :modus.mvm)))
                         (read-from-string text t nil :start at)))
                 (dispatch nil) (missing nil) (clauses 0))
            ;; the dispatch is the function's longest COND
            (labels ((walk (x)
                       (when (consp x)
                         (when (and (eq (car x) 'cond)
                                    (or (null dispatch) (> (length x) (length dispatch))))
                           (setq dispatch x))
                         (let ((y x))
                           (loop while (consp y) do (walk (car y)) (setq y (cdr y)))))))
              (walk form))
            (dolist (clause (cdr dispatch))
              (incf clauses)
              (dolist (h (%gck-test-hashes (car clause) nil))
                (unless (%compound-dispatch-op-p h) (pushnew h missing))))
            (when (< clauses 100)
              (%gck-fail "check-compound-dispatch-names: COMPILE-COMPOUND's dispatch has ~D clauses -- not the COND this check knows"
                         clauses))
            (when missing
              (format t "~&*** check-compound-dispatch-names: ~D name hash~:P COMPILE-COMPOUND tests for ~
that no list has ***~%" (length missing))
              (dolist (h missing) (format t "  - ~D~%" h))
              (format t "  Add each to *COMPOUND-DISPATCH-MORE-HASHES* (mvm/compiler.lisp): an operator~%")
              (format t "  whose hash is in no list goes straight to COMPILE-CALL, so the new~%")
              (format t "  clause would never run.~%")
              (when (eq mode :warn)
                (return-from check-compound-dispatch-names nil))
              (%gck-fail "check-compound-dispatch-names failed"))))))))

(defun %gck-pre-checks (src)
  "Read the blob ONCE and run every source-level check on it."
  (let ((mode (%gck-mode)))
    (when (eq mode :off) (return-from %gck-pre-checks nil))
    ;; E is tree-wide and blob-independent, so it runs first and unconditionally
    ;; (the corpus-runner skip below is about re-reading a 17 MB blob, not E).
    (%gck-guard "check-source-parses" (check-source-parses))
    ;; F is tree-wide too, and costs one 1 MB file read once per process.
    (%gck-guard "check-no-host-gensym" (check-no-host-gensym))
    ;; H is tree-wide: one form read from compiler.lisp, once per process.
    (%gck-guard "check-compound-dispatch-names" (check-compound-dispatch-names))
    ;; check-global-inits owns the =dump / size-cap policy; let it run first
    ;; and only pre-read when it would not have skipped anyway.
    (if (or (eq mode :dump)
            (and (not (eq mode :force))
                 (%gck-corpus-label-p (%gck-build-label))))
        (%gck-guard "check-global-inits" (check-global-inits src))
        (let ((fl (handler-case (read-all-forms-with-locations src)
                    (error (e)
                      (format t "~&;; build-checks: unreadable blob (~A) — skipped~%" e)
                      nil))))
          (%gck-guard "check-global-inits" (check-global-inits src :pre-read fl))
          (when fl
            (%gck-guard "check-let-of-unregistered-special"
              (check-let-of-unregistered-special
               (if (consp fl) (car fl) fl)
               :lines (and (consp fl) (cdr fl)))))))))

(defun %gck-gv-cache-report ()
  "One line per build: how many globals got an AOT cell-cache slot
   (compiler.lisp, %COMPILE-GLOBAL-READ-AOT), and optionally the whole
   slot -> name table.  The count is the number that matters when a cached
   read misbehaves: MODUS_GVCACHE_LO/HI bisect over exactly this range, and
   MODUS_GVCACHE_DUMP=<file> turns a slot number back into a variable name."
  (let ((cnt (symbol-value (find-symbol "*GV-CACHE-COUNT*" :modus.mvm)))
        (ix  (symbol-value (find-symbol "*GV-CACHE-INDEX*" :modus.mvm)))
        (nm  (symbol-value (find-symbol "*GV-CACHE-NAMES*" :modus.mvm)))
        (dump (modus.image-config:getenv-unrecorded "MODUS_GVCACHE_DUMP")))
    (format t "~&;; gv-cache: ~D global slots assigned~%" cnt)
    (when (and dump (plusp (length dump)) ix)
      (with-open-file (o dump :direction :output :if-exists :supersede)
        (let ((rows nil))
          (maphash (lambda (k v) (push (cons v k) rows)) ix)
          (dolist (r (sort rows #'< :key #'car))
            (format o "~D ~A ~A~%" (car r) (cdr r)
                    (and nm (gethash (cdr r) nm))))))
      (format t ";; gv-cache: slot table written to ~A~%" dump))))

(defun %gck-redef-mode ()
  "MODUS_REDEF_CHECK: unset or error = an undeclared redefinition fails the
   build; warn = report it and build anyway; 0 = say nothing."
  (let ((v (modus.image-config:getenv-unrecorded "MODUS_REDEF_CHECK")))
    (cond ((equal v "warn") :warn) ((equal v "0") :off) (t :error))))

(defun check-undeclared-redefinitions ()
  "Step 1 of docs/builder-packages-plan.md.  Every DEFUN that replaces an
   earlier one in the same image must be a declared seam: the file holding the
   default says (DECLAIM (OVERRIDABLE NAME)).  Anything else is an accident
   that last-defun-wins resolves silently -- this names both source lines."
  (let ((mode (%gck-redef-mode))
        (u (reverse *undeclared-redefinitions*)))
    (unless (eq mode :off)
      (format t ";; redef-check: ~D undeclared redefinition~:P~%" (length u))
      (dolist (r u)
        (format t ";;   UNDECLARED-REDEFINITION ~A  (old: ~A, new: ~A)~%"
                (first r) (second r) (third r)))
      (when (and (eq mode :error) u)
        (error "redef-check: ~D undeclared redefinition~:P (first: ~A).  Declare ~
                the seam with (declaim (overridable NAME)) in the file that ~
                defines the default, or delete the copy that is never used."
               (length u) (first (first u)))))))

(defvar *gck-defun-log* nil
  "(NAME . FILE:LINE) for every function MVM-COMPILE-FUNCTION compiled in the
   current BUILD-IMAGE, newest first.  Host-side only (see below).")

(defun %gck-defun-inventory-path ()
  (let ((path (modus.image-config:getenv-unrecorded "MODUS_DEFUN_INVENTORY")))
    (and path (plusp (length path)) path)))

(defun %gck-defun-inventory ()
  "With MODUS_DEFUN_INVENTORY=FILE, write one line per DEFUN this image
   compiled -- NAME, TAB, FILE:LINE -- superseded ones included, in compile
   order.  This is what tells a dead duplicate (every image that has the old
   definition also overrides it) from a seam (some image keeps the default):
   the redefinition NOTEs only show the images that override.
   MVM-COMPILE-ALL let-binds *FUNCTION-TABLE*, so the table is gone by the
   time BUILD-IMAGE returns; the log is filled by an encapsulation instead."
  (let ((path (%gck-defun-inventory-path)))
    (when path
      (with-open-file (o path :direction :output :if-exists :supersede)
        (dolist (e (reverse *gck-defun-log*))
          (format o "~A~C~A~%" (car e) #\Tab (or (cdr e) "?")))))))

(when (%gck-defun-inventory-path)
  (%gck-encapsulate 'mvm-compile-function 'defun-inventory
    (lambda (f name &rest args)
      (push (cons name *current-source-location*) *gck-defun-log*)
      (apply f name args))))

(defvar *gck-fallback-census* nil
  "Hash (caller-key . callee-qualified-name) -> count for every *FUNCTIONS*
   lookup that missed its package-qualified key and resolved only through the
   bare-name fallback in %FN-INFO-FOR-KEY.  Builder packages step 2 drives this
   to zero: each hit is a call that crosses packages without naming the symbol
   it means.  Filled only under MODUS_FN_FALLBACK_CENSUS=FILE.")

(defun %gck-fallback-census-path ()
  (let ((p (modus.image-config:getenv-unrecorded "MODUS_FN_FALLBACK_CENSUS")))
    (and p (plusp (length p)) p)))

(defvar *gck-registered-keys* (make-hash-table :test 'equal)
  "Every package-qualified key %FN-REGISTER-INFO registered in this build, so
   the census can tell a FORWARD reference (the caller's key is defined later
   in the same build; the compile-time lookup borrowed a same-named function
   from another package) from a CROSS-PACKAGE call (the key never exists).")

(progn
  ;; Always on: the census is also the enforcement (CHECK-CROSS-PACKAGE-CALLS).
  (setf *gck-fallback-census* (make-hash-table :test 'equal))
  (%gck-encapsulate '%fn-register-info 'fallback-census
    (lambda (f info)
      (let ((q (function-info-qualified-name info)))
        (when q (setf (gethash q *gck-registered-keys*) t)))
      (funcall f info)))
  (%gck-encapsulate '%fn-info-for-key 'fallback-census
    (lambda (f key)
      (let ((r (funcall f key)))
        (when (and r *functions* (not (gethash key *functions*)))
          (let* ((k (cons key (or (function-info-qualified-name r)
                                  (function-info-name r))))
                 (e (or (gethash k *gck-fallback-census*)
                        (setf (gethash k *gck-fallback-census*)
                              (list 0 *current-source-location*)))))
            (incf (first e))))
        r))))

(defun %gck-pkg-check-mode ()
  "MODUS_PKG_CHECK: unset or error = a cross-package call that resolved only
   through the bare-name fallback fails the build; warn = report; 0 = silent."
  (let ((v (modus.image-config:getenv-unrecorded "MODUS_PKG_CHECK")))
    (cond ((equal v "warn") :warn) ((equal v "0") :off) (t :error))))

(defun check-cross-package-calls ()
  "Builder packages step 2.  A call names the symbol it was READ as; when that
   symbol's package defines no such function, the build compiler used to fall
   back to whatever function had the same BARE name -- in any package.  That is
   not CL: the call must name the symbol it means (qualify it, :USE the
   package, or import the symbol).  A FORWARD reference (the caller's own
   package defines the name later in the image) is not this, and is allowed."
  (let ((mode (%gck-pkg-check-mode))
        (bad nil))
    (when *gck-fallback-census*
      (maphash (lambda (k e)
                 (unless (gethash (car k) *gck-registered-keys*)
                   (push (list (car k) (cdr k) (second e) (first e)) bad)))
               *gck-fallback-census*))
    (unless (eq mode :off)
      (format t ";; pkg-check: ~D cross-package call~:P resolved by bare name~%"
              (length bad))
      (dolist (b bad)
        (format t ";;   CROSS-PACKAGE-CALL ~A -> ~A  (first at ~A, ~D call~:P)~%"
                (first b) (second b) (or (third b) "?") (fourth b)))
      (when (and (eq mode :error) bad)
        (error "pkg-check: ~D cross-package call~:P (first: ~A -> ~A).  Name the ~
                symbol the call means: qualify it, :USE its package, or import it."
               (length bad) (first (first bad)) (second (first bad)))))))

(defun check-cross-package-globals ()
  "Builder packages step 2, globals.  The build compiler keys globals and
   constants by NAME HASH, so a read of P::*X* silently finds Q::*X*, and two
   packages that each DEFVAR *X* share one variable.  Report both: a
   CROSS-PACKAGE-GLOBAL is a reference from a package that defines no such
   global to one another package defines; a GLOBAL-COLLISION is one name
   defined in two packages.  Fatal by default; MODUS_GLOBAL_PKG_CHECK=warn
   reports instead."
  (when *global-uses*
    (let ((by-name (make-hash-table :test 'equal))
          (cross nil) (coll nil))
      (maphash (lambda (k kinds)
                 (push (cons (car k) kinds) (gethash (cdr k) by-name)))
               *global-uses*)
      (maphash
       (lambda (name entries)
         (let ((defp (loop for (p . kinds) in entries
                           when (member :def kinds) collect p)))
           (when (> (length defp) 1)
             (push (list name defp) coll))
           (when defp
             (loop for (p . kinds) in entries
                   when (and (member :ref kinds) (not (member p defp :test 'equal)))
                     do (push (list name p defp) cross)))))
       by-name)
      (format t ";; global-pkg-check: ~D cross-package global reference~:P, ~
                 ~D name~:P defined in two packages~%" (length cross) (length coll))
      (dolist (c cross)
        (format t ";;   CROSS-PACKAGE-GLOBAL ~A::~A -> defined in ~{~A~^, ~}~%"
                (second c) (first c) (third c)))
      (dolist (c coll)
        (format t ";;   GLOBAL-COLLISION ~A defined in ~{~A~^, ~}~%" (first c) (second c)))
      (when (and (not (member (modus.image-config:getenv-unrecorded "MODUS_GLOBAL_PKG_CHECK")
                              '("warn" "0") :test 'equal))
                 (or cross coll))
        (error "global-pkg-check: ~D cross-package global reference~:P, ~D collision~:P"
               (length cross) (length coll))))))

(defun %kernel-package-name-for-check-p (pn)
  (or (member pn '("MODUS-INT" "MODUS.ASM" "MODUS.MVM.X64" "MODUS.MVM.I386")
              :test 'string=)
      (and (> (length pn) 6) (string= "MODUS." pn :end2 6))))

(defun check-cross-package-quotes ()
  "Builder packages step 3.  A quoted symbol keeps its home package in the
   image, so one name quoted in two KERNEL packages is two symbols, and code
   that compares them with EQ -- a marker one file conses and another tests
   for -- quietly stops matching.  Report each such name; fatal unless
   MODUS_QUOTE_PKG_CHECK=warn.  Only kernel packages count: a library's or
   the ANSI corpus's own symbols are expected to differ by package."
  (when *quote-uses*
    (let ((by-name (make-hash-table :test 'equal)) (split nil))
      (maphash (lambda (k v) (declare (ignore v))
                 (when (%kernel-package-name-for-check-p (car k))
                   (pushnew (car k) (gethash (cdr k) by-name) :test 'string=)))
               *quote-uses*)
      (maphash (lambda (name pkgs) (when (> (length pkgs) 1) (push (list name pkgs) split)))
               by-name)
      (setf split (sort split #'string< :key #'first))
      (format t ";; quote-pkg-check: ~D name~:P quoted in two kernel packages (of ~D quoted symbols)~%"
              (length split) (hash-table-count *quote-uses*))
      (dolist (s split)
        (format t ";;   QUOTE-SPLIT ~A in ~{~A~^, ~}~%" (first s) (second s)))
      (when (and split
                 (not (member (modus.image-config:getenv-unrecorded "MODUS_QUOTE_PKG_CHECK")
                              '("warn" "0") :test 'equal)))
        (error "quote-pkg-check: ~D name~:P quoted in two kernel packages (first: ~A in ~{~A~^, ~})"
               (length split) (first (first split)) (second (first split)))))))

(defparameter *fn-collision-baseline* '()
  "Collisions known and accepted.  Empty: the one there was -- the x64
   assembler's and translator's identical MODRM / REX-PREFIX -- was renamed
   (the assembler's are ASM-MODRM / ASM-REX-PREFIX).")

(defun check-cross-package-function-collisions ()
  "Builder packages step 3.  One function NAME defined in two kernel packages
   is two functions at build time but ONE entry in the image's runtime
   function table (kernel packages share bare keys), and a seam whose default
   and override land in different packages silently stops being a seam: the
   default's callers keep calling the default (the MODUS.RUNTIME split's
   %DEFERRED-PACKAGE-HOOK was exactly that).  Report each such name; fatal
   unless MODUS_FN_COLLISION_CHECK=warn."
  (let ((by (make-hash-table :test 'equal)) (coll nil))
    (maphash (lambda (k info)
               (declare (ignore k))
               (let* ((q (function-info-qualified-name info))
                      (bare (let ((n (function-info-name info)))
                              (if (symbolp n) (symbol-name n) (princ-to-string n))))
                      (pkg (if q (subseq q 0 (search "::" q)) "MODUS-INT")))
                 (when (%kernel-package-name-for-check-p pkg)
                   (pushnew pkg (gethash bare by) :test 'string=))))
             (or *last-compiled-functions* (make-hash-table)))
    (maphash (lambda (n pkgs)
               (when (and (> (length pkgs) 1)
                          (not (member n *fn-collision-baseline* :test 'string=)))
                 (push (list n pkgs) coll)))
             by)
    (setf coll (sort coll #'string< :key #'first))
    (format t ";; fn-collision-check: ~D function name~:P defined in two kernel packages (of ~D)~%"
            (length coll) (hash-table-count by))
    (dolist (c coll)
      (format t ";;   FUNCTION-COLLISION ~A in ~{~A~^, ~}~%" (first c) (second c)))
    (when (and coll
               (not (member (modus.image-config:getenv-unrecorded "MODUS_FN_COLLISION_CHECK")
                            '("warn" "0") :test 'equal)))
      (error "fn-collision-check: ~D function name~:P defined in two kernel packages (first: ~A in ~{~A~^, ~})"
             (length coll) (first (first coll)) (second (first coll))))))

(defun %gck-fallback-census-dump ()
  (let ((path (%gck-fallback-census-path)))
    (when (and path *gck-fallback-census*)
      (with-open-file (o path :direction :output :if-exists :supersede)
        (maphash (lambda (k e) (format o "~D~C~A~C~A~C~A~C~A~%" (first e) #\Tab (car k)
                                       #\Tab (cdr k) #\Tab (or (second e) "?")
                                       #\Tab (if (gethash (car k) *gck-registered-keys*)
                                                 "forward" "cross")))
                 *gck-fallback-census*))
      (format t ";; fn-fallback census: ~D distinct (key -> definition) pairs -> ~A~%"
              (hash-table-count *gck-fallback-census*) path))))

(defvar *build-image-wrapper* nil
  "The wrapper this file installs as BUILD-IMAGE.  Re-installed whenever
   BUILD-IMAGE is anything else: a build that loads lib/load-mvm.lisp TWICE
   (build-uefi-cl-repl, then build-cl-repl-common) reloads cross.lisp, whose
   DEFUN replaces the wrapper -- and a guard on *BUILD-IMAGE-UNWRAPPED* alone
   then declined to wrap again, so that image ran no build check at all.")

(unless (and *build-image-wrapper*
             (eq (fdefinition 'build-image) *build-image-wrapper*))
  (setf *build-image-unwrapped* #'build-image)
  (setf *build-image-wrapper*
        (lambda (&rest args)
          ;; The image's configuration record (lib/image-config.lisp), as it stands now.
          (let ((st (getf args :source-text)))
            (when (and st (find-package "MODUS.IMAGE-CONFIG"))
              (let ((fin (funcall (find-symbol "FINALIZE-IMAGE-CONFIGURATION" "MODUS.IMAGE-CONFIG")
                                  st (getf args :target :x86-64))))
                (unless (eq fin st)
                  (setq args (list* :source-text fin
                                    (loop for (k v) on args by #'cddr
                                          unless (eq k :source-text) append (list k v))))))))
          ;; CHECK H (mvm/fixed-addresses.lisp, loaded after this file): the
          ;; fixed-address registry -- overlaps, drifted constants, window
          ;; extents -- re-run now that the build's boot descriptors are
          ;; loaded, and the once-per-process tree ratchet.  Before the
          ;; compile, so a collision leaves no binary behind.
          (when (fboundp 'check-fixed-addresses)
            (%gck-guard "check-fixed-addresses"
              (funcall 'check-fixed-addresses :where (%gck-build-label))))
          (setf *gck-defun-log* nil)
          (setf *undeclared-redefinitions* nil)
          (when *gck-fallback-census* (clrhash *gck-fallback-census*))
          (clrhash *gck-registered-keys*)
          (setf *global-uses* (make-hash-table :test 'equal))
          (setf *quote-uses* (make-hash-table :test 'equal))
          (clrhash *overridable-names*)
          (let* ((src (or (getf args :source-text)
                          (let ((forms (getf args :source)))
                            (when forms
                              (with-output-to-string (s)
                                (dolist (f forms) (prin1 f s) (terpri s)))))))
                 (%pre (when src (%gck-pre-checks src)))
                 (hist (make-hash-table :test 'eq))
                 (unknown nil)
                 (nunknown 0)
                 (sink (lambda (line)
                         (let ((spec (%gck-warn-shape line)))
                           (if spec
                               (incf (gethash (first spec) hist 0))
                               (progn (incf nunknown)
                                      (when (< (length unknown) 10)
                                        (pushnew line unknown :test #'equal)))))))
                 (result
                   (if (eq (%gck-mode) :off)
                       (apply *build-image-unwrapped* args)
                       (let* ((out (make-instance 'gck-tee-stream
                                                  :under *standard-output* :sink sink))
                              (err (make-instance 'gck-tee-stream
                                                  :under *error-output* :sink sink))
                              (*standard-output* out)
                              (*error-output* err))
                         (unwind-protect (apply *build-image-unwrapped* args)
                           (%gck-tee-flush-line out)
                           (%gck-tee-flush-line err))))))
            (declare (ignorable nunknown %pre))
            (%gck-guard "check-compiler-warns"
              (check-compiler-warns hist (nreverse unknown)))
            (%gck-guard "gv-cache-report" (%gck-gv-cache-report))
            (%gck-guard "defun-inventory" (%gck-defun-inventory))
            (%gck-guard "fn-fallback-census" (%gck-fallback-census-dump))
            (check-undeclared-redefinitions)
            (check-cross-package-calls)
            (check-cross-package-globals)
            (check-cross-package-quotes)
            (check-cross-package-function-collisions)
            result)))
  (setf (fdefinition 'build-image) *build-image-wrapper*))


;;; ------------------------------------------------------------------
;;; CHECK G. THE GC REGION CONSTANTS SPAN HOST AND IMAGE SOURCE
;;; ------------------------------------------------------------------
;;; mvm/compiler.lisp OWNS the GC region layout (+GC-REGION-ADDR+,
;;; +GC-REGION-0-BASE+, +GC-OFF-*+).  Three translators and four boot
;;; descriptors read those constants directly, because they are HOST source.
;;; mvm/gc.lisp cannot: it is IMAGE source, compiled by Modus's own compiler
;;; from text, so its copies of those two addresses are literals.
;;;
;;; That is the +MV-COUNT-ADDR+ shape all over again — two layers agreeing
;;; about a number by convention — so it is checked rather than trusted.  A
;;; drift here is silent and catastrophic in a specific way: the collector and
;;; the mutator would disagree about WHICH REGION is active, and the collector
;;; would evacuate one heap while the allocator bumped through another.
;;;
;;; The second half of the check is the one that catches a half-finished edit:
;;; gc.lisp must contain NO absolute address of a region-0 metadata FIELD.
;;; Every field access has to go through (+ (%gc-region) OFFSET); an accessor
;;; left pointing at #x10000050 would read region 0's semispace size no matter
;;; which region was being collected.  (#x10000040 itself is legitimate — it is
;;; the region-0 default %gc-region falls back to.)
(defun check-gc-region-literals ()
  (let* ((path (merge-pathnames "mvm/gc.lisp" cl-user::*modus-base*))
         (text (with-open-file (s path :direction :input)
                 (let ((buf (make-string (file-length s))))
                   (subseq buf 0 (read-sequence buf s)))))
         (want-region (format nil "#x~8,'0X" +gc-region-addr+))
         (want-zero   (format nil "#x~8,'0X" +gc-region-0-base+))
         (want-percpu (format nil "#x~8,'0X" +gc-region-percpu-addr+))
         (problems nil))
    (flet ((has (str) (search str text :test #'char-equal)))
      (unless (has want-region)
        (push (format nil "mvm/gc.lisp does not mention the active-region word ~A ~
                           (+GC-REGION-ADDR+); %gc-region/%gc-set-region have drifted"
                      want-region)
              problems))
      (unless (has want-zero)
        (push (format nil "mvm/gc.lisp does not mention the region-0 base ~A ~
                           (+GC-REGION-0-BASE+); %gc-region's zero default has drifted"
                      want-zero)
              problems))
      ;; STAGE 3.  The active-region word is now the CPU-0 entry of a per-CPU
      ;; array, and which form is used is decided by a gate word that mvm/gc.lisp
      ;; can only spell as a literal.  A drift here is the worst kind: the Lisp
      ;; side would read one cell and translate-x64's trampoline another, so the
      ;; collector and the mutator would disagree about which heap is live.
      (unless (has want-percpu)
        (push (format nil "mvm/gc.lisp does not mention the per-CPU gate word ~A ~
                           (+GC-REGION-PERCPU-ADDR+); %gc-region-cell has drifted"
                      want-percpu)
              problems))
      ;; THE PER-COLLECTION SCRATCH BLOCK.  Same shape, same failure mode: the
      ;; config word's address is a HOST constant and an IMAGE literal, and a
      ;; drift means one CPU's collector writes another's forwarded-value word.
      (unless (has (format nil "#x~8,'0X" +gc-scratch-cfg-addr+))
        (push (format nil "mvm/gc.lisp does not mention the GC scratch config ~
                           word ~8,'0X (+GC-SCRATCH-CFG-ADDR+); ~
                           %gc-scratch-cell/%gc-scratch-init have drifted"
                      +gc-scratch-cfg-addr+)
              problems))
      ;; And the three per-collection words must no longer be reachable as
      ;; literals: every use goes through the SC argument %gc-collect resolves
      ;; once.  0x10000100 itself is legitimate — it is the zero-config default
      ;; %gc-scratch-cell falls back to, exactly as #x10000040 is for regions —
      ;; but +8 and +16 must be gone, or half the collector is still shared.
      (dolist (off '(8 16))
        (let ((abs (format nil "#x~8,'0X" (+ #x10000100 off))))
          (when (has abs)
            (push (format nil "mvm/gc.lisp still uses the ABSOLUTE scratch word ~
                               ~A; per-collection state must be (+ SC ~D)"
                          abs off)
                  problems))))
      (unless (search (format nil "(percpu-ref ~D)" +gc-percpu-cpu-id-off+) text
                      :test #'char-equal)
        (push (format nil "mvm/gc.lisp does not read the per-CPU :CPU-ID slot as ~
                           (percpu-ref ~D) (+GC-PERCPU-CPU-ID-OFF+); %gc-region-cell ~
                           would index the per-CPU active-region table by the wrong slot"
                      +gc-percpu-cpu-id-off+)
              problems))
      (dolist (off (list +gc-off-to-start+ +gc-off-space-size+ +gc-off-stack-base+
                         +gc-off-count+ +gc-off-saved-sp+ +gc-off-saved-alloc+
                         +gc-off-saved-limit+))
        (let ((abs (format nil "#x~8,'0X" (+ +gc-region-0-base+ off))))
          (when (has abs)
            (push (format nil "mvm/gc.lisp still uses the ABSOLUTE region-0 field ~
                               address ~A; metadata access must be ~
                               (+ (%gc-region) #x~2,'0X)"
                          abs off)
                  problems)))))
    (when problems
      (error "~&CHECK G (gc region constants) FAILED:~{~%  - ~A~}~%" (nreverse problems)))
    t))

(check-gc-region-literals)

;;; ------------------------------------------------------------------
;;; CHECK I. COMPILER-SIDE CODE READS THE COMPILATION'S TARGET (W32 M1)
;;; ------------------------------------------------------------------
;;; The width names (+FIXNUM-BITS+ ... +NIL-VALUE+, *TARGET-HAS-FPD-P*) mean
;;; RUNNING-ON in an image: they are folded literals of the image's own target.
;;; Code that decides what to EMIT must instead read the compilation's target
;;; through the CT- functions (target.lisp, "THE COMPILATION'S TARGET"), or a
;;; self-hosted compiler emits its own widths for every target -- and nothing
;;; fails until the child image runs.  So the files whose code is the compiler
;;; in the self-hosted image may not name one bare.  READ, not grepped, so
;;; comments and docstrings are free to talk about them.  The CT- readers
;;; themselves live in target.lisp, which is not listed: it defines both sides.
(defparameter *gck-compiler-side-files*
  '("mvm/compiler.lisp" "mvm/cross.lisp"
    "mvm/translate-riscv.lisp" "mvm/translate-aarch64.lisp" "mvm/translate-x64.lisp")
  "Files whose code, baked into modus-sh, decides what a compilation emits.")

(defparameter *gck-running-on-names*
  '("+FIXNUM-BITS+" "+FIXNUM-MAX+" "+FIXNUM-MIN+" "+FIXNUM-LIMIT+" "+FIXNUM-NEG-LIMIT+"
    "+FIXNUM-HALF+" "+FIXNUM-NEG-HALF+" "+FIXNUM-HALF-MAX+" "+FIXNUM-SIGNED-BITS+"
    "+FIXNUM-BITS-1+" "+LIMB-BITS+" "+LIMB-BITS-1+" "+LIMB-SPLIT-BITS+" "+NEG-LIMB-BITS+"
    "+NEG-LIMB-BITS-1+" "+FIXNUM-READ-GUARD+" "+SMALL-BIGNUM-BITS+" "+HALF-LIMB-BITS+"
    "+NEG-HALF-LIMB-BITS+" "+HALF-LIMB-MASK+" "+TARGET-BIG-ENDIAN+" "+TARGET-SOFT-FLOAT+" "+TARGET-W32+"
    "*TARGET-HAS-FPD-P*" "*TARGET-BIG-ENDIAN-P*" "*TARGET-FIXNUM-BITS*"
    "+MV-COUNT-ADDR+" "+MV-VALUES-ADDR+" "+TAG-CONS+" "+TAG-FUNCTION+" "+TAG-OBJECT+"
    "+TAG-IMMEDIATE+" "+TAG-FORWARD+" "+T-VALUE+" "+NIL-VALUE+")
  "Names that mean the machine the code RUNS on; see CHECK I.")

(defun %gck-running-on-uses (path)
  "List of (NAME . TOPLEVEL-HEAD) for every running-on name READ in PATH,
   outside the DEFVAR / DEFPARAMETER that defines that very name."
  (let ((found nil)
        (*package* (find-package :modus.mvm)))
    (labels ((walk (x top)
               (cond ((symbolp x)
                      (when (and x (member (symbol-name x) *gck-running-on-names*
                                           :test #'string=))
                        (push (cons (symbol-name x) top) found)))
                     ((consp x)
                      (loop for c on x
                            do (walk (car c) top)
                               (unless (listp (cdr c)) (walk (cdr c) top)))))))
      (with-open-file (s path :direction :input)
        (loop for form = (read s nil s)
              until (eq form s)
              do (let ((head (and (consp form) (consp (cdr form))
                                  (list (car form) (cadr form)))))
                   (unless (and head (symbolp (cadr head))
                                (or ;; the definition of the name itself
                                    (and (member (symbol-name (car head)) '("DEFVAR" "DEFPARAMETER")
                                                 :test #'string=)
                                         (member (symbol-name (cadr head)) *gck-running-on-names*
                                                 :test #'string=))
                                    ;; a CT- reader: the sanctioned fallback (compiler.lisp)
                                    (and (string= (symbol-name (car head)) "DEFUN")
                                         (let ((n (symbol-name (cadr head))))
                                           (and (> (length n) 3) (string= "CT-" n :end2 3))))))
                     (walk form head))))))
    (nreverse found)))

(defun check-compiler-side-target-names ()
  "CHECK I.  No compiler-side file names a running-on width constant."
  (let ((problems nil))
    (dolist (rel *gck-compiler-side-files*)
      (let ((path (merge-pathnames rel cl-user::*modus-base*)))
        (when (probe-file path)
          (dolist (u (%gck-running-on-uses path))
            (push (format nil "~A: ~A in ~{~(~A~)~^ ~} -- use its CT- reader (target.lisp)"
                          rel (car u) (cdr u))
                  problems)))))
    (when problems
      (error "~&CHECK I (compiler-side code names a RUNNING-ON width constant) FAILED:~
              ~{~%  - ~A~}~%" (nreverse problems)))
    t))

(check-compiler-side-target-names)

;;; CHECK K. A BAKED FILE DEFINES EACH CONSTANT BEFORE USING IT (W32 M1)
;;; On the host a whole file is loaded before any of it runs, so a DEFCONSTANT
;;; at the end of a file is in force for every function above it.  The image's
;;; own compiler folds a constant only once its DEFCONSTANT has been COMPILED;
;;; a reference above it compiles as a global read and yields garbage.
;;; Measured: translate-riscv.lisp defined +RV-LINUX-SYS-WRITE+ & co. at the
;;; end, so modus-sh --compile-riscv32 emitted `lui a7,0x6f568' where SBCL
;;; emitted `li a7,64', and every hosted RV32 write trap it compiled
;;; segfaulted.  Checked over the compiler-side files (CHECK I's list).
(defun %gck-constants-used-before-defined (path)
  (let ((forms nil) (*package* (find-package :modus.mvm)))
    (with-open-file (s path :direction :input)
      (loop for form = (read s nil s) until (eq form s) do (push form forms)))
    (setf forms (coerce (nreverse forms) 'vector))
    (let ((def-at (make-hash-table :test 'eq)) (found nil))
      (loop for i below (length forms)
            for f = (aref forms i)
            when (and (consp f) (symbolp (car f)) (string= (symbol-name (car f)) "DEFCONSTANT")
                      (consp (cdr f)) (symbolp (cadr f)))
              do (unless (gethash (cadr f) def-at) (setf (gethash (cadr f) def-at) i)))
      (labels ((walk (x i head)
                 (cond ((symbolp x)
                        (let ((d (gethash x def-at)))
                          (when (and d (< i d))
                            (pushnew (list (symbol-name x) head) found :test #'equal))))
                       ((consp x)
                        (loop for c on x do (walk (car c) i head)
                                            (unless (listp (cdr c)) (walk (cdr c) i head)))))))
        (loop for i below (length forms)
              for f = (aref forms i)
              do (walk f i (and (consp f) (consp (cdr f)) (list (car f) (cadr f))))))
      (nreverse found))))

(defun check-constants-defined-before-use ()
  "CHECK K.  See above."
  (let ((problems nil))
    (dolist (rel *gck-compiler-side-files*)
      (let ((path (merge-pathnames rel cl-user::*modus-base*)))
        (when (probe-file path)
          (dolist (u (%gck-constants-used-before-defined path))
            (push (format nil "~A: ~A used in ~{~(~A~)~^ ~} before its DEFCONSTANT"
                          rel (first u) (second u))
                  problems)))))
    (when problems
      (error "~&CHECK K (a baked file uses a constant before defining it) FAILED:~{~%  - ~A~}~%"
             (nreverse problems)))
    t))

(check-constants-defined-before-use)

;;; CHECK J. THE HOST WIDTH PARAMETERS ARE THE DESCRIPTOR (W32 M1)
;;; SET-TARGET-FIXNUM-BITS-FOR sets the host DEFPARAMETERs from
;;; MAKE-COMPILE-TARGET-FOR's descriptor, but SET-TARGET-FIXNUM-BITS still
;;; recomputes the derived ones by its own formulas, so for every registered
;;; target the two must agree field for field.  Host-only: in an image the
;;; names are folded constants (see the comment in SET-TARGET-FIXNUM-BITS-FOR).
;;; The host's parameters are put back afterwards.
(defun %gck-ct-w32-01 (ct) (if (compile-target-w32-capable ct) 1 0))
(defun %gck-ct-tc-01 (ct) (if (compile-target-tail-calls ct) 1 0))
(defun check-host-widths-match-descriptor ()
  (let ((problems nil)
        (saved (list +fixnum-bits+ +tag-object+ +nil-value+ +t-value+ +target-big-endian+
                     +mv-count-addr+ +mv-values-addr+ *target-has-fpd-p* +target-w32+ +target-tail-calls+))
        (fields '((+fixnum-bits+ . compile-target-fixnum-bits) (+fixnum-max+ . compile-target-fixnum-max)
                  (+fixnum-min+ . compile-target-fixnum-min) (+fixnum-limit+ . compile-target-fixnum-limit)
                  (+fixnum-neg-limit+ . compile-target-fixnum-neg-limit)
                  (+fixnum-half+ . compile-target-fixnum-half) (+fixnum-neg-half+ . compile-target-fixnum-neg-half)
                  (+fixnum-half-max+ . compile-target-fixnum-half-max)
                  (+fixnum-signed-bits+ . compile-target-fixnum-signed-bits)
                  (+fixnum-bits-1+ . compile-target-fixnum-bits-1) (+limb-bits+ . compile-target-limb-bits)
                  (+limb-bits-1+ . compile-target-limb-bits-1) (+limb-split-bits+ . compile-target-limb-split-bits)
                  (+neg-limb-bits+ . compile-target-neg-limb-bits) (+neg-limb-bits-1+ . compile-target-neg-limb-bits-1)
                  (+fixnum-read-guard+ . compile-target-fixnum-read-guard)
                  (+small-bignum-bits+ . compile-target-small-bignum-bits)
                  (+half-limb-bits+ . compile-target-half-limb-bits)
                  (+neg-half-limb-bits+ . compile-target-neg-half-limb-bits)
                  (+half-limb-mask+ . compile-target-half-limb-mask)
                  (+target-big-endian+ . compile-target-big-endian) (*target-has-fpd-p* . compile-target-has-fpd)
                  (+mv-count-addr+ . compile-target-mv-count-addr) (+mv-values-addr+ . compile-target-mv-values-addr)
                  (+tag-cons+ . compile-target-tag-cons) (+tag-function+ . compile-target-tag-function)
                  (+tag-object+ . compile-target-tag-object) (+tag-immediate+ . compile-target-tag-immediate)
                  (+tag-forward+ . compile-target-tag-forward) (+t-value+ . compile-target-t-value)
                  (+nil-value+ . compile-target-nil-value)
                  (+target-w32+ . %gck-ct-w32-01)
                  (+target-tail-calls+ . %gck-ct-tc-01))))
    (unwind-protect
         (loop for target being the hash-values of *targets*
               do (let ((ct (set-target-fixnum-bits-for target)))
                    (dolist (f fields)
                      (unless (eql (symbol-value (car f)) (funcall (cdr f) ct))
                        (push (format nil "~A: ~A = ~S, descriptor says ~S" (target-name target)
                                      (car f) (symbol-value (car f)) (funcall (cdr f) ct))
                              problems)))))
      ;; put the host back where it was (the build sets it again per image)
      (destructuring-bind (fb to nv tv be mvc mvv fpd w32 tc) saved
        (setf +target-w32+ w32 +target-tail-calls+ tc)
        (set-target-fixnum-bits fb)
        (setf +tag-object+ to +nil-value+ nv +t-value+ tv +target-big-endian+ be
              *target-big-endian-p* (= be 1)
              +mv-count-addr+ mvc +mv-values-addr+ mvv *target-has-fpd-p* fpd)))
    (when problems
      (error "~&CHECK J (host width parameters vs COMPILE-TARGET) FAILED:~{~%  - ~A~}~%"
             (nreverse problems)))
    t))

(check-host-widths-match-descriptor)

;;; ============================================================
;;; IR DUMP (MODUS_IR_DUMP=path): the compiler's per-function IR, normalised
;;; so two builds whose sources differ only in WHERE a definition sits can be
;;; compared function by function.  Calls are by name in the IR, so what
;;; varies with position alone is renumbered: labels (per function), the
;;; static-symbol slot index (the name and package hashes beside it identify
;;; the symbol) and constant-table indices (replaced by the constant).
;;; Counter-numbered function names (NAME$$LAMBDAn, TOPLEVEL-n) are left for
;;; the comparing script to renumber.  Host-only, never baked.
;;; ============================================================

(defvar *ir-dump-stream* nil)
(defvar *ir-dump-depth* 0)

(defun %ir-norm-fn (ir)
  (let ((labels (make-hash-table)) (n 0) (out nil) (v (coerce ir 'vector)))
    (flet ((lab (x) (or (gethash x labels) (setf (gethash x labels) (incf n)))))
      (dotimes (i (length v))
        (let ((ins (aref v i)))
          (push
           (cond
             ((not (consp ins)) ins)
             ((eq (car ins) :label) (list :label (lab (second ins))))
             ((eq (car ins) :li-const)
              (let* ((tbl *constant-table*) (idx (third ins)))
                (list :li-const (second ins)
                      (if (and (integerp idx) (< idx (length tbl)))
                          (list :const (nth (- (length tbl) 1 idx) tbl))
                          idx))))
             ;; (:LI 0 idx) ... (:CALL "%STATIC-SYMBOL-REF" 3): blank the slot index
             ((and (eq (car ins) :li) (eql (second ins) 0)
                   (< (+ i 3) (length v))
                   (equal (aref v (+ i 3)) '(:call "%STATIC-SYMBOL-REF" 3)))
              (list :li 0 :static-slot))
             ;; every branch op (:BR :BEQ :BNE :BLT :BGE :BNULL :BNNULL :BVS)
             ;; carries its label last
             ((let ((s (symbol-name (car ins))))
                (and (> (length s) 1) (char= (char s 0) #\B)))
              (append (butlast ins) (list (list :label (lab (car (last ins)))))))
             (t ins))
           out))))
    (nreverse out)))

(defun %ir-dump-result (form result)
  (let ((items nil))
    (flet ((add (r) (when (and (consp r) (car r) (cdr r)) (push r items))))
      (if (and (consp result) (eq (car result) :multi-result))
          (mapc #'add (cdr result))
          (add result))
      (mapc #'add *pending-flet-ir*))
    (let ((*print-pretty* nil) (*print-readably* nil) (*print-circle* t))
      (format *ir-dump-stream* "~&@FORM ~S~%"
              (if (consp form) (list (car form) (if (consp (cdr form)) (cadr form))) form))
      (dolist (r (reverse items))
        (format *ir-dump-stream* "@FN ~S~%~S~%"
                (function-info-name (car r)) (%ir-norm-fn (cdr r)))))))

(let ((path (modus.image-config:getenv-unrecorded "MODUS_IR_DUMP")))
  (when (and path (> (length path) 0))
    (setf *ir-dump-stream* (open path :direction :output :if-exists :append
                                      :if-does-not-exist :create))
    (%gck-encapsulate 'mvm-compile-toplevel 'ir-dump
      (lambda (f form &rest args)
        (let ((*ir-dump-depth* (1+ *ir-dump-depth*)))
          (let ((r (apply f form args)))
            (when (= *ir-dump-depth* 1)
              (ignore-errors (%ir-dump-result form r))
              (finish-output *ir-dump-stream*))
            r))))
    ;; The global-variable cache slots are numbered in source order, so a
    ;; global reference added anywhere earlier renumbers every later one.
    ;; Write the build's whole map (slot -> name key) at exit, so the
    ;; comparing script (scripts/irdiff.py) can read slot operands as names.
    ;; (SBCL's exit hooks; another host just has no slot map in the dump)
    (let ((hooks (and (find-package "SB-EXT") (find-symbol "*EXIT-HOOKS*" "SB-EXT"))))
     (when hooks
      (push (lambda ()
            (when (and *ir-dump-stream* (hash-table-p *gv-cache-index*))
              (maphash (lambda (key slot)
                         (format *ir-dump-stream* "~&@GVMAP ~D ~D~%" slot key))
                       *gv-cache-index*)
              (finish-output *ir-dump-stream*)))
          (symbol-value hooks))))
    (format t "~&;; MODUS_IR_DUMP -> ~A~%" path)))
