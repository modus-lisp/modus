;;;; mvm-eval.lisp — in-image runtime evaluator: compile a list of top-level
;;;; forms to ONE MVM bytecode module and execute the trailing expression via
;;;; mvm-interpret.  Extracted verbatim from build-generic.lisp's
;;;; *stage2-test-source* so the same source feeds BOTH the generic oracle
;;;; binary and the ANSI image (WS3: self-host the compiler + retire the
;;;; tree-walker).  Depends on mvm.lisp (ISA), interp.lisp (mvm-interpret),
;;;; and compiler.lisp (mvm-compile-toplevel / emit pipeline) being loaded
;;;; earlier in the image source.
;; mvm-eval-forms: compile a LIST of top-level forms (helper defuns followed by a
;; trailing expression) into ONE bytecode module and run the expression.  CALLs
;; between the functions resolve in-module (bytecode->bytecode) so NO native
;; bridge / value marshalling is needed — one representation throughout.  This
;; is the 'drop native' model: the interpreter runs everything as bytecode.
(defvar *mvm-eval-buffer* nil
  "PERF: persistent 64KB bytecode buffer reused across mvm-eval-forms calls (see
   the reuse site) instead of (make-array 65536) every call — mvm-buffer-used-
   bytes copies the bytecode out before the next call, so nothing retains it.")

(defun %eval-cache-key (forms)
  "FORMS' key in *MVM-EVAL-CACHE*: with the OPTIMIZE policy in force, when it is not the usual one."
  (if (and (eql *compile-safety* 1) (not (eql *compile-speed* 3)))
      forms
      (list* *compile-safety* (eql *compile-speed* 3) forms)))

(defvar *mvm-eval-cache* nil
  "PERF Round 2 (compile-caching): EQUAL hash, FORMS → (bc entry fn-table
   rt-table lam-offsets) — the compiled MVM module for those forms.  mvm-eval of a
   tiny form is ~26x compile-bound; the harness/asdf re-eval the same forms
   constantly, so caching the compiled bytecode skips the whole ~15M-cycle
   compile and pays only ~0.6M interpret.  Re-interpreting the cached bytecode
   is correct: the RESULT depends on live runtime state, not the cache.  bc is a
   COPY (mvm-buffer-used-bytes) so it's safe despite *mvm-eval-buffer* reuse.")

(declaim (overridable %mvm-eval-cache-limit))
(defun %mvm-eval-cache-limit ()
  "How many forms *MVM-EVAL-CACHE* may hold.  At the limit it is dropped and
   starts again: it had no bound, so a process that evaluates forms it never
   repeats -- a REPL session, a server reading requests -- kept every one,
   with its bytecode and tables, for as long as it ran.  0: no cache at all
   (MODUS_SMALL_IMAGE, build-cli-common.lisp: a 1 MB Mac's young heap is
   40 KB)."
  4096)

(defvar *e2-active-defun-names* nil
  "Names (strings) of the top-level DEFUNs of the mvm-eval module CURRENTLY
   being interpreted.  Def persistence installs those defuns' trampolines
   at module-BUILD time — BEFORE the module's code runs — so a runtime
   (fmakunbound 'f) executing before the (defun f …) in the same module
   (uiop's defun* expands `(defun* (f) …)` to exactly
   `(progn (fmakunbound 'f) (defun f …))`) would UNDO the installation
   and leave F undefined (the asdf resolve-location /
   process-source-registry-directive silent-death class).  fmakunbound
   consults this list and SKIPS removal for names the running module is
   (re)defining, honoring source order.  Set (lexical-save + setq-restore)
   around the module run in mvm-eval-forms; a condition escaping the run can
   leave it stale, which self-heals at the next mvm-eval-forms call and at
   worst makes an unrelated fmakunbound of one of these names a no-op.")

;;; ============================================================
;;; WS4 STAGE 5b — runtime JIT seam (bytecode → native → execute)
;;; ============================================================
;;;
;;; *use-jit* (default NIL): when T, mvm-eval-forms / %mvm-eval-run-tuple execute a
;;; compiled module by TRANSLATING its bytecode to native x64, mmap'ing an
;;; exec page, relocating out-of-module CALLs + patching const-pool immediates
;;; (the Stage 1-4 mechanism), and %jit-call'ing the entry — instead of
;;; mvm-interpret.  Set at boot (build-time default baked from MODUS_USE_JIT).
;;; ANY failure in the JIT path falls back to mvm-interpret, so correctness is
;;; never worse than JIT-off (unsupported forms — strings/length/MV — just take
;;; the interpret path).  When *use-jit* is NIL the seam is inert: mvm-eval is
;;; byte-for-byte behavior-identical to before.
(defvar *use-jit* nil
  "WS4-S5b: T = execute compiled mvm-eval modules as native JIT'd code (with
   interpret fallback on any error); NIL = pure mvm-interpret (unchanged).
   NB: the seam gates on the FUNCTION %jit-enabled-p (below), not on this
   special directly — a global-variable setq in kernel-main did NOT reliably
   propagate to mvm-eval's compiled read in the ANSI image (the value stayed NIL),
   whereas a defun resolves through the proven SFT (name-hash) path.  This
   special is kept for documentation / an alternate runtime override; the
   default %jit-enabled-p returns its value if bound, else NIL.")

;;; WS5 #203 — THE RE-EXECUTION GUARD.
;;;
;;; The interpret fallback re-runs the WHOLE FORM.  That is only SAFE while no
;;; user code has run yet; once control has entered JIT'd native code, the
;;; form's side effects have already happened, and re-running duplicates them.
;;; The old `(t (c) ...interpret...)` handler could not tell the two apart, so
;;; an ordinary error signalled by the user's own code replayed every side
;;; effect that preceded it (measured: pre=2 post=1 for a 3-setq progn).
;;;
;;; These two flags let the handler decide.  Both default to NIL, which is also
;;; what an uninitialised defvar reads as (compiler limitation #7), so no
;;; explicit init is required — but they MUST be saved/restored around each
;;; attempt rather than dynamically rebound, because JIT'd native code can call
;;; back into mvm-eval (a macroexpander running during a later form's compile),
;;; and because an escaping condition would otherwise leak the set value the
;;; same way *handler-bind-stack* used to (see 279f2cc).
(defvar *jit-native-ran* nil
  "T once control has been transferred INTO JIT'd native code for the current
   %mvm-eval-jit-run attempt.  While NIL, an escaping condition can only have
   come from JIT setup (translate / page build / relocation) — no user code has
   executed, so falling back to mvm-interpret is safe and invisible.  Once T,
   an escaping condition is the user's own and MUST be re-signalled, never
   answered by re-running the form.")

(defvar *jit-infra-fallback* nil
  "T when %mvm-eval-jit-run has DELIBERATELY signalled an internal sentinel
   asking for the interpret fallback even though native code already ran — i.e.
   knowingly double-executing the form's side effects.

   WS5 #218 CLOSED THE MAIN CASE.  This used to fire for EVERY form that left
   MV-count > 1 — which is not just `(values …)` but floor / truncate /
   ceiling / round / gethash / subtypep / read-from-string /
   multiple-value-bind / -list / -call / -prog1, i.e. a large fraction of
   ordinary code.  %mvm-eval-jit-run now READS the native MV block back out of
   BSS (tagged count at #x10000090, the count-1 extras at #x10000098+) and
   publishes it as *mvm-last-mv* in the exact shape mvm-interpret produces, so
   the seam returns the values directly and the form runs exactly ONCE.

   The only remaining trigger is a count outside [0,21] — beyond the 20-slot
   MV-VALUES area — which cannot be read back without handing the collector
   words that are not MV storage.  *jit-mv-fallback-count* measures it: it
   reads 0 on every workload measured (tests/jit-diff.lisp, where it read 444
   before this change, and tests/jit-census.lisp, where R-MV went 8 -> 0).")

(defvar *jit-mv-fallback-count* nil
  "How many times the MV path forced a re-run (the remaining double-execute).
   Post-#218 this counts ONLY the out-of-range residual described in
   *jit-infra-fallback*; 0 is the expected reading.")

(defvar *jit-resignal-count* nil
  "How many times an escaping USER condition was correctly re-signalled instead
   of being answered by re-running the form.  Non-zero here is the guard doing
   exactly its job; before the fix every one of these was a duplicated form.")

(defvar *jit-target-arch* :x64
  "WS4-S5 (aarch64): which native back-end the runtime-JIT seam drives.
   :x64 (default) → %jit-translate-page-1 (translate-mvm-to-x64, contiguous
   imm64 relocation).  :aarch64 → %jit-translate-page-1-aarch64
   (translate-mvm-to-aarch64, MOVZ/MOVK-quad relocation).  Set by the aarch64
   image's boot init; the x64 image leaves it :x64 so the x64 JIT path is
   behavior-identical to pre-Stage-5 (the aarch64 branch is dead code there —
   its translate-mvm-to-aarch64 / a64-* references resolve to unused sentinels,
   symmetric to the x64 image's existing dead translate-mvm-to-x64 ref).")

(declaim (overridable %jit-enabled-p))
(defun %jit-enabled-p ()
  "WS4-S5b JIT gate.  The build OVERRIDES this defun (build-x64-linux.lisp,
   baked from MODUS_USE_JIT) to return T or NIL — last-defun-wins.  This base
   version honors *use-jit* if it is set (an alternate override point), else
   NIL (safe default: pure interpret)."
  (and (boundp (quote *use-jit*)) *use-jit*))

(defvar *jit-hot-only* t
  "RETRY-ON-HOT.  When T (default), a form is INTERPRETED on its FIRST eval and
   only JIT-translated when it is eval'd AGAIN (a cache hit -> %mvm-eval-run-tuple).
   Keeps one-shot LOAD forms (ql:quickload / quicklisp:setup are thousands of
   run-once top-level forms, most non-cacheable DEFUNs) on the fast interpret
   path instead of paying ~1ms/form of page translation they never recoup, while
   genuinely repeated forms still get native.  NIL = old eager behavior (JIT on
   first eval).  Read via %jit-hot-only-p (a bare special setq does not reliably
   propagate to mvm-eval's compiled read in-image, same as %jit-enabled-p).")

(defun %jit-hot-only-p ()
  "T = JIT only on the SECOND+ eval of a form (retry-on-hot); see *jit-hot-only*."
  (if (boundp (quote *jit-hot-only*)) *jit-hot-only* t))

(defvar *jit-inhibit* nil
  "CLASS-3 dynamic JIT inhibit.  When non-nil, %jit-active-p forces the mvm-eval
   seam onto the INTERPRET path regardless of %jit-enabled-p.  Needed because
   the ANSI gate BAKES %jit-enabled-p to a CONSTANT (build-x64-linux.lisp,
   MODUS_USE_JIT) that ignores *use-jit* — so a plain `(setq *use-jit* nil)`
   around the interp-closure trampoline compile (see %e2ic-mvm-eval-nocache) does
   NOT disable the JIT there in the gate image, and the native<->interp
   nested-call boundary fault (define-compiler-macro.1/.2/.7) resurfaces.
   %e2ic-mvm-eval-nocache sets THIS flag (lexical save + setq-restore) so the
   inhibit works uniformly in BOTH the CLI (%jit-enabled-p reads *use-jit*)
   and the gate (baked constant).  BOOTS AS NIL (defvar init-thunks are
   skipped in the ANSI image); a bare NIL read is exactly the wanted default
   (JIT not inhibited).")

(defun %jit-active-p ()
  "The mvm-eval seam gate: JIT is live only when the build enabled it AND it is
   not dynamically inhibited (see *jit-inhibit*)."
  (and (%jit-enabled-p)
       (not (and (boundp (quote *jit-inhibit*)) *jit-inhibit*))))

(defvar *jit-native-count* 0
  "WS5 diag: number of mvm-eval forms that completed via the NATIVE JIT path.")
(defvar *jit-fallback-count* 0
  "WS5 diag: number of mvm-eval forms that FELL BACK to mvm-interpret.")

;;; ------------------------------------------------------------------
;;; JIT FALLBACK CENSUS (WS4 differential coverage)
;;; ------------------------------------------------------------------
;;; *jit-fallback-count* answers "how often", never "why".  Every fallback in
;;; the seam now ALSO bumps exactly one reason counter below, so native% can be
;;; decomposed into a ranked list of blockers — the roadmap to JIT-only.
;;;
;;; The reasons are mutually exclusive and together they sum to
;;; *jit-fallback-count* (modulo the double-counting the pre-existing
;;; %jit-translate-page guard does: it bumps *jit-fallback-count* itself AND
;;; the caller's je=NIL branch bumps it again; R-TRANSLATE-ERR records the
;;; guard hit, R-PAGE-NIL the je=NIL branch, so the census reports both and the
;;; report subtracts).
;;;
;;;   R-TRANSLATE-ERR   translate-mvm-to-<arch> SIGNALLED — a translator gap.
;;;                     *jit-translate-err-count* (pre-existing) is this.
;;;   R-RELOC-CALL-UNRESOLVED   an out-of-module CALL names a function that
;;;                     %mvm-resolve-runtime-fn cannot find at all.
;;;   R-RELOC-CALL-NONNATIVE    the callee resolved but is a HEAP closure
;;;                     (tag 9, a runtime DEFUN) — no PROT_EXEC, so the
;;;                     #206 guard refuses the patch.  THE structural blocker
;;;                     for JIT-only: it fires for any form calling code that
;;;                     was itself defined at runtime.
;;;   R-RELOC-FNADDR-FAIL       a #'NAME value load could not be resolved.
;;;   R-MMAP-FAIL       %mmap-exec-page returned a non-address.
;;;   R-CONST-BAKED     a const-pool heap address would be baked into a
;;;                     function that OUTLIVES the module (a persisted DEFUN,
;;;                     a lambda body, an flet body) — where the next
;;;                     collection makes it stale and nothing re-bakes it.
;;;                     See the GC-SAFETY GATE in %jit-translate-page-1.
;;;   R-MV              the form left an MV count OUTSIDE [0,21] — past the
;;;                     20-slot MV-VALUES area — so the native block cannot be
;;;                     read back and the form is re-interpreted.
;;;                     (*jit-mv-fallback-count*.)  Since WS5 #218 an ordinary
;;;                     multiple-value form is NOT a fallback at all: the block
;;;                     is reproduced from BSS into *mvm-last-mv*.
;;;   R-NATIVE-ESCAPE   native code RAN and escaped with a non-condition
;;;                     (the unresolved-runtime-function sentinel).  This is
;;;                     the one reason that DOUBLE-EXECUTES side effects.
;;;   R-PAGE-NIL        the page build returned NIL (the union of the RELOC/
;;;                     MMAP reasons above, counted at the seam).
(defvar *jit-r-reloc-call-unresolved* nil)
(defvar *jit-r-reloc-call-nonnative* nil)
(defvar *jit-r-reloc-fnaddr-fail* nil)
(defvar *jit-r-mmap-fail* nil)
(defvar *jit-r-page-nil* nil)
(defvar *jit-r-native-escape* nil)
;;; AArch64 UNCOUNTED-EXIT INSTRUMENTATION.
;;; %jit-translate-page-1-aarch64 used to `(setq ok nil)` in three relocation
;;; loops and `return-from … nil` at two more places WITHOUT bumping any
;;; counter, so a ~50% fallback rate showed up as R-PAGE-NIL = total with every
;;; named reason reading 0 — i.e. the census could not name the blocker at all.
;;; The three SITE counters below are per-relocation-site; the four PAGE
;;; counters are per rejected page (first cause wins), so they are the ones that
;;; decompose *jit-fallback-count*.
(defvar *jit-r-lrel-fail* nil
  "SITE count: an IN-MODULE fn-addr (closure slot-0 / #'LOCAL) reloc failed —
   fn-map had no native offset, or the entry was not 16-byte aligned.")
(defvar *jit-r-crel-encode-fail* nil
  "SITE count (aarch64): an out-of-module CALL reloc resolved to a real address
   but could not be ENCODED — no linkage-cell arena page, or the cell sits
   further than ADRP's ±4 GB from the code page.  Expected to stay 0; a nonzero
   value means the call sequence fell back to interpretation and is the signal
   to revisit the PC-relative call shape.")
(defvar *jit-r-eoff-nil* nil
  "PAGE count: fn-map held no native offset for the module's ENTRY function, so
   there was nothing to call even though every reloc resolved.")
(defvar *jit-r-aa-crel-pages* nil
  "PAGE count: rejected because an OUT-OF-MODULE CALL could not be relocated.")
(defvar *jit-r-aa-frel-pages* nil
  "PAGE count: rejected because an out-of-module #'NAME value load failed.")
(defvar *jit-r-aa-lrel-pages* nil
  "PAGE count: rejected because an IN-MODULE fn-addr reloc failed.")
(defvar *jit-r-const-baked* nil
  "R-CONST-BAKED: the module's native code would contain BAKED const-pool heap
   addresses (%jit-patch-consts movabs sites), which the next collection makes
   stale with no way to re-bake.  See the GC-SAFETY GATE in
   %jit-translate-page-1 — such a module is INTERPRETED, so every quoted
   constant is read live out of *e2-const-pool* by op-LI-CONST.")

(defvar *jit-census-on* nil
  "When T the census ALSO records the NAMES/messages behind each blocked
   relocation and translator gap (bounded lists below), not just the tallies.
   Off by default so a production JIT run pays only fixnum increments.")

(defvar *jit-blocked-callees* nil
  "Census detail: bounded alist (NAME . COUNT) of out-of-module CALL targets
   that failed relocation.  Ranked, this IS the JIT-only roadmap.")
(defvar *jit-blocked-fnaddrs* nil
  "Census detail: bounded alist (NAME . COUNT) for failed #'NAME relocations.")
(defvar *jit-translate-err-msgs* nil
  "Census detail: bounded alist (MESSAGE . COUNT) of translator-gap errors.")

(defun %jit-census-note (name place)
  "Bump NAME's count in the bounded alist held in the census PLACE list, and
   return the (possibly extended) list.  Callers setq the special from this."
  (let ((l place) (hit nil))
    (loop
      (when (null l) (return nil))
      (when (and (stringp (car (car l))) (stringp name)
                 (string= (car (car l)) name))
        (setq hit (car l))
        (return nil))
      (setq l (cdr l)))
    (cond (hit (rplacd hit (+ 1 (cdr hit))) place)
          ((>= (length place) 96) place)          ; bounded — never unbounded growth
          (t (cons (cons name 1) place)))))

(defun %jit-err-tag (c)
  "A short, groupable STRING for condition C — its simple-condition format
   control when it has one, else a generic marker.  Never signals."
  (handler-case
      (let ((fc (simple-condition-format-control c))
            (fa (handler-case (simple-condition-format-arguments c)
                  (t (c3) nil))))
        ;; The translator's own errors are all raised as
        ;;   (error "~A (fn ~D '~A' mvm-pos ~D opcode ~D operands ~S)" msg ...)
        ;; so the CONTROL string is the same for every gap and the first
        ;; ARGUMENT is the actual message.  Group on control+first-arg.
        (if (stringp fc)
            (if (and (consp fa) (stringp (car fa)))
                (concatenate 'string (car fa) " | " fc)
                fc)
            "<condition-no-string-control>"))
    (t (c2) "<condition-unreportable>")))

(defun %mvm-on-main-thread-p ()
  "T on the MAIN thread, and unconditionally in every image that never turned
   per-CPU storage on — the same 0x10000FF8 gate %GC-REGION-CELL branches on,
   so a single-threaded image pays one load and a branch and behaves exactly
   as before.

   WHY THE CACHES ASK: a module compiled DURING A CALL ON A WORKER is
   allocated in the WORKER'S region, and a global cache is region-0-reachable
   — so caching it publishes a region-0 -> worker reference that the worker's
   own collector can never fix (the forbidden direction; see the B-LITE block
   in net/hosted-sync.lisp).  Measured: one evaluated DEFUN whose body defers
   to per-call mvm-eval, first-called on a worker, left EXACTLY ONE such
   reference via *MVM-EVAL-CACHE*, constant in K.  A worker therefore runs
   uncached — correctness for a soundness invariant, at a perf cost only a
   worker-side eval loop would notice."
  (if (= (mem-ref #x10000FF8 :u32) 0)
      t
      (if (= (percpu-ref 16) 0) t nil)))

(defvar *jit-page-cache* nil
  "WS4-S5b per-module JIT cache.  EQ hash keyed by the compiled BC byte-array
   identity → a jit-entry list (base eoff cpatches gc-stamp).  A repeated mvm-eval
   of the SAME cached module reuses the already-translated exec page instead of
   re-translating (that's the speedup: translate cost amortizes over re-evals).
   After a GC the const-pool objects MOVE (the pool is a GC root the collector
   updates); each cached page's baked const immediates go stale, so we compare
   gc-stamp to (%gc-count) and RE-PATCH from the updated pool before re-exec.")

(defvar *mvm-eval-no-cache* nil
  "When T, mvm-eval-forms bypasses *mvm-eval-cache* entirely (neither hit nor
   store) for the current call.  Set (setq + unwind-protect restore) by
   %e2ic-mvm-eval-nocache: the interp-closure entry compiles forms that embed
   CAPTURED ENV CONSES via the quote pool — two DIFFERENT closures can have
   EQUAL forms (same params/body, structurally-equal but non-eq env pairs),
   and an EQUAL-keyed cache hit would hand closure B a module whose const
   pool holds closure A's cells (shared state, the two-counters bug).")

(defun %mvm-literals-same-p (a b)
  "A and B are EQUAL forms (the cache key) whose LITERAL objects are also the
   same: a quoted object and every self-evaluating atom that is not a symbol,
   number or character must be EQ.  The compiled module holds the first
   form's literals, so without this a hit for (the t 'X) with X merely EQUAL
   to the cached one returned the cached object (upstream THE.3-11: two
   EQUAL pathnames, *TERMINAL-IO* vs *DEBUG-IO*)."
  (loop
    (cond
      ((eq a b) (return t))
      ;; a hash table, package, stream, readtable or random state is a
      ;; self-evaluating object made of conses: the SAME object (THE.8)
      ((and (consp a) (not (%rt-consp a))) (return nil))
      ((consp a)
       (unless (consp b) (return nil))
       (if (and (eq (car a) 'quote) (consp (cdr a)))
           (return (eq (cadr a) (cadr b)))
           (progn
             (unless (%mvm-literals-same-p (car a) (car b)) (return nil))
             (setq a (cdr a) b (cdr b)))))
      ((or (symbolp a) (numberp a) (characterp a)) (return (eql a b)))
      (t (return nil)))))

(defun %mvm-eval-cacheable-p (forms)
  "T unless any top-level form is a DEF* / IN-PACKAGE / EVAL-WHEN whose FIRST
   compile has side effects (macro/trampoline/package registration) that a
   cache HIT would skip.  Those always take the full (uncached) compile path;
   plain expressions — the bulk of harness evals — are cached."
  (dolist (f forms t)
    (when (and (consp f) (symbolp (car f)))
      (let ((n (symbol-name (car f))))
        (when (or (string-equal n "DEFUN") (string-equal n "DEFMACRO")
                  (string-equal n "DEFPACKAGE") (string-equal n "IN-PACKAGE")
                  (string-equal n "DEFVAR") (string-equal n "DEFPARAMETER")
                  (string-equal n "DEFCONSTANT") (string-equal n "DEFSTRUCT")
                  (string-equal n "DEFCLASS") (string-equal n "DEFGENERIC")
                  (string-equal n "DEFMETHOD") (string-equal n "DEFTYPE")
                  (string-equal n "DEFINE-CONDITION") (string-equal n "DEFSETF")
                  (string-equal n "DEFINE-SYMBOL-MACRO") (string-equal n "MACROLET")
                  (string-equal n "DEFINE-METHOD-COMBINATION")
                  (string-equal n "EVAL-WHEN"))
          (return-from %mvm-eval-cacheable-p nil))))))

(defun %e2-defun-head-p (head)
  "T if HEAD names DEFUN as a definition of the function its second element names:
   CL's DEFUN, or a symbol spelled DEFUN that is no macro of its own.  A package that
   shadows DEFUN with its own macro (cortez's floor: a Zetalisp DEFUN whose &QUOTE
   arguments make it a macro on the name plus a NAME/&quote function) defines what its
   EXPANSION defines.  Read by name, such a form registered NAME for persistence and
   the install that followed left NAME with neither the macro its expansion had just
   installed nor any function -- DEFPROP, a fexpr, was then compiled as a call, and
   (DEFPROP AREF ALOC LOCF-METHOD) died on the variable AREF.  Not CL's and a macro
   goes to the expansion branch of %E2-SCAN-PERSIST, which sees the real definitions."
  (and (symbolp head)
       (string-equal (symbol-name head) "DEFUN")
       (or (eq (symbol-package head) (%cl-package))
           (not (macro-function head)))))

(defun %defuns-over-macros (forms)
  "Calls that take away the macros the DEFUNs among FORMS replace, for the module's
   thunk (compiler.lisp %DEFUN-OVER-MACRO-P).  A new form: no DEFMACRO of it is known yet."
  (setq *%form-macros* nil)
  (let ((l nil))
    (dolist (f forms l)
      (when (and (consp f) (consp (cdr f)) (symbolp (car f)) (%e2-defun-head-p (car f))
                 (%defun-over-macro-p f))
        (setq l (cons (list (quote modus.runtime::%forget-macro) (list (quote quote) (cadr f))) l))))))

(defun %e2-scan-persist (f acc depth)
  "WS3 def persistence pre-scan (see persist-names in mvm-eval-forms): return ACC
   extended with the names (strings) of every toplevel-context DEFUN in form F.
   CLHS 3.2.3.1: forms in a top-level EVAL-WHEN / PROGN / LOCALLY body are
   THEMSELVES top level — recurse those.  A top-level MACRO call's expansion is
   also processed as top level, so a head that is none of the above is expanded
   ONE step (macroexpand-1-mvm sees both the compiler *macro-table* and, under
   *mvm-eval-runtime-p*, the runtime macro tables) and re-inspected — this is what
   lets the scan see uiop's (with-upgradability () (defun featurep ...)) →
   eval-when → defun* → progn → defun chain.  The old raw-heads-only scan
   missed every macro-wrapped defun: single-form (eval FORM) compiles FORM as
   the %mvm-eval-thunk BODY (compile-form, never mvm-compile-toplevel), so the
   compiler-recorded *e2-persist-defuns* path never fired either, and the
   block's own (detect-os) funcall-by-symbol died with CALL-IND non-callable
   (asdf gauntlet FAILFORM 43/45).  DEPTH guards runaway expansion; expansion
   errors are treated as no-expansion (the real compile will report them)."
  (if (or (> depth 40) (not (and (consp f) (symbolp (car f)))))
      acc
      (let ((hn (symbol-name (car f))))
        (cond
          ((and (%e2-defun-head-p (car f)) (symbolp (cadr f)))
           ;; Key the persist name by the SAME string the compiler uses for
           ;; function-info-name (%rt-fn-name): package-qualified PKG::NAME
           ;; for a runtime-born library's symbols, bare otherwise.  If this
           ;; stayed bare while the compiler qualified, the install loop's
           ;; (member pn persist-names) below would miss and the trampoline
           ;; would only get installed via the compiler-recorded path.
           (cons (%rt-fn-name (cadr f)) acc))
          ((string-equal hn "EVAL-WHEN")
           (dolist (sub (cddr f) acc)
             (setq acc (%e2-scan-persist sub acc 0))))
          ((or (string-equal hn "PROGN") (string-equal hn "LOCALLY"))
           (dolist (sub (cdr f) acc)
             (setq acc (%e2-scan-persist sub acc 0))))
          ;; PERF GATE: only a RUNTIME user macro (with-upgradability et al,
          ;; resolved via macroexpand-1-mvm's *mvm-eval-runtime-p* fallback) can
          ;; hide a toplevel defun the raw heads miss.  Bootstrap/compile-time
          ;; macros in *macro-table* (loop, handler-case, dolist, …) never
          ;; expand to toplevel defuns — skip them so the pre-scan doesn't
          ;; double-run their expanders on every mvm-eval call.
          ;; EXCEPTIONS: DEFCLASS / DEFINE-CONDITION / DEFSTRUCT are bootstrap
          ;; macros whose expansions DO contain toplevel defuns (slot
          ;; accessor/reader/writer fns, struct constructors/accessors).
          ;; Gated out, a single-form (eval '(defclass X … :accessor A-X))
          ;; compiled A-X only in-module (the form is the %mvm-eval-thunk BODY,
          ;; so the compiler-recorded path never fires either) and every
          ;; LATER eval got UNDEFINED-FUNCTION A-X — asdf's COMPONENT-CHILDREN
          ;; / COMPONENT-OPERATION-TIMES (mark-component-preloaded, gauntlet
          ;; form 241).  Let those three fall through to the expansion branch.
          ((and *macro-table*
                (not (string-equal hn "DEFCLASS"))
                (not (string-equal hn "DEFINE-CONDITION"))
                (not (string-equal hn "DEFSTRUCT"))
                (%macro-expander (car f) (normalize-name (car f))))
           acc)
          ;; A LOOK, not an expansion of the program: %QUIET-MACROEXPAND-1, the
          ;; compiler's own look-ahead, behind a barrier, a THROW in flight passed
          ;; on -- and with the hook at FUNCALL, because the compile that follows
          ;; starts a new memo and expands the form again.  This was
          ;; (handler-case (macroexpand-1-mvm f) (t (c) (cons f nil))), through
          ;; the user's *MACROEXPAND-HOOK*: a hook that leaves an expansion by
          ;; THROW (cortez carries a missing name out that way) threw from HERE,
          ;; the catch-all took the throw for a failure and returned, and
          ;; *CATCH-ACTIVE* stayed set -- after which no HANDLER-CASE in the
          ;; image caught an ERROR again: each passed it on as a throw in
          ;; flight, out of the whole LOAD.  The hook sees the one real
          ;; expansion, COMPILE-FORM's, as on SBCL.
          (t
           (let ((ex (let ((hook *macroexpand-hook*))
                       (setq *macroexpand-hook* 'funcall)
                       (unwind-protect (or (%quiet-macroexpand-1 f) (cons f nil))
                         (setq *macroexpand-hook* hook)))))
             (if (cdr ex)
                 (%e2-scan-persist (car ex) acc (+ depth 1))
                 acc)))))))

;;; --- WS4-S5b JIT machinery (small factored helpers) ---
;;;
;;; Kept deliberately SMALL / non-inlined into kernel-main or mvm-eval-forms
;;; (the boot-crash/layout class — a big body baked past a branch-displacement
;;; boundary SIGSEGVs at boot).  Each does one step; the seam calls %mvm-eval-jit-run.

(defun %jit-write-imm64 (base off word)
  "Write the 64-bit WORD little-endian into the exec page at BASE+OFF (the
   10-byte movabs's imm64 slot)."
  (let ((a (+ base off)) (v word) (j 0))
    (loop while (< j 8)
          do (progn
               (setf (mem-ref (+ a j) :u8) (logand v 255))
               (setq v (ash v -8))
               (setq j (+ j 1))))))

;;; ---------------------------------------------------------------------------
;;; LINKAGE CELLS — proper CL late binding for out-of-module native CALLs.
;;;
;;; Historically a native caller baked the callee's native address at page
;;; build (crel), so a later (re)definition of the callee was invisible: the
;;; caller kept calling the old code (the native-callers-ignore-redefinition
;;; drop-in gap).  A LINKAGE CELL is a stable u64 holding the callee's CURRENT
;;; native code address.  The aarch64 crel emits `MOVZ x16,<cell>; LDR x16,[x16];
;;; BLR x16` — the caller loads the target from the cell at every call, so
;;; repointing the cell on (re)definition makes all callers, present and future,
;;; see the new code.  This is SBCL's fdefn mechanism.  Gated by
;;; *jit-linkage-cells*; the aarch64 translator's crel emit and the aarch64 crel
;;; patch below BOTH read it and MUST agree per page (they do — same dynamic
;;; extent inside %jit-translate-page).  aarch64 only for now (x64 crel unchanged).
;;; ---------------------------------------------------------------------------

(defvar *jit-linkage-cells* nil
  "When T, out-of-module native CALLs route through a stable per-name LINKAGE
   CELL so a callee (re)definition is seen by all callers (proper CL late
   binding).  When NIL/unbound, the callee address is baked at page build (early
   binding, historical).  Set T at runtime by %jit-boot-init (Limitation 7).")

(defvar *jit-lcell-table* nil
  "name(string) -> cell address (a stable u64 in an %mmap-exec-page arena).")
(defvar *jit-lcell-next* 0 "bump pointer into the current cell arena page.")
(defvar *jit-lcell-end* 0 "end of the current cell arena page.")

(defvar *jit-data-next* nil
  "Low end of the JIT arena's DATA pages, which grow DOWN from its top while
   code pages grow up from its base.  NIL until the first is taken.")

(defun %jit-data-page ()
  "A 16 KB page of DATA in the JIT arena, taken from the top down: the
   linkage cells.  Kept apart from code so a snapshot's arena splits into a
   code part, which an iOS app carries as signed read-only pages, and a data
   part, which must stay writable (a restore at another slide rewrites the
   cells; lib/save-image.lisp).  16 KB, iOS's page size, so the two parts
   never share one.  0 when there is no arena (the caller falls back to an
   ordinary exec page)."
  (let ((alo (%core-jit-arena-lo)) (bump (%core-jit-arena-bump)))
    (if (or (= bump 0) (= alo 0))
        0
        (let* ((top (or *jit-data-next* (%core-jit-arena-hi)))
               (p (- top 16384)))
          (if (<= p (+ bump 16384))
              0
              (progn (setq *jit-data-next* p) p))))))

(defun %jit-linkage-cell (name)
  "Return the stable u64 cell address holding NAME's current native code
   address, creating it (zero-initialised) on first request.  NIL only if the
   arena page could not be mapped."
  (when (null *jit-lcell-table*)
    (setq *jit-lcell-table* (make-hash-table :test (function equal))))
  (let ((c (gethash name *jit-lcell-table*)))
    (if c
        c
        (progn
          (when (>= *jit-lcell-next* *jit-lcell-end*)
            (let* ((d (%jit-data-page))
                   (p (if (> d 0) d (%jit-ovf-or (%mmap-exec-page 4096) 4096)))
                   (len (if (> d 0) 16384 4096)))
              (if (< p 4096)
                  (return-from %jit-linkage-cell nil)
                  (setq *jit-lcell-next* p *jit-lcell-end* (+ p len)))))
          (let ((cell *jit-lcell-next*))
            (setq *jit-lcell-next* (+ cell 8))
            (setf (mem-ref cell :u64) 0)
            (puthash name *jit-lcell-table* cell)
            cell)))))

(defun %jit-lcell-set (name addr)
  "Point NAME's linkage cell at ADDR (untagged native code address).  Called on
   (re)definition (%jit-install-native-fns) so existing callers pick up the new
   code.  No-op unless linkage cells are on."
  (when (and (boundp (quote *jit-linkage-cells*)) *jit-linkage-cells*)
    (let ((cell (%jit-linkage-cell name)))
      ;; RAW-ADDR: a Lisp (setf (mem-ref … :u64)) stores the value's TAGGED form
      ;; (fixnum n -> n<<1), and the caller's LDR reads the slot's RAW bits, so
      ;; store HALF the (16-aligned) address — its raw bits are then exactly ADDR.
      ;; Storing ADDR itself makes the BLR branch to 2*ADDR (#(SIMPLE-ERROR NIL)).
      (when cell (setf (mem-ref cell :u64) (ash addr -1))))))

(defun %jit-write-movz-quad (base off word)
  "WS4-S5 (aarch64): patch a MOVZ/MOVK quad (4 consecutive 32-bit words) at
   BASE+OFF with the 4 imm16 halves of WORD.  Register-agnostic: reads each
   placeholder word and REPLACES its imm16 field (bits 5..20) with (half << 5),
   preserving the placeholder's Rd + move-wide opcode base — so a li-const/
   fn-addr site targeting ANY Xd (not just x16) patches correctly.  The aarch64
   analogue of %jit-write-imm64.

   RE-RUNNABLE (WS5 aa64 const-staleness fix): the imm16 field is CLEARED
   (#xFFE0001F keeps every bit except 5..20) before the half is OR'd in.  The
   old code OR'd into a field it assumed was still the 0 placeholder, which is
   true on the FIRST bake but silently corrupts a re-bake — and a re-bake is
   exactly what %jit-entry-for must do after a collection moves the const-pool
   objects.  On a virgin placeholder the mask is a no-op, so first-bake output
   is byte-identical to before."
  (let ((k 0))
    (loop
      (when (>= k 4) (return nil))
      (let* ((wo (+ off (* k 4)))
             (w (logior (mem-ref (+ base wo) :u8)
                        (ash (mem-ref (+ base (+ wo 1)) :u8) 8)
                        (ash (mem-ref (+ base (+ wo 2)) :u8) 16)
                        (ash (mem-ref (+ base (+ wo 3)) :u8) 24)))
             (imm (logand (ash word (- (* k 16))) #xFFFF))
             (nw (logior (logand w #xFFE0001F) (ash imm 5))))
        (setf (mem-ref (+ base wo) :u8) (logand nw 255))
        (setf (mem-ref (+ base (+ wo 1)) :u8) (logand (ash nw -8) 255))
        (setf (mem-ref (+ base (+ wo 2)) :u8) (logand (ash nw -16) 255))
        (setf (mem-ref (+ base (+ wo 3)) :u8) (logand (ash nw -24) 255)))
      (setq k (+ k 1)))))

(defun %jit-write-pcrel-quad (base off target)
  "Rewrite the MOVZ/MOVK placeholder quad at BASE+OFF (16 bytes, register taken
   from its first word) to form TARGET from the PC: ADRP + ADD #lo12, then two
   NOPs.  For a TARGET in the image's own layout -- image code, a JIT page or
   thunk, a region word -- under a PC-relative layout (*A64-PCREL*), so the
   page is correct at any slide: a snapshot's JIT pages run unpatched after a
   restore elsewhere (lib/save-image.lisp), which iOS, where they are signed
   code, requires.  A tagged code word (entry|3) works too: entries are 16-
   aligned, so the tag never crosses a page.  Elsewhere the absolute quad."
  (if (not (and (boundp (quote *a64-pcrel*)) *a64-pcrel*))
      (%jit-write-movz-quad base off target)
      (let* ((pc (+ base off))
             (rd (logand (logior (mem-ref pc :u8) (ash (mem-ref (+ pc 1) :u8) 8)) 31))
             (pages (- (ash target -12) (ash pc -12))))
        (%jit-write-word32 base off (logior #x90000000 (ash (logand pages 3) 29)
                                            (ash (logand (ash pages -2) #x7FFFF) 5) rd))
        (%jit-write-word32 base (+ off 4) (logior #x91000000 (ash (logand target 4095) 10)
                                                  (ash rd 5) rd))
        (%jit-write-word32 base (+ off 8) #xD503201F)
        (%jit-write-word32 base (+ off 12) #xD503201F))))

(defun %jit-write-word32 (base off w)
  "Store the 32-bit instruction W at BASE+OFF, little-endian."
  (setf (mem-ref (+ base off) :u8) (logand w 255))
  (setf (mem-ref (+ base (+ off 1)) :u8) (logand (ash w -8) 255))
  (setf (mem-ref (+ base (+ off 2)) :u8) (logand (ash w -16) 255))
  (setf (mem-ref (+ base (+ off 3)) :u8) (logand (ash w -24) 255)))

(defun %jit-write-call-adrp (base off target)
  "Patch the two-instruction PC-relative address load at BASE+OFF so that x16
   holds the 64-bit word stored at TARGET:

     [off+0]  ADRP x16, page(TARGET)
     [off+4]  LDR  x16, [x16, #lo12(TARGET)]

   (the BLR x16 the translator emitted at off+8 needs no patch).  The aarch64
   counterpart of %JIT-WRITE-MOVZ-QUAD for out-of-module CALL sites, and three
   words shorter at every one of them.

   Returns T on success and NIL — having written NOTHING — when the site cannot
   be encoded, which is the caller's signal to reject the page and let the form
   interpret.  Two ways that happens, both checked rather than assumed, because
   a wrong immediate here is a wild branch (and on bare metal a silent spin):
     - the signed page delta does not fit ADRP's 21 bits (±4 GB), or
     - TARGET is not 8-byte aligned, which LDR's scaled imm12 cannot express.
   Both hold comfortably for a linkage cell (8-byte bump-allocated out of the
   same %mmap-exec-page arena as the code page), which is why this is the right
   shape for the call sequence and not for, say, a main-image code address."
  (let* ((pc (+ base off))
         (delta (ash (- (- target (logand target 4095))
                        (- pc (logand pc 4095)))
                     -12))
         (lo12 (logand target 4095)))
    (if (or (< delta -1048576) (> delta 1048575)
            (not (eql (logand lo12 7) 0)))
        nil
        (progn
          ;; ADRP x16, #delta : 1 immlo(2) 10000 immhi(19) Rd(5)
          (%jit-write-word32 base off
                             (logior #x90000000
                                     (ash (logand delta 3) 29)
                                     (ash (logand (ash delta -2) #x7FFFF) 5)
                                     16))
          ;; LDR x16, [x16, #lo12] : 1111100101 imm12 Rn Rt, imm12 = lo12/8
          (%jit-write-word32 base (+ off 4)
                             (logior #xF9400000
                                     (ash (ash lo12 -3) 10)
                                     (ash 16 5)
                                     16))
          t))))

(defun %jit-patch-call-site (base off name addr)
  "Patch ONE out-of-module CALL relocation site at BASE+OFF so it calls ADDR
   (an untagged native code address) for callee NAME.  Returns T on success,
   NIL if the caller must reject the page.

   THE SINGLE PLACE that knows the shape the translator emitted, so the two can
   never disagree: with *JIT-LINKAGE-CELLS* on the translator emitted ADRP+LDR
   and this points them at NAME's stable cell (and stores ADDR in it); with
   cells off it emitted an absolute MOVZ/MOVK quad and this fills it with ADDR.
   Every patcher — the production JIT driver and the build's aa64s3/s4 probes —
   goes through here."
  (if (and (boundp (quote *jit-linkage-cells*)) *jit-linkage-cells*)
      (let ((cell (%jit-linkage-cell name)))
        (if cell
            ;; store HALF the addr: a Lisp (setf (mem-ref … :u64)) stores the
            ;; value's TAGGED form (n -> n<<1) and the emitted LDR reads the
            ;; slot's RAW bits, so [cell] then reads back as exactly ADDR.
            (progn (setf (mem-ref cell :u64) (ash addr -1))
                   (%jit-write-call-adrp base off cell))
            nil))
      (progn (%jit-write-movz-quad base off addr) t)))

(defun %jit-patch-consts (base cpatches)
  "Bake each live const-pool object's tagged native word into its movabs imm64.
   CPATCHES = list of (imm64-native-off . pool-idx).  Re-runnable after GC.

   WS5 #223: CPATCHES is EMPTY on x64 whenever the constant-vector indirection
   is active (*x64-jit-constvec-p*), because the translator then emits a load
   from the GC-updated vector instead of a baked address.  This function stays
   for the aarch64 back-end (GC off, pool never moves) and for any build that
   leaves the indirection off."
  (dolist (p cpatches)
    ;; A NEGATIVE offset is a WS5 #223 constant-vector record, not a byte patch
    ;; site: there is no immediate to bake, the index is carried only so
    ;; %jit-constvec-need can size the vector.  Skip it.
    (when (>= (car p) 0)
      (let ((obj (if *e2-const-pool* (%e2-const-ref (cdr p)) nil)))
        (%jit-write-imm64 base (car p) (%val->word obj))))))

(defun %jit-constvec-need (cpatches)
  "1 + the highest constant-vector index in CPATCHES (the entries with a
   negative byte offset), or 0 if there are none.  Computed from the list
   %jit-translate-page-1 already snapshots, so no additional cross-package
   global read sits on the path that decides the vector's length."
  (let ((mx -1))
    (dolist (p cpatches)
      (when (and (< (car p) 0) (> (cdr p) mx))
        (setq mx (cdr p))))
    (+ mx 1)))

(defvar *jit-cv-sites* nil
  "DIAGNOSTIC: pages built carrying at least one constant-vector site.")
(defvar *jit-cv-reject* nil
  "How many page builds were REJECTED because the installed constant vector did
   not cover the module's own indices.  Nonzero means the sizing path is wrong;
   the page is not used, so the form interprets instead of faulting.")
(defvar *jit-cv-diag* nil
  "Bounded diagnostic-print budget; NIL until first use.")

(defun %jit-cv-verbose-p ()
  "Opt-in gate for the WS5 #223 constant-vector diagnostics.  T prints a bounded
   CVDIAG line per checkpoint; NIL (default) keeps the JIT path silent."
  nil)

(defun %jit-constvec-covers-p (cpatches where)
  "T if the INSTALLED constant vector exists and is long enough for every
   constant-vector index this module was compiled against.

   This is a correctness guard, not just a probe.  The emitted sequence is
   `movabs d,<root>; mov d,[d]; mov d,[d + idx*8 + 7]` — if the root is 0 or the
   vector is shorter than IDX, that third instruction reads unmapped memory and
   the process dies with no diagnosable state.  There is no way to bounds-check
   it in the emitted code, so it is checked HERE, once per page build, against
   the same list the sizing used.  A failure returns NIL and the caller
   abandons the page, so the form interprets — wrong-but-alive instead of a
   SIGSEGV, and the interpret path is byte-for-byte the pre-#223 behaviour.

   The vector's REAL length is read with %prim-array-length rather than trusting
   *jit-constvec-cap*: if the bug is that the cap bookkeeping disagrees with the
   object, trusting the bookkeeping would make this guard agree with the bug."
  (let ((n 0) (mx -1))
    (dolist (p cpatches)
      (when (< (car p) 0)
        (setq n (+ n 1))
        (when (> (cdr p) mx) (setq mx (cdr p)))))
    (if (eql n 0)
        t
        (let* ((v (%jit-constvec))
               (vlen (if v (%prim-array-length v) 0))
               ;; INTACTNESS, not just length.  The vector is reachable ONLY
               ;; from the BSS root, so if the collector ever declines to
               ;; forward it (rather than merely moving it) the root points at
               ;; recycled from-space and every slot read is garbage — which
               ;; looks exactly like the observed fault.  Slot 0 must still be
               ;; pool entry 0; comparing against the pool, which is rooted
               ;; through the globals alist, detects recycling for free.
               (intact (or (null *e2-const-count*) (eql *e2-const-count* 0)
                           (and v (> vlen 0)
                                (eq (aref v 0) (%e2-const-ref 0)))))
               (ok (and v (> vlen mx) intact)))
          (setq *jit-cv-sites* (if *jit-cv-sites* (+ 1 *jit-cv-sites*) 1))
          (when (null *jit-cv-diag*) (setq *jit-cv-diag* 0))
          (unless ok
            (setq *jit-cv-reject* (if *jit-cv-reject* (+ 1 *jit-cv-reject*) 1)))
          ;; Bounded output: the first few pages carrying sites, plus the first
          ;; few rejections.  A gate run builds tens of thousands of pages, so an
          ;; unbounded print would bury the answer it is meant to produce.
          ;; Diagnostics are OPT-IN (%jit-cv-verbose-p, a defun not a defvar —
          ;; defvar init-thunks do not run in-image).  A shipping CLI must not
          ;; print to stdout on the JIT path; flip the defun to T to debug.
          (when (and (%jit-cv-verbose-p)
                     (< *jit-cv-diag* 12) (or (not ok) (< *jit-cv-sites* 4)))
            (setq *jit-cv-diag* (+ *jit-cv-diag* 1))
            (format t "CVDIAG ~A ok=~A sites=~D maxidx=~D vlen=~D intact=~A cap=~S hi=~S count=~S~%"
                    where (if ok "T" "NIL") n mx vlen (if intact "T" "NIL")
                    *jit-constvec-cap* *jit-constvec-hi* *e2-const-count*))
          ok))))

;;; ============================================================
;;; WS5 #223 — the GC-updated JIT constant vector (Lisp side)
;;; ============================================================
;;;
;;; The translator (mvm/translate-x64.lisp, +op-li-const+) compiles a quoted
;;; literal reference to
;;;
;;;     movabs d, 0x10000F00 ; mov d,[d] ; mov d,[d + idx*8 + 7]
;;;
;;; i.e. slot IDX of an ordinary heap ARRAY reachable from a fixed BSS word that
;;; the collector scans as a root.  This file owns that array: allocating it,
;;; installing it in the BSS word, growing it, and keeping slot I equal to
;;; (%e2-const-ref I).
;;;
;;; The pool is APPEND-ONLY (%e2-const-register in mvm/compiler.lisp hands out
;;; *e2-const-count* and increments; nothing ever rewrites or removes an entry),
;;; so synchronisation is a high-water mark, not a rescan: only indices
;;; [*jit-constvec-hi*, *e2-const-count*) are ever copied.  Total work over a
;;; session is O(number of consts), not O(consts x pages).
;;;
;;; Retention: the vector holds a second reference to every const the pool
;;; already holds forever, so it adds NO new retention class — *e2-const-pool*
;;; is itself an unbounded append-only global.
;;;
;;; 0x10000F00 is repeated here as a literal rather than shared with the
;;; translator's *x64-jit-constvec-root*: the two files are in different
;;; packages, and an in-image defconstant does not fold.  If one moves, move both.
;;;
;;; ============================================================
;;; THE ROOT IS PER-TARGET (#282 residual, found 2026-08-31)
;;; ============================================================
;;;
;;; x64's root is #x10000F00 (*x64-jit-constvec-root*, translate-x64.lisp:99).
;;; aarch64's is #x10000FD0 (*aarch64-jit-constvec-root*, translate-aarch64.lisp
;;; :208) — deliberately NOT F00, because on bare-metal aarch64 F00 is
;;; +rpi-cl-dtb-ptr-slot+ (boot/boot-rpi-cl.lisp:153), the firmware device-tree
;;; pointer.  The emitted li-const load reads the per-target root
;;; (translate-aarch64.lisp:3069) and the aarch64 native GC trampoline scans the
;;; per-target root as a fixed root (translate-aarch64.lisp:5114) — but THIS
;;; file, which is the only thing that ever WRITES the vector into a root,
;;; hardcoded x64's F00 on both back-ends.  So on aarch64:
;;;
;;;   * the vector was published at F00 while the code loaded from F10 (always
;;;     0 — measured: JD 87 = 0 after a full bare-metal virt boot);
;;;   * nothing rooted F00, so the word went stale at the first collection and
;;;     %jit-constvec handed back a recycled from-space address (measured:
;;;     %prim-array-length of it = 14,593,280);
;;;   * %jit-constvec-covers-p's INTACT test therefore failed on every page
;;;     build that carried a constvec site, and its `return-from … nil` at
;;;     %jit-translate-page-1-aarch64 is one of the two exits that bump NO R-*
;;;     census counter — so the blocker was invisible to the census.
;;;     Measured on bare-metal QEMU virt: *jit-cv-reject* = 261 of 263 total
;;;     fallbacks, *jit-native-count* = 0, with R-TRANSLATE-ERR / R-RELOC-* /
;;;     R-MMAP / R-CONST-BAKED all 0.
;;;   * worse than "no JIT": %jit-sync-constvec's mirror loop kept doing
;;;     (aset (%jit-constvec) k o) into that recycled address — wild heap
;;;     writes on a path that ran even though not one form ever went native.
;;;
;;; This is the CONVENTION-SLOT ADDRESS DIVERGENCE class (CLAUDE.md #260/#261):
;;; one side of a contract addresses a slot differently from the other.  The
;;; cure is the same one #261 used — resolve the address in ONE place, from the
;;; back-end selector, so the writer and the reader cannot drift apart.

(defun %jit-constvec-root ()
  "The BSS word holding the tagged JIT constant vector FOR THE ACTIVE BACK-END.
   Must equal the translator's own root — *x64-jit-constvec-root* (#x10000F00)
   or *aarch64-jit-constvec-root* (#x10000FD0) — because the emitted li-const
   load and the collector's fixed-root scan both use that one.

   A DEFUN, not a defvar: a defvar initform does not run in-image (Limitation 7)
   and this is read on the JIT's hot path.  BOUNDP-guarded so an image whose
   *jit-target-arch* never got set falls back to the x64 slot, which is the
   historical value — i.e. this change is a no-op on x64 by construction."
  (if (and (boundp (quote *jit-target-arch*)) (eq *jit-target-arch* :aarch64))
      (%conv-addr #x10000FD0)
      (%conv-addr #x10000F00)))

(defvar *jit-constvec-cap* nil
  "Allocated length of the JIT constant vector, or NIL before the first sync.")

(defvar *jit-constvec-hi* nil
  "High-water mark: pool indices [0,*jit-constvec-hi*) are already mirrored into
   the vector.  NIL before the first sync.")

(defun %jit-constvec ()
  "The live JIT constant vector, or NIL if none has been installed yet.
   ALWAYS re-read through this — never cache the array across an allocation,
   because the collector moves it and updates the BSS word in place.
   `mem-ref :u64` is a raw-word reinterpret in both directions (the keyword
   intern table at #x10000148 is stored and read exactly this way, see
   init-keyword-table / find-symbol), so an unset root reads back as FIXNUM 0."
  (let ((w (mem-ref (%jit-constvec-root) :u64)))
    (if (eql w 0) nil w)))

(defun %jit-constvec-install (v)
  "Publish V as the JIT constant vector by storing its tagged word in the fixed
   BSS root the emitted code loads from and the collector forwards.
   PER-TARGET address — see %jit-constvec-root."
  (setf (mem-ref (%jit-constvec-root) :u64) v)
  v)

(defun %jit-sync-constvec (vneed)
  "Make the JIT constant vector hold every *e2-const-pool* entry registered so
   far AND be long enough for every :li-const index the translation just
   emitted.  Returns the pool high-water mark.

   Called from %jit-translate-page-1 after translation (so both
   *e2-const-count* and *x64-li-constvec-max* are final) and BEFORE the page is
   executed.  Idempotent and cheap in the steady state: when nothing new was
   registered it is a few global reads and a comparison.

   VNEED is 1 + the highest constant-vector index this translation emitted
   (%jit-constvec-need of the caller's *x64-li-const-patches* snapshot).

   TWO BOUNDS, NOT ONE.  Sizing by *e2-const-count* alone is WRONG and was the
   cause of a whole class of gate SIGSEGVs: compile-quote also emits :li-const
   with a *constant-table* index (string literals >= 256 chars and the generic
   quote fallback), which has no relation to the quote pool and can exceed it.
   The baked-immediate path absorbed that silently — %jit-patch-consts' gethash
   missed and it baked (%val->word nil) — but a vector load of the same index
   reads PAST THE END of the array and yields an arbitrary heap word.  So the
   vector covers max(*e2-const-count*, *x64-li-constvec-max* + 1) and every slot
   that is not a live pool entry holds NIL, which reproduces the old value
   exactly.  See the constant-vector records in mvm/translate-x64.lisp's
   +op-li-const+ handler.

   The NIL prefill also replaces MAKE-ARRAY's fixnum-0 fill: 0 is not what the
   baked path produced, and it is TRUE in CL, so a stale slot read as 0 would
   change behaviour rather than merely being unhelpful.

   GC safety: MAKE-ARRAY may collect.  The OLD vector stays reachable through
   the BSS root across that collection and is re-read afterwards; the NEW vector
   is only reachable from this frame's stack slot, which the conservative root
   scan finds and updates.  Neither AREF nor ASET allocates, so no collection
   can happen inside any of the loops."
  (let* ((n (if *e2-const-count* *e2-const-count* 0))
         (need (if (> vneed n) vneed n)))
    (when (null *jit-constvec-cap*) (setq *jit-constvec-cap* 0))
    (when (null *jit-constvec-hi*) (setq *jit-constvec-hi* 0))
    (when (> need *jit-constvec-cap*)
      (let* ((want (let ((c (if (> *jit-constvec-cap* 0)
                                (* *jit-constvec-cap* 2)
                                1024)))
                     (if (< c need) need c)))
             (nv (make-array want)))
        ;; NIL-fill first (see the docstring): every slot that never receives a
        ;; pool entry must read back NIL, not MAKE-ARRAY's fixnum 0.
        (let ((k 0))
          (loop
            (when (>= k want) (return nil))
            ;; CLAUDE.md limitation 2: a variable-index ASET in non-last
            ;; position needs a binding to force dest=frame-slot.
            (let ((dummy (aset nv k nil))) dummy)
            (setq k (+ k 1))))
        ;; re-read AFTER the alloc: a GC inside make-array moves the old vector
        ;; and rewrites the BSS root.
        (let ((old (%jit-constvec))
              (k 0)
              (lim *jit-constvec-hi*))
          (loop
            (when (>= k lim) (return nil))
            (let ((dummy (aset nv k (aref old k)))) dummy)
            (setq k (+ k 1))))
        (%jit-constvec-install nv)
        (setq *jit-constvec-cap* want)))
    ;; Mirror only genuinely-new POOL entries.  The high-water mark tracks the
    ;; POOL, never the allocated length — slots past *e2-const-count* stay NIL
    ;; and are correctly overwritten later if the pool grows into them.
    (let ((k *jit-constvec-hi*))
      (loop
        (when (>= k n) (return nil))
        (let ((o (if *e2-const-pool* (%e2-const-ref k) nil)))
          (let ((dummy (aset (%jit-constvec) k o))) dummy))
        (setq k (+ k 1))))
    (setq *jit-constvec-hi* n)
    n))

(defun %jit-patch-consts-aarch64 (base cpatches)
  "aarch64 sibling of %jit-patch-consts: bake each live const-pool object's
   tagged word into its MOVZ/MOVK quad.  CPATCHES = list of (movz-byte-off .
   pool-idx).  Re-runnable after GC (see %jit-write-movz-quad's imm16 clear).
   The caller must flush the I-cache over the patched range."
  (dolist (p cpatches)
    ;; #282: a NEGATIVE offset is a constant-VECTOR sizing record, not a patch
    ;; site — there is no immediate to bake, and treating it as one would write
    ;; a quad at a negative offset.  Skip it (x64's %jit-patch-consts does the
    ;; same).  This also covers %jit-entry-for's post-GC re-bake, which calls
    ;; through here with the entry's stored cpatches.
    (when (>= (car p) 0)
      (let ((obj (if *e2-const-pool* (%e2-const-ref (cdr p)) nil)))
        (%jit-write-movz-quad base (car p) (%val->word obj))))))

;; Pool-EXPLICIT patcher variants for the cross-page sweep
;; (%jit-refresh-all-pages): identical to the two above but read POOL, the
;; page's OWN const pool (stored in its jit-entry), instead of the global
;; *e2-const-pool* — which is only that page's pool at its own seam.
(defun %jit-patch-consts-pool (base cpatches pool)
  (dolist (p cpatches)
    (let ((obj (if pool (gethash (cdr p) pool) nil)))
      (%jit-write-imm64 base (car p) (%val->word obj)))))
(defun %jit-patch-consts-aarch64-pool (base cpatches pool)
  (dolist (p cpatches)
    (let ((obj (if pool (gethash (cdr p) pool) nil)))
      (%jit-write-movz-quad base (car p) (%val->word obj)))))

;;; #306 LATE-BOUND BRIDGE (x64).  A JIT'd page's out-of-module CALL is a
;;; `movabs rax, imm64; call rax` whose imm64 must be a NATIVE entry.  When the
;;; callee resolves to a heap object — an interp closure, a #x52 closure, or a
;;; STANDARD-GENERIC-FUNCTION (CLOS accessors: never native by construction) —
;;; the page used to be rejected and the WHOLE caller ran interpreted, ~1000x
;;; slower.  Now the site is patched to a per-site THUNK that shifts the args up
;;; one register, loads V0 with a stable NAME INDEX, sets nargs, and tail-jumps
;;; to the baked %JIT-BRIDGE-N, which resolves the name at CALL time (late
;;; binding — redefinition-safe, GC-safe: the thunk holds no heap pointer) and
;;; FUNCALLs.  Sites with >3 args still fail the page (rare; register window).
(defvar *jit-bridge-names* nil "Vector of callee NAME strings, indexed by thunk.")
(defvar *jit-bridge-pairs* nil
  "Parallel to *JIT-BRIDGE-NAMES*: each callee's *SYMBOL-FUNCTION-TABLE* entry
   CONS once a call has resolved it (see %JIT-BRIDGE-RESOLVE).  Made on the
   main thread with the names vector, so a worker only stores an existing
   region-0 cons into it.")
(defvar *jit-bridge-bare-pairs* nil
  "Parallel to *JIT-BRIDGE-NAMES*: the BARE-name table entry a package-qualified
   callee fell back to (%MVM-RUNTIME-FALLBACK-NAME), valid while its stamp in
   *JIT-BRIDGE-BARE-GENS* equals *JIT-BRIDGE-GEN*.  Made on the main thread.")
(defvar *jit-bridge-bare-gens* nil)
(defvar *jit-bridge-count* nil "Fill index into *jit-bridge-names*.  NIL = 0.")
(defvar *jit-thunk-page* nil "Current thunk pool page base (exec).")
(defvar *jit-thunk-bump* nil "Byte offset of the next free thunk in the page.")
(defvar *jit-bridged-sites* nil "CENSUS: call sites patched to a bridge thunk.")
(defvar *jit-bridge-on* nil
  "Runtime gate for the late-bound bridge.  A defvar reads NIL at boot
   (limitation 7), so the bridge is OFF through boot — boot-time forms are
   one-shot and the aarch64 boot BRK'd with it on — and is enabled by
   (setq *jit-bridge-on* t) after boot (the CLI toplevel does this once
   validated; until then it is explicit).")
(defun %jit-bridge-on-p () *jit-bridge-on*)
;; DEFUNs, not defconstants: a defconstant in this file read UNBOUND at
;; runtime (the positional-folding class), which faulted the builder.
(defun %jit-thunk-size () 48)
(defun %jit-bridge-cap ()
  ;; One index per #'NAME thunk and per call-site bridge.  4096 ran out while
  ;; kiln loaded its world (3876 call-site bridges alone), and from then on any
  ;; function calling a not-yet-native callee -- every runtime DEFCLASS
  ;; accessor is a closure -- failed its page and stayed INTERPRETED.  The
  ;; thunks carry the index as a 32- or 64-bit immediate; only this table bounds it.
  65536)

(defvar *jit-bridge-sites* nil
  "Vector, bridge index -> (PAGE-BASE . IMM-OFFSET) of the call site its thunk
   was patched into, until %JIT-BRIDGE-SELF-PATCH points the site at native
   code.")

(defun %jit-bridge-note-site (idx base off)
  ;; EVERY INDEX, not the first 4096: the vector grows (doubling, to the bridge
  ;; table's cap).  A site past 4096 went unremembered, so it never patched
  ;; itself to its callee's native code and paid the bridge on every call --
  ;; and the T420 desk's core makes 12,700 bridges.
  (when (and (>= idx 0) (< idx (%jit-bridge-cap)))
    (let ((v *jit-bridge-sites*))
      (unless (and v (not (fixnump v)) (< idx (length v)))
        (let ((new (make-array (min (%jit-bridge-cap)
                                    (max 4096 (* 2 (if (and v (not (fixnump v))) (length v) 0))
                                         (+ idx 1)))
                               :initial-element nil)))
          (when (and v (not (fixnump v))) (replace new v))
          (setq *jit-bridge-sites* new))))
    (setf (svref *jit-bridge-sites* idx) (cons base off))))

(defun %jit-bridge-self-patch (idx f)
  "Bridge IDX resolved to F: when F is native code, rewrite the call site the
   thunk was patched into to call F directly, once.  A call to a function that
   was not native when its caller's page was built (a forward reference, the
   usual case in a file) paid the bridge, a generic FUNCALL and its checks on
   every call for good.  Early binding from then on, as for any call resolved
   at page build on x86-64.  Only on an unarmed image: another thread could
   be executing the instruction."
  (let ((sites *jit-bridge-sites*))
    (when (and sites (not (fixnump sites)) (< idx (length sites))
               (eql (mem-ref #x10000DB8 :u32) 0)
               (not (eq *jit-target-arch* :aarch64)))
      (let ((site (svref sites idx)))
        (when (consp site)
          (let ((word (%val->word f)))
            (when (eql (logand word 15) 3)
              ;; Through the callee's LINKAGE STUB when it can have one (see
              ;; x64 LINKAGE STUBS): every redefinition -- native or not --
              ;; retargets the stub, so the site never goes stale.  Only
              ;; without a stub is the raw entry baked, and the site then
              ;; remembered under the name for %JIT-REPATCH-SITES.
              (let* ((nm (and *jit-bridge-names* (aref *jit-bridge-names* idx)))
                     (stub (and (stringp nm) (%jit-x64-stub nm (- word 3)))))
                (%jit-write-imm64 (car site) (cdr site) (or stub (- word 3)))
                (setf (svref sites idx) nil)
                (when (and (stringp nm) (null stub))
                  (unless (consp *jit-patched-sites*)
                    (setq *jit-patched-sites* (make-hash-table :test (function equal))))
                  (setf (gethash nm *jit-patched-sites*)
                        (cons site (gethash nm *jit-patched-sites*))))))))))))

(defvar *jit-patched-sites* nil
  "EQUAL hash NAME -> call sites %JIT-BRIDGE-SELF-PATCH pointed at NAME's
   native code; repointed when NAME is installed native again.")

(defun %jit-repatch-sites (name addr)
  "Point every self-patched call site of NAME at ADDR (untagged entry)."
  (when (and (consp *jit-patched-sites*) (eql (mem-ref #x10000DB8 :u32) 0))
    (dolist (site (gethash name *jit-patched-sites*))
      (%jit-write-imm64 (car site) (cdr site) addr))))

(defun %jit-bridge-resolve (idx)
  "The callee of bridge thunk IDX, resolved at CALL time (late binding).  The
   symbol-function-table entry CONS is cached per thunk: PUTHASH updates it in
   place, so a redefinition is still seen, and a call no longer pays an EQUAL
   hash of the callee's name (~10% of an operandi ACP turn).  A direct key hit
   is cached for good; a bare-name fallback per redefinition generation."
  (let* ((pairs *jit-bridge-pairs*)
         (pair (and (%prim-simple-vector-p pairs) (< idx (%prim-array-length pairs))
                    (svref pairs idx))))
    (if (and (consp pair) (cdr pair))
        (let ((f (cdr pair)) (sites *jit-bridge-sites*))
          ;; Only a NATIVE callee whose site is still pending can be patched:
          ;; a closure callee -- every runtime DEFCLASS accessor -- comes back
          ;; here on every call, and the attempt (plus a generic LENGTH) was a
          ;; third of an accessor call.
          (when (and (%prim-simple-vector-p sites) (< idx (%prim-array-length sites)))
            (let ((site (svref sites idx)))
              (when (consp site)
                (if (eql (logand (%val->word f) 15) 3)
                    ;; native now -- a RETIRED site too: a runtime accessor
                    ;; promotes itself to a native stub once hot
                    (progn
                      (when (eq (car site) :retired) (setf (svref sites idx) (cdr site)))
                      (%jit-bridge-self-patch idx f))
                    ;; Not native code (a closure): the site stays a bridge.
                    ;; Retire it, keeping the site, so %JIT-BRIDGE-N's inline
                    ;; path serves it until the callee turns native.  Main
                    ;; only: the marker is a fresh cons stored into a global
                    ;; vector, and a worker's cons there is the store the
                    ;; shared-store guard refuses (glass's sender died on it).
                    ;; A worker leaves the site pending and resolves here.
                    (unless (or (eq (car site) :retired) (not (%mvm-on-main-thread-p)))
                      (setf (svref sites idx) (cons :retired site)))))))
          f)
        (let* ((nm (if (and *jit-bridge-names* (< idx (length *jit-bridge-names*)))
                       (aref *jit-bridge-names* idx) nil))
               (bps *jit-bridge-bare-pairs*) (bgs *jit-bridge-bare-gens*)
               (gen *jit-bridge-gen*)
               (bslot (and (%prim-simple-vector-p bps) (%prim-simple-vector-p bgs)
                           (< idx (%prim-array-length bps)) (< idx (%prim-array-length bgs))))
               (bp (and bslot (eql (svref bgs idx) gen) (svref bps idx))))
          ;; A package-qualified callee bound through its BARE name: the bare
          ;; entry, cached under the redefinition generation.  Any DEFUN /
          ;; (SETF FDEFINITION) / FMAKUNBOUND -- including one that defines
          ;; the qualified key itself -- bumps the generation, and PUTHASH of
          ;; the bare name updates the cached cons in place.  Without it every
          ;; such call re-ran SUBSEQ + FIND-SYMBOL + two EQUAL hashes.
          (if (and (consp bp) (cdr bp))
              (cdr bp)
              (let* ((sft (and (boundp '*symbol-function-table*) *symbol-function-table*))
                     (p (and nm pairs (< idx (length pairs)) sft
                             (%gethash-pair nm sft))))
                (if (and (consp p) (cdr p))
                    (progn (setf (aref pairs idx) p) (cdr p))
                    (let* ((bare (and nm sft (%mvm-runtime-fallback-name nm)))
                           (q (and bare (%gethash-pair bare sft))))
                      (if (and (consp q) (cdr q))
                          (progn
                            ;; pair before stamp: a reader that sees the
                            ;; stamp sees this pair (a region-0 table cons)
                            (when bslot
                              (setf (svref bps idx) q)
                              (setf (svref bgs idx) gen))
                            (cdr q))
                          ;; UNDEFINED-FUNCTION, as the interpreter signals for
                          ;; the same call: a site whose callee did not exist
                          ;; when its page was built is bridged too
                          ;; (%JIT-RELOC-CALLS).
                          (%jit-bridge-undefined nm idx))))))))))

(defun %jit-bridge-undefined (nm idx)
  "Signal UNDEFINED-FUNCTION for bridge thunk IDX's callee NM, with SBCL's two
   restarts: CONTINUE resolves the name again (a handler that has just defined
   it resumes the call in place, nothing unwound and nothing re-run) and
   USE-VALUE calls the function it is given instead.  Without them a handler
   that could supply the function had only one move, unwinding and starting
   its whole computation over."
  (restart-case (error (quote undefined-function)
                       :name (%runtime-fn-name-symbol nm))
    (continue ()
      :report "Retry calling the function."
      (%jit-bridge-resolve idx))
    (use-value (f)
      :report "Call a function given in its place."
      ;; For this call only: a new generation, so that neither
      ;; %JIT-BRIDGE-LOOKUP nor %JIT-BRIDGE-ANY keeps F as the callee's
      ;; definition.
      (setq *jit-bridge-gen* (+ *jit-bridge-gen* 1))
      (if (functionp f) f (fdefinition f)))))
;; THE BRIDGE'S HIT, INLINE: a cached pair whose site is settled (patched, or
;; retired because the callee is a closure -- every runtime DEFCLASS accessor)
;; is the callee itself; anything else asks %JIT-BRIDGE-RESOLVE.
(defun %jit-bridge-fn (idx)
  (let ((pairs *jit-bridge-pairs*) (sites *jit-bridge-sites*))
    (if (and (%prim-simple-vector-p pairs) (< idx (%prim-array-length pairs)))
        (let ((pair (svref pairs idx)))
          (if (and (consp pair) (cdr pair))
              (let ((f (cdr pair))
                    (site (and (%prim-simple-vector-p sites) (< idx (%prim-array-length sites))
                               (svref sites idx))))
                (if (or (null site)
                        (and (eq (car site) :retired)
                             (not (eql (logand (%val->word f) 15) 3))))
                    f
                    (%jit-bridge-resolve idx)))
              (%jit-bridge-resolve idx)))
        (%jit-bridge-resolve idx))))
(defun %jit-bridge-0 (idx) (funcall (%jit-bridge-fn idx)))
(defun %jit-bridge-1 (idx a) (funcall (%jit-bridge-fn idx) a))
(defun %jit-bridge-2 (idx a b) (funcall (%jit-bridge-fn idx) a b))
(defun %jit-bridge-3 (idx a b c) (funcall (%jit-bridge-fn idx) a b c))

(defun %jit-bridge-entry (n)
  "Untagged native entry of %jit-bridge-N."
  (let ((f (symbol-function (cond ((= n 0) (quote %jit-bridge-0))
                                  ((= n 1) (quote %jit-bridge-1))
                                  ((= n 2) (quote %jit-bridge-2))
                                  (t (quote %jit-bridge-3))))))
    (- (%val->word f) 3)))

;; SMALL FUNCTIONS, FEW LIVE TEMPS: the first cut was one big builder whose
;; first-use init faulted in the baked image while the same forms worked at
;; the REPL and the builder worked once its tables existed — the MVM
;; caller-save clobber signature (reference_mvm_caller_save_bug).  Each step
;; below keeps at most two values live across a call.
(defun %jit-thunk-new-page ()
  ;; x64's %mmap-exec-page yields a SAP-able page (the page-1 idiom is
  ;; (sap-address (make-sap page))); aarch64's yields the INTEGER address and
  ;; its page path uses it directly — mirror each arch's own idiom.
  (let ((pg (%jit-ovf-or (%mmap-exec-page 4096) 4096)))
    (let ((base (if (eq *jit-target-arch* :aarch64) pg (sap-address (make-sap pg)))))
      (if (< base 4096)
          nil
          (progn (setq *jit-thunk-page* base)
                 (setq *jit-thunk-bump* 0)
                 base)))))

(defun %jit-bridge-ensure ()
  "First-use init of the bridge tables; T when usable."
  (when (null *jit-bridge-names*)
    (setq *jit-bridge-names* (make-array (%jit-bridge-cap)))
    (setq *jit-bridge-count* 0))
  ;; A snapshot from before the cap rose: carry its names into a bigger table.
  (when (< (length *jit-bridge-names*) (%jit-bridge-cap))
    (let ((nv (make-array (%jit-bridge-cap))) (old *jit-bridge-names*))
      (dotimes (i (length old)) (aset nv i (aref old i)))
      (setq *jit-bridge-names* nv)))
  ;; Per-thunk cache of the callee's symbol-function-table pair, same size.
  (when (or (null *jit-bridge-pairs*)
            (< (length *jit-bridge-pairs*) (%jit-bridge-cap)))
    (setq *jit-bridge-pairs* (make-array (%jit-bridge-cap) :initial-element nil)))
  (when (or (null *jit-bridge-bare-pairs*)
            (< (length *jit-bridge-bare-pairs*) (%jit-bridge-cap)))
    (setq *jit-bridge-bare-pairs* (make-array (%jit-bridge-cap) :initial-element nil)
          *jit-bridge-bare-gens* (make-array (%jit-bridge-cap) :initial-element nil)))
  (when (null *jit-thunk-page*)
    (%jit-thunk-new-page))
  (if *jit-thunk-page* t nil))

;; The hand-assembled thunks store to PER-THREAD WINDOW slots (the nargs slot,
;; the bridge index), so the store is the window access every compiled store to
;; those slots is: `mov dword fs:[SLOT], IMM' on Linux.  Windows overrides it
;; with the TEB-slot form (boot/boot-win64.lisp), which is longer and uses RAX --
;; free in a thunk, whose next instruction loads RAX -- and gives thunks a
;; bigger slot (%JIT-THUNK-STRIDE).  SLOT is the window slot's low 16 bits
;; (#x10000000 + SLOT); IMM is 32 bits.
(declaim (overridable %jit-window-store))
(defun %jit-window-store (slot imm)
  (list #x64 #xC7 #x04 #x25 (logand slot 255) (logand (ash slot -8) 255) #x00 #x10
        (logand imm 255) (logand (ash imm -8) 255) (logand (ash imm -16) 255)
        (logand (ash imm -24) 255)))

(declaim (overridable %jit-thunk-stride))
(defun %jit-thunk-stride () 48)

(defun %jit-thunk-alloc ()
  "Address of a fresh thunk slot (%JIT-THUNK-STRIDE bytes, 16-aligned), or NIL."
  (when (> (+ *jit-thunk-bump* (%jit-thunk-stride)) 4096)
    (%jit-thunk-new-page))
  (if (null *jit-thunk-page*)
      nil
      (let ((a (+ *jit-thunk-page* *jit-thunk-bump*)))
        (setq *jit-thunk-bump* (+ *jit-thunk-bump* (%jit-thunk-stride)))
        a)))

(defun %jit-emit-bytes (addr bytes)
  (let ((k 0))
    (dolist (b bytes)
      (setf (mem-ref (+ addr k) :u8) b)
      (setq k (+ k 1)))
    k))

(defun %jit-thunk-emit-shift (addr nargs)
  "Shift args up one register (V0..V3 = RSI RDI R8 R9); return bytes written."
  (let ((k 0))
    (when (>= nargs 3) (setq k (+ k (%jit-emit-bytes (+ addr k) (list #x4D #x89 #xC1)))))  ; mov r9,r8
    (when (>= nargs 2) (setq k (+ k (%jit-emit-bytes (+ addr k) (list #x49 #x89 #xF8)))))  ; mov r8,rdi
    (when (>= nargs 1) (setq k (+ k (%jit-emit-bytes (+ addr k) (list #x48 #x89 #xF7)))))  ; mov rdi,rsi
    k))

(defun %jit-thunk-emit-tail (addr k idx nargs)
  "movabs rsi,<tagged idx>; mov dword fs:[0x10000150],nargs+1; movabs rax,bridge;
   jmp rax.  THE NARGS SLOT IS PER-THREAD (a window slot, compiler.lisp THE
   PER-THREAD WINDOW), so the store carries the FS override like every compiled
   one; FS base 0 — the main thread, an image without threads — is the absolute
   slot.  Without it a worker's thunk wrote MAIN's nargs and the bridge read
   the worker's stale one: measured as &rest lists of the wrong length (and a
   thread returning the tail of an earlier call's argument list) whenever two
   threads called through bridges."
  (%jit-emit-bytes (+ addr k) (list #x48 #xBE))
  (%jit-write-imm64 addr (+ k 2) (ash idx 1))
  (let ((j (+ k 10 (%jit-emit-bytes (+ addr k 10) (%jit-window-store #x150 (+ nargs 1))))))
    (%jit-emit-bytes (+ addr j) (list #x48 #xB8))
    (%jit-write-imm64 addr (+ j 2) (%jit-bridge-entry nargs))
    (%jit-emit-bytes (+ addr j 10) (list #xFF #xE0))
    (+ j 12)))

(defun %jit-thunk-fill (addr name nargs)
  (let ((idx *jit-bridge-count*))
    (setf (aref *jit-bridge-names* idx) name)
    (setq *jit-bridge-count* (+ idx 1))
    (%jit-thunk-emit-tail addr (%jit-thunk-emit-shift addr nargs) idx nargs)
    addr))

(defun %jit-make-bridge-any-thunk (name &optional to)
  "x86-64 ANY-ARITY bridge thunk for a call to NAME: its address or NIL.  The
   nargs-specific thunk shifts V0..V3 up to make room for the name index, which
   cannot reach a 5th+ argument on the stack, so a site with more than 3
   arguments failed its page -- and FORMAT, a heap closure, is called with 4+
   all over jzon and flexi-streams.  This one passes the index out of band in
   the per-thread slot fs:[0x10000178] and jumps to %JIT-BRIDGE-ANY with every
   argument register, stack argument and the nargs slot untouched:
     mov dword fs:[0x10000178], idx ; movabs rax, bridge-any ; jmp rax"
  (if (or (null (%jit-bridge-ensure)) (>= *jit-bridge-count* (%jit-bridge-cap)))
      nil
      (let ((addr (%jit-thunk-alloc)))
        (if (null addr)
            nil
            (let ((idx *jit-bridge-count*))
              (setf (aref *jit-bridge-names* idx) name)
              (setq *jit-bridge-count* (+ idx 1))
              (let ((j (%jit-emit-bytes addr (%jit-window-store #x178 idx))))
                (%jit-emit-bytes (+ addr j) (list #x48 #xB8))
                (%jit-write-imm64 addr (+ j 2) (or to (%jit-bridge-any-entry)))
                (%jit-emit-bytes (+ addr j 10) (list #xFF #xE0)))
              addr)))))

(defvar *jit-fnaddr-x64-thunks* nil
  "EQUAL hash NAME -> its x86-64 late-binding #'NAME thunk address: one per
   name, so fn-addr sites do not each spend a slot of the bridge table.")

(defun %jit-fnaddr-any-thunk-x64 (name)
  "A 16-byte-aligned x86-64 any-arity bridge thunk for NAME (cached per name),
   usable as a function value once tagged 3, or NIL."
  (unless (consp *jit-fnaddr-x64-thunks*)
    (setq *jit-fnaddr-x64-thunks* (make-hash-table :test (function equal))))
  (or (gethash name *jit-fnaddr-x64-thunks*)
      (let ((th (%jit-make-bridge-any-thunk name)))
        (when (and th (eql (logand th 15) 0))
          (setf (gethash name *jit-fnaddr-x64-thunks*) th)
          th))))

(defun %jit-make-bridge-thunk (name nargs)
  "Build the x64 bridge thunk for a NARGS-arg call to NAME; its address or NIL."
  (if (or (null nargs) (> nargs 3) (null (%jit-bridge-ensure))
          (>= *jit-bridge-count* (%jit-bridge-cap)))
      nil
      (let ((addr (%jit-thunk-alloc)))
        (if (null addr) nil (%jit-thunk-fill addr name nargs)))))

;;; x64 LINKAGE STUBS -- late binding for native calls to runtime DEFUNs.
;;; A native caller bakes its callee's address (`movabs rax, imm64; call rax'),
;;; so a callee redefined afterwards went unseen by every caller already built
;;; (the residual %JIT-INSTALL-NATIVE-FNS documents).  aarch64 has LINKAGE
;;; CELLS; this is x64's equivalent without a translator change: a call to a
;;; runtime DEFUN that is native at relocation time bakes the address of a
;;; per-name 16-byte stub instead,
;;;     +0  FF 25 02 00 00 00   jmp qword [rip+2]
;;;     +6  CC CC
;;;     +8  target (raw code address, an aligned 8-byte store)
;;; and every (re)definition rewrites the target: the new native code, or a
;;; late-binding any-arity bridge that resolves the name at call time when the
;;; new definition is an interpreter trampoline.  One indirect jump per call.
;;; Needed by default once DEFUNs go native on their own (the hot-function JIT):
;;; before that, a caller compiled while its callee was interpreted reached it
;;; through a bridge and was late-bound anyway.  The stubs hold arena addresses
;;; and are not moved by %JIT-AFTER-RELOCATE: x64 restores its arena at a fixed
;;; address.
(defvar *jit-x64-stubs* nil
  "NAME -> (STUB-ADDRESS . ANY-BRIDGE-THUNK-or-NIL), x64 linkage stubs.")

(defun %jit-x64-stub-set (stub addr)
  ;; RAW-ADDR, as %JIT-LCELL-SET: a :u64 store writes a fixnum's TAGGED bits,
  ;; so half the (16-aligned) address leaves exactly ADDR in the word.
  (setf (mem-ref (+ stub 8) :u64) (ash addr -1)))

(defun %jit-x64-stub (name addr)
  "NAME's linkage stub, pointed at raw code address ADDR; NIL if no exec slot."
  (when (null *jit-x64-stubs*)
    (setq *jit-x64-stubs* (make-hash-table :test (function equal))))
  (let ((e (gethash name *jit-x64-stubs*)))
    (if e
        (progn (%jit-x64-stub-set (car e) addr) (car e))
        (let ((a (and (%jit-bridge-ensure) (%jit-thunk-alloc))))
          (when a
            (%jit-emit-bytes a (list #xFF #x25 2 0 0 0 #xCC #xCC))
            (%jit-x64-stub-set a addr)
            (puthash name *jit-x64-stubs* (cons a nil))
            a)))))

(declaim (overridable %jit-x64-stub-retarget))   ; the web arm (build-web.lisp): its thunks
(defun %jit-x64-stub-retarget (name addr)
  "NAME was (re)defined: point its stub, if it has one, at native ADDR -- or,
   with ADDR NIL, at a bridge that resolves NAME when called."
  (let ((e (and *jit-x64-stubs* (gethash name *jit-x64-stubs*))))
    (when e
      (if addr
          (%jit-x64-stub-set (car e) addr)
          (let ((th (or (cdr e)
                        (let ((b (%jit-make-bridge-any-thunk name)))
                          (when b (setf (cdr e) b))
                          b))))
            (when th (%jit-x64-stub-set (car e) th)))))))

;;; SETTLING.  A call site patches itself when it is first taken with its callee
;;; native (%JIT-BRIDGE-SELF-PATCH), but never on an image with threads.  A desk
;;; on a PC starts its threads before nearly all of its code first runs, so of
;;; its 37,000 sites 31,800 went by their bridge for ever: a syscall of a space's
;;; took 20 us instead of 13, an Android application twice as long to open.  So whoever
;;; makes such an image settles all of them at once, before it is saved.
(defun %jit-settle-bridges (&optional (from 0))
  "Point the call sites from index FROM on that still go by their bridge, and
   whose callee is native code by now, at its linkage stub, which every
   redefinition retargets.  How many.  A site whose callee has no stub, or goes
   by its bare name, is left.  For x86-64 with no other core in native code: the
   address is one store, so a thread of this core, wherever it was interrupted,
   never meets half of it."
  (let ((held (%eval-lock-acquire)) (sites *jit-bridge-sites*) (names *jit-bridge-names*)
        (sft *symbol-function-table*) (n (or *jit-bridge-count* 0)) (done 0) (i from))
    (unwind-protect
         (when (and sites (not (fixnump sites)) names (not (eq *jit-target-arch* :aarch64)))
           (loop
             (when (or (>= i n) (>= i (length sites))) (return))
             (let* ((s (svref sites i))
                    (site (if (and (consp s) (eq (car s) :retired)) (cdr s) s))
                    (nm (and (consp site) (aref names i)))
                    (p (and (stringp nm) (%gethash-pair nm sft)))
                    (word (if (and (consp p) (cdr p)) (%val->word (cdr p)) 0)))
               (when (eql (logand word 15) 3)
                 (let ((stub (%jit-x64-stub nm (- word 3))))
                   (when stub
                     ;; half the (even) address: a :u64 store writes a fixnum's tagged bits
                     (setf (mem-ref (+ (car site) (cdr site)) :u64) (ash stub -1))
                     (setf (svref sites i) nil)
                     (setq done (+ done 1))))))
             (setq i (+ i 1))))
      (when (> held 0) (%eval-lock-release)))
    done))

;;; aarch64 bridge thunk (96-byte slot; words, I-cache flushed).  V0..V3 =
;;; x0..x3.  Layout:
;;;   [mov x3,x2 / mov x2,x1 / mov x1,x0 as needed]
;;;   movz/movk x0 <- tagged idx            (4 words, via %jit-write-movz-quad)
;;;   movz w16, #nargs+1                     52800010 | n<<5
;;;   movz/movk x17 <- #x10000150            (4 words)
;;;   str w16, [x17]                         B9000230
;;;   movz/movk x16 <- bridge-N entry        (4 words)
;;;   br x16                                 D61F0200
(defun %jit-emit-word32 (addr w)
  (setf (mem-ref addr :u8) (logand w 255))
  (setf (mem-ref (+ addr 1) :u8) (logand (ash w -8) 255))
  (setf (mem-ref (+ addr 2) :u8) (logand (ash w -16) 255))
  (setf (mem-ref (+ addr 3) :u8) (logand (ash w -24) 255))
  4)

(defun %jit-emit-quad-placeholder (addr rd)
  "MOVZ/MOVK placeholder quad for register RD (imm16 = 0); 16 bytes."
  (%jit-emit-word32 addr (logior #xD2800000 rd))
  (%jit-emit-word32 (+ addr 4) (logior #xF2A00000 rd))
  (%jit-emit-word32 (+ addr 8) (logior #xF2C00000 rd))
  (%jit-emit-word32 (+ addr 12) (logior #xF2E00000 rd))
  16)

(defun %jit-thunk-alloc-aarch64 ()
  (when (> (+ *jit-thunk-bump* 96) 4096)
    (%jit-thunk-new-page))
  (if (null *jit-thunk-page*)
      nil
      (let ((a (+ *jit-thunk-page* *jit-thunk-bump*)))
        (setq *jit-thunk-bump* (+ *jit-thunk-bump* 96))
        a)))

(defun %jit-thunk-emit-shift-aarch64 (addr nargs)
  (let ((k 0))
    (when (>= nargs 3) (setq k (+ k (%jit-emit-word32 (+ addr k) #xAA0203E3))))  ; mov x3,x2
    (when (>= nargs 2) (setq k (+ k (%jit-emit-word32 (+ addr k) #xAA0103E2))))  ; mov x2,x1
    (when (>= nargs 1) (setq k (+ k (%jit-emit-word32 (+ addr k) #xAA0003E1))))  ; mov x1,x0
    k))

(defun %jit-emit-thread-delta-aarch64 (addr k rd scratch)
  "Emit `Xrd += this thread's window delta' (translate-aarch64's
   A64-ADD-THREAD-DELTA, as bytes), using SCRATCH; nothing when the image's
   window is not per-thread.  Returns bytes written.  A thunk that stores to a
   window slot (nargs, the #'NAME index) must address THIS thread's copy — an
   absolute store hits the main thread's."
  (if (not (and (boundp (quote *a64-tls-window*)) *a64-tls-window*))
      0
      (let ((n 0)
            (tsd (and (boundp (quote *a64-tls-tsd-offset*)) *a64-tls-tsd-offset*)))
        (if tsd
            (progn
              (%jit-emit-word32 (+ addr k)                                    ; mrs x, TPIDRRO_EL0 / TPIDR_EL0
                                (logior (if (and (boundp (quote *a64-tls-tsd-tpidr*)) *a64-tls-tsd-tpidr*)
                                            #xD53BD040 #xD53BD060)
                                        scratch))
              (%jit-emit-word32 (+ addr k 4)                                  ; ldr x, [x, #tsd]
                                (logior #xF9400000 (ash (ash tsd -3) 10) (ash scratch 5) scratch))
              (setq n 8))
            (progn
              (%jit-emit-word32 (+ addr k) (logior #xD53BD040 scratch))       ; mrs x, TPIDR_EL0
              (setq n 4)))
        (%jit-emit-word32 (+ addr k n)                                        ; add rd, rd, x
                          (logior #x8B000000 (ash scratch 16) (ash rd 5) rd))
        (+ n 4))))

(defun %jit-thunk-emit-tail-aarch64 (addr k idx nargs)
  ;; nargs is a PER-THREAD window slot: add this thread's delta to its address
  ;; (see %JIT-EMIT-THREAD-DELTA-AARCH64 and x64's %JIT-THUNK-EMIT-TAIL).
  (%jit-emit-quad-placeholder (+ addr k) 0)
  (%jit-write-movz-quad addr k (ash idx 1))
  (%jit-emit-quad-placeholder (+ addr k 16) 17)
  (%jit-write-pcrel-quad addr (+ k 16) (%conv-addr #x10000150))
  (let ((j (+ k 32)))
    (setq j (+ j (%jit-emit-thread-delta-aarch64 addr j 17 16)))
    (%jit-emit-word32 (+ addr j) (logior #x52800010 (ash (+ nargs 1) 5)))   ; movz w16, #nargs+1
    (%jit-emit-word32 (+ addr j 4) #xB9000230)                              ; str w16, [x17]
    (%jit-emit-quad-placeholder (+ addr j 8) 16)
    (%jit-write-pcrel-quad addr (+ j 8) (%jit-bridge-entry nargs))
    (%jit-emit-word32 (+ addr j 24) #xD61F0200)                             ; br x16
    (+ j 28)))

(defun %jit-thunk-fill-aarch64 (addr name nargs)
  (let ((idx *jit-bridge-count*))
    (setf (aref *jit-bridge-names* idx) name)
    (setq *jit-bridge-count* (+ idx 1))
    (%jit-thunk-emit-tail-aarch64 addr (%jit-thunk-emit-shift-aarch64 addr nargs) idx nargs)
    (%jit-icache-flush addr 96)
    addr))

(defun %jit-make-bridge-thunk-aarch64 (name nargs)
  (if (or (null nargs) (> nargs 3) (null (%jit-bridge-ensure))
          (>= *jit-bridge-count* (%jit-bridge-cap)))
      nil
      (let ((addr (%jit-thunk-alloc-aarch64)))
        (if (null addr) nil (%jit-thunk-fill-aarch64 addr name nargs)))))

;;; NARGS-GENERIC LATE-BINDING #'NAME THUNK (aarch64) — the follow-on the frel
;;; comment below names.  A `#'NAME` used as a VALUE (funcall / apply / every /
;;; mapcar #'name, or the keyword MAKE-ARRAY expansion's `#'MAKE-ARRAY`) used to
;;; FAIL the whole page on aarch64 — correct (never bake a stale address) but it
;;; interpreted every such form.  Measured on reel's VP8 decoder: 118 of 121
;;; fn-addr failures were `#'MAKE-ARRAY`, taking vp8-idct / vp8-iwht /
;;; decode-key-frame / decode-macroblocks off the native path (idct ~70 ms a
;;; call under TCG vs microseconds native).
;;;
;;; The existing nargs-SPECIFIC thunk shifts x0..x3 to make room for the name
;;; index in x0 and bumps nargs — so it needs the arity at build time and cannot
;;; serve a value that may be called with any arity.  This thunk instead passes
;;; the index OUT-OF-BAND: it writes idx to a fixed slot through scratch x17 and
;;; `br`s to %JIT-BRIDGE-ANY with every argument register, the caller's stack
;;; pushes and the nargs slot UNTOUCHED.  The bridge's own &rest prologue then
;;; collects exactly the caller's arguments (the #x0530 copy, cap 64) and
;;; APPLYs the name resolved AT CALL TIME — late-bound on every call, which is
;;; also the correct behaviour for a name CLOS redefines later (the staleness
;;; that got the board shipped MODUS_RPI_JIT=0).  Closure-vs-native entry is
;;; delegated to Lisp FUNCALL, so no hand-written dispatch.
;;;
;;; Reentrancy: the slot is written by the thunk immediately before the branch
;;; and read by the bridge's body before it makes any call; nothing intervenes
;;; on one thread, and the slot is PER-THREAD (an AArch64 window offset,
;;; compiler.lisp %TLS-WINDOW-A64-OFFSET-P; the thunk adds its thread's delta)
;;; so two threads cannot trade indices.  Slot #x10000178 is the free 8 bytes in the
;;; convention block (#x150 nargs … #x1D0 all taken; #x1F0 is the write-char
;;; scratch).  One thunk per NAME, cached, so `#'foo` from many pages shares an
;;; address.  Layout (14 words, in a 96-byte slot):
;;;   movz/movk x17 <- idx (raw)         4 words
;;;   movz/movk x16 <- #x10000178        4 words
;;;   str  w17, [x16]                    B9000211
;;;   movz/movk x16 <- bridge-any entry  4 words
;;;   br   x16                           D61F0200
(defun %jit-fnaddr-idx-slot () (%conv-addr #x10000178))
(defvar *jit-fnaddr-thunks* nil "Alist NAME-string -> thunk address (one per name).")
(defvar *jit-fnaddr-thunk-index* nil
  "EQUAL hash NAME-string -> its *JIT-FNADDR-THUNKS* entry.  The alist is
   searched at every call-site relocation and every redefinition, and with one
   thunk per not-yet-native callee it runs to thousands of names: a STRING=
   scan per lookup.  Built from the alist on first use, so an older snapshot
   (alist only) gets one too.")

;; A caller compiled before its callee existed links the callee's thunk under the
;; name it read, "PKG::F", while a later DEFUN in a build-baked package is keyed
;; BARE, "F" (%SYM-NAME-OR-HASH), and invalidates that key: the qualified thunk
;; kept the first definition's native code cached for good (aarch64; x64's
;; forward calls go through the bridge cache, bumped by *JIT-BRIDGE-GEN*).  So a
;; redefinition of F also clears the thunks of the qualified names that fall
;; back to it.
(defvar *jit-fnaddr-thunk-aliases* nil
  "EQUAL hash BARE-name -> the package-qualified names with a #'NAME thunk whose
   %MVM-RUNTIME-FALLBACK-NAME is it.  Built from *JIT-FNADDR-THUNKS* on first use.")
(defun %jit-fnaddr-thunk-note-alias (name)
  (let ((bare (and (stringp name) (%mvm-runtime-fallback-name name))))
    (when bare
      (let ((old (gethash bare *jit-fnaddr-thunk-aliases*)))
        (unless (member name old :test (function string=))
          (setf (gethash bare *jit-fnaddr-thunk-aliases*) (cons name old)))))))
(defun %jit-fnaddr-thunk-aliases-of (name)
  "The qualified names with thunks that fall back to the bare NAME."
  (when (and (stringp name) *jit-fnaddr-thunks*)
    (when (null *jit-fnaddr-thunk-aliases*)
      (setq *jit-fnaddr-thunk-aliases* (make-hash-table :test (function equal)))
      (dolist (e *jit-fnaddr-thunks*) (%jit-fnaddr-thunk-note-alias (car e))))
    (gethash name *jit-fnaddr-thunk-aliases*)))
(defun %jit-fnaddr-thunk-entry (name)
  "NAME's (NAME . thunk-address) entry, or NIL."
  (when (and (stringp name) *jit-fnaddr-thunks*)
    (when (null *jit-fnaddr-thunk-index*)
      (let ((h (make-hash-table :test (function equal))))
        (dolist (e *jit-fnaddr-thunks*)
          (unless (gethash (car e) h) (setf (gethash (car e) h) e)))
        (setq *jit-fnaddr-thunk-index* h)))
    (gethash name *jit-fnaddr-thunk-index*)))
(defun %jit-bridge-any (&rest args)
  "Late-bound target of a #'NAME value thunk: resolve the name whose index the
   thunk stored in the fn-addr slot, then apply it to the caller's arguments."
  (let* ((idx (mem-ref #x10000178 :u32))
         (gen *jit-bridge-gen*)
         (f (%jit-bridge-lookup idx)))
    ;; Cache a NATIVE target (tag-3 code word) in the thunk so the next call
    ;; branches straight to it; a heap function (interpreted closure, tag 9)
    ;; keeps taking this path.  Cleared by %jit-fnaddr-thunk-invalidate on
    ;; redefinition.
    (let ((word (%val->word f)))
      ;; Not when the generation moved during the lookup: F may be a USE-VALUE
      ;; restart's, which stands in for this one call.
      (when (and (eql (logand word 15) 3) (eql gen *jit-bridge-gen*))
        (let* ((nm (aref *jit-bridge-names* idx))
               (h (%jit-fnaddr-thunk-entry nm)))
          ;; RAW-ADDR-AUDIT: the thunk's LDR reads the slot's RAW bits, and a
          ;; Lisp (setf (mem-ref … :u64)) stores the value's tagged form
          ;; (fixnum n is stored as n<<1), so store HALF the (4-aligned)
          ;; address — its raw bits are then exactly the entry address.
          ;; Storing the address itself branched to twice it (a recovered
          ;; fault, surfacing as #(SIMPLE-ERROR NIL)).
          ;; Only while this process can write code: a restored snapshot's
          ;; thunks are signed, read-only pages on iOS (lib/save-image.lisp),
          ;; and there every call takes this slow path instead.
          (when (and h (%jit-enabled-p))
            (setf (mem-ref (%jit-fnaddr-thunk-cache-slot (cdr h)) :u64)
                  (ash (- word 3) -1))))))
    (apply f args)))

;; The overflow region's state (see %JIT-OVF-UP-P, by %JIT-ARENA-ROOM-P).
(defvar *jit-ovf-state* nil
  "NIL: never (this session builds); :ARMED: a saved core, the region not looked at yet; :UP; :OFF.")
(defvar *jit-ovf-segs* nil "The region's segments, (LO . HI) each; LO's first word is its next byte.")
(defparameter *jit-ovf-windows* '((#x12000000 . #x1DC00000) (#x20200000 . #x2B000000))
  "Where the overflow region may lie: the fixed heap's range, less its scratch addresses.")

(defun %jit-before-save ()
  "Before a snapshot (lib/save-image.lisp): empty every #'NAME thunk's cached
   target.  It is an absolute address in a code page, which a restore at
   another slide could not correct where the pages are read-only (iOS)."
  (dolist (h *jit-fnaddr-thunks*)
    (setf (mem-ref (%jit-fnaddr-thunk-cache-slot (cdr h)) :u64) 0))
  (setq *native-sym-cache* nil)              ; resolved again after a restore
  ;; The overflow region's code is not in the core: a session that used it cannot save.  The core
  ;; this saves takes the region up after its restore (%JIT-OVF-UP-P).
  (when (and (eq *jit-ovf-state* :up) (> (%jit-ovf-used) 0))
    (error "save: ~D bytes of JIT code are in the overflow region, which a core does not carry"
           (%jit-ovf-used)))
  (setq *jit-ovf-state* :armed *jit-ovf-segs* nil)
  nil)

(defun %jit-after-relocate (l0 l1 d)
  "After a restore at another slide: move by D what the arena's DATA pages
   hold as raw addresses -- each linkage cell's native entry address, and the
   mutex-cell allocator's base, next and limit (net/hosted-sync.lisp
   %SYNC-CELL-CTL, when it lives in a data page).  The pages' own addresses,
   held in Lisp variables, were moved with the rest of the heap."
  (let ((ctl (and (boundp (quote *sync-ctl*)) *sync-ctl*)))
    (when (and (integerp ctl) (> ctl 0))
      (dolist (off (list #x08 #x10 #x18))
        (let ((a (%gc-read64 (+ ctl off))))
          (when (and (>= a l0) (< a l1))
            (%gc-write64 (+ ctl off) (+ a d)))))))
  (when *jit-lcell-table*
    (maphash (lambda (name cell)
               (declare (ignore name))
               (let ((a (%gc-read64 cell)))
                 (when (and (>= a l0) (< a l1))
                   (%gc-write64 cell (+ a d)))))
             *jit-lcell-table*))
  nil)
(defun %jit-bridge-any-entry ()
  (- (%val->word (symbol-function (quote %jit-bridge-any))) 3))
(defun %jit-fnaddr-thunk-cache-slot (addr)
  "Byte offset of the cached native target inside a #'NAME thunk (the 96-byte
   slot is 16-aligned, so +88 is an 8-aligned data word after the code, which
   is up to 80 bytes with the per-thread delta).  0 = not cached: take the
   slow path."
  (+ addr 88))

(defvar *jit-bridge-fns* nil
  "THE BRIDGE'S FUNCTION CACHE: IDX -> the function the #'NAME thunk IDX last
   resolved to, valid while *JIT-BRIDGE-FN-GENS*[IDX] is *JIT-BRIDGE-GEN*.  A
   NATIVE target is cached in the thunk itself and never gets here; this is for
   the rest -- a closure, which is every runtime DEFCLASS accessor and GF stub --
   whose every call re-hashed its name string in *SYMBOL-FUNCTION-TABLE*: ~5 us
   of a 7.8 us slot accessor.  Filled on the main thread only (a worker's lookup
   result may be its own region's object; see %MVM-ON-MAIN-THREAD-P).")
(defvar *jit-bridge-fn-gens* nil)
(defvar *jit-bridge-gen* 0
  "Bumped by every %JIT-FNADDR-THUNK-INVALIDATE -- any redefinition -- which
   empties the whole bridge function cache at once.")

(defun %jit-bridge-lookup (idx)
  "%JIT-BRIDGE-RESOLVE through *JIT-BRIDGE-FNS*."
  (let ((v *jit-bridge-fns*) (g *jit-bridge-fn-gens*) (gen *jit-bridge-gen*))
    (if (and v (< idx (length v)) (eql (aref g idx) gen))
        (aref v idx)
        (let ((f (%jit-bridge-resolve idx)))
          (when (%mvm-on-main-thread-p)
            (when (or (null v) (>= idx (length v)))
              (let* ((n (max 1024 (* 2 (+ idx 1))))
                     (nv (make-array n :initial-element nil))
                     (ng (make-array n :initial-element nil)))
                (when v
                  (dotimes (i (length v))
                    (aset nv i (aref v i))
                    (aset ng i (aref g i))))
                (setq *jit-bridge-fns* nv *jit-bridge-fn-gens* ng v nv g ng)))
            (aset v idx f)
            (aset g idx gen))
          f))))

;;; ============================================================
;;; REDEFINING A KERNEL FUNCTION
;;; ============================================================
;;; Functions compiled into the image call each other with a direct BL / CALL, so
;;; a runtime DEFUN or (SETF FDEFINITION) of one of them reached only the callers
;;; that look the name up -- the REPL, FUNCALL, JIT code through its linkage
;;; cells -- and never the rest of the kernel: a fix typed at the board's REPL to
;;; a driver function did nothing until every caller up the chain was retyped too.
;;;
;;; (What follows is x64 and aarch64; i386, arm32, ppc32, RISC-V and 68k, hosted or bare, do
;;; the same through their native tiers: mvm/jit-pads.lisp; the 68k Mac has its own one-word
;;; pads, mvm/mac68k-redefine.lisp.  Another image built without a tier has no pads: there
;;; an image function's own callers keep the original.)
;;;
;;; So every image function has TWO entry points (the translators' CALL PAD): a
;;; direct call lands on 16 inert bytes that fall through into the function, and
;;; the function OBJECT -- #'NAME, the symbol-function table -- is the address 16
;;; bytes on.  The first redefinition of a kernel function rewrites its pad into
;;; a jump to NAME's late-binding entry -- the #'NAME thunk (aarch64) or the
;;; any-arity bridge thunk (x64), which resolve the current definition at call
;;; time, interpreted or native.  Every direct caller now goes there; a caller
;;; holding the OLD function object enters past the pad and runs the old code,
;;; as in CL, so the advice idiom (let ((old #'f)) (setf (fdefinition 'f) ...
;;; (apply old args))) works, and so does putting the old object back.
;;;
;;; The pad is written one aligned 32-bit word at a time, in an order that never
;;; leaves a half-written instruction reachable from its first byte: first a
;;; short jump over the pad (the fall-through, still), then the target word, then
;;; the jump.  A thread already standing INSIDE the pad's second half while it is
;;; written is the one window, nanoseconds wide.
;;;
;;; Kernel code is writable where this runs: the hosted ELF's one LOAD segment is
;;; RWE, and the Pi maps its image Normal, executable and writable.  A saved core
;;; does not carry kernel code, so %KERNEL-REDIRECTS-REAPPLY redoes the patches
;;; after a restore.

(defvar *kernel-redirects* nil
  "EQUAL hash: NAME -> the address of its patched call pad.")
(defvar *kernel-redirect-seen* nil
  "EQUAL hash of every NAME the redefinition hook has seen.  Only a name's FIRST
   redefinition can find its kernel code in the table -- after that the table
   may hold anything, even another kernel function (SETF FDEFINITION of #'G).")

;; The seams of mvm/jit-pads.lisp, the other targets' pads.
(declaim (overridable %kernel-pads-p %kernel-pad-bytes %kernel-pad-state %kernel-pad-prepack
                      %kernel-patch-pad %kernel-redirect-target %krest-function))

(defun %kernel-pads-p ()
  "Can this process redirect the image's callers?"
  (and (%jit-enabled-p) (member *jit-target-arch* (quote (:aarch64 :x64)))))

(defun %kernel-pad-bytes () 16)

(defun %kernel-pad-state (pad)
  "PAD (16 bytes before a function object): :PRISTINE, :PATCHED, or NIL when it
   is not a call pad at all (runtime-JIT code, or an image built without pads)."
  (let ((w0 (mem-ref pad :u32)) (w1 (mem-ref (+ pad 4) :u32))
        (w2 (mem-ref (+ pad 8) :u32)) (w3 (mem-ref (+ pad 12) :u32)))
    (if (eq *jit-target-arch* :aarch64)
        (cond ((and (eql w0 #xAA1103F1) (eql w1 #xAA1103F1)          ; orr x17,xzr,x17
                    (eql w2 #xAA1103F1)
                    (or (eql w3 #xAA1103F1)
                        (eql (logand w3 #xFFFFE01F) #xD28A4011)))     ; movz x17,#x52nn
               :pristine)
              ((and (eql w0 #x58000051) (eql w1 #xD61F0220)) :patched))
        (cond ((and (eql w0 #x00841F0F) (eql w1 #x4441504B)          ; nop [rax+rax+"KPAD"]
                    (eql w2 #x00841F0F)
                    (or (eql w3 #x4441504B)
                        (eql (logand w3 #xFF00FFFF) #x4400524B)))      ; ... "KR<n>D"
               :pristine)
              ((and (eql w0 #x000225FF) (eql w1 #x90660000)) :patched)))))

(defun %kernel-pad-prepack (pad)
  "A pristine pad's record of how its callers call: the required-argument count
   N when they may PRE-PACK the &rest list (compile-call's static-rest path:
   arguments N.. arrive as ONE list, nargs slot 255), else NIL."
  (let ((w3 (mem-ref (+ pad 12) :u32)))
    (if (eq *jit-target-arch* :aarch64)
        (when (eql (logand w3 #xFFFFE01F) #xD28A4011)
          (logand (ash w3 -5) 255))
        (when (eql (logand w3 #xFF00FFFF) #x4400524B)
          (logand (ash w3 -16) 255)))))

(defun %kernel-patch-pad (pad to)
  "Make the call pad at PAD an absolute jump to TO.  aarch64: ldr x17,#8 /
   br x17 / .quad (x17 is the intra-call scratch; nothing at a function's entry
   reads it).  x64: jmp qword [rip+2] / xchg ax,ax / .quad."
  (let ((a64 (eq *jit-target-arch* :aarch64)))
    ;; 1. jump over the pad -- behaviour unchanged, and nothing new enters it
    (setf (mem-ref pad :u32) (if a64 #x14000004 #x90660EEB))   ; b .+16 | jmp short .+16
    (%jit-icache-flush pad 16)
    ;; 2. the target word (8-aligned)
    (setf (mem-ref (+ pad 8) :u32) (logand to #xFFFFFFFF))
    (setf (mem-ref (+ pad 12) :u32) (logand (ash to -32) #xFFFFFFFF))
    ;; 3. the jump's second word, then its first
    (setf (mem-ref (+ pad 4) :u32) (if a64 #xD61F0220 #x90660000))
    (%jit-icache-flush pad 16)
    (setf (mem-ref pad :u32) (if a64 #x58000051 #x000225FF))
    (%jit-icache-flush pad 16)
    t))

(defun %kernel-redirect-target (name prepack pad)
  "NAME's late-binding entry (raw code address) or NIL.  PREPACK (a required
   count, see %KERNEL-PAD-PREPACK) routes the calls through %KREST-n instead.  aarch64: its #'NAME
   thunk, which caches a native target.  x64: its linkage stub, which every
   (re)definition retargets -- at new native code directly, else at an
   any-arity bridge that resolves NAME when called."
  pad
  (if prepack
      (%kernel-rest-thunk name prepack)
  (if (eq *jit-target-arch* :aarch64)
      (%jit-make-fnaddr-thunk-aarch64 name)
      (let ((e (and *jit-x64-stubs* (gethash name *jit-x64-stubs*))))
        (if e
            (car e)
            (let ((b (%jit-make-bridge-any-thunk name)))
              (when b
                (let ((st (%jit-x64-stub name b)))
                  (when st (setf (cdr (gethash name *jit-x64-stubs*)) b))
                  st))))))))

;;; PRE-PACKED &REST.  A kernel caller of a function with &rest (or &key) and no
;;; &optional conses the rest list ITSELF and passes it as one argument after the
;;; N required ones, with 255 in the nargs slot (compile-call's static-rest
;;; path).  Only the callee knows N, so neither late-binding entry above can take
;;; that call: their &REST prologues read the first argument as the packed list.
;;; %KREST-N is compiled by the same compiler with the same shape, so its
;;; prologue accepts both conventions -- pre-packed, and an honest nargs from
;;; FUNCALL / JIT code -- and APPLYs NAME's current definition, found through
;;; the index the thunk passes out of band exactly as %JIT-BRIDGE-ANY's.  The
;;; index is read first, before anything can call another thunk.  Each %KREST-N
;;; is ~35 KB -- the &REST prologue, which every &rest function carries -- so
;;; there are four: 375 of the image's 382 pre-packed functions take at most 3
;;; required arguments (MERGE, ENCODE-UNIVERSAL-TIME and four internals take
;;; more, and their kernel callers keep the old definition, said at the time).
(defun %krest-function (idx)
  "The function the adapters' out-of-band index IDX names."
  (%jit-bridge-lookup idx))
(defun %krest-apply (idx args)
  ;; The adapters' one APPLY site.
  (apply (%krest-function idx) args))
(defun %krest-0 (&rest r)
  (%krest-apply (mem-ref #x10000178 :u32) r))
(defun %krest-1 (a &rest r)
  (%krest-apply (mem-ref #x10000178 :u32) (cons a r)))
(defun %krest-2 (a b &rest r)
  (%krest-apply (mem-ref #x10000178 :u32) (cons a (cons b r))))
(defun %krest-3 (a b c &rest r)
  (%krest-apply (mem-ref #x10000178 :u32) (cons a (cons b (cons c r)))))

(defun %krest-entry (n)
  "Raw entry of the adapter for N required arguments, or NIL past the last."
  (let ((f (case n
             (0 (function %krest-0)) (1 (function %krest-1)) (2 (function %krest-2))
             (3 (function %krest-3)))))
    (when f (- (%val->word f) 3))))

(defun %krest-too-many (name n)
  (format *error-output* "~&;; ~A: ~D required arguments before a pre-packed &rest -- kernel callers keep the old definition~%" name n)
  nil)

(defvar *kernel-rest-thunks* nil "EQUAL hash: NAME -> its %KREST thunk.")

(defun %kernel-rest-thunk (name n)
  "A thunk that passes NAME's bridge index out of band and jumps to %KREST-N;
   NIL when there is no such adapter (the function is then left early-bound,
   and said so) or no executable slot."
  (let ((old (and *kernel-rest-thunks* (gethash name *kernel-rest-thunks*)))
        (to (%krest-entry n)))
    (cond
      (old old)
      ((null to) (%krest-too-many name n))
      (t
       (let ((th (if (eq *jit-target-arch* :aarch64)
                     (%kernel-rest-thunk-aarch64 name to)
                     (%jit-make-bridge-any-thunk name to))))
         (when th
           (when (null *kernel-rest-thunks*)
             (setq *kernel-rest-thunks* (make-hash-table :test (function equal))))
           (puthash name *kernel-rest-thunks* th))
         th)))))

(defun %kernel-rest-thunk-aarch64 (name to)
  "The slow path of a #'NAME thunk (%JIT-FNADDR-THUNK-FILL-AARCH64) alone, ending
   in a branch to TO: no cached target, since a cached native definition would be
   entered with the caller's pre-packed arguments."
  (if (or (null (%jit-bridge-ensure)) (>= *jit-bridge-count* (%jit-bridge-cap)))
      nil
      (let ((addr (%jit-thunk-alloc-aarch64)))
        (when addr
          (let ((idx *jit-bridge-count*) (k 0))
            (setf (aref *jit-bridge-names* idx) name)
            (setq *jit-bridge-count* (+ idx 1))
            (%jit-emit-quad-placeholder (+ addr k) 17)
            (%jit-write-movz-quad addr k idx)
            (setq k (+ k 16))
            (%jit-emit-quad-placeholder (+ addr k) 16)
            (%jit-write-pcrel-quad addr k (%jit-fnaddr-idx-slot))
            (setq k (+ k 16))
            (setq k (+ k (%jit-emit-thread-delta-aarch64 addr k 16 9)))   ; x16 += delta (x9 scratch)
            (%jit-emit-word32 (+ addr k) #xB9000211)          ; str w17, [x16]
            (setq k (+ k 4))
            (%jit-emit-quad-placeholder (+ addr k) 16)
            (%jit-write-pcrel-quad addr k to)
            (setq k (+ k 16))
            (%jit-emit-word32 (+ addr k) #xD61F0200)          ; br x16
            (%jit-icache-flush addr 96)
            addr)))))

(defvar *kernel-code-read-only* nil
  "T once a pad write has faulted: this process cannot write the image's code.")

(defun %kernel-redirect (name old)
  "OLD, NAME's definition being replaced, is a code object: if it has a pristine
   call pad, point the pad at NAME's late binding.

   WHERE THE IMAGE'S CODE IS READ-ONLY -- the Darwin runner and the phone map it
   r-x -- the pad's first store faults, before it has changed a byte, and the
   redefinition must still happen: this is called from inside DEFUN, and a fault
   escaping it lost the DEFUN itself (sb-gray's 31 %GRAY-WRAP wrappers, so no CL
   stream function reached a Gray stream on iOS).  There a redefinition reaches
   what looks the name up -- FUNCALL, the REPL, JIT code through its linkage
   cells -- and the image's own direct callers keep the original, as before
   2026-10-14."
  (when *kernel-code-read-only* (return-from %kernel-redirect nil))
  (let ((pad (- (%val->word old) 3 (%kernel-pad-bytes))))
    (when (eq (%kernel-pad-state pad) :pristine)
      (let ((target (%kernel-redirect-target name (%kernel-pad-prepack pad) pad)))
        (when target
          (unless (handler-case (%kernel-patch-pad pad target)
                    (error () (setq *kernel-code-read-only* t) nil))
            (return-from %kernel-redirect nil))
          (when (null *kernel-redirects*)
            (setq *kernel-redirects* (make-hash-table :test (function equal))))
          (puthash name *kernel-redirects* pad)
          t)))))

(declaim (overridable %kernel-redirect-hook))   ; the web arm (build-web.lisp): no pads
(defun %kernel-redirect-hook (name)
  "From %JIT-FNADDR-THUNK-INVALIDATE, before NAME's binding changes."
  (when (and (stringp name) (> (length name) 0) (%kernel-pads-p)
             (boundp (quote *symbol-function-table*)) *symbol-function-table*
             (%mvm-on-main-thread-p))
    (when (null *kernel-redirect-seen*)
      (setq *kernel-redirect-seen* (make-hash-table :test (function equal))))
    (unless (gethash name *kernel-redirect-seen*)
      (puthash name *kernel-redirect-seen* t)
      (let ((old (gethash name *symbol-function-table*)))
        ;; (Not "unless registered": a DEFUN registers its module before this
        ;; runs.  The first-seen rule is what tells kernel code apart.)
        (when (and old (eql (logand (%val->word old) 15) 3))
          (%kernel-redirect name old))))))

(defun %kernel-redirects-reapply ()
  "After a core restore: the image's code came from the binary, unpatched."
  (when *kernel-redirects*
    (maphash (lambda (name pad)
               (when (eq (%kernel-pad-state pad) :pristine)
                 (let ((target (%kernel-redirect-target name (%kernel-pad-prepack pad) pad)))
                   (when target (%kernel-patch-pad pad target)))))
             *kernel-redirects*))
  nil)

;;; THE SAME FUNCTION AGAIN.  A running image given a library's next release is given mostly
;;; functions it has: installing those makes garbage of machine code nobody can free, and takes the
;;; time a desk stands still.  Where *FN-CODE* is a table, a pea's DEFUN is remembered by what it was
;;; made of (mvm/fasl.lisp, %FASL-EVAL), and one made of the same is left alone.
(defvar *fn-code* nil
  "NIL (off), or an EQL hash table: a function name's hash -> the hash of the packed module it is from.
   No entry: defined some other way since.")
(defun %fn-code-forget (name)
  "NAME is getting a definition, or losing the one it has."
  (when (and (boundp (quote *fn-code*)) *fn-code*)
    (remhash (compute-name-hash name) *fn-code*)))

(defun %jit-fnaddr-thunk-invalidate (name)
  "A DEFUN / (setf symbol-function) of NAME: drop the cached native target of
   its #'NAME thunk so the next call re-resolves — late binding is what the
   thunk exists for.  No-op when NAME has no thunk (and on x64, which bakes).
   Every call also empties the bridge function cache (*JIT-BRIDGE-GEN*)."
  (%kernel-redirect-hook name)
  (%fn-object-forget name)
  (setq *jit-bridge-gen* (if (integerp *jit-bridge-gen*) (+ *jit-bridge-gen* 1) 1))
  (setq *native-sym-cache* nil)              ; (funcall 'NAME ...) re-resolves
  ;; Only while this process can write code, as the fill above is: a restored iOS
  ;; snapshot's thunks are read-only pages, and their cache slots were emptied before
  ;; the save (%JIT-BEFORE-SAVE), so there is nothing to clear and the store would fault.
  (let ((h (%jit-fnaddr-thunk-entry name)))
    (when (and h (%jit-enabled-p))
      (setf (mem-ref (%jit-fnaddr-thunk-cache-slot (cdr h)) :u64) 0)))
  ;; and the thunks of PKG::NAME linked while NAME was undefined (above)
  (when (%jit-enabled-p)
    (dolist (q (%jit-fnaddr-thunk-aliases-of name))
      (let ((h (%jit-fnaddr-thunk-entry q)))
        (when h (setf (mem-ref (%jit-fnaddr-thunk-cache-slot (cdr h)) :u64) 0)))))
  ;; x64 native callers reach a runtime DEFUN through its linkage stub: until
  ;; a native definition is installed (which retargets it again), resolve late.
  (when (not (eq *jit-target-arch* :aarch64))
    (%jit-x64-stub-retarget name nil))
  ;; AND NATIVE CALLERS: a LINKAGE CELL held the OLD definition's native code,
  ;; and only %JIT-INSTALL-NATIVE-FNS ever repointed it -- so a redefinition
  ;; that is not native (an interpreted DEFUN under hot-only JIT, a
  ;; (SETF FDEFINITION) of a closure) was invisible to every caller compiled
  ;; before it: after JIT-EAGER, i.e. in every saved core, cl-fips's
  ;; (setf (fdefinition 'x) broken) negative controls never reached x, and a
  ;; live patch had to turn *JIT-HOT-ONLY* off to take.  Point the cell at
  ;; NAME's late-binding #'NAME thunk, which resolves the current definition
  ;; at call time; a native install that follows this call (that path calls
  ;; here first) then repoints the cell straight at the new code.  Only for a
  ;; name that HAS a cell -- some native caller links through it.
  (when (and (%jit-enabled-p)
             (boundp (quote *jit-linkage-cells*)) *jit-linkage-cells*
             *jit-lcell-table* (gethash name *jit-lcell-table*))
    (let ((th (%jit-make-fnaddr-thunk-aarch64 name)))
      (when th (%jit-lcell-set name th)))))

(defun %jit-fnaddr-thunk-fill-aarch64 (addr name)
  ;; Layout:   0: ldr x16, [pc+88]   cached native target (raw code address)
  ;;           4: cbz x16, +8        not cached -> slow path
  ;;           8: br  x16            direct: args / nargs / LR untouched
  ;;          12: slow: movz/movk x17 <- idx; movz/movk x16 <- slot;
  ;;              str w17,[x16]; movz/movk x16 <- %jit-bridge-any; br x16
  ;;          88: cache word (8 bytes), 0 until %jit-bridge-any fills it.
  ;; The index slot is PER-THREAD (%JIT-FNADDR-IDX-SLOT): two threads in two
  ;; #'NAME thunks at once each pass their own index — the slow path adds this
  ;; thread's window delta to the slot address, and %JIT-BRIDGE-ANY reads it
  ;; through the window.
  ;; The cached call costs 3 instructions instead of an &rest cons + APPLY
  ;; per call — (every #'zerop blk) ran the slow path once PER ELEMENT.
  (let ((idx *jit-bridge-count*) (k 0))
    (setf (aref *jit-bridge-names* idx) name)
    (setq *jit-bridge-count* (+ idx 1))
    (%jit-emit-word32 (+ addr k) #x580002D0)          ; ldr x16, [pc, #88]
    (setq k (+ k 4))
    (%jit-emit-word32 (+ addr k) #xB4000050)          ; cbz x16, +8
    (setq k (+ k 4))
    (%jit-emit-word32 (+ addr k) #xD61F0200)          ; br x16
    (setq k (+ k 4))
    (setf (mem-ref (%jit-fnaddr-thunk-cache-slot addr) :u64) 0)
    (%jit-emit-quad-placeholder (+ addr k) 17)
    (%jit-write-movz-quad addr k idx)
    (setq k (+ k 16))
    (%jit-emit-quad-placeholder (+ addr k) 16)
    (%jit-write-pcrel-quad addr k (%jit-fnaddr-idx-slot))
    (setq k (+ k 16))
    (setq k (+ k (%jit-emit-thread-delta-aarch64 addr k 16 9)))   ; x16 += delta (x9 scratch)
    (%jit-emit-word32 (+ addr k) #xB9000211)          ; str w17, [x16]
    (setq k (+ k 4))
    (%jit-emit-quad-placeholder (+ addr k) 16)
    (%jit-write-pcrel-quad addr k (%jit-bridge-any-entry))
    (setq k (+ k 16))
    (%jit-emit-word32 (+ addr k) #xD61F0200)          ; br x16
    (%jit-icache-flush addr 96)
    addr))
(defun %jit-make-fnaddr-thunk-aarch64 (name)
  "Thunk address (16-aligned, so |3 is a valid tag-3 word) for #'NAME, or NIL."
  (let ((hit (%jit-fnaddr-thunk-entry name)))
    (if hit
        (cdr hit)
        (if (or (null name) (null (%jit-bridge-ensure)) (>= *jit-bridge-count* (%jit-bridge-cap)))
            nil
            (let ((addr (%jit-thunk-alloc-aarch64)))
              (if (null addr)
                  nil
                  (let ((a (%jit-fnaddr-thunk-fill-aarch64 addr name)))
                    (let ((e (cons name a)))
                      (setq *jit-fnaddr-thunks* (cons e *jit-fnaddr-thunks*))
                      (when *jit-fnaddr-thunk-index*
                        (setf (gethash name *jit-fnaddr-thunk-index*) e))
                      (when *jit-fnaddr-thunk-aliases*
                        (%jit-fnaddr-thunk-note-alias name)))
                    a)))))))

(defun %jit-reloc-calls (base relocs rt-table)
  "Patch each out-of-module CALL movabs with the resolved native callee address.
   Returns T if every reloc resolved, NIL if any failed (→ caller falls back)."
  (let ((ok t))
    (dolist (r relocs)
      (let* ((name (%mvm-runtime-key (gethash (cdr r) rt-table)))
             (fn (and name (%mvm-resolve-runtime-fn name)))
             ;; %val->word FN = the callee's tagged native word (entry|3; the
             ;; LEA+OR-3 tag from mvm-fn-addr — entry is 16-aligned so low nibble
             ;; is 3).  The JIT's `movabs rax, imm64; call rax` calls the imm
             ;; DIRECTLY (verified: no runtime shift of the imm), so imm must be
             ;; the UNTAGGED entry = word - 3.  The old `(- (ash word -1) 3)`
             ;; HALVED the entry (it assumed %val->word left-shifts the native
             ;; word; it does NOT — the VALUE it returns already IS the native
             ;; word).  A halved entry is either below the load base (unmapped)
             ;; or lands mid-instruction — and for EVAL it landed on an INT3
             ;; (0xCC) byte, so `(eval …)` SIGTRAP'd whenever its (mapped) halved
             ;; target got called.
             ;; WS5 #206: the callee must be NATIVE code.  A function defined at
             ;; RUNTIME (a defun evaluated by an earlier top-level form) is not
             ;; — symbol-function holds a HEAP closure object, and the heap is
             ;; mapped PROT_READ|WRITE with no PROT_EXEC.  Patching its address
             ;; into `movabs rax, imm64; call rax` jumps into non-executable
             ;; memory: SEGV_ACCERR, caught by the boot signal handler, surfaced
             ;; as an escape MID-EXECUTION, and answered by re-running the whole
             ;; form — which is the observed side-effect doubling (task #203).
             ;; Same class as the DGMC GF-array bug that SUB-3'd into the heap.
             ;;
             ;; The low nibble already separates them and cannot collide (see
             ;; CLAUDE.md: cons=1, fn=3, char=5, obj=9 are disjoint, and
             ;; mvm-fn-addr's LEA+OR-3 makes a native fn word ALWAYS end in 3).
             ;;   (symbol-function 'car) -> 15165315        low nibble 3, in-image
             ;;   a runtime (defun kk …)  -> 129844928268201 low nibble 9, on-heap
             ;; So: only patch a tag-3 word.  Anything else fails the reloc,
             ;; which fails the page build, which makes %mvm-eval-jit-run take
             ;; its je=NIL branch and interpret the form ONCE — the correct
             ;; value with no duplicated side effects.  Losing the JIT for forms
             ;; that call runtime-defined functions is the price until a
             ;; late-bound bridge exists; a correct interpret beats a wrong
             ;; native jump.
             (word (if fn (%val->word fn) 0))
             (nativep (eql (logand word 15) 3))
             (raw0 (if nativep (- word 3) 0))
             ;; A RUNTIME DEFUN (registered module) is called through its x64
             ;; linkage stub, so a later redefinition reaches this caller.
             ;; So is a COMMON-LISP function that takes methods: a later DEFMETHOD
             ;; on CLOSE replaces it, and a caller already compiled has to see that.
             (raw (if (and (> raw0 0) name (not (eq *jit-target-arch* :aarch64))
                           (or (%jit-registered-p name)
                               (modus.runtime::%cl-generic-name-string-p name)))
                      (or (%jit-x64-stub name raw0) raw0)
                      ;; An IMAGE function is called at its call pad, like the image's own
                      ;; callers do, so redefining it reaches this caller too.
                      (if (and (> raw0 0) (%kernel-pad-state (- raw0 16)))
                          (- raw0 16)
                          raw0))))
        ;; #306 BRIDGE: a resolved-but-non-native callee gets a thunk instead
        ;; of failing the page (x64 only; nargs from the translator's parallel
        ;; alist, NIL on aarch64 → falls through to the old reject).
        ;; Also for a callee that does not exist YET (unresolved): the
        ;; bridge resolves at call time, and a DEFGENERIC whose methods call
        ;; the GF it is defining (jzon's WRITE-VALUE) is the common case.
        ;; More than 3 arguments (or an unknown count): the any-arity thunk.
        (when (and (= raw 0) name (%jit-bridge-on-p) (not (eq *jit-target-arch* :aarch64)))
          (let* ((na (assoc (car r) *x64-call-reloc-nargs*))
                 (few (and na (cdr na) (<= (cdr na) 3)))
                 ;; MORE THAN 3 ARGUMENTS: through NAME's
                 ;; linkage stub, the any-arity bridge behind it until NAME goes
                 ;; native -- %JIT-INSTALL-NATIVE-FNS then retargets the stub, and
                 ;; this caller calls the native code.  The bare any-arity thunk
                 ;; was baked into the site for good (nothing patches it: no
                 ;; self-patch, unlike the per-site thunks), so a caller built
                 ;; before its callee -- the usual order in %JIT-EAGER-ALL --
                 ;; called it through %JIT-BRIDGE-ANY's &REST and APPLY on every
                 ;; call, forever.  MEASURED on the T420 desk: the station clock's
                 ;; pixel loops called %SC-BLEND (4 arguments) that way, 80 bytes
                 ;; of garbage a pixel -- 210 KB a frame, 12 MB/s at 60 fps -- and
                 ;; the same loops built after %SC-BLEND made none.  The FN-ADDR
                 ;; path (%KERNEL-REDIRECT-TARGET) has always done this.  Also for
                 ;; a callee not defined yet: the stub's bridge resolves it when
                 ;; called, and its first DEFUN retargets the stub.
                 (st (and (not few) (%kernel-redirect-target name nil nil)))
                 (th (or st
                         (if few
                             (%jit-make-bridge-thunk name (cdr na))
                             (%jit-make-bridge-any-thunk name)))))
            (when th
              (setq raw th)
              ;; Remember a per-site thunk's site, so the bridge can patch it
              ;; once NAME is native (%JIT-BRIDGE-RESOLVE).  A stub needs none.
              (unless st
                (%jit-bridge-note-site (- *jit-bridge-count* 1) base (car r)))
              (setq *jit-bridged-sites*
                    (if *jit-bridged-sites* (+ 1 *jit-bridged-sites*) 1)))))
        (if (> raw 0)
            (%jit-write-imm64 base (car r) raw)
            (progn
              ;; CENSUS: distinguish "no such runtime function" from "resolved
              ;; but it is a heap closure" — the latter is the #206 guard and
              ;; the dominant structural blocker for JIT-only.
              (if fn
                  (setq *jit-r-reloc-call-nonnative*
                        (if *jit-r-reloc-call-nonnative*
                            (+ 1 *jit-r-reloc-call-nonnative*) 1))
                  (setq *jit-r-reloc-call-unresolved*
                        (if *jit-r-reloc-call-unresolved*
                            (+ 1 *jit-r-reloc-call-unresolved*) 1)))
              (when (and *jit-census-on* name)
                (setq *jit-blocked-callees*
                      (%jit-census-note
                        (if fn (concatenate 'string name " [heap-closure]")
                            (concatenate 'string name " [unresolved]"))
                        *jit-blocked-callees*)))
              (setq ok nil)))))
    ok))

(defun %jit-reloc-fn-addrs (base relocs rt-table)
  "Class 2: patch each out-of-module FN-ADDR movabs with the resolved fn's
   TAGGED native word — the SAME object %mvm-resolve-runtime-fn / symbol-function
   returns.  Unlike a CALL target (which is patched UNTAGGED = word-3 because the
   `call rax` jumps to it directly), a FN-ADDR is a VALUE load: the callable
   object flows into eq / eql / funcall, so the imm must be the full tagged word
   (entry|3).  This makes `(eq #'eq (symbol-function 'eq))` T and
   `%ht-canonicalize-test`'s `(eql v (function %eq-fn))` succeed under JIT.
   Returns T if every reloc resolved, NIL if any failed (→ caller falls back).

   TAG-3 REQUIRED, same rule %jit-reloc-calls has had since #206 — but here for
   a GC reason rather than a PROT_EXEC one.  `#'NAME` of a RUNTIME-defined
   function that kept its interpreter trampoline resolves to a HEAP closure
   (tag 9), and baking a heap address into an immediate is exactly the hazard
   the GC-SAFETY GATE in %jit-translate-page-1 exists to prevent: the collector
   moves the closure and the immediate is never re-patched.  Measured on main —
   a const-free lambda that merely mentions `(function tf)` for a const-bearing
   runtime `tf` returns correctly, then after ONE collection faults hard enough
   to escape its own handler-case (`UNHANDLED-ESCAPE … NIL`).  Const patches and
   these two relocation classes are the ONLY places an immediate is baked, so
   with this guard in place a built page provably holds no heap address at all
   and is GC-immune by construction.  A non-tag-3 target now fails the reloc,
   which fails the page build, which interprets the form once — correct, and
   the trampoline is late-bound there anyway."
  (let ((ok t))
    (dolist (r relocs)
      (let* ((name (%mvm-runtime-key (gethash (cdr r) rt-table)))
             (fn (and name (%mvm-resolve-runtime-fn name)))
             (word0 (if fn (%val->word fn) 0))
             (word (if (eql (logand word0 15) 3)
                       word0
                       ;; Not native (yet): a LATE-BINDING value, the x86-64
                       ;; any-arity bridge thunk tagged as a function, which
                       ;; resolves NAME on every call -- the x64 twin of the
                       ;; aarch64 #'NAME thunk.  A forward #'NAME (a function
                       ;; defined later in the file) used to fail the page and
                       ;; leave the whole function interpreted for good;
                       ;; cl-bench DDERIV's handlers were 17 us a call that way.
                       (let ((th (and name (%jit-bridge-on-p)
                                      (%jit-fnaddr-any-thunk-x64 name))))
                         (if th (logior th 3) 0)))))
        (if (> word 0)
            (%jit-write-imm64 base (car r) word)
            (progn
              (setq *jit-r-reloc-fnaddr-fail*
                    (if *jit-r-reloc-fnaddr-fail*
                        (+ 1 *jit-r-reloc-fnaddr-fail*) 1))
              (when (and *jit-census-on* name)
                (setq *jit-blocked-fnaddrs*
                      (%jit-census-note name *jit-blocked-fnaddrs*)))
              (setq ok nil)))))
    ok))

;;; ============================================================
;;; WS5 #222 — NATIVE INSTALLATION OF RUNTIME-DEFINED FUNCTIONS
;;; ============================================================
;;;
;;; The last JIT fallback reason.  `mvm-eval` of `(defun f …)` installed F as
;;; %mvm-make-trampoline — a HEAP CLOSURE (tag 9) that re-enters mvm-interpret.
;;; A later top-level form calling F then failed the #206 native-callee
;;; relocation in %jit-reloc-calls (which requires tag nibble 3) and the WHOLE
;;; calling module interpreted.  That single gap was three blockers at once:
;;;   1. it was the only remaining JIT fallback reason (R-RELOC-CALL-NONNATIVE);
;;;   2. actor-spawn does `(actor-set id #x30 (untag fn))` and JUMPS there, and
;;;      an untagged heap closure is a non-executable heap address, so no
;;;      runtime-defined function could ever be an actor entry;
;;;   3. a --load-able ANSI corpus is entirely runtime DEFUNs, so it would run
;;;      100% interpreted.
;;;
;;; The mechanism: the module the JIT already translates for the top-level form
;;; ALREADY CONTAINS native code for every function the form defines — the same
;;; translate-mvm-to-x64 output, in the same exec page, with the same ABI as a
;;; build-time-native function.  Nothing new needs to be compiled.  All that was
;;; missing was to publish each defun's entry ADDRESS instead of a trampoline:
;;; fn-map gives NAME → native label, label-position gives its byte offset, and
;;; the exec page is 4096-aligned while the in-JIT *x64-native-code-offset* is 0
;;; (build-generic-cli.lisp / build-ansi-common.lisp co-init), so every function
;;; entry is 16-BYTE aligned inside the page and the OR-3 discipline of
;;; translate-x64.lisp (mvm-fn-addr = LEA + OR-3) applies verbatim:
;;; `(logior (+ base off) 3)` is a well-formed tag-3 native function word,
;;; disjoint from cons(1)/char(5)/obj(9).  %word->val reinterprets it as the
;;; function VALUE, which is exactly the object symbol-function returns for a
;;; build-time function — so eq/funcall/symbol-function identity is preserved
;;; and %jit-reloc-fn-addrs keeps patching the full TAGGED word.
;;;
;;; LIFETIME.  The exec page must outlive the compilation unit, and it does: it
;;; is mmap'd memory OUTSIDE the GC heap, and x64 never munmaps (the
;;; %jit-free-page reclamation is gated to *jit-target-arch* :aarch64 and is
;;; further gated on the result not being a function).  It is never scanned or
;;; moved by the collector, and a tag-3 word on the stack is not a pointer tag
;;; so the conservative root scan ignores it.  The cost is that a REDEFINITION
;;; leaks its predecessor's page (a few KB); see %jit-install-native-fns.
;;;
;;; THE CONST-POOL RESTRICTION — LIFTED by WS5 #223 (the constant vector).
;;; %jit-patch-consts USED TO bake each const-pool object's CURRENT tagged heap
;;; address into a movabs immediate.  Those objects MOVE under the Cheney
;;; collector, and the re-bake (%jit-entry-for, keyed on %gc-count) only fires
;;; when a page is re-entered THROUGH THE SEAM.  A persistently-installed
;;; function is entered directly by native code, so nothing re-baked it and a GC
;;; left it holding a dangling from-space address.  There is no Lisp-visible
;;; post-GC hook to fix that from here (gc_trampoline is emitted assembly and
;;; never calls back into Lisp), so a function was installed natively only when
;;; NO const patch site fell inside ITS OWN native byte range — quoted literals,
;;; strings, &key and special reads all kept interpreter trampolines.
;;;
;;; The restriction is now gone at its root: under *x64-jit-constvec-p* the
;;; translator emits `movabs d,<fixed BSS root>; mov d,[d]; mov d,[d+idx*8+7]`,
;;; a load from an ordinary heap array the collector forwards, so no address is
;;; ever baked and nothing needs re-baking.  *x64-li-const-patches* is therefore
;;; EMPTY on that path and %jit-fn-native-offsets' cleanliness test admits every
;;; function.  The per-function range analysis is KEPT rather than deleted: it is
;;; the safety interlock that makes the feature correct-by-construction if the
;;; indirection is ever off (a different back-end, a build that leaves the flag
;;; NIL) — cpatches non-empty then re-imposes exactly the old, conservative rule.
;;; See the WS5 #223 block above %jit-sync-constvec for the mechanism.

(defun %jit-fn-native-offsets (ft-list fn-map nlen cpatches)
  "Alist (NAME . NATIVE-BYTE-OFFSET) for every function of FT-LIST whose native
   code range in the freshly translated page contains NO const-pool patch site.
   FT-LIST entries are (name mvm-offset length) in EMISSION order, so a
   function's native range ends at the next function's native start (or NLEN for
   the last one — conservatively over-wide, since the GC trampoline and the
   handler-stack helpers are emitted after the last function; over-wide can only
   REJECT a function, never admit a dirty one).

   A name appearing twice in FT-LIST is skipped entirely: fn-map is keyed by
   NAME, so a duplicate resolves to the LAST label and the range attribution
   would be wrong for the earlier one."
  (let ((raw nil))
    (dolist (e ft-list)
      (let* ((nm (car e))
             (dup nil))
        ;; reject duplicate names (fn-map would alias them)
        (let ((seen 0))
          (dolist (e2 ft-list)
            (when (string= (car e2) nm) (setq seen (+ seen 1))))
          (when (> seen 1) (setq dup t)))
        (unless dup
          (let* ((lbl (gethash nm fn-map))
                 (p (if lbl (label-position lbl) nil)))
            (when (and p (integerp p))
              (setq raw (cons (cons nm p) raw)))))))
    ;; For each candidate, END = the smallest start strictly greater than its
    ;; own (scan, not "next in list", so the result does not depend on FT-LIST
    ;; being sorted by native offset).
    (let ((out nil))
      (dolist (c raw)
        (let ((start (cdr c))
              (end nlen)
              (clean t))
          (dolist (o raw)
            (when (and (> (cdr o) start) (< (cdr o) end)) (setq end (cdr o))))
          (dolist (cp cpatches)
            (when (and (>= (car cp) start) (< (car cp) end)) (setq clean nil)))
          (when clean (setq out (cons c out)))))
      out)))

(defun %jit-fn-native-offsets-aarch64 (ft-list fn-map nlen cpatches)
  "AArch64 sibling of %jit-fn-native-offsets: the (NAME . NATIVE-BYTE-OFFSET)
   alist %jit-install-native-fns needs to publish a module's top-level DEFUNs as
   REAL NATIVE functions (WS5 #222).

   IT EXISTS BECAUSE THE TWO BACK-ENDS RETURN DIFFERENT FN-MAPS, and that alone
   is why aarch64 never got #222.  translate-mvm-to-x64's fn-map is keyed by
   NAME and holds a LABEL (label-position resolves it); translate-mvm-to-aarch64's
   is keyed by MVM BYTECODE OFFSET and holds the native BYTE OFFSET directly
   (see its docstring, and %jit-translate-page-1-aarch64's own
   `(gethash mvm-entry fn-map)` for the module entry).  FT-LIST is
   (NAME MVM-OFFSET LENGTH) on both back-ends, so CADR bridges the two.

   WHAT IT FIXES.  With element 6 of the aarch64 jit-entry hardwired to NIL,
   %mvm-eval-jit-run's `(when (and persist-names (cadr (cddddr je)) …))` never
   fired, so EVERY runtime DEFUN kept the %mvm-make-trampoline heap closure
   (tag 9).  The out-of-module CALL relocation requires a tag-3 NATIVE callee
   (#206 — the heap has no PROT_EXEC), so every later form calling a runtime
   DEFUN failed relocation and the WHOLE calling module interpreted.  That is
   self-propagating: a library is a connected component of runtime DEFUNs, so
   loading one leaves all of it interpreted.  Measured on QEMU virt before this
   change: 227 of 227 fallbacks were out-of-module CALL rejects, 1491 of 1518
   failed sites were [heap-closure], and *jit-native-defun-count* was 0.

   CLEANLINESS RULE, identical to the x64 sibling: a function is admitted only
   if its native byte range holds NO BAKED const patch site, because a baked
   const is a heap address in code that outlives the seam and nothing re-bakes
   it.  On this back-end the page-level R-CONST-BAKED gate has already rejected
   the whole module if any positive-offset patch exists, so the test is normally
   vacuous — it is kept as the interlock that re-imposes the old conservative
   rule automatically should the constvec ever be off.  NEGATIVE offsets are
   constvec SIZING records, not patch sites: they name a slot in the GC-updated
   constant vector, which is append-only and globally indexed, so an installed
   function reading it after any number of collections still gets its own
   constant.  They are GC-safe anywhere and must not reject a function."
  (let ((raw nil))
    (dolist (e ft-list)
      (let ((nm (car e)) (dup nil))
        ;; A name appearing twice makes the range attribution ambiguous — skip
        ;; both, exactly as the x64 sibling does.
        (let ((seen 0))
          (dolist (e2 ft-list)
            (when (string= (car e2) nm) (setq seen (+ seen 1))))
          (when (> seen 1) (setq dup t)))
        (unless dup
          (let ((p (gethash (cadr e) fn-map)))
            (when (integerp p) (setq raw (cons (cons nm p) raw)))))))
    ;; END = the smallest start strictly greater than this one (scanned, so the
    ;; result does not depend on FT-LIST ordering), else NLEN.  Over-wide for
    ;; the last function, which can only REJECT one, never admit a dirty one.
    (let ((out nil))
      (dolist (c raw)
        (let ((start (cdr c)) (end nlen) (clean t))
          (dolist (o raw)
            (when (and (> (cdr o) start) (< (cdr o) end)) (setq end (cdr o))))
          (dolist (cp cpatches)
            (when (and (>= (car cp) 0) (>= (car cp) start) (< (car cp) end))
              (setq clean nil)))
          (when clean (setq out (cons c out)))))
      out)))

(defun %jit-native-defuns-p ()
  "Gate for native installation of runtime-defined functions.  A FUNCTION, not a
   defvar: defvar init-thunks do not run in-image (CLAUDE.md limitation 7), so a
   `(defvar *x* t)` would read NIL — the same reason %jit-enabled-p is a defun."
  t)

(defvar *jit-native-defun-count* nil
  "DIAGNOSTIC: how many runtime-defined functions have been installed as real
   native code by %jit-install-native-fns.  NIL on a JIT-off image.")

(declaim (overridable %jit-install-native-fns))
(defun %jit-install-native-fns (base fnoffs names)
  "Publish each function of FNOFFS whose NAME is in NAMES (the top-level DEFUNs
   of this module) as a REAL NATIVE function at BASE+offset, in both global
   function tables — *symbol-function-table* by name (the mvm-eval native-call
   bridge / %mvm-resolve-runtime-fn key, hence %jit-reloc-calls) and
   *native-sym-function-table* by name-hash (symbol-function / funcall).  This
   OVERWRITES the interpreter trampoline mvm-eval-forms installed moments
   earlier; puthash is last-write-wins, matching the last-defun-wins rule.
   Returns the number installed.

   The entry must be 16-BYTE aligned for the OR-3 tag to read back as 3; the
   page is page-aligned and the translator aligns every function entry mod 16
   against *x64-native-code-offset* (0 in JIT mode), so this holds — but it is
   CHECKED, and a misaligned entry is skipped rather than published as a word
   whose low nibble could collide with cons(1)/char(5)/obj(9).

   REDEFINITION.  Publishing a new address does NOT retract addresses already
   baked into previously built exec pages, so a page that baked the OLD native
   address of NM keeps calling it — EARLY BINDING, the same semantics a
   build-time native caller already has (CLAUDE.md active limitation 1,
   last-defun-wins).  The CACHED-module half of that is handled, but NOT here:
   it is handled in mvm-eval-forms' trampoline install loop, which is the only
   place NM's PREVIOUS binding is still visible (this function runs after that
   loop has already overwritten it).  See the WS5 #222 REDEFINITION
   INVALIDATION comment there.  The residual — an already-installed native
   function whose page baked a callee that is later redefined — is a real
   divergence from the interpreter's late binding and is reported, not fixed;
   see docs/gate-results/GATE-RESULT-jit-defun.md.

   The superseded page is NOT unmapped (a live caller may hold its address), so
   each redefinition leaks its predecessor's page — a few KB per redefinition,
   bounded by redefinition count, not by call count."
  (let ((n 0))
    (dolist (e fnoffs)
      (let ((nm (car e)))
        (when (and (member nm names :test (function string=))
                   ;; NEVER OVER A REPLACEMENT.  A registered module is NAME's
                   ;; DEFUN; if NAME has since become a generic function (one that
                   ;; adopted the DEFUN as its fallback method) or a (SETF
                   ;; FDEFINITION) closure, installing would clobber it -- and a
                   ;; hot call to the old trampoline, held by that GF, reaches here.
                   (%jit-own-definition-p
                    nm (and (boundp (quote *symbol-function-table*))
                            (gethash nm *symbol-function-table*))))
          (let ((addr (+ base (cdr e))))
            (when (eql (logand addr 15) 0)
              (let ((fn (%word->val (logior addr 3))))
                (when (boundp (quote *symbol-function-table*))
                  ;; A GENERIC FUNCTION'S DISPATCHER: CLOS finds the GF from
                  ;; the function object (cl-clos.lisp %FN-TO-GF, an ASSOC on
                  ;; *GF-FN-TO-NAME*), which still names the trampoline this
                  ;; replaces -- so natively COMPUTE-APPLICABLE-METHODS of
                  ;; #'NAME found nothing, and every warp consumer refused to
                  ;; initialise.  Register the native function as well.
                  (let* ((old (gethash nm *symbol-function-table*))
                         (kept (%fn-object-kept nm))
                         (gf (and old (boundp (quote *gf-fn-to-name*))
                                  (assoc old *gf-fn-to-name*))))
                    (when gf (%register-gf-fn fn (cdr gf)))
                    (%jit-fnaddr-thunk-invalidate nm)
                    ;; the same definition, compiled: a program goes on being
                    ;; handed the object it was handed for it
                    (%fn-object-keep nm kept))
                  (puthash nm *symbol-function-table* fn))
                (when (boundp (quote *native-sym-function-table*))
                  (puthash (compute-name-hash nm) *native-sym-function-table* fn))
                ;; LINKAGE CELL: repoint NM's cell at the new native code so
                ;; every already-built caller that calls through the cell picks
                ;; up this (re)definition — proper CL late binding.
                (%jit-lcell-set nm addr)
                (when (not (eq *jit-target-arch* :aarch64))
                  (%jit-x64-stub-retarget nm addr)
                  ;; And x86-64 sites a bridge patched to NM's raw code (no stub).
                  (%jit-repatch-sites nm addr))
                (setq n (+ n 1))))))))
    (setq *jit-native-defun-count*
          (if *jit-native-defun-count* (+ *jit-native-defun-count* n) n))
    n))

;;; ---------------------------------------------------------------------------
;;; JIT-EAGER — compile every still-interpreted runtime DEFUN to native, on
;;; demand.  With *jit-hot-only* T (the default) a DEFUN keeps its interpreter
;;; trampoline forever: DEFUNs are never re-eval'd, so retry-on-hot never fires
;;; for them.  That is right for fast loading but wrong for a heap that is about
;;; to be SNAPSHOT (save-and-die): a core saved that way restores every library
;;; function as bytecode, and the bare-metal interpreter arms are not the native
;;; ones (found on the Zero 2 W: the interpreted %mmap-exec-page echoes its
;;; argument).  Loading with *jit-hot-only* NIL instead pays eager translation
;;; for EVERY top-level form of the load (16 min for reel on an A53).
;;;
;;; So: the trampoline installer records each DEFUN's compiled module — the
;;; same bc/entry/tables %mvm-eval-jit-run would translate — in
;;; *jit-module-registry*, and JIT-EAGER walks it, builds each module's exec
;;; page ONCE (%jit-translate-page: the flip-safe guard, so a translator gap is
;;; a counted skip, never an error) and publishes its DEFUNs as native with
;;; %jit-install-native-fns, exactly as a hot-only-NIL load would have.  The
;;; page is not entered (no %jit-call), so nothing runs and no side effect
;;; repeats.  Call it before %save-image, or after restoring a bytecode core.
;;; The registry is a heap hash table, so it travels in the core too.

(defvar *jit-defun-trampolines* nil
  "NAME -> the interpreter trampoline mvm-eval installed for the runtime DEFUN
   NAME, so a later native install can tell NAME's own definition from whatever
   has replaced it since (a generic function, a (SETF FDEFINITION) closure).")

(defun %jit-note-trampoline (name tramp)
  (when (null *jit-defun-trampolines*)
    (setq *jit-defun-trampolines* (make-hash-table :test (function equal))))
  (puthash name *jit-defun-trampolines* tramp))

(defvar *jit-trampoline-forwards* nil
  "NAME -> (MODULE-BYTECODE . BOX): the forwarding box of the trampoline made
   for runtime DEFUN NAME from that module.  When the module goes native the
   box gets NAME's native function FROM THAT MODULE, and the trampoline calls it
   from then on -- whatever NAME means by then.  That is what lets a trampoline
   go native after NAME was replaced: secp256k1-fast wraps its entry points with
   (SETF FDEFINITION), each wrapper calling the function object it replaced, and
   those originals stayed interpreted for good (CT-MUL-G: 20 ms native-wrapped
   vs ~9 interpreted-inner).  It cannot recreate the generic-function loop
   %JIT-HOT-PROMOTE describes: the box is never NAME's current definition, only
   the trampoline's own code, compiled.")

;; Read here, so defined here; the drain that consumes it is further down.
(defvar *jit-want-flag* nil "A cons made on the main thread; its CAR is T when some worker wants a build.")

(defun %jit-note-forward (name bc box)
  (when (and (null *jit-want-flag*) (%mvm-on-main-thread-p))
    (setq *jit-want-flag* (list nil)))
  (when (null *jit-trampoline-forwards*)
    (setq *jit-trampoline-forwards* (make-hash-table :test (function equal))))
  (puthash name *jit-trampoline-forwards* (cons bc box)))

(declaim (overridable %jit-native-fn-at))
(defun %jit-native-fn-at (addr)
  "The function object for native code entered at ADDR, or NIL when ADDR cannot
   be one.  A native function's word is its 16-aligned address tagged 3.  The
   web image overrides it: its JIT pages hold bytecode its VM runs, and a
   function word there is the code's offset from #x10000000 times 16, tagged 3
   (build-web.lisp's %JIT-INSTALL-NATIVE-FNS).  Spelling x64's encoding into
   %JIT-SET-FORWARDS sent every promoted DEFUN's old function object -- in a
   plist, a closure, a table -- to a garbage address on the web (DDERIV)."
  (when (eql (logand addr 15) 0) (%word->val (logior addr 3))))

(defun %jit-set-forwards (bc base fnoffs names)
  "Point the forwarding box of each NAMES function this module (bytecode BC)
   defines at its native code (BASE + offset); see *JIT-TRAMPOLINE-FORWARDS*."
  (when *jit-trampoline-forwards*
    (dolist (e fnoffs)
      (let ((nm (car e)))
        (when (member nm names :test (function string=))
          (let ((f (gethash nm *jit-trampoline-forwards*))
                (fn (%jit-native-fn-at (+ base (cdr e)))))
            (when (and f (eq (car f) bc) fn)
              (setf (car (cdr f)) fn)
              (%jit-enter-native (cddr (cdr f)) fn))))))))

(defun %jit-enter-native (cell fn)
  "CELL's CAR is a DEFUN's trampoline, a closure object; FN the DEFUN's native code, a bare code
   word.  Make that the trampoline's own code word: whoever holds the object then calls the native
   code, not a wrapper that conses its arguments and values into lists to pass them on (110 ns a
   call, 8 for a lambda).  One word stored, so a worker calling it meets the old code or the new,
   both good.  Not where a native function is anything but such a word."
  (let ((tramp (and (consp cell) (car cell))))
    (when (and tramp (eql (%lowtag tramp) 9) (eql (obj-subtag tramp) #x52)
               (eql (%lowtag fn) 3) (eql (%lowtag (%word-aref tramp 0)) 3))
      (setf (car cell) nil)
      (%closure-forget-module tramp)
      (%prim-aset tramp 0 fn))))

(defun %closure-forget-module (f)
  "The closure F no longer runs its module's bytecode: nor does the module call that
   (%MVM-OWN-CLOSURE), or keep it."
  (when (>= (%prim-array-length f) 3) (%prim-aset f 2 nil)))

(defun %fn-object-native (name fn)
  "FN is the native code just published for NAME's present definition: the object a program was
   handed for it before (cl-eval.lisp ONE OBJECT PER DEFINITION) runs FN itself from now on.
   For the tiers that do not go through %JIT-SET-FORWARDS."
  (let ((kept (%fn-object-kept name)))
    (when (and kept (not (eq kept fn)))
      (%jit-enter-native (list kept) fn))))

(defun %closure-become (old new)
  "Closure OLD does what closure NEW does, without calling it."
  (when (and (eql (%lowtag old) 9) (eql (obj-subtag old) #x52)
             (eql (%lowtag new) 9) (eql (obj-subtag new) #x52))
    (%closure-forget-module old)
    (%prim-aset old 1 (%prim-aref new 1))
    (%prim-aset old 0 (%prim-aref new 0))
    t))

(defun %fn-object-take (name old new)
  "NEW, just defined as NAME, is OLD's definition in another form: OLD stays the object handed out
   for NAME, does what NEW does, and goes native when NEW does.  NIL, and NAME has a new object,
   where OLD is bare native code, which cannot change."
  (when (and (eql (%lowtag old) 9)
             (if (eql (%lowtag new) 3)
                 (%jit-enter-native (list old) new)
                 (%closure-become old new)))
    (let* ((f (and *jit-trampoline-forwards* (gethash name *jit-trampoline-forwards*)))
           (cell (and f (cddr (cdr f)))))
      (when (and (consp cell) (eq (car cell) new)) (setf (car cell) old)))
    (%fn-object-keep name old)
    t))

(defun %jit-own-definition-p (name current)
  "True when CURRENT -- NAME's definition now -- is NAME's runtime DEFUN: the
   trampoline mvm-eval installed for it, or native code installed over that.
   Anything else (a generic function that adopted the DEFUN, a closure set by
   (SETF FDEFINITION)) replaced it, and a registered module for NAME is stale."
  (or (null current)
      (eql (logand (%val->word current) 15) 3)
      (and *jit-defun-trampolines*
           (eq current (gethash name *jit-defun-trampolines*)))))

(declaim (overridable %runtime-form-native))
(defun %runtime-form-native (bc entry ft-list fn-table rt-table lam-offsets)
  "A NATIVE thunk for the module of a top-level form that builds closures (a
   DEFMETHOD's method function, a hook pushed onto a list), or NIL to
   interpret it.  The form runs once, but the closures it makes outlive it, and
   an interpreted closure re-enters the interpreter at every call.  Nothing
   here; the native i386 tier (mvm/jit-i386-native.lisp) overrides it.  The x64
   JIT has its own path (%MVM-EVAL-JIT-RUN)."
  bc entry ft-list fn-table rt-table lam-offsets
  nil)

;;; LAMBDAS TRANSLATED AT THEIR FIRST CALL.  A native tier translated every top-level form that
;;; builds closures, thunk and all, though the thunk runs once and most of the closures (a
;;; DEFMETHOD's, of a library just loaded) are never called: natrium's load was mostly that.
;;; When the thunk makes only capture-free lambdas, a copy of it is interpreted in which each
;;; is a constant: a closure (%LAZY-LAMBDA) that has the module translated when first called.
;;; The interpreter's own closures, which native code cannot call, never exist.  A thunk that
;;; makes a capturing closure is translated as before.

(defvar *lazy-forms* nil
  "Bytecode -> #(MODULE FNS THUNK-CODE SITES).  MODULE as in *JIT-MODULE-REGISTRY*; FNS NIL
   until one of its lambdas is called, then an alist (OFFSET . NATIVE-FUNCTION), or :NONE when
   it was refused; THUNK-CODE the thunk with its lambdas loaded as constants; SITES an alist
   (OFFSET . CONSTANT-INDEX) of those, or :NO when the form is not one for this.")

(defvar *jit-translating* nil
  "T while the JIT, or a native tier, translates a module.")

;;; NO TRANSLATION INSIDE ANOTHER.  A translator keeps what it is making in globals -- the code
;;; area's next free byte, a shared buffer, the page's relocations -- and it runs code of the
;;; program's: looking up a callee installs the surface its package belongs to (SB-THREAD's
;;; forms, from inside a riscv64 translation, went to the address the outer module was then
;;; written to), and with the Gray stream classes loaded FORMAT, which x86-64's translator calls
;;; for every page, is a run-time DEFUN that call can make hot (the outer page got the inner
;;; one's addresses).  So what asks for a translation during one interprets, and asks again.
(declaim (overridable %jit-nested-p))
(defun %jit-nested-p ()
  "Whether a translation started now would run inside another."
  *jit-translating*)

(defun %jit-resolve-callees (rt-table)
  "Look up every function a module calls by name, so that the surfaces those names belong to are
   installed now, their code native, and not from inside the module's translation."
  (when (and rt-table (boundp (quote *symbol-function-table*)) *symbol-function-table*)
    (let ((k +mvm-runtime-call-base+))
      (loop
        (let ((name (gethash k rt-table)))
          (unless name (return nil))
          (when (and (stringp name) (not (gethash name *symbol-function-table*)))
            (%mvm-resolve-runtime-fn name))
          (setq k (+ k 1)))))))

(defmacro %while-translating (rt-table form)
  "FORM, which translates a module whose runtime table is RT-TABLE."
  (list (quote progn) (list (quote %jit-resolve-callees) rt-table)
        (list (quote setq) (quote *jit-translating*) t)
        (list (quote unwind-protect) form (list (quote setq) (quote *jit-translating*) nil))))

;;; A BIG MODULE, A FEW FUNCTIONS AT A TIME.  Translating takes some fifty times the bytecode in
;;; lists, labels and fixups, all of it live until the module's branches are resolved.  cl-ppcre's
;;; CREATE-SCANNER-AUX is one module of 18 functions, 690 KB, and took 30 MB for 800 KB of code:
;;; more heap than the library needs.  So its functions are translated in parts, one that is
;;; called or named by another before it, those that call each other together, and a part finds
;;; the ones placed before it by address (%JIT-PLACED).
(defvar *jit-placed* nil "While a module is translated in parts: bytecode offset -> function, for those done.")
(defconstant +jit-whole-bytes+ 65536 "A module with no more bytecode than this is translated whole.")
(defconstant +jit-part-bytes+ 32768 "A part takes another function while it has less than this.")

(defun %jit-placed (pc)
  "The native address of this module's function at bytecode offset PC, when an earlier part has it."
  (let ((f (and (boundp (quote *jit-placed*)) *jit-placed* (gethash pc *jit-placed*))))
    (and f (logand (%val->word f) -16))))

(defun %jit-module-parts (bc fns fn-table)
  "FNS, a module's functions as (NAME OFFSET LENGTH ...), as a list of parts, each sorted by offset."
  (let ((at (make-hash-table)) (index (make-hash-table)) (low (make-hash-table))
        (n 0) (stack nil) (groups nil) (parts nil) (part nil) (size 0))
    (dolist (f fns) (setf (gethash (second f) at) f))
    ;; Tarjan's strongly connected components, which come out callees first
    (labels ((visit (f)
               (let ((o (second f)))
                 (setq n (+ n 1))
                 (setf (gethash o index) n (gethash o low) n)
                 (setq stack (cons f stack))
                 (dolist (x (bytecode-call-operands bc o (+ o (third f))))
                   (when (< x +mvm-runtime-call-base+)
                     (let* ((pc x)
                            (g (gethash pc at)))
                       (when g
                         (unless (gethash pc index) (visit g))
                         (when (member g stack :test (function eq))
                           (setf (gethash o low) (min (gethash o low) (gethash pc low))))))))
                 (when (= (gethash o low) (gethash o index))
                   (let ((group nil))
                     (loop (let ((g (car stack)))
                             (setq stack (cdr stack) group (cons g group))
                             (when (eq g f) (return))))
                     (setq groups (cons group groups)))))))
      (dolist (f fns) (unless (gethash (second f) index) (visit f))))
    (dolist (group (nreverse groups))
      (setq part (append group part))
      (dolist (f group) (setq size (+ size (third f))))
      (when (>= size +jit-part-bytes+) (setq parts (cons part parts) part nil size 0)))
    (when part (setq parts (cons part parts)))
    (mapcar (lambda (p) (sort p (function <) :key (function second))) (nreverse parts))))

(defun %translate-in-parts (m with-thunk translate)
  "Module M's functions as (NAME . FUNCTION), by TRANSLATE, a native tier's of a module and
   WITH-THUNK that gives them in the order of their offsets; or NIL.  A part that fails leaves the
   code of those before it unused."
  (let* ((bc (first m)) (size 0)
         (fns (if with-thunk
                  (third m)
                  (remove "%MVM-EVAL-THUNK" (third m) :key (function car) :test (function string=)))))
    (dolist (f fns) (setq size (+ size (third f))))
    (if (or (<= size +jit-whole-bytes+) (null (cdr fns)))
        (funcall translate m with-thunk)
        (let ((*jit-placed* (make-hash-table)) (out nil))
          (dolist (part (%jit-module-parts bc fns (fourth m)) out)
            (let ((done (funcall translate (list* bc (second m) part (nthcdr 3 m)) with-thunk)))
              (unless done (return nil))
              (loop for f in part for d in done
                    do (setf (gethash (second f) *jit-placed*) (cdr d)))
              (setq out (append done out))))))))

(declaim (overridable %runtime-lambda-native))
(defun %runtime-lambda-native (cell offset)
  "The native function for the lambda at OFFSET of the module in CELL (*LAZY-FORMS*), or
   NIL to interpret it.  The native tiers override it; this is the x86-64 / AArch64 JIT's."
  (when (and (null (svref cell 1)) (%jit-active-p) (%mvm-on-main-thread-p) (not (%jit-nested-p)))
    (%lazy-form-fn cell offset (%jit-lazy-translate cell)))
  (%lazy-form-known cell offset))

(defun %lazy-lambda (cell offset inner)
  "What the capture-free lambda at OFFSET is until its first call; INNER interprets it.
   Then its own slot 0, a closure's code, becomes the native code, which has no use for the
   environment left in slot 1: whoever holds it calls the native function directly."
  (let ((self (list nil)) (inner (list inner)) (refused (list nil)))
    (setf (car self)
          (%note-trampoline-code
           (lambda (&rest args)
             (let* ((in (car inner))    ; before F: a thread that finds F drops it
                    (f (if (or *%arity-probe* (car refused))
                           nil
                           (%runtime-lambda-native cell offset))))
               (cond (f (%prim-aset (car self) 0 f)
                        (setf (car inner) nil)      ; it holds the module's bytecode
                        (apply f args))
                     (t (when (and (svref cell 1) (not *%arity-probe*)) (setf (car refused) t))   ; tried, not put off
                        (apply in args)))))))
    (car self)))

(defun %lazy-form-known (cell offset)
  (let ((fns (svref cell 1)))
    (and (consp fns) (cdr (assoc offset fns)))))

(defun %lazy-form-fn (cell offset fns)
  "Keep FNS, the alist (NAME . FUNCTION) CELL's module was translated to (NIL: refused), by
   offset, and answer OFFSET's."
  (let ((ft-list (third (svref cell 0))))
    (setf (svref cell 1)
          (or (mapcar (lambda (f)
                        (cons (second (assoc (car f) ft-list :test (function string=))) (cdr f)))
                      fns)
              :none))
    (setf (svref cell 0) nil)           ; tried: its bytecode is not wanted again
    (%lazy-form-known cell offset)))

(defun %lazy-form-site (insns ft-list fn-table)
  "INSNS, from a FN-ADDR on: the lambda's bytecode offset, the register its closure goes to and
   the instructions after it, when they are COMPILE-MAKE-CLOSURE's for a capture-free lambda of
   this module; NIL when not."
  (let* ((n (second (caddr (first insns))))
         ;; N is the function's offset, as the encoder writes every operand that names a function
         ;; (%BC-FN-TARGET).  Less than the number of functions it was taken for an index: in a
         ;; form of 42 lambdas and more the one at offset 41 was another, and ran in its place.
         (off n)
         (name (first (find off ft-list :key (function second))))
         (at (and name (search "$$" name :from-end t)))
         (ops (list +op-fn-addr+ +op-push+ nil +op-push+ nil +op-alloc-obj+
                    +op-pop+ +op-obj-set+ +op-pop+ +op-obj-set+)))
    (when (and at (eql (search "$$LAMBDA" name :start2 at) at)
               (>= (length insns) (length ops))
               (every (lambda (op d) (or (null op) (= op (cadr d)))) ops insns))
      (let* ((alloc (caddr (nth 5 insns))) (dest (first alloc))
             (env (caddr (nth 7 insns))) (fn (caddr (nth 9 insns))))
        (when (and (= (third alloc) +subtag-closure+)
                   (= (first env) dest) (= (second env) 1)
                   (= (first fn) dest) (= (second fn) 0))
          (list off dest (nthcdr 10 insns)))))))

(defun %lazy-form-cell (bc entry ft-list fn-table rt-table lam-offsets)
  "The form's *LAZY-FORMS* cell.  Not one for this (SITES :NO): a thunk that loops, calls a
   function of its own module, or makes a capturing closure."
  (let* ((e (assoc "%MVM-EVAL-THUNK" ft-list :test (function string=)))
         (pc (and e (second e)))
         (end (if e (+ pc (third e)) 0))
         (insns nil) (sites nil)
         (code nil))
    (when (and e (cdr ft-list))
      (loop while (< pc end)
            do (let ((d (decode-instruction bc pc)))
                 (push (cons pc d) insns)
                 (setq pc (cddr d))))
      (setq insns (nreverse insns) code (subseq bc 0 end))
      (loop while insns
            do (let* ((d (car insns)) (op (cadr d)) (operands (caddr d)) (next (cdr insns)))
                 (cond ((or (<= +op-br+ op +op-bnnull+) (= op +op-bvs+))
                        (when (< (car (last operands)) 0) (setq next nil sites :no)))
                       ((or (= op +op-call+) (= op +op-tailcall+))
                        (when (< (first operands) +mvm-runtime-call-base+)
                          (setq next nil sites :no)))
                       ((and (= op +op-fn-addr+) (< (second operands) +mvm-runtime-call-base+))
                        (let ((site (%lazy-form-site insns ft-list fn-table)))
                          (if (null site)
                              (setq next nil sites :no)
                              (let ((idx (%e2-const-register (list (first site)))) (at (car d)))
                                (setq next (third site))
                                (fill code +op-nop+ :start at
                                      :end (if next (car (first next)) end))
                                (setf (aref code at) +op-li-const+
                                      (aref code (+ at 1)) (second site))
                                (dotimes (i 8)
                                  (setf (aref code (+ at 2 i)) (logand (ash idx (* -8 i)) 255)))
                                (push (cons (first site) idx) sites))))))
                 (setq insns next))))
    (vector (list bc entry ft-list fn-table rt-table lam-offsets nil nil) nil code
            (or sites :no))))

(defun %form-lazy-thunk (bc entry ft-list fn-table rt-table lam-offsets)
  "For a native tier's %RUNTIME-FORM-NATIVE: a function that interprets the form's thunk,
   its lambdas to be translated at their first calls; NIL when the form is not one for that."
  (unless *lazy-forms* (setq *lazy-forms* (make-hash-table :test (function eq))))
  (let ((cell (or (gethash bc *lazy-forms*)
                  (setf (gethash bc *lazy-forms*)
                        (%lazy-form-cell bc entry ft-list fn-table rt-table lam-offsets)))))
    (when (consp (svref cell 3))
      ;; new lambdas for each evaluation of the form
      (dolist (site (svref cell 3))
        (setf (aref (car *e2-const-pool*) (cdr site))
              (%lazy-lambda cell (car site)
                            (%mvm-make-trampoline bc fn-table rt-table (car site) nil
                                                  lam-offsets))))
      (%mvm-make-trampoline (svref cell 2) fn-table rt-table entry nil nil))))

(defun %lazy-form-done (bc)
  "The form whose module is BC has run, and is not to run again under this bytecode: forget what
   is kept for another run.  Its closures were held by the table and the quote pool, and each
   holds the module, so nothing a library's toplevel forms made was ever freed."
  (let ((cell (and *lazy-forms* (gethash bc *lazy-forms*))))
    (when cell
      (when (consp (svref cell 3))
        (dolist (site (svref cell 3)) (setf (aref (car *e2-const-pool*) (cdr site)) nil))
        (setf (svref cell 3) nil))
      (setf (svref cell 2) nil)
      (remhash bc *lazy-forms*))))

(defun %run-native-thunk (thunk)
  "Run a form's native THUNK in place of mvm-interpret: its primary value, with
   *MVM-LAST-MV* set as the interpreter leaves it ((count . secondaries), or NIL
   for exactly one value)."
  (let* ((vals (multiple-value-list (funcall thunk)))
         (n (length vals)))
    (setq *mvm-last-mv* (if (eql n 1) nil (cons n (cdr vals))))
    (car vals)))

;;; THIS JIT'S LAZY LAMBDAS (x86-64, AArch64).  It translated every form that makes a closure as the
;;; form ran, a page for a thunk that runs once and a method nobody may call: 59% of cl-ppcre's
;;; load from a pea.  They wait for their first call as on the native tiers, but only while the
;;; image has one thread: a build belongs to the main thread, and a worker that called a waiting
;;; lambda first would interpret it.  JIT-EAGER, which runs before threads are switched on and
;;; before a core is saved, builds what waits (%JIT-BUILD-LAZIES); the one at a LOAD's end does not.
;;; COROUTINES ARE NOT THREADS.  They switch threads on, for the collector's scan of the parked ones,
;;; but every one of them runs on the main thread and may build.  Until a thread is made
;;; (*JIT-COROUTINES-ONLY*) lambdas go on waiting: of the 27,150 that wait in a boot of cortez,
;;; whose machine is a coroutine, 3,505 are ever called.

(defvar *jit-lazy-pending* nil
  "The cells (*LAZY-FORMS*) whose lambdas this JIT has not translated.")
(defvar *jit-lazy-keep* nil "T while a LOAD's own JIT-EAGER runs: lambdas go on waiting for their first call.")
(defvar *jit-lazy-off* nil "T: translate a lambda-bearing form when it runs, as before.")
(defvar *jit-coroutines-only* nil
  "T from COROUTINES-START until another thread is about to be made (%RT-THREADS-ON,
   %MAKE-NATIVE-THREAD, whose JIT-EAGER then builds what waits).")

(defun %jit-lazy-thunk (bc entry ft-list fn-table rt-table lam-offsets)
  "A thunk that interprets the form, its lambdas to be translated at their first calls, or NIL."
  (when (and (%jit-active-p) (not *jit-lazy-off*)
             (or (= (mem-ref #x10000FF8 :u32) 0)
                 (and *jit-coroutines-only* (%mvm-on-main-thread-p))))
    (let ((th (%form-lazy-thunk bc entry ft-list fn-table rt-table lam-offsets)))
      (if th
          (push (gethash bc *lazy-forms*) *jit-lazy-pending*)
          (remhash bc *lazy-forms*))
      th)))

(defun %jit-lazy-translate (cell)
  "Translate CELL's module: the alist (NAME . FUNCTION) of its functions, or NIL."
  (let* ((m (svref cell 0))
         (je (%jit-translate-page (first m) (second m) (reverse (third m)) (fifth m)))
         (out nil))
    (when je
      (dolist (e (cadr (cddddr je)) out)
        (let ((fn (%jit-native-fn-at (+ (car je) (cdr e)))))
          (when fn (push (cons (car e) fn) out)))))))

(defun %jit-build-lazies ()
  "Translate every module whose lambdas still wait; the number of them."
  (let ((n 0) (cells *jit-lazy-pending*))
    (setq *jit-lazy-pending* nil)
    (dolist (cell cells n)
      (unless (svref cell 1)
        (%lazy-form-fn cell 0 (%jit-lazy-translate cell))
        (setq n (+ n 1))))))

(declaim (overridable %runtime-defun-hook))
(defun %runtime-defun-hook (names)
  "Called with a module's DEFUN names once mvm-eval has installed their
   interpreter trampolines and registered the module.  Nothing here; the 68k
   threaded JIT (mvm/jit-68k.lisp, later in the image) overrides it to
   translate them."
  names
  nil)

(defvar *jit-module-registry* nil
  "NAME (string) -> (bc entry ft-list fn-table rt-table lam-offsets persist-names)
   for every runtime DEFUN installed as an interpreter trampoline.  Boots NIL
   (defvars don't init); %jit-register-module creates it lazily.")

(defvar *jit-script-def-names* nil
  "Names registered by toplevel forms of a LOAD, at any depth, not yet handed to %JIT-BUILD-SCRIPT-DEFS.  See cl-eval.lisp, A SCRIPT'S
   OWN DEFUNS START NATIVE.")

(defvar *jit-source-links* nil
  "NAME (string) -> (FILE FORM-INDEX . CHAR-OFFSET): where a runtime DEFUN came
   from, recorded when its module registers -- FILE the file install-tarball is
   reading (its path in the tarball; else *LOAD-TRUENAME*), one shared object
   per file, FORM-INDEX its top-level form in that
   file, CHAR-OFFSET where the form starts (NIL when read through the FASL
   cache).  It outlives JIT-PRUNE, which drops the bytecode and translation
   tables of native modules: the source, not the bytecode, is the way back from
   compiled code.  See JIT-SOURCE.")

(defun %jit-note-source (names)
  (let ((file (or (and (boundp (quote *%it-source-file*)) *%it-source-file*)
                  (and (boundp (quote *load-truename*)) *load-truename*))))
    (when file
      (when (null *jit-source-links*)
        (setq *jit-source-links* (make-hash-table :test (function equal))))
      (let ((link (cons file
                        (cons (and (boundp (quote *%it-form-index*)) *%it-form-index*)
                              (and (boundp (quote *%it-form-offset*)) *%it-form-offset*)))))
        (dolist (nm names) (puthash nm *jit-source-links* link))))))

(defun jit-source (name)
  "Where runtime DEFUN NAME (\"PKG::NAME\", or a symbol) was loaded from:
   (FILE FORM-INDEX . CHAR-OFFSET), or NIL."
  (let ((key (if (symbolp name)
                 (let ((p (symbol-package name)))
                   (if (and p (not (string= (package-name p) "COMMON-LISP-USER")))
                       (concatenate (quote string) (package-name p) "::" (symbol-name name))
                       (symbol-name name)))
                 name)))
    (and *jit-source-links* (gethash key *jit-source-links*))))

(defvar *jit-capture-insns* nil
  "T: compile runtime modules with mvm.lisp's *INSN-SINK* on, so the module
   carries its instructions already decoded (the native 68k tier turns it on).")
(defvar *jit-last-insns* nil
  "(BC . INSNS) of the last module emitted with the sink on: tied to its
   bytecode vector, so a module registered from elsewhere (a cache) never
   picks up another module's instructions.")

(defun %jit-registry-key (name)
  "*JIT-MODULE-REGISTRY*'s key for function NAME: the key runtime DEFUN made for
   it (%SYM-NAME-OR-HASH), \"PKG::NAME\" for a runtime-born package's symbol.
   The tiers' %JIT-EAGER-ALL looked NAME up by (STRING NAME), the bare name, so
   (compile 'pkg::f) silently translated nothing outside the bare-key packages:
   a natrium payload's COMPILE pass left every module interpreted."
  (if (stringp name)
      name
      (let ((k (modus.runtime::%sym-name-or-hash name)))
        (if (and (consp k) (stringp (car k)) (> (length (car k)) 0))
            (car k)
            (string name)))))

;;; A module's runtime table numbers its out-of-module references from #x40000000 (and their
;;; interpreter cells from minus that): past a 32-bit image's fixnums, so each module made
;;; its own bignum keys, two per reference -- 7,226 bignums, 115 KB of the Palm signer's
;;; saved core.  One object per value is enough: an EQL table finds a bignum by value.
(defvar *rt-key-cache* nil
  "Simple vector: slot I the shared key #x40000000+I, slot 512+I its negation.")

(defun %rt-canon-key (n)
  "N, or the object already standing for N's value when N is a bignum runtime-table key."
  (if (typep n (quote fixnum))
      n
      (let* ((neg (< n 0)) (i (- (if neg (- n) n) #x40000000)))
        (if (or (< i 0) (>= i 512))
            n
            (let ((j (if neg (+ i 512) i)))
              (unless (simple-vector-p *rt-key-cache*)
                (setq *rt-key-cache* (make-array 1024 :initial-element nil)))
              (or (svref *rt-key-cache* j) (setf (svref *rt-key-cache* j) n)))))))

(defun %packed-unpacking-p ()
  (and (boundp (quote *packed-unpacking*)) *packed-unpacking*))

(defun %jit-register-module (names bc entry ft-list fn-table rt-table lam-offsets)
  ;; a packed DEFUN (mvm/fasl.lisp) was noted as it was loaded; this is its first call
  (unless (%packed-unpacking-p) (%jit-note-source names))
  (when (and (not (%packed-unpacking-p)) (boundp (quote *%load-depth*)) (integerp *%load-depth*) (> *%load-depth* 0))
    (setq *jit-script-def-names* (append names (if (consp *jit-script-def-names*)
                                                   *jit-script-def-names*
                                                   nil))))
  (when (and (boundp (quote *jit-module-registry*)) (null *jit-module-registry*))
    (setq *jit-module-registry* (make-hash-table :test (function equal))))
  (when (boundp (quote *jit-module-registry*))
    (let ((m (list bc entry ft-list fn-table rt-table lam-offsets names
                   ;; 7: the instructions, decoded, when this module was emitted
                   ;; with the sink on (*JIT-CAPTURE-INSNS*)
                   (and (consp *jit-last-insns*) (eq (car *jit-last-insns*) bc)
                        (cdr *jit-last-insns*)))))
      (dolist (nm names) (puthash nm *jit-module-registry* m)))))

(defun %jit-registered-p (name)
  "T when NAME is a runtime DEFUN (it has a registered module, or had one before
   JIT-PRUNE: a source link)."
  (if (or (and *jit-module-registry* (gethash name *jit-module-registry*))
          (and *jit-source-links* (gethash name *jit-source-links*)))
      t nil))

;;; NATIVE CODE NEEDS NO BYTECODE.  Once a native tier has translated a module and installed its
;;; functions, nothing runs its bytecode again -- the code has its own constants and call cells --
;;; but the registry, the tier's done list, the names of its trampolines and its first-call stubs
;;; went on holding it, with its tables: 0.94 MB of a 32-bit heap once natrium had loaded, 1.3 MB
;;; for cl-ppcre.  So the tiers drop it here, as JIT-PRUNE does before a core is saved.

(defun %jit-module-native (m)
  "Module M is native: the registry keeps it no longer.  A name defined again since has another
   module, which stays.  T; or NIL on a worker, which leaves these tables as they are: the main
   thread enters its DEFUNs in them without a lock."
  (when (%mvm-on-main-thread-p)
    (dolist (nm (nth 6 m) t)
      (when (eq (gethash nm *jit-module-registry*) m)
        (remhash nm *jit-module-registry*)
        (when *jit-defun-trampolines* (remhash nm *jit-defun-trampolines*)))
      (let ((f (and *jit-trampoline-forwards* (gethash nm *jit-trampoline-forwards*))))
        (when (and f (eq (car f) (first m))) (remhash nm *jit-trampoline-forwards*))))))

;; A first-call stub's BOX is (NATIVE INTERPRETED): the function it goes on to, NIL until that is
;; known, and the interpreter's trampoline, which holds the module.
(defun %stub-native (box fn)
  "BOX's stub goes on to native FN from now on, and does not hold the bytecode."
  (let ((orig (cadr box)))
    (setf (car box) fn)
    (when (and orig (hash-table-p *%fn-names*) (%mvm-on-main-thread-p)) (remhash orig *%fn-names*))
    (setf (cadr box) nil)))

(defun %stub-target (box)
  ;; the second read first: another thread may be in %STUB-NATIVE, which sets the first before it
  (let ((orig (cadr box))) (or (car box) orig (car box))))

(declaim (overridable %jit-forget-modules))
(defun %jit-forget-modules (bcs)
  "JIT-PRUNE's second seam: modules BCS (their bytecode) are gone; a native tier drops them
   from its own lists.  The arm32 tier's done list kept every pruned module's bytecode alive:
   the registry entries went, the 2 MB of bytecode stayed (natrium/secp256k1 on the Palm)."
  bcs
  nil)

(declaim (overridable %jit-prune-module-p))
(defun %jit-prune-module-p (bc names)
  "May JIT-PRUNE drop module BC, whose DEFUNs are NAMES: JIT-EAGER built it, and every
   name still resolves to native code.  A native tier with its own bookkeeping (the arm32
   one, mvm/jit-arm32-native.lisp) overrides it."
  (let ((all t))
    (dolist (nm names) (unless (%jit-fn-native-p nm) (setq all nil)))
    (and all names (member bc *jit-eager-built* :test (function eq)) t)))

(defun jit-prune ()
  "THE EXPLICIT CLEAN STEP, run before a save (alongside SAVE-AND-DIE's full
   collection).  A runtime DEFUN keeps, for JIT-EAGER, its module's bytecode
   and translation tables (call relocations, function offsets, lambda offsets)
   -- in *JIT-MODULE-REGISTRY*, *JIT-EAGER-BUILT*, the trampoline tables and
   the page cache -- long after its native code is installed.  Measured on a
   Zero network core: the registry was the largest structure in the heap.
   For every module that JIT-EAGER built and whose names ALL still resolve to
   native code, drop all of it; the native code keeps its own constants (the
   GC-rooted constant vector) and its linkage cells, and *JIT-SOURCE-LINKS*
   keeps the way back to the source.  A module with any name not native --
   failed, skipped, or replaced since -- is left whole.  Returns
   (:PRUNED modules :NAMES n :KEPT modules :EVAL-CACHE forms), and drops the
   eval cache (below)."
  (let ((pruned 0) (nnames 0) (kept 0) (mods nil) (gone nil))
    (when *jit-module-registry*
      (maphash (lambda (k m) k (unless (member m mods :test (function eq)) (setq mods (cons m mods))))
               *jit-module-registry*)
      (dolist (m mods)
        (let ((bc (car m)) (names (car (cddr (cddddr m)))))
          (if (%jit-prune-module-p bc names)
              (progn
                (dolist (nm names)
                  (remhash nm *jit-module-registry*)
                  (when *jit-defun-trampolines* (remhash nm *jit-defun-trampolines*))
                  (when *jit-trampoline-forwards* (remhash nm *jit-trampoline-forwards*)))
                (when *jit-page-cache* (remhash bc *jit-page-cache*))
                (setq *jit-eager-built* (delete bc *jit-eager-built* :test (function eq)))
                (setq gone (cons bc gone))
                (setq pruned (+ pruned 1) nnames (+ nnames (length names))))
              (setq kept (+ kept 1)))))
      (%jit-forget-modules gone))
    ;; The eval cache (*MVM-EVAL-CACHE*: source forms -> compiled module) is a
    ;; compile-speed cache for forms evaluated again; in a saved core it held
    ;; every top-level form of every library loaded, its bytecode and tables --
    ;; 0.45 MB of bytecode nothing else referenced on a Zero network core.  It
    ;; refills itself on demand.
    (let ((forms (if (hash-table-p *mvm-eval-cache*) (hash-table-count *mvm-eval-cache*) 0)))
      (setq *mvm-eval-cache* nil)
      (list :pruned pruned :names nnames :kept kept :eval-cache forms
            :fn-names (%jit-prune-fn-names)))))

(defun %jit-prune-fn-names ()
  "JIT-PRUNE's last step: *%FN-NAMES* (function object -> name, for printing) is an EQ table
   with strong keys, so it kept every interpreter trampoline a runtime DEFUN ever had -- and
   through it the module's bytecode -- after native code replaced it.  On the Palm, natrium/
   secp256k1's 827 such entries held 1.9 MB of bytecode in a saved core.  Drop each entry whose
   name now reaches NATIVE code (tag 3) through another object; a still-interpreted function
   keeps its name for backtraces.  The number dropped."
  (let ((gone nil))
    (when (hash-table-p *%fn-names*)
      (maphash (lambda (fn name)
                 (when (stringp name)
                   (let ((now (%mvm-resolve-runtime-fn name)))
                     (when (and now (not (eq now fn)) (eql (logand (%val->word now) 15) 3))
                       (setq gone (cons fn gone))))))
               *%fn-names*)
      (dolist (fn gone) (remhash fn *%fn-names*)))
    (length gone)))

(defun compact-names ()
  "THE OTHER EXPLICIT CLEAN STEP before a save (kiln runs it after JIT-PRUNE):
   one narrow string per name across the image's name tables --
   *SYMBOL-FUNCTION-TABLE*'s keys, *JIT-SOURCE-LINKS*'s keys, *SYM-NAME-TABLE*'s
   values, the runtime-table names of the modules *JIT-MODULE-REGISTRY* keeps.
   The image fills those from its own literals, a separate copy per table; on a Zero network core that was 9000 entries and 0.4 MB of heap.
   The table that matches them up is local and dropped with the call: kept in
   the image, canonicalising as the JIT went, it cost more than it saved.
   Returns how many entries changed."
  (let ((canon (make-hash-table :test (function equal))))
    (+ (%narrow-table-keys (if (boundp (quote *symbol-function-table*))
                               *symbol-function-table* nil)
                           canon)
       (%narrow-table-keys *jit-source-links* canon)
       (%narrow-table-values (if (boundp (quote *sym-name-table*))
                                 *sym-name-table* nil)
                             canon)
       ;; each kept module's runtime table: the names it calls out to, a copy per
       ;; module ("%WRONG-NARGS" 415 times in the Palm signer's core)
       (let ((n 0) (seen nil))
         (when (hash-table-p *jit-module-registry*)
           (maphash (lambda (k m)
                      k
                      (let ((rt (fifth m)))
                        (unless (member rt seen :test (function eq))
                          (setq seen (cons rt seen))
                          (setq n (+ n (%narrow-table-values rt canon))))))
                    *jit-module-registry*))
         n))))

(defun %canonical-name (name canon)
  "NAME's one narrow string in CANON (an EQUAL table), entered on first sight."
  (or (gethash name canon)
      (let ((c (%narrow-copy name)))
        (puthash c canon c)
        c)))

(defun %narrow-table-keys (ht canon)
  "Re-key EQUAL hash table HT with CANON's strings.  Returns how many keys changed."
  (let ((pairs nil) (n 0))
    (when (hash-table-p ht)
      (maphash (lambda (k v)
                 (when (stringp k)
                   (let ((c (%canonical-name k canon)))
                     (unless (eq c k) (setq pairs (cons (cons c v) pairs))))))
               ht)
      (dolist (p pairs)
        (remhash (car p) ht)
        (puthash (car p) ht (cdr p))
        (setq n (+ n 1))))
    n))

(defun %narrow-table-values (ht canon)
  "Replace the string values of hash table HT with CANON's strings.  Returns how
   many values changed."
  (let ((pairs nil) (n 0))
    (when (hash-table-p ht)
      (maphash (lambda (k v)
                 (when (stringp v)
                   (let ((c (%canonical-name v canon)))
                     (unless (eq c v) (setq pairs (cons (cons k c) pairs))))))
               ht)
      (dolist (p pairs)
        (puthash (car p) ht (cdr p))
        (setq n (+ n 1))))
    n))

(defun %jit-fn-native-p (name)
  (let ((f (%mvm-resolve-runtime-fn name)))
    (and f (eql (logand (%val->word f) 15) 3))))

(defvar *jit-eager-failed* nil
  "(BYTECODE . NATIVE-COUNT) for each module JIT-EAGER failed to translate,
   with *JIT-NATIVE-DEFUN-COUNT* as it was then; see %JIT-EAGER-ALL.  Boots
   NIL (a defvar init does not run in-image), which is the right empty value.")
(defvar *jit-eager-built* nil
  "Module bytecode vectors JIT-EAGER has translated: never translated again,
   even when one of their names is not native (redefined by a later module).")
(defvar *jit-skip-prefixes* nil
  "Registered DEFUN names (\"PKG::NAME\") that JIT-EAGER leaves as
   interpreter trampolines, by prefix.  NIL = the default list (%JIT-SKIP-LIST);
   set to (list) to JIT everything.")

(defun %jit-skip-list ()
  (let ((v (handler-case *jit-skip-prefixes* (error (c) nil))))
    (if v v
        ;; THE LOADER'S OWN CODE STAYS INTERPRETED.  JIT-compiling the
        ;; Quicklisp client and then quickloading with it lost the load
        ;; (bordeaux-threads loaded, then the process exited silently): some
        ;; client function miscompiles.  Library code is where the time goes;
        ;; the client runs once per system.
        (list "QL-" "QUICKLISP"))))

(defun %jit-skip-name-p (nm skips)
  (and (stringp nm)
       (dolist (p skips nil)
         (when (and (>= (length nm) (length p)) (string= p nm :end2 (length p)))
           (return t)))))

(defun %jit-build-module (m now)
  "Translate registered module M (a *JIT-MODULE-REGISTRY* value) and publish
   its DEFUNs as native.  The number installed, or NIL when the page did not
   build -- or would not: M failed when *JIT-NATIVE-DEFUN-COUNT* was already
   NOW, and nothing it calls has gone native since (see %JIT-EAGER-ALL)."
  ;; a restored core has room the session that made it had not (the overflow region)
  (when (and (eq *jit-ovf-state* :armed) (%mvm-on-main-thread-p)) (%jit-ovf-up-p))
  (let ((f (assoc (car m) *jit-eager-failed* :test (function eq))))
    (if (and f (eql (cdr f) now))
        nil
        (let ((je (%jit-translate-page (car m) (cadr m) (reverse (caddr m))
                                       (car (cddddr m)))))
          (if (and je (cadr (cddddr je)))
              (let ((n (%jit-install-native-fns (car je) (cadr (cddddr je))
                                                (car (cddr (cddddr m))))))
                (%jit-set-forwards (car m) (car je) (cadr (cddddr je))
                                   (car (cddr (cddddr m))))
                ;; OFF-MAIN, DO NOT RECORD: the cons would be a
                ;; worker object in a region-0 list.
                (when (%mvm-on-main-thread-p)
                  (setq *jit-eager-built* (cons (car m) *jit-eager-built*))
                  (when f (setq *jit-eager-failed*
                                (remove f *jit-eager-failed*))))
                n)
              (progn
                (when (%mvm-on-main-thread-p)
                  (if f
                      (setf (cdr f) (or *jit-native-defun-count* 0))
                      (setq *jit-eager-failed*
                            (cons (cons (car m) (or *jit-native-defun-count* 0))
                                  *jit-eager-failed*))))
                nil))))))

(declaim (overridable %jit-first-call-p))
(defun %jit-first-call-p ()
  "Does this image's tier translate a runtime DEFUN at its first call, so that nothing has
   to ask for what was loaded to be translated?  Not this JIT; the native tiers of hosted
   arm32, ppc32 and 68k say T."
  nil)

(declaim (overridable %jit-eager-all))
(defun %jit-eager-all (&optional name)
  "Translate every registered runtime DEFUN that is still an interpreter
   trampoline to native code and publish it.  Returns (INSTALLED MODULES
   FAILED).  Needs the JIT active.  NAME is the function COMPILE was given
   (cl-eval %COMPILE-IMPL); this JIT translates everything pending anyway, the
   68k threaded JIT (mvm/jit-68k.lisp) only NAME's module.

   TO A FIXPOINT.  A module is only translated once every function it calls
   is native, so one pass leaves a caller behind whenever its callee comes
   later in the pass -- or is REDEFINED by a later module (reel's NEON loop
   filter replaces the scalar one; its callers stayed interpreted, the whole
   VP8 loop filter, every pixel of every frame).  So passes repeat while the
   previous one installed something, at most eight.

   A FAILED MODULE IS RETRIED ONLY WHEN IT CAN NOW SUCCEED: when more functions
   have gone native since it failed.  Otherwise nothing about it has changed
   (its bytecode is immutable) and it would fail again -- not cheaply:
   MEASURED on the AArch64 CLI, re-attempting its 19 untranslatable modules
   cost 140 MB of region-0 garbage per JIT-EAGER, and %MAKE-NATIVE-THREAD calls
   JIT-EAGER on every spawn.  That garbage collected region 0 under running
   workers (docs/macos-hosting.md, sb-thread).  A module that built is never
   built again (*JIT-EAGER-BUILT*)."
  (if (not (and (%jit-active-p) (boundp (quote *jit-module-registry*))
                *jit-module-registry*))
      (list 0 0 0)
      (let ((installed 0) (modules 0) (failed 0) (pass 0))
        (loop
          (let ((pending nil) (done nil) (this-pass 0) (fails 0)
                (now (or *jit-native-defun-count* 0)))
            ;; collect first: publishing mutates the tables we would otherwise walk
            (let ((skips (%jit-skip-list)))
              (maphash (lambda (nm m)
                         (when (and (not (%jit-skip-name-p nm skips))
                                    (not (%jit-fn-native-p nm))
                                    (not (member (car m) *jit-eager-built* :test (function eq))))
                           (when (not (member m pending :test (function eq)))
                             (setq pending (cons m pending)))))
                       *jit-module-registry*))
            (dolist (m pending)
              (when (not (member (car m) done :test (function eq)))
                (setq done (cons (car m) done))
                (let ((n (%jit-build-module m now)))
                  (if n
                      (setq modules (+ modules 1) this-pass (+ this-pass n))
                      (setq fails (+ fails 1))))))
            (setq installed (+ installed this-pass) failed fails pass (+ pass 1))
            (when (or (= this-pass 0) (>= pass 8)) (return nil))))
        (when (> installed 0) (%jit-retry-drain))
        (list installed modules failed))))

;;; ---------------------------------------------------------------------------
;;; HOT-FUNCTION JIT.  *JIT-HOT-ONLY* decides per TOPLEVEL FORM, and a DEFUN is
;;; a form that runs once, so a library's functions stayed interpreted however
;;; often they were called: natrium's own test suite is one (RUN-ALL) form and
;;; ran past 30 minutes on modus, against minutes after a JIT-EAGER.  JIT-EAGER
;;; is the AOT tool (iOS, a core about to be saved); this is the automatic one.
;;;
;;; Each runtime DEFUN's trampoline counts its calls and the time they spend
;;; interpreted.  At *JIT-HOT-CALLS* calls, or %JIT-HOT-NS of interpreted time,
;;; it builds the function's registered module -- after the not-yet-native DEFUNs
;;; that module calls, depth first, so its calls link to native code rather
;;; than through late-bound bridges -- with exactly JIT-EAGER's machinery
;;; (%JIT-BUILD-MODULE).  Publishing updates the symbol-function table entry in
;;; place, which every caller reads at call time (the interpreter's stub cells,
;;; the x64 bridge thunks), so callers go native without being rebuilt; a
;;; caller still holding the trampoline object itself is forwarded.
;;;
;;; WHAT COUNTS: calls that reach the trampoline, i.e. from outside the
;;; function's own module.  A self-recursive call is a call inside its own
;;; bytecode, so one deep (FIB 30) stays interpreted to the end -- there is no
;;; on-stack replacement either -- and so does a single call that loops for a
;;; long time.  The next outside call after promotion runs native -- and the
;;; time budget makes that the call after the first expensive one.

(defvar *jit-hot-calls* nil
  "Calls an interpreted runtime DEFUN takes before it is compiled native, with
   the interpreted DEFUNs it calls.  NIL = 64.  0 = never: DEFUNs interpret
   until JIT-EAGER.  Read when a DEFUN is installed.")
(defvar *jit-hot-promoted* nil "CENSUS: modules built by a hot DEFUN (callees included).")
(defvar *jit-hot-failed* nil "CENSUS: those whose page did not build (they stay interpreted).")
(defvar *jit-hot-busy* nil "T while a hot build runs: a trampoline firing inside it waits.")

(defun %jit-busy-p ()
  "Whether a build started now would run inside another one."
  (or *jit-hot-busy* (%jit-nested-p)))

(defun %jit-hot-call-threshold ()
  (let ((v (handler-case *jit-hot-calls* (error (c) nil))))
    (if (integerp v) v 64)))

(declaim (overridable %jit-hot-ns))
(defun %jit-hot-ns ()
  "Interpreted time (ns) after which a DEFUN is built regardless of its call
   count: about what translating a module costs, so a function past it has
   already paid for its own compilation.  A target with no clock reads 0
   from %IRT-NS throughout and is promoted by count alone."
  10000000)

(defun %jit-module-callees (m)
  "Names registered module M calls out of module: its runtime table's stubs."
  (let ((rt (car (cddddr m))) (out nil))
    (when rt
      (maphash (lambda (k v) (when (stringp v) (setq out (cons v out)))) rt))
    out))

(defun %jit-hot-build (name skips seen)
  "Build NAME's module, its interpreted callees' modules first.  SEEN is
   (VISITED-BYTECODES . BUDGET): each module is visited once, and at most
   BUDGET are built, which bounds the pause one hot call can cause."
  (let ((m (and *jit-module-registry* (gethash name *jit-module-registry*))))
    (when (and m (> (cdr seen) 0)
               (not (%jit-skip-name-p name skips))
               (not (%jit-fn-native-p name))
               ;; Built even when NAME no longer names this DEFUN (a GF adopted
               ;; it, a (SETF FDEFINITION) wrapper): installing then publishes
               ;; nothing for NAME and only forwards the old trampoline to its
               ;; own native code (%JIT-SET-FORWARDS).
               (not (member (car m) (car seen) :test (function eq)))
               (not (member (car m) *jit-eager-built* :test (function eq))))
      (setf (car seen) (cons (car m) (car seen)))
      (setf (cdr seen) (- (cdr seen) 1))
      (dolist (c (%jit-module-callees m))
        (%jit-hot-build c skips seen))
      (if (%jit-build-module m (or *jit-native-defun-count* 0))
          (setq *jit-hot-promoted* (if *jit-hot-promoted* (+ 1 *jit-hot-promoted*) 1))
          (setq *jit-hot-failed* (if *jit-hot-failed* (+ 1 *jit-hot-failed*) 1))))))

(defun %jit-build-script-defs ()
  "Build the modules of the names in *JIT-SCRIPT-DEF-NAMES* (and their
   interpreted callees first), as a hot promotion would, and clear the list.
   NIL when this is not the moment (the JIT off or inhibited, a worker thread,
   a build already running); the names then wait for the next chance."
  (when (and (%jit-enabled-p) (%jit-active-p) (%mvm-on-main-thread-p)
             (not (%jit-busy-p)) (consp *jit-script-def-names*))
    (let ((names (reverse *jit-script-def-names*))
          (before (or *jit-native-defun-count* 0))
          (seen (cons nil 4096))
          (skips (%jit-skip-list)))
      (setq *jit-script-def-names* nil)
      (setq *jit-hot-busy* t)
      (unwind-protect
           (dolist (nm names) (%jit-hot-build nm skips seen))
        (setq *jit-hot-busy* nil))
      (when (> (or *jit-native-defun-count* 0) before) (%jit-retry-drain))
      t)))

(defun %jit-hot-promote (name self)
  "NAME's trampoline SELF reached its threshold: build its module.  NIL once
   done (SELF finds its native code in its forwarding box); :RETRY when this is
   not the moment (the JIT inhibited, a worker thread -- a build records into
   region-0 tables -- or a build already running).  SELF stays interpreted when
   its page will not build (no JIT, skip-listed, a translator gap).

   NEVER FORWARD BY NAME.  A generic function defined over a DEFUN keeps the
   DEFUN's trampoline as its fallback method.  Promoting that trampoline by NAME
   found the GENERIC FUNCTION, and forwarding to it closed a cycle -- GF,
   fallback, trampoline, GF -- that ran until the stack was gone (the modus
   agent, ~2 minutes into a cl-marmot session: SIGSEGV on a PUSH).  So SELF only
   ever forwards to its own module's code, through its box."
  (cond ((not (%jit-enabled-p)) nil)
        ((or (not (%jit-active-p)) (not (%mvm-on-main-thread-p)) (%jit-busy-p)) :retry)
        (t (let ((before (or *jit-native-defun-count* 0)))
             (setq *jit-hot-busy* t)
             (unwind-protect
                  (%jit-hot-build name (%jit-skip-list) (cons nil 64))
               (setq *jit-hot-busy* nil))
             (when (> (or *jit-native-defun-count* 0) before) (%jit-retry-drain)))
           ;; Nothing to forward to by NAME: the build put SELF's own native
           ;; code in SELF's box (%JIT-SET-FORWARDS), and NAME may by now be
           ;; anything -- a GF whose fallback method is SELF, a wrapper that
           ;; calls SELF.  Forwarding to NAME's definition was the loop.
           nil)))

;;; HOT ON A WORKER.  A build records into region-0 tables, so only the main
;;; thread builds (%JIT-HOT-PROMOTE answers :RETRY anywhere else) -- and a DEFUN
;;; that only workers call (glass's RFB sender, a gateway's crypto) used to be
;;; retried forever and stay interpreted: a Pi Zero's ZRLE stream spent 6 s at
;;; a time in the interpreter.  Now the worker RAISES the trampoline's WANTED
;;; cell and one global flag -- both stores of T into conses the main thread
;;; made, so legal from any core -- and the main thread builds what is wanted
;;; the next time it idles (net/bare-threads.lisp %BT-MAIN-IDLE) or between two
;;; toplevel forms of a load, through the same %JIT-HOT-BUILD a promotion uses.
;;; WANTED goes T -> :DONE when the drain takes it, built or not, so a module
;;; that will not translate is not retried every 64 calls.
(defvar *jit-want-built* nil "CENSUS: modules the drain built for workers.")


(defun %jit-want (fwd)
  (let ((f *jit-want-flag*))
    (when (and (consp f) (consp (cdr fwd)) (null (cadr fwd)))
      (setf (cadr fwd) t)
      (setf (car f) t))))

(defun %jit-drain-wanted ()
  "On the main thread: build every DEFUN a worker found hot.  The count taken."
  (let ((f *jit-want-flag*))
    (if (and (consp f) (car f) (%mvm-on-main-thread-p) *jit-trampoline-forwards*
             (%jit-enabled-p) (%jit-active-p) (not (%jit-busy-p)))
        (let ((names nil))
          (setf (car f) nil)
          (maphash (lambda (k v)
                     (let ((box (cdr v)))
                       (when (and (consp box) (consp (cdr box)) (eq (cadr box) t))
                         (setf (cadr box) :done)
                         (when (null (car box)) (setq names (cons k names))))))
                   *jit-trampoline-forwards*)
          (when names
            (let ((before (or *jit-native-defun-count* 0)))
              (setq *jit-hot-busy* t)
              (unwind-protect
                   (let ((skips (%jit-skip-list)) (seen (cons nil 64)))
                     (dolist (n names) (%jit-hot-build n skips seen)))
                (setq *jit-hot-busy* nil))
              (setq *jit-want-built* (+ (or *jit-want-built* 0) (length names)))
              (when (> (or *jit-native-defun-count* 0) before) (%jit-retry-drain))))
          (length names))
        0)))

(defun %mvm-make-defun-trampoline (name bc ftab rt offset lam-offsets)
  "The interpreter trampoline for runtime DEFUN NAME (%MVM-MAKE-TRAMPOLINE),
   counting toward the hot-function JIT: NAME is built after *JIT-HOT-CALLS*
   calls, or as soon as its calls have spent %JIT-HOT-NS interpreted, so a
   function that is called rarely but works hard (natrium's SHA256 is the whole
   compression loop in one DEFUN: 1.7 s a call interpreted) goes native after
   its first expensive call rather than its 64th.  Once NAME is native, a
   caller still holding this object is forwarded to the native code.
   Multiple values pass through either way."
  (let ((inner (%mvm-make-trampoline bc ftab rt offset nil lam-offsets)))
    ;; NO JIT, NOTHING TO COUNT TOWARD: the plain trampoline.  The counting
    ;; wrapper reads the clock twice a call (in nanoseconds: a bignum on a
    ;; 30-bit tower), conses its arguments and values, and -- with promotion
    ;; answering :RETRY forever -- did so on every call: measured on a 68000
    ;; Mac, the bulk of an interpreted recursive call.
    (if (not (%jit-enabled-p))
        (progn (%note-fn-name inner name) inner)
        (%mvm-defun-counting-trampoline name bc inner))))

(defun %mvm-defun-counting-trampoline (name bc inner)
  "%MVM-MAKE-DEFUN-TRAMPOLINE's wrapper round INNER when there is a JIT."
  (let ((left (%jit-hot-call-threshold))
        (spent 0)
        ;; the native function this trampoline forwards to once there is one:
        ;; set by a promotion here or by its module being built from anywhere
        ;; (*JIT-TRAMPOLINE-FORWARDS*)
        ;; (NATIVE WANTED): WANTED is raised by a worker that found NAME hot --
        ;; only the main thread may build (%JIT-WANT, %JIT-DRAIN-WANTED)
        (fwd (list nil nil))
        ;; ITSELF, through a box: a variable assigned only OUTSIDE the closure is
        ;; captured by value here, i.e. as NIL.
        (self (list nil)))
    (%jit-note-forward name bc fwd)
    (setf (car self)
    (lambda (&rest args)
      (cond
       ;; asked its arity (%FUNCTION-ARITY): the interpreted body's, which is
       ;; the function's, never by calling the native one it may forward to
       (*%arity-probe* (funcall inner))
       ((or (car fwd) (<= left 0))
          (values-list (multiple-value-list (apply (or (car fwd) inner) args))))
       (t
          (let* ((t0 (%irt-ns))
                 (vals (multiple-value-list (apply inner args))))
            (setq left (- left 1))
            (setq spent (+ spent (- (%irt-ns) t0)))
            (when (or (= left 0) (> spent (%jit-hot-ns)))
              (let ((r (%jit-hot-promote name (car self))))
                (if (eq r :retry)
                    (progn (unless (%mvm-on-main-thread-p) (%jit-want fwd))
                           (setq left (%jit-hot-call-threshold) spent 0))
                    (setq left 0))))
            (values-list vals))))))
    (setf (cddr fwd) (list (car self)))        ; for %JIT-ENTER-NATIVE
    (%note-trampoline-code (car self))
    (%note-fn-name (car self) name)
    (car self)))

;;; The NAME of each runtime DEFUN's trampoline, for %FUNCTION-NAME
;;; (cl-eval.lisp): the trampoline's code is %MVM-MAKE-DEFUN-TRAMPOLINE's
;;; lambda, shared by every DEFUN, so nothing else can say which function a
;;; redefined DEFUN's old object was.  Main thread only (a worker's closure must
;;; not reach a global); one entry per DEFUN and redefinition.
(defvar *%fn-names* nil)

(defun %note-fn-name (fn name)
  (when (and fn name (%mvm-on-main-thread-p))
    (unless (hash-table-p *%fn-names*)
      (setq *%fn-names* (make-hash-table :test (quote eq))))
    (setf (gethash fn *%fn-names*) (if (symbolp name) (symbol-name name) name))))

;;; STATIC VECTORS.  A large array that lives for the rest of the process --
;;; a model's weights -- does not belong in the copying heap: every collection
;;; would copy it, and the hosted heap's semispaces (~900 MB in a 1808 MB
;;; mapping) cannot hold one the size of a 0.5B-parameter model anyway.
;;; MAKE-STATIC-VECTOR puts it in its own anonymous mmap with an ordinary
;;; vector header, so it IS a (simple-array ...) to every array path (AREF,
;;; LENGTH, %vi-ld*, %f32v-ref, READ-SEQUENCE), and the collector leaves it
;;; alone: a slot is only rewritten when it points into this region's
;;; from-space, and a byte/float vector's contents are never scanned.  It
;;; lives until FREE-STATIC-VECTOR unmaps it (a model's KV cache goes with its
;;; context).  After that nothing may use it, not even pass it to a function;
;;; a reference left in a heap object is harmless, since the collector only
;;; compares a slot's address with its own spaces.
;;;
;;; The header is written a byte at a time: a :u64 MEM-REF store writes a
;;; value's TAGGED form, so it cannot produce the (odd) header word
;;; (length << 8) | subtag.  Where there is no mmap -- bare metal, or a failed
;;; call -- the result is an ordinary MAKE-ARRAY: same type, same contents,
;;; just in the heap.
(defun %static-vector-subtag (element-type)
  (cond ((equal element-type '(unsigned-byte 8)) (values #x11 1))
        ((member element-type '(single-float short-float)) (values #x12 4))
        ((and (member element-type '(double-float long-float)) (%f64-vectors-p)) (values #x18 8))
        (t (error "MAKE-STATIC-VECTOR: element type ~S is not (UNSIGNED-BYTE 8) or SINGLE-FLOAT"
                  element-type))))

(defun %store-word-bytes (raw w)
  (dotimes (i 8) (setf (mem-ref (+ raw i) :u8) (ldb (byte 8 (* 8 i)) w))))

(defvar *static-vector-maps* nil
  "(TAGGED-WORD . BYTES) for every live mapping MAKE-STATIC-VECTOR made: what
   FREE-STATIC-VECTOR may unmap.")

;;; STATIC MEMORY ON BARE METAL.  A board has no mmap, so a static vector there
;;; comes from %STATIC-REGION, RAM the memory map gives no collector (the Pi's:
;;; boot-rpi-cl.lisp).  It is bump-allocated and never freed.  The bump word and
;;; a spinlock word live at the region's start, so every core allocates from it
;;; under XCHG-MEM like any other raw word; nothing about it is on a heap.
;;; Like an mmap, it belongs to ONE boot: a core does not carry it, and a
;;; restored process starts the region over (%CORE-RUN-RESTORE-HOOKS) -- a
;;; static vector made before SAVE-IMAGE is gone after the restore.  Cold DRAM
;;; is not zero (a Zero's reads 0x55555555), so every allocation is zeroed.
;;; %STATIC-REGION's default (0 0: none) is in lib/save-image.lisp, which precedes
;;; the board source that overrides it; defined here, after it, the default won.
;;; An image without lib/save-image.lisp has no static region.

(defvar *static-region-ready* nil
  "T once this boot has set up %STATIC-REGION's bump and lock words.")

(defun %static-alloc (bytes)
  "Raw address of BYTES (rounded to 16) of zeroed static memory, or 0 when there
   is no static region or it is full."
  (multiple-value-bind (base size) (handler-case (%static-region) (error () (values 0 0)))
    (if (or (zerop size) (<= bytes 0))
        0
        (let ((lock base) (bump (+ base 8)) (end (+ base size))
              (bytes (* 16 (ceiling bytes 16))))
          (unless *static-region-ready*
            (setf (mem-ref lock :u64) 0)
            (setf (mem-ref bump :u64) (+ base 64))
            (setq *static-region-ready* t))
          (loop (when (zerop (xchg-mem lock 1)) (return)))
          (let ((a (mem-ref bump :u64)))
            (if (> (+ a bytes) end)
                (setq a 0)
                (setf (mem-ref bump :u64) (+ a bytes)))
            (mfence)
            (xchg-mem lock 0)
            ;; zeroed four bytes at a time: a 32-bit target's :U64 store writes
            ;; only four (the PowerPC Mac's), and an 8-byte step left half of it
            (unless (zerop a)
              (do ((p a (+ p 4))) ((>= p (+ a bytes))) (setf (mem-ref p :u32) 0)))
            a)))))

;;; RESTORE HOOKS.  What a library keeps outside the heap -- an mmap, the static
;;; region, a descriptor -- a core does not carry.  ADD-RESTORE-HOOK registers a
;;; function of no arguments to run, in the order added, once a restored process
;;; is up (after %CORE-POST-RESTORE and the kernel redirects, before anything the
;;; core was saved to run).  A hook that signals is reported and the rest run.
(defvar *restore-hooks* nil "Functions run after a core is restored, oldest first.")

(defun add-restore-hook (fn)
  "Run FN (no arguments) whenever a core saved from this process is restored."
  (unless (member fn *restore-hooks*)
    (setq *restore-hooks* (append *restore-hooks* (list fn))))
  fn)

(defun %core-run-restore-hooks ()
  ;; the image's own first: the restored process has none of the saved one's
  ;; mappings, and the static region starts over
  (setq *static-vector-maps* nil)
  (setq *static-region-ready* nil)
  (dolist (fn *restore-hooks*)
    (handler-case (funcall fn)
      (error (e) (format t "~&;; restore hook failed: ~a~%" e)))))

(defun make-static-vector (n &key (element-type '(unsigned-byte 8)))
  "An N-element (simple-array ELEMENT-TYPE (*)), zero-filled, outside the
   moving heap (see STATIC VECTORS above).  ELEMENT-TYPE is (UNSIGNED-BYTE 8)
   or SINGLE-FLOAT."
  (multiple-value-bind (subtag width) (%static-vector-subtag element-type)
    (let* ((bytes (+ 16 (* 16 (ceiling (* n width) 16))))
           ;; mmap(NULL, bytes, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS)
           ;; a board's static region first (bare metal has no mmap)
           (s (%static-alloc bytes))
           (a (if (zerop s)
                  (handler-case (syscall6 (%sys-mmap-nr) 0 bytes 3 #x22 -1 0) (error () nil))
                  s)))
      (if (and (integerp a) (> a 4096))
          (progn
            (%store-word-bytes a (logior (ash n 8) subtag))
            (%store-word-bytes (+ a 8) 0)
            ;; static RAM is never freed: only a mapping goes on the list
            (when (zerop s) (push (cons (+ a 9) bytes) *static-vector-maps*))
            (%word->val (+ a 9)))
          (make-array n :element-type element-type
                        :initial-element (cond ((= subtag #x12) 0.0)
                                               ((= subtag #x18) 0.0d0)
                                               (t 0)))))))

(defun free-static-vector (v)
  "Unmap V, a vector MAKE-STATIC-VECTOR returned; T if it did.  A vector it
   did not map (the in-heap fallback, anything else) is left to the
   collector, and NIL returned."
  (let* ((w (%val->word v))
         (e (assoc w *static-vector-maps*)))
    (when e
      (setq *static-vector-maps* (remove e *static-vector-maps*))
      (handler-case (syscall6 (%sys-munmap-nr) (- w 9) (cdr e) 0 0 0 0) (error () nil))
      t)))

(defun %init-modus-package ()
  "Bind the MODUS package's generic runtime functions.  Called from kernel-main
   AFTER the symbol-function table is populated (the package itself is created
   early in %init-packages so the reader can name MODUS:… symbols).  A call to a
   non-CL-USER symbol resolves via its QUALIFIED name string, so both the
   symbol's function cell and the qualified SFT key are set.

   %GC-SAFE-BLOCK-6 is the hosted image's syscall path for runtime-loaded code
   (an intrinsic SYSCALL there does not return the kernel's answer).  natrium's
   gossamer maps its secret arena through it; its symbol used to exist only
   because the sockets shim happened to quote it, and when that line changed the
   arena silently stopped coming up.  An image without it skips the name."
  (let ((p (find-package "MODUS")))
    (when p
      (dolist (nm (list "JIT-EAGER" "JIT-PRUNE" "JIT-SOURCE" "MAKE-STATIC-VECTOR" "FREE-STATIC-VECTOR"
                      "ADD-RESTORE-HOOK" "%STATIC-ALLOC" "%GC-SAFE-BLOCK-6"))
        (let ((fn (%mvm-resolve-runtime-fn nm)))
          (when fn
            (let ((dst (intern nm p)))
              (set-symbol-function dst fn)
              (when (boundp (quote *symbol-function-table*))
                (puthash (concatenate (quote string) "MODUS::" nm)
                         *symbol-function-table* fn)))))))))

(defun jit-eager (&rest form)
  "Compile-ahead the runtime JIT.  With no argument, translate every registered
   runtime DEFUN that is still an interpreter trampoline to native code and
   return (INSTALLED MODULES FAILED).

   With one argument FORM (a quoted form), FIRST make every DEFUN native, THEN
   compile and run FORM natively and return its value.  Because the callees are
   already native when FORM is compiled, FORM's call sites relocate to the
   native entry points instead of interpreter trampolines — so a driver form
   (a benchmark loop, a decode) runs fully native, not through the trampolines a
   normally-JIT'd caller bakes for runtime-defined callees.  This is the honest
   way to time or run native code that calls runtime DEFUNs."
  ;; one still packed (mvm/fasl.lisp) has no registered module yet
  (%packed-ensure)
  (unless *jit-lazy-keep* (%jit-build-lazies))
  (let ((counts (%jit-eager-all)))
    (if (null form)
        counts
        ;; FORM given: run it with the JIT forced on and not hot-gated, so this
        ;; single eval JITs and binds its calls to the natives just published.
        (let ((*jit-hot-only* nil))
          (declare (special *jit-hot-only*))
          (eval (car form))))))

(defun %jit-eager-at-load ()
  "JIT-EAGER as a LOAD's end runs it: the lambdas go on waiting for their first call."
  (let ((keep *jit-lazy-keep*))
    (setq *jit-lazy-keep* t)
    (unwind-protect (jit-eager) (setq *jit-lazy-keep* keep))))

;; Debug aid: a function of (BYTES LENGTH) called with every x64 JIT page's
;; native code before it is copied out (a script sets it to dump the bytes
;; for objdump).  NIL in normal use.
(defvar *jit-native-dump-hook* nil)

;;; THE JIT CODE MAP.  The profiler and the backtracer name a JIT address by
;;; the DEFUNs in *SYMBOL-FUNCTION-TABLE*, which knows nothing of the other
;;; functions a module carries -- lambdas, closures, a method's body, the
;;; toplevel form's thunk -- so their code was credited to whichever DEFUN sat
;;; below it in the arena (a method body profiled as ASDF::%QUIRK-FLOAT-
;;; FEATURES).  Every x64 page now records each function's exact extent,
;;; (START END NAME ARITY), newest first; net/hosted-backtrace.lisp reads the
;;; first three, %FUNCTION-ARITY the fourth.  Main
;;; thread only, as the other JIT caches: a worker's conses must not reach a
;;; global.  The x64 arena is bump-allocated and never reused, so extents
;;; never go stale.
(defvar *jit-code-map* nil)

(defun %jit-note-code (base ft-list fn-map nlen)
  (when (%mvm-on-main-thread-p)
    (let ((starts nil))
      (dolist (e ft-list)
        (let* ((lbl (gethash (car e) fn-map))
               (p (and lbl (label-position lbl))))
          (when (integerp p) (setq starts (cons (cons p e) starts)))))
      (setq starts (sort starts (function <) :key (function car)))
      (let ((l starts))
        (loop
          (when (null l) (return nil))
          (let ((s (car (car l)))
                (e (if (cdr l) (car (car (cdr l))) nlen)))
            (when (< s e)
              (setq *jit-code-map*
                    (cons (list (+ base s) (+ base e) (car (cdr (car l)))
                                (car (cdr (cdr (cdr (cdr (car l)))))))
                          *jit-code-map*))))
          (setq l (cdr l)))))))

;; The aarch64 sibling: its FN-MAP is keyed by MVM offset (FT-LIST's CADR) and
;; holds native byte offsets directly (see %jit-fn-native-offsets-aarch64).
;; Without it, every JIT'd function was unnamed on aarch64 -- a sampling
;; profiler's samples in the arena were bare addresses -- and %FUNCTION-ARITY
;; answered NIL for all of them.  Unlike x64's, this arena frees a transient
;; form's page after its call, and a later page can reuse the range; the map
;; is newest first and every reader takes the first extent that holds an
;; address, so the live function wins.
(defun %jit-note-code-aarch64 (base ft-list fn-map nlen)
  (when (%mvm-on-main-thread-p)
    (let ((starts nil))
      (dolist (e ft-list)
        (let ((p (gethash (car (cdr e)) fn-map)))
          (when (integerp p) (setq starts (cons (cons p e) starts)))))
      (setq starts (sort starts (function <) :key (function car)))
      (let ((l starts))
        (loop
          (when (null l) (return nil))
          (let ((s (car (car l)))
                (e (if (cdr l) (car (car (cdr l))) nlen)))
            (when (< s e)
              (setq *jit-code-map*
                    (cons (list (+ base s) (+ base e) (car (cdr (car l)))
                                (car (cdr (cdr (cdr (cdr (car l)))))))
                          *jit-code-map*))))
          (setq l (cdr l)))))))

(defvar *%jit-code-starts* nil
  "(MAP . TABLE): *JIT-CODE-MAP*'s entries by the address they start at, as far as its cons MAP.")

(defun %jit-code-entry-at (code)
  "The newest *JIT-CODE-MAP* entry that starts at CODE, which a live function's code does.  Main
   only.  The map grows at its head by an entry a function compiled -- some fifty thousand in
   cortez, and each arity asked walked it: what is new since the last question is put in a table."
  (let ((map *jit-code-map*) (c *%jit-code-starts*) (new nil))
    (unless (and c (eq (car c) map))
      (let ((l map) (old (and c (car c))))
        (loop
          (when (or (null l) (eq l old)) (return nil))
          (setq new (cons (car l) new))
          (setq l (cdr l)))
        ;; the cons indexed last is not in the map: it was made anew, so is the table
        (when (or (null c) (null l))
          (setq c (cons nil (make-hash-table :test 'eql)))))
      (dolist (e new) (setf (gethash (first e) (cdr c)) e))   ; oldest first: the newest wins
      (setf (car c) map)
      (setq *%jit-code-starts* c))
    (values (gethash code (cdr c)))))

(defun %function-arity (fn)
  "How many arguments FN takes, as (REQUIRED . MAX) with MAX NIL when it takes
   any number more (&rest, &key), or NIL when that is not known: image code,
   and code another thread compiled.  What the entry check of a run-time
   compiled function accepts, kept as data (FUNCTION-INFO-ARITY) since the
   check itself is only compare-and-branch code.  A trampoline is asked, not
   called (*%ARITY-PROBE*); JIT code -- a closure by its slot 0 -- is found in
   *JIT-CODE-MAP* by its address."
  (when (functionp fn)
    (let ((head (ignore-errors (%prim-aref fn 0))))
      (if (and head (member head *%trampoline-codes* :test (function eq)))
          (let ((*%arity-probe* t)) (funcall fn))
          ;; No JIT code map, no answer -- and nothing to compute first: on a
          ;; port with no JIT (riscv32/64, arm32) %TLS-SELF-BASE is NIL, so the
          ;; scratch address below signalled TYPE-ERROR.  %EXPANDER-REFUSES-TWO-P
          ;; caught it, but only after an outer HANDLER-BIND had seen it: under
          ;; rt's ERROR handler LOOP's duplicated-variable PROGRAM-ERROR never
          ;; arrived (LOOP.4.7/4.8, LOOP.5.ERROR.3/4).
          ;; The words come from %VAL->WORD (the register: exact on the 64-bit
          ;; ports, the only ones with a code map), not %GC-WORD-OF through the
          ;; window's scratch word +#x50A0.  That word is the hosted window's; on
          ;; bare x64 the main thread's window is one page and #x100050A0 is a
          ;; HEAP address, so the store overwrote whatever object lived there
          ;; with FN.
          (when (consp *jit-code-map*)
          (let* ((w (%val->word fn))
                 (code (if (= (logand w 15) 3)
                           (- w 3)
                           (and (functionp head)
                                (let ((c (%val->word head)))
                                  (and (= (logand c 15) 3) (- c 3)))))))
            (when (and code (consp *jit-code-map*))
              (let ((e (if (%mvm-on-main-thread-p)
                           (%jit-code-entry-at code)
                           (find-if (lambda (e) (and (<= (first e) code) (< code (second e))))
                                    *jit-code-map*))))
                (and e (= code (first e)) (fourth e))))))))))

;; translate-x64.lisp's; declared here for the reads below.
(defvar *x64-jit-shared-gc-tramp*)
(defvar *x64-last-gc-tramp-label*)

(defun %jit-arena-room-p (size)
  "True unless the JIT arena has no room for a SIZE-byte code page.  Code is
   bump-allocated UP from the arena's base and data pages (%JIT-DATA-PAGE, the
   linkage cells) are taken DOWN from its top, and the trap that bumps checks
   neither: past the lowest data page a code page overwrote live linkage cells,
   and past the top it was unmapped memory.  Either way the next store faulted
   and the load hung with no message -- cortez's kernel, ~100000 JIT pages in.
   With no room the page is not taken and the form interprets, as when mmap
   fails.  No arena (bump word 0): mmap(NULL) pages, no limit here."
  (let ((bump (%core-jit-arena-bump)))
    (or (= bump 0)
        (<= (+ bump size 16384 (%jit-arena-reserve))
            (or *jit-data-next* (%core-jit-arena-hi))))))

(defun %jit-arena-reserve ()
  "Arena bytes the JIT's own code pages leave free, for pages taken from the arena
   directly (%MMAP-EXEC-PAGE): above all the bare x64 thread layer's area (vessel
   kernel/net/bare-threads-x64.lisp %BT-X64-AREA-BYTES, 19 MB), taken at the first
   MAKE-THREAD -- after a saved core has restored its arena -- and the linkage cells'
   fallback pages, with a megabyte over.  A desk whose build JITted until the arena
   was full (loom and weft: 128 MB of code) had nowhere to put them, so its first
   thread was refused and the gateway never started.  0 without the thread layer,
   and 0 once the overflow region is up: the thread area goes there."
  (if (and (fboundp '%bt-x64-area-bytes) (not (%jit-ovf-up-p)))
      (+ (funcall '%bt-x64-area-bytes) #x100000)
      0))

;;; THE OVERFLOW REGION (bare x64, the sized heap).  The arena is 128 MB at a fixed address, and a
;;; desk's build fills it: what was not native by the save ran interpreted for ever -- scribe's
;;; OpenType shaping, 150 ms a string, and every page of Web waited on it (T420, 2026-12-13).  With
;;; the sized heap (MODUS_X64_DYN_HEAP: the heap at #x50000000 and up), the fixed layout's heap range
;;; below the stack is idle RAM, identity-mapped and executable: no heap, no collector metadata, no
;;; guard there (boot-x64 takes the geometry from the block at #x6F000).  So a restored core takes
;;; JIT pages from it once the arena is full -- the code translated at a function's first call.
;;;   ONLY AFTER A RESTORE: code here is not in a core, so a build must never put any here.
;;; %JIT-BEFORE-SAVE arms the region in the core it saves; the session that saves never has it.
;;;   ONLY WHAT THE FIRMWARE CALLED FREE: the stub's copy of the UEFI map (#x70000) is read, and only
;;; conventional and boot-services memory (types 7, 3, 4) inside *JIT-OVF-WINDOWS* is used -- not
;;; loader data (the arena's own pages, the core), not Sandy Bridge's reserved 0x20000000-0x201FFFFF,
;;; and not the fixed scratch addresses some libraries keep in that range (0x11xxxxxx, 0x1DD00000+).
;;;   A SEGMENT'S NEXT FREE BYTE is its own first word, raw memory: a page translated on a worker
;;; thread bumps it with a plain store, as #x0531 bumps the arena's, not a Lisp store into a global.
(defun %jit-ovf-capable-p ()
  "Whether this machine has the overflow region's RAM idle: only a bare x64 image built for the
   sized heap (build-cl-repl-common *X64-DYN-HEAP-CORE-SOURCE*) defines %X64-HEAP-LAYOUT, whose
   first value says whether the stub could place the heap above the core -- not when it fell back
   to the fixed layout, whose heap is there.  Asked at run time, not overridden: this file loads
   after the core sources, so a DEFUN there was replaced by this one (T420, 2026-12-13)."
  (and (fboundp '%x64-heap-layout) (values (funcall '%x64-heap-layout))))

(defun %jit-ovf-scan ()
  "The overflow region's segments from the saved UEFI map: (LO . HI) each, 1 MB or more."
  (let* ((at #x70000) (bytes (mem-ref at :u32)) (dsz (mem-ref (+ at 8) :u32)) (segs nil))
    (when (and (> dsz 0) (<= bytes 65536))
      (dotimes (i (floor bytes dsz))
        (let* ((d (+ at #x20 (* i dsz))) (ty (mem-ref d :u32)))
          (when (and (member ty '(3 4 7)) (= (mem-ref (+ d 12) :u32) 0) (= (mem-ref (+ d 28) :u32) 0))
            (let* ((lo (mem-ref (+ d 8) :u32)) (hi (+ lo (* 4096 (mem-ref (+ d 24) :u32)))))
              (dolist (w *jit-ovf-windows*)
                (let ((a (max lo (car w))) (b (min hi (cdr w))))
                  (when (>= (- b a) #x100000) (setq segs (cons (cons a b) segs))))))))))
    segs))

(defun %jit-ovf-up-p ()
  "Whether the overflow region is in use; the first call after a restore looks for it."
  (when (eq *jit-ovf-state* :armed)
    (setq *jit-ovf-state* :off)
    (when (%jit-ovf-capable-p)
      (let ((segs (%jit-ovf-scan)))
        (when segs
          (dolist (s segs) (setf (mem-ref (car s) :u64) (+ (car s) 16)))
          (setq *jit-ovf-segs* segs *jit-ovf-state* :up)
          ;; WHAT FAILED FOR WANT OF ROOM IS TRIED AGAIN.  The image that made this core filled its
          ;; arena: the last 716 modules of a desk were left interpreted, marked as failed, and
          ;; nothing they call going native meant nothing tried them -- the SHA-256 of lib/pea.lisp
          ;; among them, 18 s of a start.
          (setq *jit-eager-failed* nil)))))
  (eq *jit-ovf-state* :up))

(defun %jit-ovf-page (size)
  "SIZE bytes (16-aligned) of the overflow region, or 0: none, or full."
  (if (not (%jit-ovf-up-p))
      0
      (let ((n (max 16 (logand (+ size 15) -16))))
        (dolist (s *jit-ovf-segs* 0)
          (let ((p (mem-ref (car s) :u64)))
            (when (<= (+ p n) (cdr s))
              (setf (mem-ref (car s) :u64) (+ p n))
              (return p)))))))

(defun %jit-ovf-addr-p (w)
  "Whether address W is in the overflow region."
  (and (eq *jit-ovf-state* :up)
       (dolist (s *jit-ovf-segs* nil)
         (when (and (>= w (car s)) (< w (cdr s))) (return t)))))

(defun %jit-ovf-or (p size)
  "P, a page from the arena; or, when the arena had none (P not an address), SIZE bytes of the
   overflow region -- still 0 where there is none."
  (if (< p 4096) (%jit-ovf-page size) p))

(defun %jit-ovf-used ()
  "Bytes of the overflow region handed out."
  (let ((n 0))
    (when (eq *jit-ovf-state* :up)
      (dolist (s *jit-ovf-segs*) (setq n (+ n (- (mem-ref (car s) :u64) (car s) 16)))))
    n))

(declaim (overridable %jit-translate-page-1))
(defun %jit-translate-page-1 (bc ft-list rt-table)
  "Inner: translate BC → native x64, mmap an exec page, copy bytes, relocate
   calls + patch consts.  Returns a jit-entry list (base eoff cpatches
   gc-stamp psize fn-native-offsets) or NIL if RELOCATION failed.  MAY signal
   (translator gap) — the guard wrapper %jit-translate-page turns any signal
   into NIL.

   Element 6 (FN-NATIVE-OFFSETS) is the per-function (name . native-offset)
   alist %jit-install-native-fns needs to publish this module's top-level
   DEFUNs as real native functions; see the WS5 #222 block above."
  (setq *x64-jit-mode* t)
  (multiple-value-bind (nbuf fn-map) (translate-mvm-to-x64 bc ft-list)
    ;; ============================================================
    ;; GC-SAFETY GATE (R-CONST-BAKED) — a page that would bake const-pool
    ;; HEAP addresses is not built at all; the module INTERPRETS instead.
    ;; ============================================================
    ;; %jit-patch-consts writes each const-pool object's CURRENT tagged heap
    ;; address into a `movabs` immediate.  Those objects MOVE under the Cheney
    ;; collector, and the only re-bake (%jit-entry-for, keyed on %gc-count)
    ;; fires when a cached page is re-entered THROUGH THE SEAM.  Three ways
    ;; native code with baked consts is reached WITHOUT crossing that seam —
    ;; all three were live wrong-answer bugs on main, all measured:
    ;;
    ;;   1. A CLOSURE built by this page outlives it.  A runtime DEFMACRO's
    ;;      expander (set-macro-function), a lambda stored in a global or in a
    ;;      data structure, a lambda returned as the EVAL result: each is a
    ;;      #x52 closure whose slot-0 points into this exec page.  It is
    ;;      funcalled directly, never through the seam, so nothing re-bakes it.
    ;;        (eval '(defmacro m (a b) (list '+ a b)))  … one GC …
    ;;        (macroexpand-1 '(m 2 3))  =>  (#<?> 2 3)   [garbage head]
    ;;      That is the bug this gate was written for.
    ;;
    ;;   2. A #222-installed native DEFUN reaches dirty code by CALLING it.
    ;;      %jit-fn-native-offsets only checks a function's OWN byte range, but
    ;;      an in-module call is a direct in-page branch, so a const-CLEAN
    ;;      function installed natively can jump straight into a const-DIRTY
    ;;      sibling:
    ;;        (eval '(progn (defun h1 () (list 'aa "bb")) (defun h2 () (h1))))
    ;;        … one GC …   (h1) => (AA "bb")   (h2) => (#<?> #<?>)
    ;;      h1 kept its trampoline and is fine; h2 was published native and is
    ;;      not.  The per-function check cannot see this; a page-level gate can.
    ;;
    ;;   3. A collection fires DURING this page's own execution.  The entry
    ;;      re-bake happens at entry; a top-level form that allocates past the
    ;;      threshold has every remaining const go stale mid-flight:
    ;;        (eval '(progn <allocate until gc_count moves> (list 'ee "ff")))
    ;;        => (#<?> #<?>)
    ;;      No persistence and no closure involved — an ordinary form, silently
    ;;      wrong.  Nothing short of a page-level gate covers this one.
    ;;
    ;;   4. `#'RUNTIME-DEFUN` as a VALUE.  %jit-reloc-fn-addrs baked whatever
    ;;      word the name resolved to, and a runtime DEFUN that kept its
    ;;      interpreter trampoline is a tag-9 HEAP closure.  A const-free lambda
    ;;      that merely mentions `(function tf)` therefore held a heap address
    ;;      too, and after one collection faulted hard enough to escape its own
    ;;      handler-case.  Closed in %jit-reloc-fn-addrs itself (tag-3 required,
    ;;      matching %jit-reloc-calls) rather than here, because the right answer
    ;;      is to fail that reloc, not to inspect ranges.
    ;;
    ;; Rejecting the page is CORRECT-BY-CONSTRUCTION, in the same sense as the
    ;; #206 tag-3 callee guard: with no const patch sites the page contains NO
    ;; baked heap address at all.  The only other places an immediate is baked
    ;; are the two relocation classes (%jit-reloc-calls / %jit-reloc-fn-addrs),
    ;; and BOTH now require a tag-3 native word — build-time image code or a
    ;; `%mmap-exec-page` page, neither of which the collector ever moves.  So
    ;; `cpatches = NIL` implies GC-immune, with no post-GC hook needed anywhere.
    ;;
    ;; The interpreted module is immune for the reason the DEFUN trampolines
    ;; already were: mvm-interpret's op-LI-CONST does
    ;; `(%e2-const-ref idx)` at EXECUTION time, so it reads whatever
    ;; the collector has updated the pool to hold.  Measured directly — inside
    ;; ONE lambda body after a collection, an explicit `(gethash idx
    ;; *e2-const-pool*)` returned the live object while the quoted literal
    ;; beside it returned the stale one.
    ;;
    ;; SCOPE — why the gate is "outside the THUNK", not "any const at all".
    ;; The blanket rule (reject on ANY cpatch) is sound but unaffordable: the
    ;; top-level thunk of `(defun f …)` carries the NAME 'F as a const, so
    ;; EVERY runtime defun form would be rejected and #222 would never install
    ;; anything native again — a runtime DEFUN's body would go back to being
    ;; interpreted.  Measured, not assumed: with the blanket rule the class
    ;; probes' own `(dotimes (j 100000) (make-list 40))` allocation loop went
    ;; from seconds to not finishing in two minutes.
    ;;
    ;; The thunk is the ONE function in the module that is entered only through
    ;; the seam, exactly once, with %jit-entry-for's re-bake in front of it.
    ;; Every OTHER function in the page — top-level defuns, lambda/closure
    ;; bodies, flet/labels bodies — either persists past the module (installed,
    ;; captured in a closure, stored) or is the in-page callee of something that
    ;; does.  So: a const patch site inside ANY non-thunk function rejects the
    ;; page; const sites confined to the thunk are allowed to bake.
    ;;
    ;; RESIDUAL — NOW CLOSED for the thunk (#278, hazard-3 fix): the thunk's
    ;; own consts no longer bake at all.  With *x64-jit-constvec-p* on, the
    ;; translator emits the THUNK's :li-const as a load through the GC-updated
    ;; constant vector (WS5 #223's indirection, scoped to the one function that
    ;; is entered only through the seam), recording a NEGATIVE-offset sizing
    ;; entry instead of a byte patch site.  A mid-flight collection therefore
    ;; can no longer stale a running top-level form's remaining literals — the
    ;; proven ql:quickload killer (the "~&>>> " loader-loop SIGSEGV).  NON-thunk
    ;; consts still emit baked movabs sites and this gate still rejects any
    ;; page carrying one, so the accepted-page set is unchanged.  Deleting the
    ;; gate entirely (vector loads everywhere) is the full #226 follow-up.
    ;; *jit-r-const-baked* counts how often the gate fires.
    (let ((%cpatches nil))
      ;; Only POSITIVE offsets are baked movabs patch sites; negative entries
      ;; are constant-vector sizing records (GC-safe anywhere) — skip them.
      (dolist (%p *x64-li-const-patches*)
        (when (>= (car %p) 0) (setq %cpatches (cons %p %cpatches))))
      (when %cpatches
        (let* ((%tlbl (gethash "%MVM-EVAL-THUNK" fn-map))
               (%tstart (if %tlbl (label-position %tlbl) nil)))
          (if (not (integerp %tstart))
              ;; No identifiable thunk range → cannot prove any const site is
              ;; seam-guarded.  Reject.
              (progn
                (setq *jit-r-const-baked*
                      (if *jit-r-const-baked* (+ 1 *jit-r-const-baked*) 1))
                (return-from %jit-translate-page-1 nil))
              ;; THUNK END = the smallest OTHER function start strictly greater
              ;; than %TSTART, else the whole buffer.  Scanned (not "next in
              ;; ft-list") so the answer does not depend on ft-list ordering.
              ;; When the thunk is emitted LAST the range runs to the end of the
              ;; buffer, which over-covers the translator's trailing GC/handler
              ;; helpers — those are hand-emitted asm and carry no :li-const, so
              ;; nothing dirty can hide there.
              (let ((%tend (code-buffer-position nbuf)))
                (dolist (%e ft-list)
                  (let* ((%l (gethash (car %e) fn-map))
                         (%p (if %l (label-position %l) nil)))
                    (when (and (integerp %p) (> %p %tstart) (< %p %tend))
                      (setq %tend %p))))
                (dolist (%cp %cpatches)
                  (when (or (< (car %cp) %tstart) (>= (car %cp) %tend))
                    (setq *jit-r-const-baked*
                          (if *jit-r-const-baked* (+ 1 *jit-r-const-baked*) 1))
                    (return-from %jit-translate-page-1 nil))))))))
    ;; WS5 #223 (thunk-scoped): mirror every newly registered const-pool entry
    ;; into the GC-rooted constant vector the thunk's emitted loads read from.
    ;; Must happen before the page runs; a no-op when the indirection is off.
    (%jit-sync-constvec (%jit-constvec-need *x64-li-const-patches*))
    ;; WS5 #223 SAFETY GUARD.  Verify the vector actually covers this module's
    ;; indices before any of its code can run.  If it does not, abandon the page
    ;; and let the form interpret — the emitted slot load has no bounds check and
    ;; an uncovered index is an unmapped read, i.e. an undiagnosable SIGSEGV.
    (unless (%jit-constvec-covers-p *x64-li-const-patches* "build")
      (return-from %jit-translate-page-1 nil))
    (when *jit-native-dump-hook*
      (funcall *jit-native-dump-hook* (code-buffer-bytes nbuf) (code-buffer-position nbuf)))
    (let* ((nlen (code-buffer-position nbuf))
           (nbytes (code-buffer-bytes nbuf))
           (relocs *x64-call-relocs*)
           (fa-relocs *x64-fn-addr-relocs*)
           (cpatches *x64-li-const-patches*)
           (elabel (gethash "%MVM-EVAL-THUNK" fn-map))
           (eoff (if elabel (label-position elabel) 0))
           ;; JIT-FIX (Fix 2): the exec page must be big enough for the ACTUAL
           ;; native code length.  A fixed 4096-byte page overran on every
           ;; flet/labels/CLOS-dispatch module (their native code is 1k-15k+
           ;; bytes) — the copy loop below wrote past the mapped region → a
           ;; SIGSEGV the mvm-eval seam caught as a (nil-condition) fallback, so
           ;; those whole shape classes ran interpret-only (native%≈0).  Round
           ;; nlen UP to a 4096-byte multiple (+1 page of slack for the copy's
           ;; tail / alignment) so the full native module fits.
           ;; WITH AN ARENA (bump word set), EXACT SIZE, 16-aligned, as aarch64:
           ;; #x0531 bump-allocates 16-aligned blocks there, so a module needs
           ;; no page of its own.  Page + slack page per module was ~7 KB each --
           ;; 108 MB of the T420 desk's 128 MB arena for 15k functions, and the
           ;; desk's own code (loaded last) found it full and interpreted (2.5 s
           ;; frames).  mmap(NULL) pages (no arena) keep the page rounding.
           (psize (if (= (%core-jit-arena-bump) 0)
                      (ash (+ 1 (ash nlen -12)) 12)
                      (max 16 (logand (+ nlen 15) -16))))
           (page (%jit-ovf-or (if (%jit-arena-room-p psize) (%mmap-exec-page psize) 0) psize))
           (base (sap-address (make-sap page))))
      ;; SAFE-FLIP GUARD (x64 parity with the aarch64 sibling): mmap failure
      ;; returns -errno, a small/negative integer.  Writing to it would fault;
      ;; return NIL so the seam interprets this form.
      (when (< base 4096)
        (setq *jit-r-mmap-fail*
              (if *jit-r-mmap-fail* (+ 1 *jit-r-mmap-fail*) 1))
        (return-from %jit-translate-page-1 nil))
      ;; Copy native bytes into the exec page.
      (let ((k 0))
        (loop while (< k nlen)
              do (progn
                   (setf (mem-ref (+ base k) :u8) (aref nbytes k))
                   (setq k (+ k 1)))))
      (if (and (%jit-reloc-calls base relocs rt-table)
               (%jit-reloc-fn-addrs base fa-relocs rt-table))
          (progn
            (%jit-patch-consts base cpatches)
            (%jit-note-code base ft-list fn-map nlen)
            ;; The first page's collector becomes every later page's (see
            ;; *x64-jit-shared-gc-tramp*).
            (when (and (null *x64-jit-shared-gc-tramp*) *x64-last-gc-tramp-label*
                       (integerp (label-position *x64-last-gc-tramp-label*)))
              (setq *x64-jit-shared-gc-tramp*
                    (+ base (label-position *x64-last-gc-tramp-label*))))
            ;; 5th = PSIZE (read only on the aarch64 reclaim path; harmless
            ;; here).  6th = the per-function native-offset alist for WS5 #222
            ;; native DEFUN installation.  7th = THIS module's const pool —
            ;; %jit-patch-consts reads the GLOBAL *e2-const-pool*, which is
            ;; only correct at this module's own seam; the cross-page sweep
            ;; (%jit-refresh-all-pages) must patch from the page's OWN pool.
            (list base eoff cpatches (%gc-epoch) psize
                  (%jit-fn-native-offsets ft-list fn-map nlen cpatches)
                  *e2-const-pool*))
          nil))))

(defun %jit-resolve-adrp-fixups (base)
  "Fill in the ADRP of every PC-relative layout address in the page just
   copied to BASE (translate-aarch64.lisp *AARCH64-JIT-ADRP-FIXUPS*): the page
   delta from the ADRP's own address to its target.  The ADD after it already
   holds the target's low 12 bits.  NIL when a target is out of ADRP's reach
   (+/-4 GB): the page must not run.  An arena placed far from the layout (the
   address hint not honoured) wrapped the delta, and the page read and wrote 4 GB
   off -- the boot-time memory faults; the image build checks this, the JIT did not."
  (let ((ok t))
  (dolist (f *aarch64-jit-adrp-fixups* ok)
    (let* ((at (+ base (* 4 (car f))))
           (pages (- (ash (cdr f) -12) (ash at -12)))
           (word (logior (mem-ref at :u8) (ash (mem-ref (+ at 1) :u8) 8)
                         (ash (mem-ref (+ at 2) :u8) 16) (ash (mem-ref (+ at 3) :u8) 24)))
           (new (logior (logand word #x9F00001F)
                        (ash (logand pages 3) 29)
                        (ash (logand (ash pages -2) #x7FFFF) 5))))
      (setf (mem-ref at :u8) (logand new 255))
      (setf (mem-ref (+ at 1) :u8) (logand (ash new -8) 255))
      (setf (mem-ref (+ at 2) :u8) (logand (ash new -16) 255))
      (setf (mem-ref (+ at 3) :u8) (logand (ash new -24) 255))
      (unless (and (>= pages (- (ash 1 20))) (< pages (ash 1 20))) (setq ok nil))))))

(defun %jit-reclaim-page (b0 b1)
  "A REJECTED PAGE GOES BACK.  The arena is a bump allocator, so a page built
   and then refused (a relocation it could not resolve) was simply lost -- and
   %JIT-EAGER-ALL retries every failed module whenever anything new is native,
   so 27 modules that never build cost ~780 KB per JIT-EAGER, for ever.  B0/B1:
   the arena's bump before and after this page was taken.  Rewound only while
   the page is still the last thing taken (a thunk page taken during
   relocation moves the bump, and then the page stays)."
  (when (and (> b0 0) (> b1 b0) (= (%core-jit-arena-bump) b1))
    (setf (mem-ref (%core-jit-bump-slot) :u64) (ash b0 -1))
    t))

(defvar *jit-reclaim-on* nil
  "Reclaim JIT pages (STEP-A).  Off unless set; its readers also guard with BOUNDP.")
(defvar *jit-fallback-names* nil
  "The DEFUNs whose forms last fell back to interpretation (a diagnostic).")
(defvar *jit-last-condition* nil
  "The condition the last JIT fallback caught (a diagnostic).")

(defun %jit-translate-page-1-aarch64 (bc mvm-entry ft-list rt-table)
  "WS4-S5 (aarch64) sibling of %jit-translate-page-1.  translate-mvm-to-aarch64
   wants an eql-keyed func-idx→MVM-offset HASH (not x64's (name offset length)
   list), so build it from FT-LIST.  Translate BC under *aarch64-jit-mode*, mmap
   an exec page, copy the native words, relocate out-of-module CALLs (untagged
   callee addr = word-3) + #'NAME fn-addrs (tagged word) + patch li-const quads
   (pool object tagged word), flush the I-cache, and return a jit-entry
   (base eoff cpatches gc-stamp psize).
   Returns NIL if any reloc failed to resolve (→ interpret fallback).  MAY signal
   a translator gap — the %jit-translate-page guard turns it into NIL.

   WS5 #203 CORRECTION (this was THE aarch64 library-macro bug).  The old
   docstring here claimed \"cpatches is NIL: GC is off on aarch64-linux so the
   const-pool never moves and %jit-entry-for's post-GC re-bake never fires\".
   GC is NOT off on aarch64-linux — it collects exactly like x64, just sooner.
   So every JIT'd aarch64 page baked const-pool HEAP addresses that went
   permanently stale at the first collection, with (a) no GC-safety gate and
   (b) cpatches = NIL, which made %jit-entry-for's re-bake a no-op.  A runtime
   DEFMACRO's expander is a closure living in such a page, so after one GC:
       (eval '(defmacro m (a b) (list '+ a b)))  … one GC …
       (macroexpand-1 '(m 2 3))  =>  (#<?> 2 3)
   — the whole \"library FUNCTIONS work but library MACROS fail\" class
   (alexandria/bordeaux-threads/iterate/cl-utilities on the aarch64 ladder).
   x64 closed this with the GC-SAFETY GATE in %jit-translate-page-1; that gate
   is now ported here verbatim in intent, and cpatches is carried so the
   thunk's own consts are re-baked on a post-GC cache hit."
  (setq *aarch64-jit-mode* t)
  ;; WS5 aarch64 JIT: function entries must be 16-BYTE aligned inside the exec
  ;; page.  A closure's fn-addr slot is tagged with +tag-function+ (3) and
  ;; +op-call-ind+ validates `addr & 15 == 3` before SUB-3/BLR, so the raw
  ;; entry address needs low nibble 0.  The exec page from %mmap-exec-page is
  ;; page (4096) aligned, so the constraint reduces to native-offset mod 16 = 0
  ;; — which is what translate-mvm-to-aarch64's fn-entry NOP pad computes when
  ;; *aarch64-fn-align-offset* is 0.  In-image that global has no value (defvar
  ;; init-thunks don't run — CLAUDE.md item 7) and the pad loop degenerated to
  ;; zero padding, so entries landed on arbitrary 4-byte boundaries.  Set it
  ;; explicitly here (JIT-only; the host image builds set their own value
  ;; host-side and never call this function).
  (setq *aarch64-fn-align-offset* 0)
  (setq *a64-jit-page-reject* nil)
  (let ((ftbl (make-hash-table :test (quote eql))))
    (let ((i 0)) (dolist (e ft-list) (setf (gethash i ftbl) (cadr e)) (setq i (+ i 1))))
    (multiple-value-bind (nbuf fn-map) (translate-mvm-to-aarch64 bc ftbl)
      ;; #307 page rejection (flag, not a condition — see *a64-jit-page-reject*).
      (when *a64-jit-page-reject*
        (setq *jit-fallback-count*
              (if *jit-fallback-count* (+ 1 *jit-fallback-count*) 1))
        (return-from %jit-translate-page-1-aarch64 nil))
      ;; ============================================================
      ;; GC-SAFETY GATE (R-CONST-BAKED) — aarch64 port of the x64 gate in
      ;; %jit-translate-page-1.  See that function's long comment for the four
      ;; hazard shapes; the reasoning is arch-independent, only the encoding
      ;; (MOVZ/MOVK quad vs movabs imm64) and the offset units differ.
      ;;
      ;; A const patch site inside ANY function OTHER than the top-level thunk
      ;; means a heap address is baked into code that OUTLIVES the seam (a
      ;; lambda body / closure — e.g. a runtime DEFMACRO expander — or an
      ;; in-page callee of one).  Nothing re-bakes those, so reject the page
      ;; and let the module INTERPRET: op-LI-CONST reads *e2-const-pool* at
      ;; execution time, which the collector keeps live.  Const sites confined
      ;; to the thunk are allowed — the thunk is entered only through the seam,
      ;; behind %jit-entry-for's post-GC re-bake.
      ;;
      ;; Offsets are BYTE offsets on both sides: *aarch64-li-const-patches*
      ;; records (movz-byte-pos . pool-idx) and FN-MAP maps an MVM function
      ;; offset to a native BYTE offset (same units %jit-write-movz-quad and
      ;; the lrel patch loop below already use).
      ;; #282 LAYER 2: reject any page carrying a BAKED const site.
      ;;
      ;; A baked li-const is a heap address written into the instruction
      ;; stream.  %jit-entry-for re-bakes such sites after a collection, but
      ;; only when the seam RE-ENTERS the thunk — so a collection that fires
      ;; while the thunk is STILL RUNNING (any long loop; the htgrow2 repro's
      ;; 8000-iteration puthash loop crosses its first GC at ~i=5500) leaves
      ;; the remainder of that very run loading stale from-space addresses,
      ;; which become arbitrary garbage at the next semispace flip.  That was
      ;; the gdbstub-captured APPLY-of-fixnum crash (PC=0x2).
      ;;
      ;; With the constvec on (*aarch64-jit-constvec-p*), li-const emits an
      ;; indirect load through *aarch64-jit-constvec-root* and records a
      ;; NEGATIVE offset instead — no baked address, nothing to go stale, and
      ;; the collector forwards the vector through that root.  Those entries
      ;; are sizing records, so they never trip this gate.  A baked entry can
      ;; still appear (constvec off, or idx > 4095 exceeding the LDR's scaled
      ;; offset), and it is rejected wherever it sits — including inside the
      ;; thunk, which is where x64's gate differs: x64 can admit thunk-confined
      ;; baked sites because its full-scope constvec covers the mid-run window
      ;; regardless.  Rejected forms interpret; op-LI-CONST reads
      ;; *e2-const-pool* at execution time, which the collector keeps live.
      (dolist (%cp *aarch64-li-const-patches*)
        (when (>= (car %cp) 0)
          (setq *jit-r-const-baked*
                (if *jit-r-const-baked* (+ 1 *jit-r-const-baked*) 1))
          (return-from %jit-translate-page-1-aarch64 nil)))
      ;; Mirror every newly registered pool entry into the GC-rooted vector the
      ;; emitted loads read from, and size it to cover this module's indices.
      ;; Must happen before the page can run; a no-op when the indirection is
      ;; off (no negative entries → need 0).
      (%jit-sync-constvec (%jit-constvec-need *aarch64-li-const-patches*))
      ;; SAFETY GUARD: the emitted slot load has NO bounds check, so an index
      ;; the installed vector does not cover is an unmapped read — an
      ;; undiagnosable SIGSEGV.  Verify coverage before any of this code runs;
      ;; on failure abandon the page and let the form interpret.
      (unless (%jit-constvec-covers-p *aarch64-li-const-patches* "build-aa64")
        (return-from %jit-translate-page-1-aarch64 nil))
      (let* ((nwords (a64-buffer-position nbuf))
             (code (a64-buffer-code nbuf))
             (nlen (* nwords 4))
             (crel *aarch64-call-relocs*)
             (frel *aarch64-fn-addr-relocs*)
             (lrel *aarch64-fn-addr-local-relocs*)
             (cpat *aarch64-li-const-patches*)
             (eoff (gethash mvm-entry fn-map))
             ;; EXACT SIZE, 16-aligned: the arena is a bump allocator that
             ;; hands out 16-aligned blocks (#x0531), so a module needs no
             ;; page of its own.  Rounding each to a page plus a page of slack
             ;; was ~2 KB a module -- 5 MB of a 25 MB Zero core's arena.  Pages
             ;; only if JIT pages are ever freed (%JIT-FREE-PAGE munmaps, which
             ;; would take the neighbours with them); *JIT-RECLAIM-ON* is unbound.
             (psize (if (and (boundp (quote *jit-reclaim-on*)) (symbol-value (quote *jit-reclaim-on*)))
                        (ash (+ 1 (ash nlen -12)) 12)
                        (logand (+ nlen 15) -16)))
             (b0 (%core-jit-arena-bump))
             (base (%mmap-exec-page psize))
             (b1 (%core-jit-arena-bump))
             ;; WHY: 0 = no failure yet, 1 = out-of-module CALL, 2 = #'NAME
             ;; value load, 3 = in-module fn-addr.  FIRST cause wins, so the
             ;; page-level counters partition the rejected pages exactly.
             (k 0) (ok t) (why 0))
        ;; SAFE-FLIP GUARD: MAP_FAILED (mmap returns -errno = a NEGATIVE/tiny Lisp
        ;; integer, vs a huge-positive address) → DON'T write/call a bad page;
        ;; return NIL so the seam falls back to mvm-interpret for this form.
        (when (< base 4096)
          (setq *jit-r-mmap-fail*
                (if *jit-r-mmap-fail* (+ 1 *jit-r-mmap-fail*) 1))
          (return-from %jit-translate-page-1-aarch64 nil))
        (loop
          (when (>= k nwords) (return nil))
          (let ((w (aref code k)) (o (* k 4)))
            (setf (mem-ref (+ base o) :u8) (logand w 255))
            (setf (mem-ref (+ base (+ o 1)) :u8) (logand (ash w -8) 255))
            (setf (mem-ref (+ base (+ o 2)) :u8) (logand (ash w -16) 255))
            (setf (mem-ref (+ base (+ o 3)) :u8) (logand (ash w -24) 255)))
          (setq k (+ k 1)))
        ;; PC-RELATIVE LAYOUT ADDRESSES (the deferred :ADRP-ABS fixups).
        (unless (%jit-resolve-adrp-fixups base)
          (when (eql why 0) (setq why 4))         ; a layout address out of ADRP reach
          (setq ok nil))
        ;; Out-of-module CALL relocations (untagged callee addr = word-3).
        ;; WS5 #206: the callee must carry the FN tag — see %jit-reloc-calls for
        ;; the full account.  A RUNTIME-defined function (a defun evaluated by an
        ;; earlier top-level form) is a HEAP CLOSURE, tag 9, and the heap has no
        ;; PROT_EXEC; branching to it faults mid-execution and the fallback then
        ;; re-runs the form, duplicating its side effects.  The tag test is
        ;; arch-independent (cons=1/fn=3/char=5/obj=9 are disjoint everywhere),
        ;; so aarch64 needs exactly the same guard as x64 — this is the same
        ;; defect, not a port of an x64-specific workaround.
        (dolist (r crel)
          (let* ((name (%mvm-runtime-key (gethash (cdr r) rt-table)))
                 (fn (and name (%mvm-resolve-runtime-fn name)))
                 (word (if fn (%val->word fn) 0))
                 (addr (if (eql (logand word 15) 3) (- word 3) 0)))
            ;; ANY ARITY: the #'NAME thunk takes the arguments as they are (the
            ;; callee's index rides in a window slot, and the call site has set
            ;; nargs), so a callee that is not native yet is no reason to refuse
            ;; the page.  Through the linkage cell, which %JIT-INSTALL-NATIVE-FNS
            ;; repoints at the callee's native code the moment it has some -- so
            ;; MUTUAL RECURSION across modules compiles too (scribe's
            ;; GLYPH-OUTLINE and %COMPOSITE-GLYPH each waited for the other, and
            ;; every glyph, so every line of text glass draws, ran interpreted).
            ;; FIRST, because it is ONE thunk per NAME, shared by every caller:
            ;; the per-site bridge below spends a table index per call site.
            ;; Also for a callee that does not exist YET (unresolved), as x64's
            ;; bridge already does: the thunk resolves NAME when called (an
            ;; UNDEFINED-FUNCTION, with CONTINUE and USE-VALUE, if it still does
            ;; not exist).  Was: the page was refused and the module interpreted
            ;; for good -- every function calling one defined later in its file
            ;; (stage's %MAKE-CONSTRAINT -> %WARM-START, its kiln backend's
            ;; BACKEND-DRAW-MESH -> %CLEAR-VIEWPORT: 24 of stage's modules).
            (when (and (= addr 0) name (%jit-bridge-on-p))
              (let ((th (%jit-make-fnaddr-thunk-aarch64 name)))
                (when th
                  (setq addr th)
                  (setq *jit-bridged-sites*
                        (if *jit-bridged-sites* (+ 1 *jit-bridged-sites*) 1)))))
            ;; #306 BRIDGE (aarch64 arm): non-native callee -> per-site thunk.
            (when (and (= addr 0) fn (%jit-bridge-on-p))
              (let* ((na (assoc (car r) *aarch64-call-reloc-nargs*))
                     (th (and na (%jit-make-bridge-thunk-aarch64 name (cdr na)))))
                (when th
                  (setq addr th)
                  (setq *jit-bridged-sites*
                        (if *jit-bridged-sites* (+ 1 *jit-bridged-sites*) 1)))))
            (if (> addr 0)
                ;; LINKAGE CELL: point the caller's ADRP/LDR pair at NAME's
                ;; stable cell (the LDR dereferences it at call time) and make
                ;; the cell hold the current native address.  A later
                ;; redefinition repoints the cell, so this caller follows.
                ;; %JIT-PATCH-CALL-SITE owns the shape and reads the same
                ;; *jit-linkage-cells* the emit did, so the two cannot disagree;
                ;; NIL back means "cannot encode" (no cell arena, or an ADRP
                ;; page delta out of range) and rejects the page rather than
                ;; leaving a wild branch behind.
                (unless (%jit-patch-call-site base (car r) name addr)
                  (setq *jit-r-crel-encode-fail*
                        (if *jit-r-crel-encode-fail* (+ 1 *jit-r-crel-encode-fail*) 1))
                  (when (eql why 0) (setq why 1))
                  (setq ok nil))
                (progn
                  ;; CENSUS (x64 parity): "resolved but it is a HEAP closure —
                  ;; a runtime DEFUN" is a completely different blocker from
                  ;; "no such runtime function", and only the first is fixable
                  ;; by publishing runtime DEFUNs natively (WS5 #222).
                  (if fn
                      (setq *jit-r-reloc-call-nonnative*
                            (if *jit-r-reloc-call-nonnative*
                                (+ 1 *jit-r-reloc-call-nonnative*) 1))
                      (setq *jit-r-reloc-call-unresolved*
                            (if *jit-r-reloc-call-unresolved*
                                (+ 1 *jit-r-reloc-call-unresolved*) 1)))
                  ;; Name recording is OPT-IN (*jit-census-on*): %jit-census-note
                  ;; concatenates a fresh string and linearly rescans a
                  ;; 96-entry alist at EVERY failed site, which measurably slows
                  ;; a library load.  The tallies above are always on.
                  ;; boundp-guarded because a defvar initform may not have run
                  ;; (Limitation 7), and an UNBOUND-VARIABLE signalled here is
                  ;; swallowed by %jit-translate-page's handler-case, which would
                  ;; re-badge every reject as R-TRANSLATE-ERR and destroy the
                  ;; very attribution this census exists to provide.
                  (when (and name (boundp (quote *jit-census-on*)) *jit-census-on*
                             (boundp (quote *jit-blocked-callees*)))
                    (setq *jit-blocked-callees*
                          (%jit-census-note
                            (if fn (concatenate (quote string) name " [heap-closure]")
                                (concatenate (quote string) name " [unresolved]"))
                            *jit-blocked-callees*)))
                  (when (eql why 0) (setq why 1))
                  (setq ok nil)))))
        ;; Out-of-module #'NAME fn-addr relocations (a #'NAME used as a VALUE:
        ;; funcall / apply / mapcar #'name).
        ;;
        ;; LATE-BIND FIX (MODUS_RPI_JIT=1 vs CLOS).  The old code BAKED the
        ;; resolved tagged fn word into the MOVZ quad here — it resolved #'NAME
        ;; ONCE, at page-build.  A name that CLOS defines or redefines AFTER the
        ;; page is built (every generic function; any forward reference) is then
        ;; frozen as a STALE object.  That is precisely what made the aarch64 JIT
        ;; die in ql:quickload: QL-DIST::ENABLED-DISTS does (funcall #'enabledp d),
        ;; the page had baked the pre-CLOS `enabledp' stub, and dispatch went to
        ;; the stub instead of the installed GF — the measured reason the board
        ;; shipped MODUS_RPI_JIT=0.  The INTERPRETER's op-fn-addr (interp.lisp)
        ;; re-resolves the name via %mvm-resolve-runtime-fn on EVERY execution, so
        ;; it is always late-bound and correct (why JIT-off completes ql).  Match
        ;; it: never bake — FAIL the page so this one form interprets (a page /
        ;; setup failure BEFORE any native code runs, so no double-execution).
        ;; Only forms that take a #'NAME as a value fall back; regular calls (crel,
        ;; #306 bridge) and in-module #'local closures (lrel, below) still JIT.
        ;; Keeping these forms NATIVE via a nargs-generic late-binding thunk
        ;; (%jit-make-bridge-thunk-aarch64 is nargs-specific today) is the follow-on.
        (dolist (r frel)
          (let* ((name (%mvm-runtime-key (gethash (cdr r) rt-table)))
                 ;; AN IMAGE FUNCTION IS ITSELF.  #'EQUAL in JIT'd code used to be
                 ;; the thunk below -- a DIFFERENT object from (symbol-function
                 ;; 'equal) -- so anything that recognises a function by identity
                 ;; failed: MAKE-HASH-TABLE took :TEST #'EQUAL for an unknown test
                 ;; and made an EQL table, every list key missed, and reed's Vorbis
                 ;; window cache (one per packet, never found) grew until decoding
                 ;; stopped.  The image's own code is part of the binary, never
                 ;; moved and not what the late binding below protects (CLOS
                 ;; generic functions, forward references), so a native word below
                 ;; the JIT arena is written as it is.
                 (img (let* ((fn (and name (%mvm-resolve-runtime-fn name)))
                             (w (if fn (%val->word fn) 0))
                             (alo (%core-jit-arena-lo)))
                        (if (and (eql (logand w 15) 3) (> alo 0) (< w alo) (not (%jit-ovf-addr-p w))) w nil)))
                 ;; NARGS-GENERIC LATE-BINDING THUNK (see %jit-make-fnaddr-thunk-
                 ;; aarch64): the #'NAME value becomes a stable tag-3 word in the
                 ;; exec thunk page that re-resolves NAME on every call — never a
                 ;; baked object, so no staleness, and the form stays NATIVE.
                 ;; Was: fail the page unconditionally (118/121 of reel's fn-addr
                 ;; rejects were `#'MAKE-ARRAY` from the keyword expansion).
                 (th (and (null img) name (%jit-bridge-on-p)
                          (%jit-make-fnaddr-thunk-aarch64 name))))
            (when img (setq th (- img 3)))
            (if th
                (%jit-write-pcrel-quad base (car r) (logior th 3))
                (progn
                  (setq *jit-r-reloc-fnaddr-fail*
                        (if *jit-r-reloc-fnaddr-fail*
                            (+ 1 *jit-r-reloc-fnaddr-fail*) 1))
                  (when (and name (boundp (quote *jit-census-on*)) *jit-census-on*
                             (boundp (quote *jit-blocked-fnaddrs*)))
                    (setq *jit-blocked-fnaddrs*
                          (%jit-census-note name *jit-blocked-fnaddrs*)))
                  (when (eql why 0) (setq why 2))
                  (setq ok nil)))))
        ;; WS5: IN-MODULE fn-addr relocations.  These are the sites that build a
        ;; CLOSURE (make-closure stores the lambda's fn-addr in slot 0) and any
        ;; #'LOCAL-FN value-load.  The whole-image path defers them to
        ;; apply-aarch64-fn-addr-patches, which the JIT never runs, so before
        ;; this loop every JIT-built closure carried fn-addr 0 and funcall of it
        ;; took +op-call-ind+'s bad-callable trap → PROGRAM-ERROR with the body
        ;; never entered.  Patch value = (base + fn-native-offset) | +tag-function+.
        ;; If the entry is not 16-aligned the tag nibble would not read back as
        ;; 3 and call-ind would reject it, so fail the reloc instead of shipping
        ;; a closure that traps — the seam then interprets this form (correct,
        ;; just not native).
        (dolist (r lrel)
          (let* ((noff (gethash (cdr r) fn-map))
                 (addr (if noff (+ base noff) 0)))
            (if (and noff (eql (logand addr 15) 0))
                (%jit-write-pcrel-quad base (car r) (logior addr 3))
                (progn
                  (setq *jit-r-lrel-fail*
                        (if *jit-r-lrel-fail* (+ 1 *jit-r-lrel-fail*) 1))
                  (when (eql why 0) (setq why 3))
                  (setq ok nil)))))
        ;; Quoted-literal / string li-const patches (pool object tagged word).
        ;; Post-gate these are THUNK-ONLY sites, so %jit-entry-for's post-GC
        ;; re-bake (which runs before the seam re-enters the thunk) covers them.
        (%jit-patch-consts-aarch64 base cpat)
        (%jit-icache-flush base nlen)
        ;; PAGE-LEVEL ATTRIBUTION.  One bump per REJECTED page, by first cause,
        ;; so these partition the R-PAGE-NIL total (the site counters above can
        ;; multiply-count a single page).
        (unless (and ok eoff)
          (cond ((eql why 1) (setq *jit-r-aa-crel-pages*
                                   (if *jit-r-aa-crel-pages*
                                       (+ 1 *jit-r-aa-crel-pages*) 1)))
                ((eql why 2) (setq *jit-r-aa-frel-pages*
                                   (if *jit-r-aa-frel-pages*
                                       (+ 1 *jit-r-aa-frel-pages*) 1)))
                ((eql why 3) (setq *jit-r-aa-lrel-pages*
                                   (if *jit-r-aa-lrel-pages*
                                       (+ 1 *jit-r-aa-lrel-pages*) 1)))
                (t (setq *jit-r-eoff-nil*
                         (if *jit-r-eoff-nil* (+ 1 *jit-r-eoff-nil*) 1)))))
        (if (and ok eoff)
            ;; 3rd element = CPATCHES, so %jit-entry-for can re-bake after a
            ;; collection moved the pool objects (was NIL, which silently
            ;; disabled the re-bake — see the docstring).
            ;; 5th element = PSIZE, so a transient form's page can be munmap'd
            ;; (%jit-free-page base psize) after its native call — see
            ;; %mvm-eval-jit-run's reclamation.
            ;; 6th = the per-function native-offset alist for WS5 #222 native
            ;; DEFUN installation.  This was hardwired NIL, which silently
            ;; disabled #222 on this back-end: every runtime DEFUN kept its
            ;; tag-9 heap trampoline, so every later form CALLING one failed the
            ;; #206 native-callee relocation and the whole calling module
            ;; interpreted — call-relocation contagion across a library's entire
            ;; call graph.  See %jit-fn-native-offsets-aarch64 for why a
            ;; separate function is needed (the two back-ends' fn-maps are keyed
            ;; differently) and for the measurement.
            ;; 7th = this module's const pool for the cross-page sweep (see the
            ;; x64 creator's comment).
            (progn
              (%jit-note-code-aarch64 base ft-list fn-map nlen)
              (list base eoff cpat (%gc-epoch) psize
                    (%jit-fn-native-offsets-aarch64 ft-list fn-map nlen cpat)
                    *e2-const-pool*))
            (progn (%jit-reclaim-page b0 b1) nil))))))

(defvar *jit-translate-err-count* 0
  "DIAGNOSTIC: count of translate-time errors caught by %jit-translate-page's
   guard (distinct from MV/reloc/page-unavailable fallbacks).")
(defvar *jit-last-translate-err* nil
  "DIAGNOSTIC: the last condition caught by %jit-translate-page's guard.")

;;; #306 RETRY QUEUE — dissolve the R-CALL-NONNAT contagion.
;;;
;;; A DEFUN module whose exec page fails to build at DEFINITION time (almost
;;; always because a CALLEE was not native YET — %jit-reloc-calls rejects a
;;; heap-closure callee) installs its functions as interpreter trampolines
;;; and, until now, they stayed interpreted FOREVER: every later caller of
;;; those functions then failed ITS reloc too.  Load ORDER, not capability,
;;; decided what ran native (~50% fallback on bare-metal aarch64, where the
;;; interpreter is ~1000x slower than native code — see
;;; reference_interp_speed_fully_attributed).
;;;
;;; The cure is retry-at-the-minting-point: the ONLY place a native
;;; symbol-function entry is made is %jit-install-native-fns after a
;;; successful page build, so remember each failed DEF* module (its bc,
;;; entry, ft-list, rt-table, names) and re-attempt the translation whenever
;;; a NEW native function appears (that is exactly when a queued module's
;;; missing callee may have become native).  Success installs natives via the
;;; normal path and overwrites the trampolines (last-write-wins).  Bounded:
;;; at most (%jit-retry-max-attempts) tries per module, queue capped, drain
;;; guarded against reentrancy (%jit-install-native-fns is called from the
;;; drain itself).
(defvar *jit-retry-queue* nil
  "List of (attempts bc entry ft-list rt-table names) for DEF* modules whose
   page failed to build.  Boots NIL (defvars don't init) — that is the empty
   queue.")
(defvar *jit-retry-busy* nil "Reentrancy guard for %jit-retry-drain.")
(defvar *jit-retry-on* nil
  "Opt-in gate for the retry queue.  Boots NIL = OFF: on hosted aarch64 the
   retried pages broke iterate's probes (sum/collect => ERR) with the bridge
   on OR off, while retry-off is correct and fastest — a retried translation
   still lacks some seam state beyond the const pool.  (setq *jit-retry-on* t)
   enables it for experiments.")
(defvar *jit-retry-succeeded* nil
  "CENSUS: modules that went native on a retry.  NIL = 0.")
(defvar *jit-retry-exhausted* nil
  "CENSUS: modules dropped after (%jit-retry-max-attempts) failures.  NIL = 0.")
(defun %jit-retry-max-attempts () 4)
(defun %jit-retry-queue-cap () 256)
(defun %jit-retry-install-gap () 16)
(defvar *jit-retry-doc* nil
  "An entry is re-attempted only after this many NEW native installs since
   its last attempt, so a module whose callee is defined 60 defuns later
   still gets its chance without a translate storm (4 attempts x 16 = 64).")

(defun %jit-retry-enqueue (bc entry ft-list rt-table names)
  "Remember a DEF* module whose page failed, if the queue has room."
  (when (and names *jit-retry-on*
             (< (length *jit-retry-queue*) (%jit-retry-queue-cap)))
    (setq *jit-retry-queue*
          (cons (list 0 bc entry ft-list rt-table names
                      (or *jit-native-defun-count* 0)
                      ;; The module's OWN const pool: %jit-translate-page bakes
                      ;; literals from the GLOBAL *e2-const-pool*, which is
                      ;; only correct at this module's own seam.  A retry runs
                      ;; at a LATER module's seam, so it must restore this.
                      *e2-const-pool*)
                *jit-retry-queue*))))

(defun %jit-retry-drain ()
  "Re-attempt every queued module once.  Called after a successful native
   install (a new native callee exists).  A module that builds is installed
   and removed; one that fails is kept with attempts+1, or dropped at the cap."
  (when (and *jit-retry-queue* (not *jit-retry-busy*))
    (setq *jit-retry-busy* t)
    (unwind-protect
        (let ((keep nil) (now (or *jit-native-defun-count* 0)))
          (dolist (e *jit-retry-queue*)
            (let* ((attempts (car e)) (bc (cadr e)) (entry (caddr e))
                   (ft-list (cadddr e)) (rt-table (car (cddddr e)))
                   (names (cadr (cddddr e)))
                   (last (caddr (cddddr e)))
                   (pool (cadddr (cddddr e)))
                   (je (if (< (- now last) (%jit-retry-install-gap))
                           nil
                           ;; Lexical-save + setq-restore of the pool (the
                           ;; codebase's escape-safe idiom, not a dynamic LET).
                           (let ((saved *e2-const-pool*))
                             (setq *e2-const-pool* pool)
                             (let ((r (%jit-translate-page bc entry ft-list rt-table)))
                               (setq *e2-const-pool* saved)
                               r)))))
              (cond
                ((and je (cadr (cddddr je)))
                 (%jit-install-native-fns (car je) (cadr (cddddr je)) names)
                 (%jit-set-forwards bc (car je) (cadr (cddddr je)) names)
                 ;; The retried page MUST be in *jit-page-cache*: that is what
                 ;; %jit-refresh-all-pages sweeps to re-bake const-pool
                 ;; immediates after a GC.  Create the cache if %jit-entry-for
                 ;; has not yet (a `when` here skipped the store on early
                 ;; boots, leaving the page with STALE literals after the next
                 ;; collection — a GC-timing-dependent FILE-ERROR under KVM).
                 (unless *jit-page-cache*
                   (setq *jit-page-cache* (make-hash-table :test (quote eq))))
                 (setf (gethash bc *jit-page-cache*) je)
                 (setq *jit-retry-succeeded*
                       (if *jit-retry-succeeded* (+ 1 *jit-retry-succeeded*) 1)))
                ((< (- now last) (%jit-retry-install-gap))
                 (setq keep (cons e keep)))            ; not due yet, untouched
                ((< (+ 1 attempts) (%jit-retry-max-attempts))
                 (setq keep (cons (list (+ 1 attempts) bc entry ft-list rt-table names now pool)
                                  keep)))
                (t
                 (setq *jit-retry-exhausted*
                       (if *jit-retry-exhausted* (+ 1 *jit-retry-exhausted*) 1))))))
          (setq *jit-retry-queue* keep))
      (setq *jit-retry-busy* nil))))

(defvar *jit-host-flags* nil
  "NIL, or ((SYMBOL . VALUE) ...): the translator settings this image's own
   runtime JIT was configured with.  A builder CLI (mvm/builder.lisp) records
   them at boot, because a build script it runs sets the same variables for the
   image it is building -- a Linux image built on a Windows host would otherwise
   make the host's JIT emit raw Linux syscalls and FS/GS window accesses.
   %JIT-TRANSLATE-PAGE binds them around each translation.")

(defun %jit-host-flags-swap (pairs)
  "Set each (SYMBOL . VALUE) in PAIRS; the previous values, in the same shape."
  (let ((old nil))
    (dolist (p pairs)
      (setq old (cons (cons (car p) (symbol-value (car p))) old))
      (set (car p) (cdr p)))
    old))

(defun %jit-host-flags-keep (pairs)
  "Record in PAIRS the values their symbols have now: what a host translation left
   in the host's own state (a constant-vector high-water mark, say) is the host's
   for the next one, not lost when the target's values are put back."
  (dolist (p pairs) (setf (cdr p) (symbol-value (car p)))))

(defun %host-compile-toplevel (form)
  "MVM-COMPILE-TOPLEVEL for code that runs HERE (EVAL, LOAD, a script's
   toplevel): with *JIT-HOST-FLAGS* in force, so a build script's settings for
   its target (the Darwin layout's *CONV-DELTA*, say) do not reach the host's
   own compiles."
  (if *jit-host-flags*
      (let ((saved (%jit-host-flags-swap *jit-host-flags*)))
        (unwind-protect (mvm-compile-toplevel form)
          (%jit-host-flags-keep *jit-host-flags*)
          (%jit-host-flags-swap saved)))
      (mvm-compile-toplevel form)))

(defun %jit-translate-page (bc mvm-entry ft-list rt-table)
  "NIL when called from inside a translation (%JIT-NESTED-P)."
  (unless (%jit-nested-p)
    (%while-translating rt-table
     (if *jit-host-flags*
         (let ((saved (%jit-host-flags-swap *jit-host-flags*)))
           (unwind-protect (%jit-translate-page-0 bc mvm-entry ft-list rt-table)
             (%jit-host-flags-keep *jit-host-flags*)
             (%jit-host-flags-swap saved)))
         (%jit-translate-page-0 bc mvm-entry ft-list rt-table)))))

(defun %jit-translate-page-0 (bc mvm-entry ft-list rt-table)
  "FLIP-SAFETY GUARD (Fix 1): translate + build a JIT exec page for BC, but
   turn ANY error signalled while translating/relocating (e.g. a translator
   gap such as `Unknown register: 0` in a flet/labels/CLOS-dispatch shape)
   into a clean NIL return, so the caller falls back to mvm-interpret and the
   program's RESULT is never changed.  Every path from a top-level/load eval
   to translate-mvm-to-x64 runs through this function (both %mvm-eval-jit-run
   call shapes call %jit-entry-for or %jit-translate-page), so a translator
   gap can NEVER escape as an uncaught error nor produce a wrong value — it
   only costs one interpret fallback.  NB: the outer seam handler-case in
   %mvm-eval-run-tuple / mvm-eval-forms is kept as belt-and-suspenders; this inner
   guard exists because a translate error must degrade to NIL (interpret)
   even in any context whose outer catch might not see it."
  (handler-case
      (if (eq *jit-target-arch* :aarch64)
          (%jit-translate-page-1-aarch64 bc mvm-entry ft-list rt-table)
          (%jit-translate-page-1 bc ft-list rt-table))
    (t (c)
       (setq *jit-translate-err-count*
             (if (boundp (quote *jit-translate-err-count*))
                 (+ 1 *jit-translate-err-count*) 1))
       (setq *jit-last-translate-err* c)
       (when *jit-census-on*
         (setq *jit-translate-err-msgs*
               (%jit-census-note (%jit-err-tag c) *jit-translate-err-msgs*)))
       (setq *jit-fallback-count*
             (if *jit-fallback-count* (+ 1 *jit-fallback-count*) 1))
       nil)))

(defvar *jit-all-fresh-stamp* nil
  "The %gc-count as of the last %JIT-REFRESH-ALL-PAGES sweep.  Boots NIL
   (defvars don't init) so the first call always sweeps.")
(defvar *jit-refresh-busy* nil
  "Reentrancy guard: MAPHASH inside the sweep may itself route calls
   through APPLY, which calls the sweep.")

(defun %jit-refresh-all-pages ()
  "Re-patch const immediates of EVERY cached runtime-JIT page whose
   gc-stamp is stale.  %JIT-ENTRY-FOR covers only the mvm-eval cache
   path; a DIRECT call into a JIT page (APPLY/FUNCALL of a resolved
   runtime defun, or a JIT-to-JIT baked call) otherwise executes stale
   const-pool immediates after any GC — task #278's install drain, and
   a 4-line repro: (eval defun with a quoted literal) + %gc-collect +
   (funcall 'it) => garbage/fault.  Cheap when clean: one %gc-count
   read + eql against the sweep stamp."
  (when (and *jit-page-cache* (not *jit-refresh-busy*))
    (let ((now (%gc-epoch)))
      (unless (eql now *jit-all-fresh-stamp*)
        (setq *jit-refresh-busy* t)
        (unwind-protect
            (let ((stale nil))
              ;; Collect first — repatching mutates the table (puthash
              ;; fresh entries) and mutating under maphash is undefined.
              ;; ONLY entries carrying their OWN pool (7th element) are
              ;; sweepable: %jit-patch-consts reads the GLOBAL
              ;; *e2-const-pool*, which belongs to whatever module is
              ;; current — patching another page against it CORRUPTS that
              ;; page (measured: the first sweep build broke setup).
              ;; Pool-less entries stay stale-stamped and are re-baked at
              ;; their own seam by %jit-entry-for as before.
              (maphash (lambda (bc hit)
                         (when (and (not (eql now (cadddr hit)))
                                    (caddr (cddddr hit)))
                           (setq stale (cons (cons bc hit) stale))))
                       *jit-page-cache*)
              (dolist (pair stale)
                (let* ((bc (car pair))
                       (hit (cdr pair))
                       (pool (caddr (cddddr hit)))
                       (fresh (list (car hit) (cadr hit) (caddr hit) now
                                    (car (cddddr hit)) (cadr (cddddr hit))
                                    pool)))
                  (if (eq *jit-target-arch* :aarch64)
                      (progn
                        (%jit-patch-consts-aarch64-pool (car fresh) (caddr fresh) pool)
                        (when (caddr fresh)
                          (%jit-icache-flush (car fresh)
                                             (if (car (cddddr fresh))
                                                 (car (cddddr fresh))
                                                 4096))))
                      (%jit-patch-consts-pool (car fresh) (caddr fresh) pool))
                  (setf (gethash bc *jit-page-cache*) fresh)))
              (setq *jit-all-fresh-stamp* now))
          (setq *jit-refresh-busy* nil))))))

(defun %jit-entry-for (bc mvm-entry ft-list rt-table)
  "Return a ready-to-call jit-entry (base eoff cpatches gc-stamp) for BC, using
   *jit-page-cache* (keyed by BC identity) if present — RE-PATCHING const
   immediates when a GC has fired since the page was built (the pool moved).
   Builds + caches a fresh page on a miss.  NIL if the page can't be built."
  (unless *jit-page-cache*
    (setq *jit-page-cache* (make-hash-table :test (quote eq))))
  (let ((hit (gethash bc *jit-page-cache*)))
    (if hit
        (let ((now (%gc-epoch)))
          (if (eql now (cadddr hit))
              hit
              ;; A GC moved the const-pool objects; re-bake immediates, then
              ;; re-store a fresh entry with the new stamp (avoid mutating a
              ;; nested list place — build + puthash is compiler-safe).
              ;; Preserve the 7th element (the page's own pool) for the
              ;; cross-page sweep.
              (let ((fresh (list (car hit) (cadr hit) (caddr hit) now
                                 (car (cddddr hit)) (cadr (cddddr hit))
                                 (caddr (cddddr hit)))))
                ;; Arch-aware: x64 bakes movabs imm64, aarch64 a MOVZ/MOVK
                ;; quad, and self-modified aarch64 code needs an I-cache flush
                ;; over the page before it is branched into again.
                (if (eq *jit-target-arch* :aarch64)
                    (progn
                      (%jit-patch-consts-aarch64 (car fresh) (caddr fresh))
                      (when (caddr fresh)
                        (%jit-icache-flush (car fresh)
                                           (if (car (cddddr fresh))
                                               (car (cddddr fresh))
                                               4096))))
                    (%jit-patch-consts (car fresh) (caddr fresh)))
                ;; OFF-MAIN, DO NOT CACHE: BC and the tuple are worker-region
                ;; objects and this table is region-0-reachable — see
                ;; %MVM-ON-MAIN-THREAD-P.
                (when (%mvm-on-main-thread-p)
                  (setf (gethash bc *jit-page-cache*) fresh))
                fresh)))
        (let ((je (%jit-translate-page bc mvm-entry ft-list rt-table)))
          (when (and je (%mvm-on-main-thread-p))
            (setf (gethash bc *jit-page-cache*) je))
          je))))

(defun %mvm-eval-jit-run (bc entry ft-list fn-table rt-table lam-offsets cache-p
                          persist-names)
  "WS4-S5b: run compiled module BC as NATIVE JIT'd code, wrapping the result
   like the interpret path (%mvm-wrap-escaping-result).  If the JIT can't build
   a page we throw to the caller's handler-case, which falls back to
   mvm-interpret (safe: no user code ran).

   MULTIPLE VALUES (WS5 #218): native writes a real BSS MV block — the count as
   a tagged fixnum at #x10000090, the count-1 extras at #x10000098+ — and this
   function READS IT BACK, publishing (count . secondaries) in *mvm-last-mv*,
   the same shape mvm-interpret leaves behind.  The seam therefore re-emits the
   values directly and MV forms run exactly ONCE.  Previously they signalled an
   MV sentinel and the interpreter re-ran the whole form, duplicating every
   side effect that had already happened.  Only a count outside [0,21] (past
   the 20-slot MV-VALUES area) still falls back; see *jit-infra-fallback*.
   CACHE-P: T = reuse/store an exec page in *jit-page-cache* (cached modules,
   where the SAME bc re-evals — the speedup source); NIL = translate once, no
   cache (the fresh-bc DEF* path, whose page would never be re-hit).

   WS4 #160 Piece 2 — CONSERVATIVE-CORRECT transient reclamation (aarch64):
   a TRANSIENT form has EMPTY lam-offsets, meaning NO lambda/closure body was
   compiled INTO its exec page — the page holds only the top-level thunk's
   straight-line code, which nothing references once the native call returns.
   Such a page is translated WITHOUT caching and munmap'd immediately after the
   call (bounding a long run of distinct transient forms — e.g. a REPL/stress
   evaluating thousands of `(+ i 1)` — to O(1) live RWX pages).  CODE-BEARING
   forms (non-empty lam-offsets: a lambda body IS in the page, so an escaping
   closure may reference it) keep the cache/retain path and are NEVER freed —
   so there is NO use-after-free by construction.  As extra insurance a page is
   also retained if the form's RESULT is itself a function.  Reclaim is gated to
   *jit-target-arch* :aarch64; on x64 TRANSIENT is always NIL so behaviour and
   emitted-runtime are unchanged (the %jit-free-page trap is a no-op there)."
  ;; #160 Piece 2 (round 2): lam-offsets is NOT a usable transient signal on
  ;; aarch64 — it is ALWAYS non-nil (measured length 7 for every top-level form,
  ;; including `(+ i 1)`), so the earlier `(null lam-offsets)` never fired and
  ;; nothing was reclaimed (still exhausting ~2350).  Use the RESULT TYPE
  ;; instead: on aarch64 translate the run-tuple page WITHOUT caching (top-level
  ;; forms rarely re-eval the SAME bc, so the cache mostly just accumulates —
  ;; the exhaustion source) and, after the native call, FREE the page UNLESS the
  ;; result is a FUNCTION (an escaping closure whose code lives IN this page).
  ;; A `defun`/`setf-fn` form returns a symbol/non-function, and its installed
  ;; body is a SEPARATE module (its own page, built on first call) — so freeing
  ;; the top-level installer page is safe (validated by the defun/closure
  ;; retention probes).  x64 is untouched (aa64 is nil → original cache path).
  ;; STEP-A: reclamation is gated behind *jit-reclaim-on* (default NIL = the
  ;; CACHED baseline — %jit-entry-for, no free).  With it NIL, aa64 behaves
  ;; exactly like x64's cache path, so STEP A measures the true baseline; the
  ;; MAP_FAILED guard in %jit-translate-page-1-aarch64 still applies to both.
  (let* ((aa64 (and (eq *jit-target-arch* :aarch64)
                    (boundp (quote *jit-reclaim-on*)) *jit-reclaim-on*))
         (je (if (and cache-p (not aa64))
                 (%jit-entry-for bc entry ft-list rt-table)
                 (%jit-translate-page bc entry ft-list rt-table))))
    (if je
        (progn
          ;; WS5 #222: publish this module's top-level DEFUNs as REAL NATIVE
          ;; functions, replacing the interpreter trampolines mvm-eval-forms
          ;; installed a moment ago.  Done HERE — after every relocation and
          ;; const patch succeeded, so the page is fully formed, and BEFORE
          ;; %jit-call, so the thunk itself (and anything it calls) already
          ;; sees the native definition, exactly as it saw the trampoline.
          ;; On a page-build failure (je NIL) nothing is published and the
          ;; trampolines stand — the interpret fallback is unchanged.
          (when (and persist-names (cadr (cddddr je)) (%jit-native-defuns-p))
            (%jit-install-native-fns (car je) (cadr (cddddr je)) persist-names)
            (%jit-set-forwards bc (car je) (cadr (cddddr je)) persist-names)
            ;; #306: a new native callee exists — give queued failed modules
            ;; their retry.
            (%jit-retry-drain))
          ;; Native code stamps MV-count into real BSS; seed it to 1 so a
          ;; single-value form reads back 1 (the thunk epilogue sets it, but
          ;; be defensive).  A form that sets it >1 falls back for correct MV.
          (setf (mem-ref #x10000090 :u64) 1)
          ;; WS5 #223 SECOND CHECK, at the LAST moment before control enters the
          ;; page.  The build-time check proves the vector was correct when the
          ;; page was made; this one proves it is STILL correct now.  A page can
          ;; be minutes and many collections old by the time it is re-entered
          ;; from *jit-page-cache*, and an installed native function's page is
          ;; re-entered without passing through here at all — so a failure here
          ;; localises the invalidation to the window between build and call,
          ;; which is the one thing the fault address cannot tell us.
          (%jit-constvec-covers-p (caddr je) "precall")
          ;; WS5 #203 POINT OF NO RETURN.  Everything above this line is JIT
          ;; setup: if it signals, no user code has run and the interpret
          ;; fallback is safe.  The instant we branch into the page, the form's
          ;; side effects begin, so any condition escaping from here on is the
          ;; user's and re-running the form would duplicate them.  Set the flag
          ;; BEFORE the call, not after — a condition signalled by the very
          ;; first instruction of the form must already count as "native ran".
          (setq *jit-native-ran* t)
          (let ((raw (%jit-call (+ (car je) (cadr je)))))
            ;; WS5 #218 — READ BACK THE NATIVE MV BLOCK.  This replaces the old
            ;; "MV form → re-interpret" sentinel, which was the last path that
            ;; re-ran a form whose side effects had already happened (measured:
            ;; `(progn (incf *k*) (floor 7 2))` left *k* = 2).  Its reach was
            ;; never limited to `(values …)`: ANY form whose last operation
            ;; leaves MV-count > 1 qualifies — floor / truncate / ceiling /
            ;; round / gethash / subtypep / read-from-string /
            ;; multiple-value-bind / -list / -call / -prog1.
            ;;
            ;; The block is the SAME location on every back-end: +mv-count-addr+
            ;; = #x10000090 holds the count as a TAGGED fixnum and the (count-1)
            ;; extras live at #x10000098 + i*8.  compile-values, op-set-mv-count
            ;; and both translators (translate-x64.lisp / translate-aarch64.lisp)
            ;; all use the compiler constant, so NO *jit-target-arch* branch is
            ;; needed here.  `mem-ref … :u64` yields the raw word, which IS the
            ;; tagged value, so mvc reads back as an ordinary integer and each
            ;; extra reads back as its Lisp object (exactly what compiled
            ;; MULTIPLE-VALUE-LIST does, compiler.lisp compile-multiple-value-list).
            ;;
            ;; ORDERING IS LOAD-BEARING — this block must be the first thing
            ;; after %jit-call and must not CALL anything until the last extra
            ;; is latched:
            ;;   * every function epilogue emits op-set-mv-count 1, so one call
            ;;     resets the count slot and we would lose the extras' length;
            ;;   * the collector scans exactly (count-1) words from #x10000098
            ;;     (translate-x64.lisp, the MV-area root scan).  If the count
            ;;     were reset while extras were still unread, a GC triggered by
            ;;     the cons loop would strand them at from-space addresses —
            ;;     the same class as the interp bug documented at interp.lisp:166.
            ;; Everything below compiles INLINE (mem-ref, fixnump, <, +, -, *,
            ;; cons), so the count stays authoritative throughout, and the
            ;; back-to-front read re-reads each BSS slot AFTER the previous
            ;; cons's possible GC — so a forwarded extra is picked up post-move.
            (let ((mvc (mem-ref #x10000090 :u64))
                  (secs nil)
                  (mv-ok nil))
              ;; Reproducible range: 0..21.  The MV-VALUES area is 20 slots
              ;; (#x10000098 .. #x10000130; +closure-env-addr+ starts at
              ;; #x10000140), so a count above 21 would read words that are NOT
              ;; MV storage and hand the GC bogus roots.  Counts that large are
              ;; already truncated by compile-values' own 16-slot storage cap on
              ;; BOTH paths, so re-interpreting them yields nothing better — but
              ;; the fallback is kept (and counted) rather than guessing.
              (if (fixnump mvc)
                  (if (< mvc 0) nil (if (< mvc 22) (setq mv-ok t) nil))
                  nil)
              (if mv-ok
                  (let ((i (- mvc 2)))
                    (loop
                      (when (< i 0) (return nil))
                      (setq secs (cons (mem-ref (+ #x10000098 (* i 8)) :u64) secs))
                      (setq i (- i 1))))
                  nil)
              (if mv-ok
                  (progn
                    ;; Publish the block in the SAME shape mvm-interpret does
                    ;; (interp.lisp: (cons count secondaries)) so the seam's
                    ;; `(values-list (cons %prim (cdr %mv)))` re-emission is
                    ;; identical for the native and interpreted paths.  mvc = 1
                    ;; means single value: NIL, which also clears a STALE
                    ;; *mvm-last-mv* left by an earlier interpret run.
                    (setq *mvm-last-mv* (if (eql mvc 1) nil (cons mvc secs)))
                    (setq *jit-native-count*
                          (if *jit-native-count* (+ 1 *jit-native-count*) 1))
                    (let ((result (%mvm-wrap-escaping-result raw bc fn-table rt-table lam-offsets)))
                      ;; Reclaim the (uncached) aarch64 page unless the RESULT is a
                      ;; function/closure whose code is in it.  car(cddddr je) = PSIZE.
                      (when (and aa64 (car (cddddr je)) (not (functionp result))
                                 ;; NEVER reclaim a page this module PUBLISHED
                                 ;; functions out of (WS5 #222): their entry
                                 ;; addresses are live in both function tables
                                 ;; and in any later page that baked them, so
                                 ;; munmap would be a use-after-free of code.
                                 ;; Reclamation is currently gated off
                                 ;; (*jit-reclaim-on* has no binding at all, so
                                 ;; AA64 is NIL), which is why this was latent;
                                 ;; now that aarch64 installs natives it is the
                                 ;; invariant made explicit, not a behaviour
                                 ;; change.
                                 (not (and persist-names (cadr (cddddr je))
                                           (%jit-native-defuns-p))))
                        (%jit-free-page (car je) (car (cddddr je))))
                      result))
                  ;; RESIDUAL SHAPE ONLY: a count outside [0,21] (or a non-fixnum
                  ;; word aliasing the slot).  Still double-executes, still
                  ;; counted — *jit-mv-fallback-count* is the proof that it does
                  ;; not fire in practice.  DON'T free the page (result unknown).
                  (progn
                    (setq *jit-infra-fallback* t)
                    (setq *jit-mv-fallback-count*
                          (if *jit-mv-fallback-count* (+ 1 *jit-mv-fallback-count*) 1))
                    (error "jit-mv-fallback"))))))
        ;; NO PAGE: %jit-translate-page's flip-safety guard returned NIL (a
        ;; translator gap it converted from a signal, or a page-build failure).
        ;; Its contract is "a translator gap can NEVER escape as an uncaught
        ;; error — it only costs one interpret fallback", so DEGRADE HERE, at
        ;; the single point of detection, rather than signalling and relying on
        ;; every caller to convert the signal back into an interpret.
        ;;
        ;; WS5 #203: `(error "jit-page-unavailable")` broke that contract on the
        ;; path that matters most for loading a library.  Both existing callers
        ;; (mvm-eval-forms and the %e2ic seam) do wrap this in a handler-case
        ;; that interprets — but MACROEXPANSION of a runtime-defined macro runs
        ;; the expander from inside %mvm-eval-compile-tuple, i.e. while COMPILING
        ;; a later top-level form, and that path has no such wrapper.  Net
        ;; effect on aarch64 (JIT on by default since #199): a macro defined by
        ;; one top-level form and used by ANY later form — the shape of every
        ;; real library, and nearly all of alexandria — died with
        ;; "jit-page-unavailable", uncatchable even by a handler-case around the
        ;; use, because the failure happened before that form ever ran.
        ;;
        ;; Interpreting here is exactly what the two callers' handlers already
        ;; do, so their behaviour is unchanged; they stay as belt-and-suspenders.
        (progn
          (setq *jit-r-page-nil*
                (if *jit-r-page-nil* (+ 1 *jit-r-page-nil*) 1))
          (setq *jit-fallback-count*
                (if *jit-fallback-count* (+ 1 *jit-fallback-count*) 1))
          ;; DIAGNOSTIC: record WHICH module fell back and WHY, so a library
          ;; load can be profiled for translator gaps by name (persist-names =
          ;; the DEFUNs this top-level form defines; *jit-last-condition* = the
          ;; translate-time signal the guard converted).  Hot-path fallbacks are
          ;; what keep a native-installed library from running at native speed —
          ;; found chasing reel's VP8 decoder (~45 of 505 fns fell back and
          ;; dominated decode time).  Read via (boundp '*jit-fallback-names*).
          (setq *jit-fallback-names*
                (cons (list persist-names
                            (if (boundp (quote *jit-last-condition*)) *jit-last-condition* nil))
                      (if (boundp (quote *jit-fallback-names*)) *jit-fallback-names* nil)))
          ;; #306: a DEF* module whose page failed — remember it for retry once
          ;; more callees have gone native (see *jit-retry-queue*).
          (when (and persist-names (%jit-native-defuns-p))
            (%jit-retry-enqueue bc entry ft-list rt-table persist-names))
          ;; THE FORM RUNS FROM HERE, so a condition it signals is the user's:
          ;; say so, exactly as the native path does before its call.  Without
          ;; it the caller's handler took this interpreted run's own error for
          ;; a setup failure and interpreted the form AGAIN -- measured:
          ;; (eval '(progn (incf *runs*) (mapcar (lambda (x) x) '(1)) (undef)))
          ;; left *runs* at 2.  A page fails to build exactly when a callee is
          ;; unresolved, which is when the run is likeliest to signal.
          (setq *jit-native-ran* t)
          (%mvm-wrap-escaping-result
            (mvm-interpret bc :entry-point entry
                           :function-table fn-table :runtime-table rt-table
                           :return-raw nil :lambda-offsets lam-offsets)
            bc fn-table rt-table lam-offsets)))))

(defun %mvm-eval-run-tuple (tuple)
  "Interpret a cached compiled module tuple (bc entry ft-list fn-table rt-table lam-offsets).
   Conditions PROPAGATE to the caller (production EVAL semantics): an error
   signalled inside the evaluated form must reach the caller's handler-case.
   The old `(handler-case ... (error (e) (list :interp-err e)))` swallowed the
   signal into a return VALUE, so every `(eval ...) must signal` ANSI test
   (vector-push*.error, defmethod.error, signals-error helpers) failed under
   the WS3 flip.  Callers that want the capture behaviour (the e2diff gate)
   wrap mvm-eval in their own handler-case."
  ;; MULTIPLE VALUES propagate (WS3 flip): mvm-interpret stashes the run's
  ;; simulated MV state in *mvm-last-mv* (read IMMEDIATELY — see interp.lisp);
  ;; re-emit via values-list so the native caller's multiple-value-list /
  ;; m-v-bind around (eval …) sees every value, matching the tree-walker.
  ;; The tail if/values-list shape is values-preserving per
  ;; tail-form-is-values-p, so this function's epilogue does NOT reset
  ;; MV-count back to 1.
  ;;
  ;; TUPLE layout (WS4-S5b): (bc entry ft-list fn-table rt-table lam-offsets)
  ;;   car=bc caddr=ft-list cadddr=fn-table (car(cddddr))=rt-table
  ;;   (cadr(cddddr))=lam-offsets.  ft-list was inserted at index 2 for the JIT.
  (let* ((%bc (car tuple))
         (%entry (cadr tuple))
         (%ftl (caddr tuple))
         (%fnt (cadddr tuple))
         (%rt (car (cddddr tuple)))
         (%lam (cadr (cddddr tuple)))
         ;; WS4-S5b: when *use-jit*, run native; fall back to interpret on a JIT
         ;; SETUP failure (unsupported form / page-build failure), and on the MV
         ;; sentinel.  %jit-active-p (not %jit-enabled-p) so *jit-inhibit*
         ;; (Class 3) works even in the gate image whose %jit-enabled-p is a
         ;; baked constant.
         ;;
         ;; WS5 #203: the handler used to be `(t (c) ...interpret...)` — it
         ;; answered EVERY condition by re-running the whole form, including a
         ;; genuine error signalled by the user's own code after that code had
         ;; already run.  Save the guard flags lexically and clear them before
         ;; the attempt (setq, not a dynamic rebind — see 279f2cc: a dynamic
         ;; rebind does not survive the native/interpret longjmp boundary the
         ;; way a lexical save + explicit restore does), then decide in the
         ;; handler on the basis of whether native code actually ran.
         (%jnr-save *jit-native-ran*)
         (%jif-save *jit-infra-fallback*)
         (%ignore1 (setq *jit-native-ran* nil))
         (%ignore2 (setq *jit-infra-fallback* nil))
         (%prim (if (%jit-active-p)
                    ;; PERSIST-NAMES = NIL on the CACHED-tuple path: this module
                    ;; was already compiled and its DEFUNs already published by
                    ;; the mvm-eval-forms call that built the tuple, so there is
                    ;; nothing new to install (and the tuple does not carry the
                    ;; name list).
                    (handler-case (%mvm-eval-jit-run %bc %entry %ftl %fnt %rt %lam t nil)
                      (t (c)
                      ;; A THROW in flight (*CATCH-ACTIVE*) is not the run failing: it is
                      ;; control leaving for its CATCH, and it goes on -- as every other
                      ;; catch-all in the image passes one.  Taken for a failure, it was
                      ;; either re-run interpreted (the form doubled, the flag left set)
                      ;; or re-signalled as an ERROR; and with *CATCH-ACTIVE* stuck, no
                      ;; HANDLER-CASE caught an error again (cortez's escape out of a
                      ;; macro expanded under TI's COMPOSE-AUTOMATIC-METHODS).
                       (when *catch-active*
                         (setq *jit-native-ran* %jnr-save)
                         (setq *jit-infra-fallback* %jif-save)
                         (%hc-longjmp))
                         (let ((%ran *jit-native-ran*)
                               (%infra *jit-infra-fallback*))
                           ;; Restore the enclosing attempt's flags before we
                           ;; either re-signal or recurse into the interpreter;
                           ;; a nested mvm-eval (a macroexpander invoked from
                           ;; JIT'd code) must not inherit ours.
                           (setq *jit-native-ran* %jnr-save)
                           (setq *jit-infra-fallback* %jif-save)
                           (if (and %ran (not %infra) (%condition-p c))
                               ;; USER CONDITION, raised after the form's side
                               ;; effects began.  Re-running would duplicate
                               ;; them.  Propagate it, exactly as the non-JIT
                               ;; path does — production EVAL semantics.
                               (progn
                                 (setq *jit-resignal-count*
                                       (if *jit-resignal-count*
                                           (+ 1 *jit-resignal-count*) 1))
                                 (error c))
                               ;; Fall back.  THREE ways to get here:
                               ;;  (1) JIT setup failed before any user code ran
                               ;;      — safe and invisible, the original intent;
                               ;;  (2) the MV out-of-range residual (WS5 #218
                               ;;      reduced this from "every MV form" to a
                               ;;      count > 21) — known double-execute;
                               ;;  (3) native ran and escaped with something that
                               ;;      is NOT a well-formed condition (%condition-p
                               ;;      false).  (3) is the unresolved-runtime-
                               ;;      function sentinel: an INFRASTRUCTURE failure
                               ;;      that happens DURING native execution, which
                               ;;      is the case the re-flip gate's
                               ;;      "infrastructure vs user condition" dichotomy
                               ;;      did not anticipate.  Re-signalling it yields
                               ;;      a malformed #(NIL NIL) at toplevel, so we
                               ;;      still fall back (and still double) until the
                               ;;      JIT can resolve runtime-defined functions.
                               (progn
                                 ;; CENSUS: split the seam-handler fallback into
                                 ;; "native already RAN" (the doubling case, an
                                 ;; infrastructure escape) vs pure setup failure.
                                 ;; NB: %infra excludes the MV residual, which
                                 ;; reaches this handler with %ran already T --
                                 ;; counting it here would double-count R-MV.
                                 (when (and %ran (not %infra))
                                   (setq *jit-r-native-escape*
                                         (if *jit-r-native-escape*
                                             (+ 1 *jit-r-native-escape*) 1)))
                                 (setq *jit-fallback-count*
                                       (if *jit-fallback-count*
                                           (+ 1 *jit-fallback-count*) 1))
                                 (%mvm-wrap-escaping-result
                                   (mvm-interpret %bc :entry-point %entry
                                                  :function-table %fnt :runtime-table %rt
                                                  :return-raw nil :lambda-offsets %lam)
                                   %bc %fnt %rt %lam))))))
                    (let ((%nt (and %lam (%runtime-form-native %bc %entry %ftl %fnt %rt %lam))))
                      (if %nt
                          (progn (setq *jit-native-ran* t) (%run-native-thunk %nt))
                          (%mvm-wrap-escaping-result
                            (mvm-interpret %bc :entry-point %entry
                                           :function-table %fnt :runtime-table %rt
                                           :return-raw nil :lambda-offsets %lam)
                            %bc %fnt %rt %lam)))))
         ;; *mvm-last-mv* must be read IMMEDIATELY after the run (see the note
         ;; at the top of this function and interp.lisp) — nothing may come
         ;; between %prim and %mv.
         (%mv *mvm-last-mv*)
         ;; CLEARED AS SOON AS LATCHED: after %mv is bound the global is stale
         ;; by this seam's own contract ("read IMMEDIATELY"), and on a WORKER
         ;; it holds a cons allocated in the worker's region — a global is
         ;; region-0-reachable, so leaving it published is one forbidden
         ;; region-0 -> worker reference per worker eval (measured: exactly
         ;; the last audit residue after the CL:INTERN fix).
         (%mvclr (setq *mvm-last-mv* nil))
         ;; WS5 #203: restore on the SUCCESS path too, but only AFTER %mv has
         ;; been latched.  The handler restores before it re-signals or falls
         ;; back; a run that completes normally would otherwise leave
         ;; *jit-native-ran* set to T, and the NEXT form's handler would read
         ;; that stale T and re-signal a setup failure it should have quietly
         ;; interpreted.
         (%ignore3 (setq *jit-native-ran* %jnr-save))
         (%ignore4 (setq *jit-infra-fallback* %jif-save)))
    (if %mv
        (if (eql (car %mv) 0)
            (values)
            ;; Secondaries escape to the native caller like the primary does,
            ;; so they get the same wrap (see the interp.lisp trampoline).
            (values-list (cons %prim
                               (let ((%acc nil))
                                 (dolist (%x (cdr %mv) (nreverse %acc))
                                   (setq %acc (cons (%mvm-wrap-escaping-result
                                                     %x %bc %fnt %rt %lam)
                                                    %acc)))))))
        %prim)))

(defun %mvm-eval-compile-tuple (forms)
  "WS4 STAGE 2 seam tap.  Compile FORMS to an MVM bytecode module via the
   SAME self-hosted compiler pipeline mvm-eval-forms uses (mvm-compile-toplevel
   + Pass1/1.5/2), but STOP before interpreting.  Returns a 6-tuple:

     (bc entry ft-list fn-table rt-table lam-offsets)

   where BC is the module bytecode, ENTRY the %MVM-EVAL-THUNK native entry
   OFFSET into BC, FN-TABLE the offset-array mvm-eval-forms hands mvm-interpret
   (:function-table), RT-TABLE the runtime-call table (out-of-module CALLs;
   EMPTY = hazard-free = JIT-executable without Stage-3 relocation),
   LAM-OFFSETS the lambda-body offset set, and FT-LIST the
   (name offset length) function-table list translate-mvm-to-x64 wants
   (the ADAPTER — built from the SAME function-info structs the compiler
   produced, so it is consistent with FN-TABLE / ENTRY).

   This does NOT install trampolines, does NOT cache, and does NOT interpret
   — it is a pure compile.  mvm-eval-forms is UNCHANGED (behavior-identical);
   this is a parallel, dead-code path reachable only from the WS4-S2 probe.
   It intentionally omits the persist/reentrancy bookkeeping because a JIT
   probe form is a single self-contained expression (no cross-call defuns)."
  (unless (or (simple-vector-p *opcode-spec-vec*)
              (and *opcode-table* (> (hash-table-count *opcode-table*) 0)))
    (setq *opcode-table* (make-hash-table :test (quote eql)))
    (%populate-opcode-table))
  (let ((*functions* (make-hash-table :test (quote equal)))
        (*function-table* nil)
        (*constant-table* nil)
        (*label-counter* 0)
        (*unresolved-calls* (make-hash-table :test (quote equal)))
        (*macro-table* (make-hash-table :test (quote eql)))
        (*%local-macros* nil)
        (*globals* (make-hash-table :test (quote eql)))
        (*constants* (make-hash-table :test (quote eql)))
        (*loop-exit-label* nil)
        (*block-labels* nil)
        (*tagbody-tags* nil)
        (*ir-push-depth* 0)
        (*label-push-depths* nil)
        (*pending-flet-ir* nil)
        (*init-thunk-names* nil)
        (all-ir nil)
        (buf nil)
        (global-offset 0)
        (entry nil)
        (rt-table (make-hash-table))
        (rt-next #x40000000))
    (declare (special *%local-macros* *init-thunk-names*))   ; #248: per unit in-image too
    (register-mvm-bootstrap-macros)
    (let* ((rforms (reverse forms))
           (last-form (car rforms))
           (last-defun-p (and (consp last-form) (%e2-defun-head-p (car last-form))
                              (symbolp (cadr last-form))))
           (expr (if last-defun-p (list (quote quote) (cadr last-form)) last-form))
           (defs (if last-defun-p forms (reverse (cdr rforms))))
           (toplevel (append defs (list (list (quote defun) (quote %mvm-eval-thunk) nil expr)))))
      (dolist (f toplevel)
        (let ((result (%host-compile-toplevel f)))
          (cond
            ((null result) nil)
            ((and (consp result) (eq (car result) :multi-result))
             (dolist (sub (cdr result))
               (when (and (car sub) (cdr sub))
                 (setq all-ir (cons (cons (car sub) (cdr sub)) all-ir)))))
            (t (when (and (car result) (cdr result))
                 (setq all-ir (cons (cons (car result) (cdr result)) all-ir)))))))
      (dolist (pend *pending-flet-ir*)
        (when (and (consp pend) (car pend) (cdr pend))
          (setq all-ir (cons pend all-ir))))
      (setq all-ir (reverse all-ir))
      ;; Size-aware gc-checks, as the image build has them (FUSE-GC-CHECKS): before
      ;; anything sizes the IR.  Runtime-compiled code otherwise checks only that
      ;; the pointer is under the limit, so a big array overshoots by its size.
      (when *gc-check-fusion-enabled*
        (dolist (e all-ir) (setf (cdr e) (fuse-gc-checks (cdr e)))))
      ;; The image build's IR clean-ups, for the functions that ask (%RT-IR-PASSES-WANTED-P).
      (dolist (e all-ir)
        (when (%rt-ir-passes-wanted-p (car e)) (setq *ira-name* (if (function-info-p (car e)) (function-info-name (car e)) (car e))) (setf (cdr e) (%rt-ir-passes (cdr e)))))
      ;; Fresh buffer (do NOT touch *mvm-eval-buffer* — keep mvm-eval-forms's reuse
      ;; buffer pristine for the oracle interpret path that runs after us).
      ;; NOTE: reusing a persistent buffer here was tried and REVERTED — the
      ;; cached tuple keeps its bytecode by reference into this array, so the
      ;; next compile overwrote cached forms (ANSI probe 8447 + the whole
      ;; 8644-8848 block).  A reuse needs an explicit copy-out first.
      (setq buf (make-mvm-buffer :bytes (make-array 65536 :element-type '(unsigned-byte 8))))
      ;; Pass 1: assign cumulative bytecode offsets + register in *functions*.
      (dolist (e all-ir)
        (let* ((info (car e)) (ir (cdr e))
               (fn-size (let ((s 0)) (dolist (insn ir) (setq s (+ s (ir-instruction-size insn)))) s)))
          (setf (function-info-bytecode-offset info) global-offset)
          (setf (function-info-bytecode-length info) fn-size)
          (setf (gethash (function-info-name info) *functions*) info)
          (setq global-offset (+ global-offset fn-size))))
      ;; Pass 1.5: out-of-module CALL / LI-FUNC names → synthetic runtime stubs.
      (dolist (e all-ir)
        (dolist (insn (cdr e))
          (let ((name (cond ((or (eq (car insn) :call) (eq (car insn) :tailcall)) (cadr insn))
                            ((eq (car insn) :li-func) (caddr insn))
                            (t nil))))
            (when (and name (stringp name) (not (gethash name *functions*)))
              (let ((info (make-function-info :name name :bytecode-offset rt-next
                                              :bytecode-length 0)))
                (setf (gethash name *functions*) info)
                (setf (gethash (%rt-canon-key rt-next) rt-table) name)
                ;; The interpreter's per-stub cache cell (%mvm-rt-cell-fn), made HERE
                ;; on the compiling thread: an actor running this module only RPLACAs it.
                (setf (gethash (%rt-canon-key (- rt-next)) rt-table) (cons nil 0))
                (setq rt-next (+ rt-next 1)))))))
      ;; Pass 2: emit bytecode.
      (dolist (e all-ir)
        (let* ((ir (cdr e)) (lp (compute-label-positions ir)))
          (emit-bytecode-for-ir buf ir lp)))
      (dolist (e all-ir)
        (when (string-equal (string (function-info-name (car e))) "%MVM-EVAL-THUNK")
          (setq entry (function-info-bytecode-offset (car e)))))
      (let ((bc (mvm-buffer-used-bytes buf))
            (fn-table (make-array (length all-ir)))
            (lam-offsets (make-hash-table))
            (ft-list nil)
            (i 0))
        (dolist (e all-ir)
          (aset fn-table i (function-info-bytecode-offset (car e)))
          (setq i (+ i 1))
          (let ((nm (string (function-info-name (car e))))
                (off (function-info-bytecode-offset (car e)))
                (len (function-info-bytecode-length (car e))))
            ;; ADAPTER: (name offset length) for translate-mvm-to-x64 — same
            ;; structs, string name.  Reverse-consed then reversed to preserve
            ;; the all-ir order (which is what fn-table indices track too).
            (setq ft-list (cons (list nm off len (function-info-arity (car e))) ft-list))
            (%lam-offsets-note-arity lam-offsets off (function-info-arity (car e)))
            (if (and (or (search "$$LAMBDA" nm) (search "$$CLOSURE" nm))
                     (not (eql off 0)))
                (puthash off lam-offsets t)
                (puthash off lam-offsets (%lam-offset-defun-tag (function-info-name (car e)))))))
        (list bc entry (reverse ft-list) fn-table rt-table lam-offsets)))))

(defvar *mvm-eval-nesting-saved* nil)

(defun %mvm-eval-forms-nested-in-static-build (forms)
  "MVM-EVAL-FORMS entered while a STATIC build is compiling (modus-sh
   --compile-uefi: a DEFCONSTANT initform, an EVAL-WHEN, anything that reaches
   EVAL mid-compile).  The nested compile goes through MVM-COMPILE-ALL, which
   SETQ-resets the compiler's SHARED globals — *mvm-gensym-counter* (every
   later gensym name, hence every baked name hash), *multi-shape-defuns*
   (replaced by the nested forms' empty table), *init-thunk-names*, the label
   counter (closure numbering) — and leaves *mvm-eval-runtime-p* /
   *mvm-emit-halves* T.  SBCL's EVAL does none of that on the host, so the
   host and in-image compiles of the same text diverged from the first such
   form (measured: 578 SET-NARGS-before-CALL and 453 LI-operand differences).
   Snapshot the lot, run, restore.  Lexical save + SETQ restore, not a special
   LET (unreliable in-image).  The ordinary runtime REPL path is untouched: it
   is only taken when *static-build-p* is T on entry."
  (let ((s-halves *mvm-emit-halves*) (s-rt *mvm-eval-runtime-p*) (s-static *static-build-p*)
        (s-gensym *mvm-gensym-counter*) (s-label *label-counter*) (s-mlabel *mvm-label-counter*)
        (s-thunks *init-thunk-names*) (s-multi *multi-shape-defuns*)
        (s-functions *functions*) (s-fntable *function-table*) (s-consttable *constant-table*)
        (s-unres *unresolved-calls*) (s-globals *globals*) (s-consts *constants*)
        (s-persist *e2-persist-defuns*) (s-pending *pending-flet-ir*)
        (s-ir *ir-buffer*) (s-tails *deferred-tails*) (s-cfn *current-function-name*)
        (s-temps *temp-reg-counter*) (s-fps *fp-reg-counter*)
        ;; The MACRO tables too — and SWAPPED for fresh ones, not just saved:
        ;; the nested compile's register-mvm-bootstrap-macros (runtime-eval
        ;; mode) registers IN-PACKAGE / DEFPACKAGE / DEFTYPE ... and in-image
        ;; those writes land in whatever table the global names, so a saved
        ;; reference alone would come back mutated (measured: 59 in-package
        ;; thunks the host never compiles).
        (s-mt *macro-table*) (s-mnt *macro-name-table*) (s-bmt *bootstrap-macro-template*)
        (s-hdt *hash-dispatch-table*) (s-clhs *clhs-standard-specials-hashes*)
        (s-memo *mexp-memo*) (s-memogc *mexp-memo-gc*)
        ;; W32 M1: the static build's COMPILE-TARGET is the CHILD's (modus-sh
        ;; --compile-riscv32 has a 30-bit one bound), but what EVAL compiles
        ;; here RUNS here, so it must be compiled for this machine: NIL.
        (s-ct *compile-target*))
    (setq *compile-target* nil)
    (setq *macro-table* (make-hash-table :test 'eql))
    (setq *macro-name-table* nil) (setq *bootstrap-macro-template* nil)
    (setq *hash-dispatch-table* nil) (setq *clhs-standard-specials-hashes* nil)
    (setq *mexp-memo* nil) (setq *mexp-memo-gc* -1)
    ;; And the nested eval is a RUNTIME eval, not part of the static build:
    ;; with *static-build-p* left T, compile-quote routes the form's own
    ;; string literals to the SERIALIZED constant table (:li-const idx), but
    ;; the interpreter resolves that index against the runtime pool, so
    ;; `#.(compute-name-hash "TYPEP")` hashed whatever object sat at that pool
    ;; index — every read-time hash in the image came back as the hash of IF
    ;; (measured under modus-sh --dump-mvm; correct from --eval).
    (setq *static-build-p* nil)
    (unwind-protect
        (%mvm-eval-forms-1 forms)
      (setq *mvm-emit-halves* s-halves) (setq *mvm-eval-runtime-p* s-rt) (setq *static-build-p* s-static)
      (setq *mvm-gensym-counter* s-gensym) (setq *label-counter* s-label) (setq *mvm-label-counter* s-mlabel)
      (setq *init-thunk-names* s-thunks) (setq *multi-shape-defuns* s-multi)
      (setq *functions* s-functions) (setq *function-table* s-fntable) (setq *constant-table* s-consttable)
      (setq *unresolved-calls* s-unres) (setq *globals* s-globals) (setq *constants* s-consts)
      (setq *e2-persist-defuns* s-persist) (setq *pending-flet-ir* s-pending)
      (setq *ir-buffer* s-ir) (setq *deferred-tails* s-tails) (setq *current-function-name* s-cfn)
      (setq *temp-reg-counter* s-temps) (setq *fp-reg-counter* s-fps)
      (setq *macro-table* s-mt) (setq *macro-name-table* s-mnt) (setq *bootstrap-macro-template* s-bmt)
      (setq *hash-dispatch-table* s-hdt) (setq *clhs-standard-specials-hashes* s-clhs)
      (setq *mexp-memo* s-memo) (setq *mexp-memo-gc* s-memogc)
      (setq *compile-target* s-ct))))

(defvar *in-image-build* nil
  "T while this image compiles an IMAGE (the builder CLI's %BUILDER-BUILD-IMAGE,
   mvm/builder.lisp), whose build runs with *STATIC-BUILD-P* NIL as SBCL's does.
   An EVAL reached mid-compile -- a target DEFMACRO's expander, a DEFCONSTANT
   initform -- must then leave the compiler as it found it, as under a static
   build: it SETQs *MVM-EVAL-RUNTIME-P* and *MVM-EMIT-HALVES* T, and the rest of
   the build compiled in runtime mode (arity checks, :LI-HALVES; the builder's
   own image differed from SBCL's by 1.8 MB).")

(defun mvm-eval-forms (forms)
  ;; *%SOLE-EVAL-FORM* (compiler.lisp): the one form, for the compiler's
  ;; DEFMACRO; SETQ and put back, as evaluations nest
  (let ((saved (and (boundp '*%sole-eval-form*) *%sole-eval-form*)))
    (setq *%sole-eval-form* (and (consp forms) (null (cdr forms)) (car forms)))
    (unwind-protect
         (if (or *static-build-p* (and (boundp '*in-image-build*) *in-image-build*))
             (%mvm-eval-forms-nested-in-static-build forms)
             (%mvm-eval-forms-1 forms))
      (setq *%sole-eval-form* saved))))

;;; ============================================================
;;; THE EVAL LOCK — one compiler at a time
;;; ============================================================
;;;
;;; The in-image compiler is process-wide state from end to end: the reused
;;; *MVM-EVAL-BUFFER*, the opcode and constant tables, *UWP-SEQ-COUNTER*, the
;;; E2 defun bookkeeping, the JIT's page and constant-vector globals.  Two
;;; threads compiling at once corrupt each other, and they DO compile at once:
;;; an interpreted closure is compiled on its FIRST CALL (%E2IC-COMPILE, through
;;; here), so workers started on closures from one toplevel form compile
;;; concurrently with each other and with main.  MEASURED (sb-thread's mutex
;;; section, with the thread root reporting escapes): a worker's interpreter
;;; hit `unknown opcode NIL' — bytecode copied out of the shared buffer while
;;; another thread was writing it.
;;;
;;; So compilation holds a RECURSIVE lock, and only compilation: the lock is
;;; dropped before the compiled code RUNS (%EVAL-LOCK-DROP-FOR-RUN at both run
;;; sites), because a run can block — a closure parked in CONDITION-WAIT holding
;;; the lock would stop the thread that must notify it from evaluating anything.
;;; It is NOT the runtime-table lock: that one moves allocation into a 64 KB
;;; slice of the lock arena, and a compile allocates far more than that.
;;;
;;; Inert until a program turns threads on (the gate at 0x10000DB8): one load
;;; and a branch.  Words: 0x10000EB0 lock, 0x10000EB8 owner (this thread's
;;; window self slot + 1, so main is 1), 0x10000EC0 depth.
(defun %eval-lock-me () (+ (mem-ref #x10000C30 :u32) 1))

(defun %eval-lock-wait ()
  "Give the core away once: sched_yield(2), syscall 24 on x86-64.  On bare metal no
   kernel is behind the instruction -- on x64 it is an illegal one (#UD), on AArch64 it
   halts the core -- so there it is the threads layer's BT-YIELD, as in THREAD-YIELD
   (net/sb-thread-shim.lisp).  Two threads of a bare desk that compiled at once, an SSH
   connection while the desk still started, ended so."
  (%layout-if :stw
    (syscall3 24 0 0 0)
    (cond ((fboundp 'bt-yield) (funcall 'bt-yield))
          ((fboundp '%bare-sync-arena) 0)
          (t (syscall3 24 0 0 0)))))

(defun %eval-lock-acquire ()
  "Take one level; returns the depth now held, or 0 with threads off."
  (if (eql (mem-ref #x10000DB8 :u32) 0)
      0
      (let ((me (%eval-lock-me)))
        (if (eql (mem-ref #x10000EB8 :u32) me)
            (progn (setf (mem-ref #x10000EC0 :u32) (+ (mem-ref #x10000EC0 :u32) 1))
                   (mem-ref #x10000EC0 :u32))
            (progn
              (loop
                (when (eql (xchg-mem (%conv-addr #x10000EB0) 1) 0) (return 0))
                ;; Somebody is compiling, which takes milliseconds: give the
                ;; core away rather than spin it.
                (%eval-lock-wait))
              (setf (mem-ref #x10000EB8 :u32) me)
              (setf (mem-ref #x10000EC0 :u32) 1)
              1)))))

(defun %eval-lock-release ()
  (let ((d (- (mem-ref #x10000EC0 :u32) 1)))
    (setf (mem-ref #x10000EC0 :u32) d)
    (when (eql d 0)
      (setf (mem-ref #x10000EB8 :u32) 0)
      (mfence)
      (setf (mem-ref #x10000EB0 :u64) 0))
    d))

(defun %eval-lock-drop-for-run ()
  "Before running compiled code: give back the level this call took."
  (if (and (not (eql (mem-ref #x10000DB8 :u32) 0))
           (eql (mem-ref #x10000EB8 :u32) (%eval-lock-me)))
      (%eval-lock-release)
      0))

(defun %mvm-eval-forms-1 (forms)
  (let ((%depth (%eval-lock-acquire))
        ;; FASL cache bookkeeping (mvm/fasl.lisp): nesting depth, and how many
        ;; OUTERMOST compiles the load loop's current form has made -- a form
        ;; is cached as a module only when that is exactly one.
        (%fd (if (integerp *fasl-depth*) *fasl-depth* 0))
        ;; an outer compile's "do not cache": a compile inside it (an expander's
        ;; first call) starts its own, and must not clear that one
        (%impure (and (boundp '*%mexp-impure*) *%mexp-impure*)))
    (setq *fasl-depth* (+ %fd 1))
    (when (and (integerp *fasl-outer*) (eql %fd (if (integerp *fasl-base*) *fasl-base* 0)))
      (setq *fasl-outer* (+ *fasl-outer* 1)))
    (unwind-protect
        (if (%mvm-on-main-thread-p)
            (%mvm-eval-forms-2 forms)
            (%mvm-eval-forms-worker forms))
      (setq *fasl-depth* %fd)
      (setq *%mexp-impure* %impure)
      ;; Still holding THIS call's level (the compile did not reach a run
      ;; site: an error, or an early exit) — give it back.
      (when (and (> %depth 0)
                 (eql (mem-ref #x10000EB8 :u32) (%eval-lock-me))
                 (>= (mem-ref #x10000EC0 :u32) %depth))
        (%eval-lock-release)))))

(defun %mvm-eval-forms-worker (forms)
  "%MVM-EVAL-FORMS-2 on a worker thread, with the compile's scratch state its own.
   The compiler keeps a compile's state in globals -- the IR being built, the
   pending FLET / LAMBDA bodies, the module's function and unresolved-call
   tables, the label and push-depth bookkeeping -- which on main hold MAIN's
   current module while it runs (a thread started from a form is started from
   inside that form's run).  A worker that compiled with them read main's
   pending bodies as its own and stored its IR into main's conses: the
   shared-store guard refused (SETF (CDR E)) in the module assembly, and
   (eval '(+ 1 2)) failed on every thread but main.  Here each starts EMPTY, as
   a fresh compile on main starts, in a binding of this thread's own (declared
   special: a compiled LET of a compiler global is otherwise lexical).

   AND THE MODULE IS INTERPRETED, NOT JIT-TRANSLATED.  The translator keeps
   its own state in globals (its error census among them), and a worker's
   module may hold literals of the worker's own quote pool, which the JIT's
   constant baking and constant vector read from the SHARED pool only."
  (let ((*jit-inhibit* t)
        (*functions* (make-hash-table :test (quote equal)))
        (*function-table* nil)
        (*constant-table* nil)
        (*unresolved-calls* (make-hash-table :test (quote equal)))
        (*pending-flet-ir* nil)
        (*init-thunk-names* nil)
        (*ir-buffer* nil)
        (*label-push-depths* nil)
        (*deferred-tails* nil)
        (*loop-exit-label* nil)
        (*block-labels* nil)
        (*tagbody-tags* nil)
        (*nonlocal-blocks* nil)
        (*nonlocal-tagbodies* nil)
        (*flet-self-exits* nil)
        (*in-loop-catch-wrap* nil)
        (*let-special-sites* nil)
        (*tagbody-emitted-labels* nil)
        (*fpd-hoisted* nil)
        (*current-function-name* nil)
        (*uwp-cleanups* nil)
        (*last-compiled-functions* nil))
    (declare (special *jit-inhibit* *functions* *function-table* *constant-table*
                      *unresolved-calls* *pending-flet-ir* *init-thunk-names* *ir-buffer*
                      *label-push-depths* *deferred-tails* *loop-exit-label*
                      *block-labels* *tagbody-tags* *nonlocal-blocks* *nonlocal-tagbodies*
                      *flet-self-exits* *in-loop-catch-wrap* *let-special-sites*
                      *tagbody-emitted-labels* *fpd-hoisted* *current-function-name*
                      *uwp-cleanups* *last-compiled-functions*))
    (%mvm-eval-forms-2 forms)))

(defun %mvm-forms-define-methods-p (forms)
  "True when FORMS is a DEFMETHOD or DEFGENERIC top-level form.  Such a form
   runs ONCE, so RETRY-ON-HOT would interpret it -- but the method function it
   makes is a lambda of this module, and an interpreted module's lambda stays
   an interpreter trampoline for every later call of the method.  JIT-EAGER
   never reaches it (it translates DEFUN modules only).  Measured on an
   operandi ACP server: jzon's WRITE-VALUE methods, interpreted, were most of
   every turn.  So these forms are translated on their first eval."
  (let ((f (if (and (consp forms) (null (cdr forms))) (car forms) forms)))
    (and (consp f)
         (symbolp (car f))
         (let ((n (symbol-name (car f))))
           (or (string= n "DEFMETHOD") (string= n "DEFGENERIC"))))))

(defvar *mvm-loop-scan-budget* 0 "Conses %MVM-FORMS-LOOP-P may still look at.")

(defun %mvm-loop-scan-args (l)
  (let ((hit nil))
    (do ((p l (cdr p))) ((or hit (atom p) (<= *mvm-loop-scan-budget* 0)) hit)
      (setq hit (%mvm-loop-scan (car p))))))

(defun %mvm-loop-scan (x)
  "True when the code X runs a looping operator; see %MVM-FORMS-LOOP-P."
  (when (and (consp x) (> *mvm-loop-scan-budget* 0))
    (setq *mvm-loop-scan-budget* (- *mvm-loop-scan-budget* 1))
    (let ((n (and (symbolp (car x)) (car x) (symbol-name (car x)))))
      (cond ((null n) (or (%mvm-loop-scan (car x)) (%mvm-loop-scan-args (cdr x))))
            ((member n '("DOTIMES" "DOLIST" "LOOP" "DO" "DO*" "TAGBODY" "PROG" "PROG*"
                         "DO-SYMBOLS" "DO-EXTERNAL-SYMBOLS" "DO-ALL-SYMBOLS")
                     :test (function string=))
             t)
            ;; only the body of FLET / LABELS / MACROLET runs now
            ((member n '("FLET" "LABELS" "MACROLET") :test (function string=))
             (and (consp (cdr x)) (%mvm-loop-scan-args (cddr x))))
            ((member n '("QUOTE" "FUNCTION" "LAMBDA") :test (function string=)) nil)
            (t (%mvm-loop-scan-args (cdr x)))))))

;;; A TOPLEVEL FORM THAT LOOPS runs once, and interpreted it is a hundred times slower or more
;;; than native: 5 us an iteration on i386.  A native tier translates it, runs it and gives its
;;; code area and constants back.  What a tier supplies: %NATIVE-SCRATCH-MARK, where its area and
;;; constants stand (NIL: no tier, or not on this thread); %NATIVE-SCRATCH-TRANSLATE, the
;;; module's functions, thunk and all, or NIL; %NATIVE-SCRATCH-RELEASE, back to a mark.
(declaim (overridable %native-scratch-mark %native-scratch-translate %native-scratch-release))
(defun %native-scratch-mark () nil)
(defun %native-scratch-translate (m) m nil)
(defun %native-scratch-release (mark) mark nil)

(defun %drop-native-consts (slots consts fill)
  "Let go of the pool constants in the vector CONSTS given slots from FILL on (a form's, once it
   has run); SLOTS is pool index -> slot.  Names' cells stay, and so do the slots: only the
   objects are released."
  (let ((mine nil))
    (maphash (lambda (idx slot) (when (>= slot fill) (push (cons idx slot) mine))) slots)
    (dolist (e mine)
      (remhash (car e) slots)
      (setf (svref consts (cdr e)) nil))))

(declaim (overridable %native-thunk-run))
(defun %native-thunk-run (forms bc entry ft-list fn-table rt-table lam-offsets)
  "A freshly compiled toplevel module run natively by a tier: (PRIMARY-VALUE), with
   *MVM-LAST-MV* set as MVM-INTERPRET leaves it, for a form that loops.  NIL: go on as before --
   no loop, no tier, or it refuses the module.  An error the running form signals propagates (the
   form is never re-run).  The code is given back when nothing of it can outlive the run: the
   module is the form's thunk alone, and nothing else was translated meanwhile."
  (let ((mark (and (%mvm-module-loops-p forms bc ft-list) (not (%jit-nested-p))
                   ;; before the mark: a surface installed now keeps its code
                   (progn (%jit-resolve-callees rt-table) (%native-scratch-mark)))))
    (when mark
      (let* ((fns (%native-scratch-translate
                   (list bc entry ft-list fn-table rt-table lam-offsets nil nil)))
             (th (cdr (assoc "%MVM-EVAL-THUNK" fns :test (function string=)))))
        (when th
          (let ((end (%native-scratch-mark)))
            (list (unwind-protect (%run-native-thunk th)
                    (when (and (null (cdr ft-list)) (equal end (%native-scratch-mark)))
                      (%native-scratch-release mark))))))))))

(defun %mvm-forms-loop-p (forms)
  "True when FORMS runs a loop NOW: a top-level form that is not a definition and
   whose code (not its quoted data, nor the bodies of the lambdas it only makes)
   holds a looping operator.  RETRY-ON-HOT interprets a form's first eval, and a
   top-level loop has no second eval -- there is no on-stack replacement -- so a
   (DOTIMES (I 3000000) ...) in a script ran interpreted to the end.  Such a form
   is translated on its first eval, like a lambda-bearing one.  A DEF... form only
   installs code, so it keeps RETRY-ON-HOT (a load's thousands of DEFUNs are why
   RETRY-ON-HOT exists).  But DEFPARAMETER, DEFVAR and DEFCONSTANT run their value
   form, and it alone is walked: passed over with the rest, four tables TI's sources
   fill in a LOOP over every character were 46 s of cortez's launch, interpreted.
   The walk stops after 4000 conses."
  (let* ((f (if (and (consp forms) (null (cdr forms))) (car forms) forms))
         (n (and (consp f) (symbolp (car f)) (car f) (symbol-name (car f)))))
    (when (and n (consp (cdr f)) (consp (cddr f))
               (member n '("DEFPARAMETER" "DEFVAR" "DEFCONSTANT") :test (function string=)))
      (setq *mvm-loop-scan-budget* 4000)
      (return-from %mvm-forms-loop-p (%mvm-loop-scan (caddr f))))
    (and n
         (not (and (>= (length n) 3) (string= (subseq n 0 3) "DEF")))
         (not (member n '("IN-PACKAGE" "DECLAIM" "PROCLAIM") :test (function string=)))
         (progn (setq *mvm-loop-scan-budget* 4000)
                (%mvm-loop-scan f)))))

(defun %mvm-module-loops-p (forms bc ft-list)
  "Does running FORMS, compiled to BC, loop?  From the source; a module replayed from the compile
   cache or a pea comes without it (FORMS is NIL), and then from the thunk's bytecode: a branch
   backward.  Asked of the source alone, a script's loop ran native the first time and
   interpreted, 500 times slower, every time after."
  (if (null forms)
      (let ((e (assoc "%MVM-EVAL-THUNK" ft-list :test (function string=))))
        (and e (bytecode-loops-p bc (second e) (+ (second e) (third e)))))
      (%mvm-forms-loop-p forms)))

;;; The second half of a fresh MVM-EVAL-FORMS: publish the module's toplevel
;;; DEFUNs (trampolines, JIT-EAGER registration), store it in the in-memory
;;; compile cache, and run it.  A function of its own so a module that did NOT
;;; come from the compiler -- one replayed from the FASL cache (mvm/fasl.lisp)
;;; -- goes through exactly the same steps.  FT-LIST is in REVERSE source
;;; order, as the compiler builds it: (name offset length) per module function.
;;; THE BYTES OF A NATIVE MODULE.  The native 68k tier translates a module from
;;; the instructions the encoder captured (*INSN-SINK*), never from its bytes,
;;; and encoding them was ~15% of a DEFUN on the Mac: the opcode lookup, the
;;; byte stores, and on a 30-bit tower a bignum shift for every 32-bit
;;; immediate.  So a DEFUN module emitted with the sink on gets NO bytes
;;; (mvm.lisp *INSN-NO-BYTES*), only its eval thunk's, which is interpreted.
;;; The rest are made from the captured instructions (%BC-FILL-FROM-INSNS: a
;;; captured instruction re-encodes to exactly its bytes) the moment anything
;;; could read them -- the DEFUN hook declined or fell back to the threaded JIT,
;;; the thunk calls into its module, a FASL records it, the eval cache keeps it,
;;; %N68-DECODE -- and once the module is native and nothing can, it never is.
;;; *BC-ELIDED* is (BC . INSNS) while BC's bytes are missing.
(defvar *bc-elided* nil)
(defvar *bc-elide-off* nil "T: always encode the bytes.")
(defvar *bc-elide-verify* nil
  "T: encode every module's bytes as before AND rebuild them from the captured
   instructions; a difference is counted in *BC-ELIDE-MISMATCHES*.")
(defvar *bc-elide-mismatches* nil)
(defvar *bc-elide-saved* 0 "CENSUS: modules that never needed their bytes.")

(defun %bc-elide-p ()
  (not (or (and (boundp (quote *bc-elide-off*)) *bc-elide-off*)
           (and (boundp (quote *bc-elide-verify*)) *bc-elide-verify*))))

(defun %bc-ensure-bytes (bc)
  "BC's bytes, all of them, if they were elided.  BC."
  (let ((e *bc-elided*))
    (when (and (consp e) (eq (car e) bc))
      (setq *bc-elided* nil)
      (%bc-fill-from-insns bc (cdr e) 0 (length bc))))
  bc)

(defun %bc-thunk-calls-module-p (insns entry ft-list)
  "Does the eval thunk at ENTRY call, or take the address of, a function of
   its own module?  Then interpreting it runs that function's bytes."
  (let ((end entry))
    (dolist (f ft-list) (when (eql (second f) entry) (setq end (+ entry (third f)))))
    (dolist (i insns nil)
      (when (and (>= (first i) entry) (< (first i) end))
        (let ((op (second i)))
          (when (or (eql op +op-call+) (eql op +op-tailcall+) (eql op +op-fn-addr+))
            (let ((operand (if (eql op +op-fn-addr+) (second (third i)) (first (third i)))))
              (when (and (integerp operand) (< operand #x40000000))
                (return t)))))))))

(defun %bc-elide-settle (bc native-p entry ft-list keep)
  "After the DEFUN hook: BC's missing bytes are made unless its module went
   NATIVE-P and nothing will interpret it (KEEP: the eval cache will)."
  (let ((e *bc-elided*))
    (when (and (consp e) (eq (car e) bc))
      (if (or keep (not (eq native-p t))
              (%bc-thunk-calls-module-p (cdr e) entry ft-list))
          (%bc-ensure-bytes bc)
          (progn
            (setq *bc-elided* nil)
            (setq *bc-elide-saved* (+ (if (integerp *bc-elide-saved*) *bc-elide-saved* 0) 1)))))))

(defun %bc-elide-verify (bc insns)
  (let ((copy (make-array (length bc) :element-type (quote (unsigned-byte 8)))))
    (%bc-fill-from-insns copy insns 0 (length bc))
    (unless (equalp copy bc)
      (setq *bc-elide-mismatches*
            (cons (let ((k (mismatch copy bc))) (list (length bc) k))
                  *bc-elide-mismatches*)))))

(defun %mvm-eval-publish-and-run (forms bc entry ft-list fn-table rt-table
                                  lam-offsets persist-names %lam-bearing %cacheable)
            ;; WS3 def persistence: install each top-level user DEFUN as a
  ;; re-entrant interp trampoline in BOTH global function tables —
  ;; *symbol-function-table* by NAME (the mvm-eval native-call bridge's
  ;; %mvm-resolve-runtime-fn key) and *native-sym-function-table* by
  ;; HASH (symbol-function / funcall key).  The trampoline closes over
  ;; BC so the module bytecode stays GC-alive; fn-table + lam-offsets
  ;; are fully built by now; env = NIL (a top-level defun captures
  ;; nothing).  A later (mvm-eval …) call OR the tree-walker now resolves f.
  ;; A form that defines functions is not cached, whatever its head (a PROGN, a macro of the
  ;; user's): a hit runs the module and defines nothing, so the same text evaluated again
  ;; after an FMAKUNBOUND left its functions undefined.
  (when persist-names (setq %cacheable nil))
  (when persist-names
    (dolist (e (reverse ft-list))
      (let ((pn (car e)))
        (when (member pn persist-names :test (function string=))
          ;; WS5 #222 REDEFINITION INVALIDATION.  This is the ONLY
          ;; point at which PN's PREVIOUS binding is still visible —
          ;; the puthash below overwrites it, and by the time
          ;; %jit-install-native-fns runs (after the page is built)
          ;; the old value is already gone.  If the previous binding
          ;; was NATIVE code (tag nibble 3 — either build-time or a
          ;; #222 install), some exec page in *jit-page-cache* may
          ;; have BAKED that address into a `movabs rax, imm64; call
          ;; rax` site, and re-running that cached page would silently
          ;; call the SUPERSEDED definition.  Drop the whole page
          ;; cache so every cached module re-translates and
          ;; re-relocates against the new definition.
          ;;
          ;; This must happen even when the NEW definition ends up
          ;; being only a trampoline (a const-bearing body, or a
          ;; module whose relocation failed): the stale cached page
          ;; still holds the OLD native address and would keep
          ;; calling it — the first redefinition bug this feature
          ;; produced (`(defun f …)` twice, then the SAME call form
          ;; text, returned the second definition's answer for the
          ;; third definition).  A FIRST definition never invalidates
          ;; anything: no page can have baked an address for a name
          ;; that did not previously resolve to native code, so
          ;; loading a library pays nothing here.
          (let ((%prev (%mvm-resolve-runtime-fn pn)))
            (when (and %prev *jit-page-cache*
                       (eql (logand (%val->word %prev) 15) 3))
              (clrhash *jit-page-cache*)))
          ;; JIT-EAGER: remember this module so the DEFUN can be
          ;; compiled native later without re-evaluating anything.
          (%jit-register-module persist-names bc entry ft-list
                                fn-table rt-table lam-offsets)
          (let ((tramp (%mvm-make-defun-trampoline
                         pn bc fn-table rt-table
                         (cadr e)
                         lam-offsets)))
            ;; puthash signature is (KEY HT VALUE) — store the
            ;; trampoline as the VALUE under PN / its name-hash.  (The
            ;; earlier `(puthash pn tramp <table>)` had HT and VALUE
            ;; swapped, so the closure was treated as the hash table and
            ;; nothing was actually stored — every later resolve of PF
            ;; returned NIL, so the trampoline never ran.)
            (%jit-note-trampoline pn tramp)
            (when (boundp (quote *symbol-function-table*))
              (%jit-fnaddr-thunk-invalidate pn)
              (%fn-code-forget pn)
              (puthash pn *symbol-function-table* tramp))
            (when (boundp (quote *native-sym-function-table*))
              (puthash (compute-name-hash pn)
                       *native-sym-function-table* tramp))))))
    ;; RUNTIME DEFUN HOOK: a backend that compiles a runtime DEFUN when it is
    ;; defined (the 68k threaded JIT, mvm/jit-68k.lisp) overrides it.
    ;; A module with no bytes keeps none only when the hook made it native and
    ;; nothing will interpret it: see THE BYTES OF A NATIVE MODULE.
    (%bc-elide-settle bc (%runtime-defun-hook persist-names) entry ft-list %cacheable))
  (when %cacheable (%bc-ensure-bytes bc))
  ;; PERF Round 2: cache the compiled module for these forms so a
  ;; later mvm-eval of the same forms skips the whole compile.  bc is a
  ;; fresh copy (mvm-buffer-used-bytes), safe despite buffer reuse.
  (when (and %cacheable
             (not *%mexp-impure*)
             ;; OFF-MAIN, DO NOT CACHE — the tuple below was
             ;; allocated in THIS thread's region during the
             ;; compile, and the cache is region-0-reachable.
             ;; Measured as EXACTLY the last remaining
             ;; region-0 -> worker reference after the CL:INTERN
             ;; lock+copy fix.  See %MVM-ON-MAIN-THREAD-P.
             (%mvm-on-main-thread-p))
    (when (or (null *mvm-eval-cache*)
              (>= (hash-table-count *mvm-eval-cache*) (%mvm-eval-cache-limit)))
      (setq *mvm-eval-cache* (make-hash-table :test (quote equal))))
    (setf (gethash (%eval-cache-key forms) *mvm-eval-cache*)
          ;; WS4-S5b: ft-list inserted at index 2 (see %mvm-eval-run-tuple
          ;; layout comment).  reverse → source order (fn-table order).
          ;; FORMS rides at index 6 so a hit can check its literals are
          ;; the SAME objects (%mvm-literals-same-p).
          ;; and index 7 the macro-definitions epoch it was compiled under.
          (list bc entry (reverse ft-list) fn-table rt-table lam-offsets forms %cacheable)))
  ;; Conditions PROPAGATE (see %mvm-eval-run-tuple): production EVAL
  ;; must let an error signalled by the form reach the caller's
  ;; handler-case instead of returning (:interp-err e) as a value.
  ;; The RESULT is wrapped when it is an in-module #x52 lambda
  ;; closure (see %mvm-wrap-escaping-result) so `(eval '#'(lambda
  ;; ...))` hands back a natively-funcallable, per-call-distinct
  ;; function object.
  ;; MULTIPLE VALUES propagate — same *mvm-last-mv* + values-list
  ;; re-emission as %mvm-eval-run-tuple (see the comment there).
  ;; *e2-active-defun-names* = persist-names for the duration of the
  ;; run so fmakunbound honors source order vs the pre-run defun
  ;; installation (see the defvar).  Lexical-save + setq-restore
  ;; (nested mvm-eval during the run saves/restores its own).
  ;; THE COMPILE IS OVER: drop the eval lock before running (see
  ;; THE EVAL LOCK).
  (%eval-lock-drop-for-run)
  (let* ((%adn-saved *e2-active-defun-names*)
         ;; WS5 #203: the re-execution guard, same as in
         ;; %mvm-eval-run-tuple.  THIS is the site the doubling was
         ;; measured at (a top-level form calling a runtime-defined
         ;; function): the old `(t (c) ...interpret...)` answered a
         ;; condition raised AFTER the form's side effects had already
         ;; run by re-running the whole form.  Lexical-save +
         ;; setq-restore, matching %adn-saved directly above.
         (%jnr-saved *jit-native-ran*)
         (%jif-saved *jit-infra-fallback*)
         (%prim (progn
                  (setq *e2-active-defun-names* persist-names)
                  (setq *jit-native-ran* nil)
                  (setq *jit-infra-fallback* nil)
                  ;; A BACKEND'S OWN NATIVE RUN of a looping form (the 68k
                  ;; native tier, jit-68k.lisp): (PRIMARY) when it ran it,
                  ;; NIL to go on as below.
                  (let ((%nt (or (%native-thunk-run forms bc entry ft-list fn-table
                                                    rt-table lam-offsets)
                                 ;; this JIT's lambdas wait for their first call
                                 (let ((%lz (and %lam-bearing (null persist-names)
                                                 (%jit-lazy-thunk bc entry ft-list fn-table
                                                                  rt-table lam-offsets))))
                                   (when %lz
                                     ;; the form's own code from here: its conditions
                                     ;; are the user's (see *JIT-NATIVE-RAN*)
                                     (setq *jit-native-ran* t)
                                     (prog1 (list (%run-native-thunk %lz))
                                       (unless %cacheable (%lazy-form-done bc))))))))
                    (if %nt
                        (car %nt)
                  ;; WS4-S5b: JIT when enabled, interpret-fallback on a
                  ;; SETUP failure (page-build fail / unsupported) or
                  ;; the MV out-of-range residual — but NOT on a user condition
                  ;; raised once native code is running.
                  ;; %jit-active-p honors *jit-inhibit* (Class 3).
                  ;; RETRY-ON-HOT: with *jit-hot-only* (default T), a
                  ;; form's FIRST eval (this fresh-compile / cache-MISS
                  ;; path) INTERPRETS; it is JIT'd only when eval'd AGAIN,
                  ;; via the cache-HIT run-tuple path above (~2247), which
                  ;; stays gated on %jit-active-p alone.  One-shot LOAD
                  ;; forms (never re-eval'd; DEFUNs aren't even cacheable)
                  ;; thus never pay JIT translation — fast loading — while
                  ;; repeated forms go native on the second run.
                  ;;
                  ;; LAMBDA-BEARING FORMS SKIP RETRY-ON-HOT.  A one-shot
                  ;; form is not one-shot CODE when it builds a closure
                  ;; that outlives it: a DEFMETHOD's method function, a
                  ;; DEFPARAMETER of a lambda, a hook pushed onto a list.
                  ;; Interpreted, each of those is a trampoline that
                  ;; re-enters mvm-interpret on EVERY call -- 3 us, against
                  ;; 0.005 us native -- and no later pass revisits it:
                  ;; %JIT-EAGER-ALL rebuilds DEFUN modules, and the form
                  ;; that made the closure never runs again.  Measured on
                  ;; warp's media player: every method body in the app
                  ;; interpreted, a generic call 4.5 us, and a 40-row
                  ;; layout 24 ms a frame.  So a module that compiled a
                  ;; lambda body is JIT'd on its first run; if the page
                  ;; cannot be built it interprets exactly as before.
                  (if (and (%jit-active-p)
                           (or (not (%jit-hot-only-p))
                               %lam-bearing
                               (%mvm-forms-define-methods-p forms)
                               (%mvm-module-loops-p forms bc ft-list)))
                      (handler-case
                          (%mvm-eval-jit-run bc entry (reverse ft-list)
                                          fn-table rt-table lam-offsets nil
                                          persist-names)
                        (t (c)
                         ;; A THROW in flight goes on -- see %MVM-EVAL-RUN-TUPLE.
                         (when *catch-active*
                           (setq *jit-native-ran* %jnr-saved)
                           (setq *jit-infra-fallback* %jif-saved)
                           (setq *e2-active-defun-names* %adn-saved)
                           (%hc-longjmp))
                           (let ((%ran *jit-native-ran*)
                                 (%infra *jit-infra-fallback*))
                             (setq *jit-native-ran* %jnr-saved)
                             (setq *jit-infra-fallback* %jif-saved)
                             (if (and %ran (not %infra) (%condition-p c))
                                 ;; User condition, after side effects
                                 ;; began → propagate, never re-run.
                                 (progn
                                   (setq *e2-active-defun-names* %adn-saved)
                                   (setq *jit-resignal-count*
                                         (if *jit-resignal-count*
                                             (+ 1 *jit-resignal-count*) 1))
                                   (error c))
                                 (progn
                           (when (and %ran (not %infra))
                             (setq *jit-r-native-escape*
                                   (if *jit-r-native-escape*
                                       (+ 1 *jit-r-native-escape*) 1)))
                           (setq *jit-fallback-count*
                                 (if *jit-fallback-count* (+ 1 *jit-fallback-count*) 1))
                           (%mvm-wrap-escaping-result
                             (mvm-interpret bc :entry-point entry
                                            :function-table fn-table
                                            :runtime-table rt-table
                                            :return-raw nil
                                            :lambda-offsets lam-offsets)
                             bc fn-table rt-table lam-offsets))))))
                      (let ((%nt (and %lam-bearing (null persist-names)
                                      (%runtime-form-native bc entry ft-list fn-table
                                                            rt-table lam-offsets))))
                        (if %nt
                            ;; the form's own code from here: its conditions
                            ;; are the user's (see *JIT-NATIVE-RAN*)
                            (progn (setq *jit-native-ran* t)
                                   (prog1 (%run-native-thunk %nt)
                                     (unless %cacheable (%lazy-form-done bc))))
                            (%mvm-wrap-escaping-result
                              (mvm-interpret bc :entry-point entry :function-table fn-table
                                             :runtime-table rt-table :return-raw nil
                                             :lambda-offsets lam-offsets)
                              bc fn-table rt-table lam-offsets))))))))
         (%mv *mvm-last-mv*)
         ;; Cleared as soon as latched — see the sibling seam above.
         (%mvclr (setq *mvm-last-mv* nil)))
    (setq *e2-active-defun-names* %adn-saved)
    ;; WS5 #203: restore the guard flags on the SUCCESS path too, or a
    ;; completed native run leaves *jit-native-ran* set and the NEXT
    ;; form's handler re-signals a setup failure it should have
    ;; quietly interpreted.  After %mv is latched, as above.
    (setq *jit-native-ran* %jnr-saved)
    (setq *jit-infra-fallback* %jif-saved)
    (if %mv
        (if (eql (car %mv) 0)
            (values)
            (values-list (cons %prim (cdr %mv))))
        %prim)))

(defvar *%unit-defined* nil
  "Inside a compilation unit, the function-name strings its compiles DEFINED
   (each module's FT-LIST names): COMPILE-FILE compiles a DEFUN without running
   it, so at the unit's end its name is not FBOUNDP yet, and is still not
   undefined.")

(defvar *%deferred-undefined* :off
  "Inside WITH-COMPILATION-UNIT (and COMPILE-FILE, which is one), the names the
   unit's compiles called while they were undefined, (SYMBOL . KEY) most recent
   first; :OFF outside.  As SBCL: a forward reference to a function a later form of the
   unit defines is not worth a warning, so the unit says at its END which of
   them are still undefined.  Main thread only, as *%CALL-NAMES*.")

(defun %warn-undefined-function (sym)
  "SBCL's warning for SYM, or for (SETF NAME) when SYM is the SET-NAME a SETF
   fallback calls (%SETF-FALLBACK-PLACE): what the source wrote."
  (let ((place (%setf-fallback-place sym)))
    (warn (make-condition 'modus.runtime::simple-style-warning
                          :format-control "undefined ~(~A~): ~S"
                          :format-arguments (list :function (if place (list 'setf place) sym))))))

(defun %call-defined-p (sym)
  "SYM can be called: FBOUNDP, or a SETF fallback's SET-NAME whose (SETF NAME)
   stands -- the one the fallback calls instead."
  (or (fboundp sym)
      (let ((place (%setf-fallback-place sym)))
        (and place (%find-setf-function place) t))))

(defun %name-key-in-p (key names)
  "KEY (a call key, maybe package-qualified) or its bare name among NAMES, the
   name strings of compiled functions."
  (let ((bare (%fn-key-unqualify key)))
    (dolist (f names nil)
      (when (or (equal f key) (and bare (equal f bare)))
        (return t)))))

(defun %warn-undefined-calls (outer ft-list)
  "Before an EVAL'd form runs: a STYLE-WARNING for each global function it calls
   that is neither defined nor defined by the form itself, shaped as SBCL's --
   format arguments (:FUNCTION name) -- since that is what a caller listening
   for it reads.  Inside a compilation unit the names are kept for its end
   instead (*%DEFERRED-UNDEFINED*).  OUTER is the enclosing compile's list, put
   back first: a handler may EVAL, and a nested compile starts its own.
   FT-LIST is the module's compiled functions, (NAME-STRING ...) each: the
   form's own DEFUNs, which are not FBOUNDP until it runs.  Not *FUNCTIONS*,
   which also holds an entry for every name the form merely CALLS.

   Why it exists: a compiled call to a name that is not yet a MACRO stays a
   call when the macro arrives, so (ONCE-ONLY (X) ...) in a macro defined before
   ONCE-ONLY evaluated (X) at every expansion.  SBCL says so as it compiles, and
   a loader that fetches definitions on demand (cortez) fetches the macro and
   compiles again; this image said nothing, and the call failed at run time on
   the macro's first argument instead (\"The function COND-FORM is undefined\")."
  (let ((names *%call-names*) (seen nil) (defined (mapcar #'car ft-list)))
    (setq *%call-names* outer)
    (when (listp *%deferred-undefined*)
      (setq *%unit-defined* (append defined *%unit-defined*)))
    (when (consp names)
      (dolist (e (reverse names))
        (let ((sym (car e)))
          (unless (or (member sym seen :test #'eq)
                      (%call-defined-p sym)
                      (%name-key-in-p (cdr e) defined)
                      ;; a DEFSTRUCT's slot initform (%DS-CLOSURE-INITFORMS): its DEFUN is in the
                      ;; same form, ahead of the constructor -- nested in a LET it is not in FT-LIST
                      (and (symbolp sym) (> (length (symbol-name sym)) 8)
                           (string= (subseq (symbol-name sym) 0 8) "%DSINIT-")))
            (setq seen (cons sym seen))
            (if (listp *%deferred-undefined*)
                (setq *%deferred-undefined* (cons e *%deferred-undefined*))
                (%warn-undefined-function sym))))))))

(defun %call-with-compilation-unit (thunk override)
  "WITH-COMPILATION-UNIT: THUNK's values, and at the end of the OUTERMOST unit
   (or of one asked to OVERRIDE) a warning for each name its compiles called
   that is still undefined then.  Only on a normal exit: an unwound unit's
   forward references were never given their chance to be defined."
  (if (or (not (%mvm-on-main-thread-p))
          (and (listp *%deferred-undefined*) (not override)))
      (funcall thunk)
      (let ((outer *%deferred-undefined*) (outer-defined *%unit-defined*) (done nil))
        (setq *%deferred-undefined* nil)
        (setq *%unit-defined* nil)
        (unwind-protect
             (multiple-value-prog1 (funcall thunk) (setq done t))
          (let ((names (reverse *%deferred-undefined*)) (defined *%unit-defined*) (seen nil))
            (setq *%deferred-undefined* outer)
            (setq *%unit-defined* outer-defined)
            (when done
              (dolist (e names)
                (let ((sym (car e)))
                  (unless (or (member sym seen :test #'eq) (%call-defined-p sym)
                              (%name-key-in-p (cdr e) defined))
                    (setq seen (cons sym seen))
                    (%warn-undefined-function sym))))))))))

(defun %mvm-eval-forms-2 (forms)
  (let ((%fslot nil) (%ftaint0 nil) (%calls-outer :off))
  ;; In-image: emit integer literals as fixnum-safe :li-halves (set the GLOBAL,
  ;; not a let-binding — compiled LET of a special may not establish a dynamic
  ;; binding the compiler's compile-integer reads).  Native builds never call
  ;; mvm-eval-forms, so the global stays NIL there.
  (setq *mvm-emit-halves* t)
  ;; Mark in-image runtime compilation so mvm-compile-toplevel routes package
  ;; side-effecting forms (DEFPACKAGE) to their runtime impl instead of the
  ;; build-time no-op.  setq (not let): compiled let of a special is unreliable
  ;; in-image (same reason as *mvm-emit-halves* above).  Native builds never
  ;; call mvm-eval-forms, so the global stays NIL at build time.
  (setq *mvm-eval-runtime-p* t)
  ;; The UNWIND-PROTECT bookkeeping the compiler keeps in two defvars must
  ;; hold real values.  Images that never run INIT-ALL-GLOBALS (the ANSI gate
  ;; runners) left them uninitialised, so a lexical RETURN-FROM out of an
  ;; UNWIND-PROTECT in EVAL'd code saw no cleanup to run and skipped it.
  ;; Only repaired when invalid, so a nested compile keeps the outer state.
  (unless (and (boundp '*uwp-seq-counter*) (integerp *uwp-seq-counter*))
    (setq *uwp-seq-counter* 0))
  (unless (and (boundp '*uwp-cleanups*) (listp *uwp-cleanups*))
    (setq *uwp-cleanups* nil))
  ;; LAZY opcode-table init.  encode-instruction (mvm.lisp) reads *opcode-table*
  ;; for each instruction's operand spec during Pass-2 emit; with a NIL table
  ;; (the ANSI image skips init-all-globals, so the defparameter init thunk
  ;; never ran) every operand is silently DROPPED → corrupt bytecode → garbage
  ;; result.  Create + populate here, on first mvm-eval use, NOT at boot: a
  ;; permanent populated *opcode-table* GC root shifts GC timing enough to
  ;; surface a latent crash elsewhere (GET-INTERNAL-RUN-TIME.2 / 0xDEAD0004),
  ;; and mvm-eval is dead code until the WS3 flip, so lazy keeps the normal image's
  ;; live set identical to baseline.  Skips when already populated (the generic
  ;; image, or a 2nd mvm-eval call).  NB %populate-opcode-table's `setf gethash`
  ;; no-ops on a NIL table, so the table MUST be created first.
  (unless (or (simple-vector-p *opcode-spec-vec*)
              (and *opcode-table* (> (hash-table-count *opcode-table*) 0)))
    (setq *opcode-table* (make-hash-table :test (quote eql)))
    (%populate-opcode-table))
  ;; FASL cache replay (mvm/fasl.lisp): a module rebuilt from the cache arrives
  ;; as (%FASL-MODULE-MARKER prepared) and runs with no compile at all.
  (when (and (consp forms) (null (cdr forms)) (consp (car forms))
             (eq (car (car forms)) '%fasl-module-marker))
    (%eval-lock-drop-for-run)
    (return-from mvm-eval-forms (%fasl-run-prepared (cadr (car forms)))))
  ;; FASL cache record: the load loop's current form takes its slot at its
  ;; FIRST outermost compile (nested evals -- macroexpanders -- never do).
  (setq %fslot (and *fasl-slot*
                    (eql *fasl-depth* (+ (if (integerp *fasl-base*) *fasl-base* 0) 1))
                    (eql *fasl-outer* 1)
                    *fasl-slot*))
  (when %fslot (setq *fasl-slot* nil) (setq *fasl-effects* (list nil)))
  (setq %ftaint0 *fasl-taint*)
  ;; PERF Round 2 (compile-caching): if these FORMS are cacheable (no side-
  ;; effecting DEF*) and already compiled, re-interpret the cached module and
  ;; skip the whole compile pipeline.  Checked BEFORE the big let so a hit pays
  ;; none of the setup/hash-alloc cost either.
  ;; Not for COMPILE-FILE's own compile of a toplevel form (mvm/fasl.lisp): a
  ;; hit would RUN the form, and record nothing.
  ;; %CACHEABLE is the macro-definitions epoch the compile starts under (see
  ;; *MACRO-DEFS-EPOCH*), or NIL: an entry is only the form's meaning while no
  ;; macro has been defined, redefined or removed since it was compiled.
  (let ((%cacheable (and (not *mvm-eval-no-cache*)
                         (> (%mvm-eval-cache-limit) 0)
                         (not (and *fasl-compile-only* (%fasl-compile-only-here-p)))
                         (%mvm-eval-cacheable-p forms)
                         (or *macro-defs-epoch* 0))))
    (when %cacheable
      (unless *mvm-eval-cache*
        (setq *mvm-eval-cache* (make-hash-table :test (quote equal))))
      (let ((%hit (gethash (%eval-cache-key forms) *mvm-eval-cache*)))
        (when (and %hit (eql (nth 7 %hit) %cacheable)
                   (%mvm-literals-same-p (nth 6 %hit) forms))
          (%eval-lock-drop-for-run)
          (return-from mvm-eval-forms (%mvm-eval-run-tuple %hit)))))
  (setq *%mexp-impure* nil)
  (when (%mvm-on-main-thread-p)
    (setq %calls-outer *%call-names*)
    (setq *%call-names* nil))
  (let ((*functions* (make-hash-table :test (quote equal)))
        (*function-table* nil)
        (*constant-table* nil)
        (*label-counter* 0)
        (*unresolved-calls* (make-hash-table :test (quote equal)))
        (*macro-table* (make-hash-table :test (quote eql)))
        (*%local-macros* nil)
        (*globals* (make-hash-table :test (quote eql)))
        (*constants* (make-hash-table :test (quote eql)))
        (*loop-exit-label* nil)
        (*block-labels* nil)
        (*tagbody-tags* nil)
        (*ir-push-depth* 0)
        (*label-push-depths* nil)
        (*pending-flet-ir* nil)
        (*init-thunk-names* nil)
        (all-ir nil)
        (buf nil)
        (global-offset 0)
        (entry nil)
        (rt-table (make-hash-table))
        (rt-next #x40000000)
        ;; WS3 def persistence: names of top-level user DEFUNs in FORMS.  Each is
        ;; compiled as a real module function and, after the module builds,
        ;; installed as a re-entrant interp trampoline in the global function
        ;; tables — so a LATER (mvm-eval …) call OR the tree-walker can call it.
        ;; Without this every (mvm-eval '(defun f …)) discarded f (closed-world
        ;; module), so no multi-form program (asdf/load/REPL) could run on mvm-eval.
        ;; Computed AFTER register-mvm-bootstrap-macros (below) via
        ;; %e2-scan-persist, which sees through EVAL-WHEN / PROGN / LOCALLY
        ;; AND macro wrappers (with-upgradability) — see its docstring.
        (persist-names nil))
    (declare (special *%local-macros* *init-thunk-names*))   ; #248: per unit in-image too
    (register-mvm-bootstrap-macros)
    ;; WS3 def persistence pre-scan.  Runs with *macro-table* freshly populated
    ;; (bootstrap macros) so %e2-scan-persist's macroexpand-1-mvm sees the same
    ;; macro environment the compile loop below will; runtime user macros
    ;; resolve through the *mvm-eval-runtime-p* fallback.
    (dolist (f forms)
      (setq persist-names (%e2-scan-persist f persist-names 0)))
    ;; Split: last form is the expression; preceding forms are definitions.
    ;; A TRAILING defun is moved into the module definitions (so it gets a real
    ;; module function + offset to install a trampoline for) and the thunk
    ;; returns its NAME (matching real defun's value), instead of being wrapped
    ;; as a nested defun that compiles in-module and yields NIL.
    (let* ((rforms (reverse forms))
           (last-form (car rforms))
           (last-defun-p (and (consp last-form) (%e2-defun-head-p (car last-form))
                              (symbolp (cadr last-form))))
           (over (%defuns-over-macros forms))
           (expr (let ((e (if last-defun-p (list (quote quote) (cadr last-form)) last-form)))
                   (if over (cons (quote progn) (append over (list e))) e)))
           (defs (if last-defun-p forms (reverse (cdr rforms))))
           (toplevel (append defs (list (list (quote defun) (quote %mvm-eval-thunk) nil expr))))
           ;; REENTRANCY: a NESTED mvm-eval during this compile loop (the toplevel
           ;; DEFMACRO handler's expander eval, build-macrolet-expander,
           ;; DEFCONSTANT value eval) re-enters mvm-eval-forms, which clears and
           ;; consumes *e2-persist-defuns* — clobbering the outer call's
           ;; accumulated names.  Save the current value in a LEXICAL here and
           ;; restore it after the union below, so each nesting level sees only
           ;; its own recordings.  (Explicit save+setq+restore, NOT a let of
           ;; the special — compiled let of a special is unreliable in-image.)
           (%e2pd-saved *e2-persist-defuns*)
           ;; Task #244.  Same reentrancy discipline as %E2PD-SAVED: publish
           ;; THIS module's pre-scanned defun names for compile-function-ref's
           ;; forward-reference test (%e2-fn-in-module-p), and put the
           ;; enclosing call's list back when the compile loop is done.
           (%e2md-saved *e2-module-defuns*))
      ;; Compiler-recorded persistence: clear the global BEFORE the compile
      ;; loop; the toplevel DEFUN handler pushes every toplevel-context defun
      ;; name (post-macroexpansion) onto it.  setq, not let (compiled let of
      ;; a special is unreliable in-image — see *mvm-emit-halves*).
      (setq *e2-persist-defuns* nil)
      (setq *%defun-deferred* nil)
      ;; Task #244: publish the pre-scanned module defun names for the
      ;; duration of the compile loop, so `#'LATER-FN' inside an EARLIER
      ;; function of this same module is recognised as in-module and
      ;; materialised as a closure instead of escaping as a raw offset.
      (setq *e2-module-defuns* persist-names)
      (dolist (f toplevel)
        (let ((result (%host-compile-toplevel f)))
          (cond
            ((null result) nil)
            ((and (consp result) (eq (car result) :multi-result))
             (dolist (sub (cdr result))
               (when (and (car sub) (cdr sub))
                 (setq all-ir (cons (cons (car sub) (cdr sub)) all-ir)))))
            (t (when (and (car result) (cdr result))
                 (setq all-ir (cons (cons (car result) (cdr result)) all-ir)))))))
      ;; Drain *pending-flet-ir*: captureless lambdas, flet/labels bodies, and
      ;; nested defuns register their (info . ir) here instead of returning it
      ;; from mvm-compile-toplevel.  Without emitting these, a `#'(lambda ...)`
      ;; (funcall lambda) would resolve its li-func to an UN-OFFSET function and
      ;; jump to bytecode 0 → infinite recursion.  Append so they get Pass-1
      ;; offsets and Pass-2 bytecode like any other function.
      (dolist (pend *pending-flet-ir*)
        (when (and (consp pend) (car pend) (cdr pend))
          (setq all-ir (cons pend all-ir))))
      (setq all-ir (reverse all-ir))
      ;; Size-aware gc-checks, as the image build has them (FUSE-GC-CHECKS): before
      ;; anything sizes the IR.  Runtime-compiled code otherwise checks only that
      ;; the pointer is under the limit, so a big array overshoots by its size.
      (when *gc-check-fusion-enabled*
        (dolist (e all-ir) (setf (cdr e) (fuse-gc-checks (cdr e)))))
      ;; The image build's IR clean-ups, for the functions that ask (%RT-IR-PASSES-WANTED-P).
      (dolist (e all-ir)
        (when (%rt-ir-passes-wanted-p (car e)) (setq *ira-name* (if (function-info-p (car e)) (function-info-name (car e)) (car e))) (setf (cdr e) (%rt-ir-passes (cdr e)))))
      ;; Union the compiler-recorded defun names (macro-hidden defuns the
      ;; raw-forms pre-scan can't see — with-upgradability → eval-when →
      ;; defun) into persist-names for the trampoline install loop below.
      ;; %MVM-EVAL-THUNK excludes itself by name.  NB: a NESTED mvm-eval during
      ;; this compile loop (a macroexpander that itself calls EVAL) would
      ;; clear/consume the global mid-flight; the pre-scan names remain as
      ;; the safety net in that (rare) case.
      (dolist (pn *e2-persist-defuns*)
        (unless (or (string-equal pn "%MVM-EVAL-THUNK")
                    (member pn persist-names :test (function string=)))
          (setq persist-names (cons pn persist-names))))
      ;; REENTRANCY: restore the enclosing mvm-eval-forms call's recordings
      ;; (see %e2pd-saved above).  Outermost call restores NIL — harmless.
      (setq *e2-persist-defuns* %e2pd-saved)
      (setq *e2-module-defuns* %e2md-saved))
    ;; Small buffer (the default 128MB byte array blows the in-image heap).
    ;; PERF: REUSE a persistent 64KB buffer instead of (make-array 65536) every
    ;; call.  A BYTE vector: MVM-EMIT-BYTE only stores bytes, and a general
    ;; vector of 65536 is 256 KB (512 KB on 64 bits) of a small image's heap --
    ;; the largest object in the 68k core (a census of its static heap).  mvm-buffer-used-bytes copies the bytecode out before the next call,
    ;; so nothing retains the buffer — safe to reset + reuse.
    (if *mvm-eval-buffer*
        (progn
          (setf (mvm-buffer-position *mvm-eval-buffer*) 0)
          (clrhash (mvm-buffer-labels *mvm-eval-buffer*))
          (setf (mvm-buffer-fixups *mvm-eval-buffer*) nil)
          (setq buf *mvm-eval-buffer*))
        (progn
          (setq buf (make-mvm-buffer :bytes (make-array 65536 :element-type '(unsigned-byte 8))))
          (setq *mvm-eval-buffer* buf)))
    ;; Pass 1: size each function, assign cumulative bytecode offsets, register
    ;; in *functions* so emit-time CALL resolution finds them.
    (dolist (e all-ir)
      (let* ((info (car e)) (ir (cdr e))
             (fn-size (let ((s 0)) (dolist (insn ir) (setq s (+ s (ir-instruction-size insn)))) s)))
        (setf (function-info-bytecode-offset info) global-offset)
        (setf (function-info-bytecode-length info) fn-size)
        (setf (gethash (function-info-name info) *functions*) info)
        (setq global-offset (+ global-offset fn-size))))
    ;; Pass 1.5: any CALL to a name NOT defined in this module is a RUNTIME call
    ;; (a native function in the image).  Register a synthetic stub at a high
    ;; offset so emit resolves the CALL there; the interpreter's runtime-table
    ;; maps that offset back to the name and funcalls the native fn (WS1 bridge).
    ;; LI-FUNC (#'NAME / (function NAME)) to an out-of-module name is also a
    ;; runtime reference: the FN-ADDR opcode reads function-info-bytecode-offset,
    ;; so registering the name at a runtime stub offset lets the interp's
    ;; op-FN-ADDR map that offset back to the name and load the REAL native
    ;; function OBJECT.  The subsequent CALL-INDIRECT then bridge-calls it —
    ;; this is the higher-order mvm-eval path (funcall/apply/mapcar #'NAME).
    (dolist (e all-ir)
      (dolist (insn (cdr e))
        ;; The fn NAME is operand 1 for :call ((:call name nargs)) but operand 2
        ;; for :li-func ((:li-func dest name)) — pick the right slot per op.
        (let ((name (cond ((or (eq (car insn) :call) (eq (car insn) :tailcall)) (cadr insn))
                          ((eq (car insn) :li-func) (caddr insn))
                          (t nil))))
          (when (and name (stringp name) (not (gethash name *functions*)))
            (let ((info (make-function-info :name name :bytecode-offset rt-next
                                            :bytecode-length 0)))
              (setf (gethash name *functions*) info)
              (setf (gethash (%rt-canon-key rt-next) rt-table) name)
              ;; The interpreter's per-stub cache cell (%mvm-rt-cell-fn), made HERE
              ;; on the compiling thread: an actor running this module only RPLACAs it.
              (setf (gethash (%rt-canon-key (- rt-next)) rt-table) (cons nil 0))
              (setq rt-next (+ rt-next 1)))))))
    ;; Pass 2: emit (CALLs resolve to in-module OR synthetic offsets via *functions*).
    ;; With *JIT-CAPTURE-INSNS*, the encoder also hands back every instruction
    ;; decoded (mvm.lisp *INSN-SINK*): SETQ, not LET -- a compiled LET of a
    ;; special does not bind it in the image.
    (setq *insn-sink* (and (boundp (quote *jit-capture-insns*)) *jit-capture-insns* (list :sink)))
    ;; NO BYTES for a DEFUN module the native tier will translate from the
    ;; captured instructions (%BC-ELIDE-P): see THE BYTES OF A NATIVE MODULE.
    (setq *insn-no-bytes* (and *insn-sink* persist-names (%bc-elide-p) t))
    (unwind-protect
         (dolist (e all-ir)
           (let* ((ir (cdr e)) (lp (compute-label-positions ir)))
             (emit-bytecode-for-ir buf ir lp)))
      (setq *jit-last-insns* (and *insn-sink* (cons :pending (nreverse (cdr *insn-sink*)))))
      (setq *insn-sink* nil))
    (dolist (e all-ir)
      (when (string-equal (string (function-info-name (car e))) "%MVM-EVAL-THUNK")
        (setq entry (function-info-bytecode-offset (car e)))))
    (let ((bc (if *insn-no-bytes*
                  (make-array (mvm-buffer-position buf) :element-type (quote (unsigned-byte 8)))
                  (mvm-buffer-used-bytes buf))))
      ;; tie the captured instructions to THIS bytecode vector
      (when (and (consp *jit-last-insns*) (eq (car *jit-last-insns*) :pending))
        (rplaca *jit-last-insns* bc))
      (setq *bc-elided* nil)
      (if *insn-no-bytes*
          (progn
            (setq *insn-no-bytes* nil)
            ;; the thunk is interpreted: its bytes now; the rest on demand
            (dolist (e all-ir)
              (when (string-equal (string (function-info-name (car e))) "%MVM-EVAL-THUNK")
                (let ((o (function-info-bytecode-offset (car e))))
                  (%bc-fill-from-insns bc (cdr *jit-last-insns*)
                                       o (+ o (function-info-bytecode-length (car e)))))))
            (setq *bc-elided* (cons bc (cdr *jit-last-insns*))))
          (when (and (boundp (quote *bc-elide-verify*)) *bc-elide-verify* (consp *jit-last-insns*)
                     (eq (car *jit-last-insns*) bc))
            (%bc-elide-verify bc (cdr *jit-last-insns*))))
      (if entry
          (let ((fn-table (make-array (length all-ir))) (i 0)
                ;; LAMBDA-OFFSETS: the bytecode entry offsets of in-module LAMBDA /
                ;; CLOSURE bodies (named *$$LAMBDA* / *$$CLOSURE* by compile-lambda).
                ;; The interp's native-bridge uses this to recognise an mvm-eval lambda
                ;; VALUE escaping to a native higher-order fn (mapcar/reduce/…) and
                ;; wrap it in a re-entrant trampoline.  Keyed by offset; ONLY genuine
                ;; lambda bodies are recorded (never the %mvm-eval-thunk / helper defuns
                ;; / the fn at offset 0), so an ordinary fixnum DATA argument — a loop
                ;; counter 0/1/2, an index — is never mistaken for a callable.
                (lam-offsets (make-hash-table))
                ;; T when the module compiled a LAMBDA / CLOSURE body -- see
                ;; LAMBDA-BEARING FORMS SKIP RETRY-ON-HOT below.
                (%lam-bearing nil)
                ;; WS4-S5b: (name offset length) list for translate-mvm-to-x64
                ;; (the JIT adapter — same function-info structs as fn-table).
                (ft-list nil))
            (dolist (e all-ir)
              (aset fn-table i (function-info-bytecode-offset (car e)))
              (setq i (+ i 1))
              (setq ft-list
                    (cons (list (string (function-info-name (car e)))
                                (function-info-bytecode-offset (car e))
                                (function-info-bytecode-length (car e))
                                (function-info-arity (car e)))
                          ft-list))
              (%lam-offsets-note-arity lam-offsets (function-info-bytecode-offset (car e))
                                       (function-info-arity (car e)))
              (let ((nm (string (function-info-name (car e))))
                    (off (function-info-bytecode-offset (car e))))
                ;; The T vs :DEFUN distinction is now COSMETIC (both entries
                ;; are accepted by %mvm-module-fn-offset-p, the only reader).
                ;; It used to matter because %mvm-wrap-escaping had a
                ;; BARE-INTEGER branch that fired on the T entries alone, and
                ;; offset 0 was excluded there so a DATA fixnum 0 (make-list 0 /
                ;; member 0 / (- 10 j)=0 in nsubstitute's bounds loops) would
                ;; not be wrapped into a #x52 trampoline.  That 0-guard was
                ;; only ever a partial patch — ANY small data fixnum can equal
                ;; a lambda offset — so the branch itself is gone; see
                ;; %MVM-WRAP-ESCAPING in interp.lisp (alexandria EXTREMUM.1).
                (if (and (or (search "$$LAMBDA" nm) (search "$$CLOSURE" nm))
                         (not (eql off 0)))
                    (progn (puthash off lam-offsets t) (setq %lam-bearing t))
                    ;; NON-lambda module fns (defuns, flet bodies, the thunk)
                    ;; record under the distinct :DEFUN marker: the #x52
                    ;; branches (module-closure vs native-closure
                    ;; discrimination via %mvm-module-fn-offset-p in
                    ;; %mvm-wrap-escaping[-result] and op-obj-subtag) accept
                    ;; any entry INCLUDING offset 0 (the first module fn — a
                    ;; materialized #'SELF closure's slot-0 is very often 0),
                    ;; which is safe because slot-0 of a #x52 is never DATA.
                    (puthash off lam-offsets (%lam-offset-defun-tag (function-info-name (car e)))))))
            (when %fslot
              (%bc-ensure-bytes bc)
              (%fasl-record %fslot forms bc entry ft-list fn-table rt-table lam-offsets
                            persist-names %lam-bearing %ftaint0)
              (setq *fasl-effects* nil))
            ;; The compile is over.  Let go of what only it needed -- the IR and
            ;; the macroexpansion memo -- so the form does not run with its own
            ;; compilation still live under it: everything it allocates is
            ;; collected against that, and on a small heap (a 1 MB Mac's is
            ;; 40 KB) it is room the form itself needs.
            (setq all-ir nil)
            (%mexp-memo-release)
            (when (%mvm-on-main-thread-p) (%warn-undefined-calls %calls-outer ft-list))
            ;; COMPILE-FILE (mvm/fasl.lisp): built, recorded, and not run.
            (if (and *fasl-compile-only* (%fasl-compile-only-skip-p %fslot forms %ftaint0))
                nil
                (%mvm-eval-publish-and-run forms bc entry ft-list fn-table rt-table
                                           lam-offsets persist-names %lam-bearing %cacheable)))
          :no-entry))))
  ))
;; Single-expression convenience.
(defun mvm-eval (form) (mvm-eval-forms (list form)))

;;; ============================================================
;;; WS3 Phase 3 — mvm-eval lambda-body-against-env entry (%e2ic)
;;; ============================================================
;;;
;;; The tree-walker (%eval-in-env) could not be deleted because it was the
;;; only engine that could evaluate a LAMBDA BODY AGAINST A CAPTURED ENV —
;;; the %interp-closure call path (compile nil '(lambda …), coerce 'function,
;;; runtime define-compiler-macro expanders, walker-created closures) and
;;; DEFTYPE expansion (%expand-deftype).  This block gives mvm-eval that entry:
;;;
;;;   %e2ic-compile PARAMS BODY ENV → native trampoline (or NIL = fallback)
;;;
;;; Design: compile `(lambda PARAMS (symbol-macrolet SM . BODY))` via mvm-eval,
;;; where SM maps each captured env binding NAME to `(cdr 'PAIR)` — PAIR
;;; being the walker's OWN alist binding cons, passed by identity through
;;; the mvm-eval quote pool (*e2-const-pool*).  Reads see the live cell value;
;;; `(setq NAME v)` expands (compile-setq symbol-macro path) to
;;; `(set-cdr 'PAIR v)` — mutating the SAME cons the walker and any sibling
;;; closures share, so mutation semantics match the walker exactly.
;;; mvm-eval returns the lambda as a re-entrant native trampoline
;;; (%mvm-wrap-escaping-result → %mvm-make-trampoline), cached per closure
;;; (5th slot of the %interp-closure list) so repeated calls pay only the
;;; ~0.6M-cycle interpret, not the ~16M-cycle compile.
;;;
;;; WS3 STEP 4 (tree-walker DELETED from production images): there is no
;;; walker fallback any more.  A shape outside mvm-eval's lambda support —
;;;   - junk lambda list (NIL / non-symbol atom element, unknown &-marker;
;;;     MACRO lambda lists — dotted tails, nested destructuring, &whole/
;;;     &environment/&body — are handled since the WS3 finisher via
;;;     compile-lambda's %transform-macro-lambda-list),
;;;   - a captured binding whose name is unresolvable,
;;;   - mvm-eval COMPILE failure (conditions during the body's execution are NOT
;;;     caught — they propagate, matching production eval semantics)
;;; — now signals an honest ERROR instead of silently degrading to a second
;;; evaluator.  The legacy fork builds get the walker from tree-walker.lisp
;;; (which overrides %call-interp-closure/%expand-deftype there).
;;; (The nested-lambda-over-captured-cells fallback is GONE: compile-lambda
;;; now threads symbol-macro bindings into nested compilation units —
;;; %collect-free-vars compiles SM names via their expansions instead of
;;; snapshot-capturing them — so an inner lambda over a captured name reads
;;; and setqs the SAME live env cons the walker and sibling closures share.
;;; The env-held-interp-closure fallback is ALSO gone: FLET/LABELS locals in
;;; a captured env compile to flet wrappers + SM entries — see
;;; %e2ic-env-pairs / %e2ic-flet-bindings.)
;;;
(defvar *e2ic-deftype-cache* nil
  "name-string → (entry . trampoline-or-:walker) for %expand-deftype's mvm-eval
   route.  The registered (params . body) ENTRY cons is stored alongside so a
   re-registered deftype (entry no longer eq) recompiles.")

(defun %e2ic-mvm-eval-nocache (form)
  "mvm-eval FORM with *mvm-eval-cache* bypassed (see *mvm-eval-no-cache*): the form
   embeds captured env conses via the quote pool, so EQUAL-keyed caching
   would alias two different closures' cells.  setq + unwind-protect (not a
   let of the special — compiled let of a special is unreliable in-image).

   CLASS-3 (JIT interp-closure nested-call boundary): compile+build this
   interp-closure trampoline with the JIT DISABLED.  An %interp-closure's
   trampoline is ALWAYS run via mvm-interpret (%mvm-make-trampoline re-enters
   the interpreter; *jit-native-count* does not move for its body), so
   JIT-translating its %mvm-eval-thunk is pure overhead — AND it triggers a
   native<->interp boundary fault: when this thunk is built under the JIT and
   the resulting interp-closure body makes a REAL out-of-module call whose
   callee is itself an interp trampoline (a user DEFUN persisted via
   %mvm-make-trampoline), invoking that inner trampoline from the outer
   interp bridge — while a JIT-native frame is on the stack — jumps to a
   corrupted native target (RIP=RAX=an unaligned exec-page address) and the
   boot SIGSEGV handler longjmps out.  `(gcd a b)` in an interp-closure works
   (gcd's symbol-function is a native builtin, not a trampoline); `(g x)` for
   a user defun faults (g's symbol-function is a trampoline).  Forcing the
   interp-closure module through the interpret path removes the extra native
   frame, so the nested interp->interp bridge call runs correctly — matching
   the JIT-off baseline exactly.  The inhibit is done via *jit-inhibit* (NOT
   `(setq *use-jit* nil)`): the ANSI gate BAKES %jit-enabled-p to a constant
   that ignores *use-jit*, so *jit-inhibit* + the %jit-active-p seam gate is
   the only inhibit that works in BOTH the CLI and the gate image.  Lexically
   saved + setq-restored (do NOT dynamically rebind the special: compiled let
   of a special is unreliable in-image — see *mvm-eval-no-cache* above)."
  (let ((%saved *mvm-eval-no-cache*)
        (%savedinh (if (boundp (quote *jit-inhibit*)) *jit-inhibit* nil)))
    (setq *mvm-eval-no-cache* t)
    (setq *jit-inhibit* t)
    (unwind-protect
        (mvm-eval form)
      (setq *mvm-eval-no-cache* %saved)
      (setq *jit-inhibit* %savedinh))))

(defun %e2ic-ll-marker (x)
  "If X is a lambda-list &-marker symbol, return its NAME string; else NIL."
  (let ((nm (%eval-sym-name x)))
    (if (and nm (> (length nm) 0) (= (%prim-aref nm 0) 38))  ; 38 = &
        nm
        nil)))

(defun %e2ic-simple-ll-p (params)
  "T when PARAMS is a lambda list the mvm-eval compile path handles.  Since
   the WS3 finisher (stage 2), MACRO-style lambda lists are ACCEPTED too —
   dotted tails, nested destructuring in the required section, and
   &whole/&environment/&body — because compile-lambda rewrites them to a
   plain (&rest …) + DESTRUCTURING-BIND form (%transform-macro-lambda-list,
   stage 1).  This is what lets walker-created macro expanders (runtime
   DEFMACRO / MACROLET / DEFINE-COMPILER-MACRO closures) and destructuring
   DEFTYPE lambda lists compile+run via %e2ic instead of the tree-walker.
   NIL (walker fallback) only for junk: a NIL element, a non-symbol
   non-cons atom in a binding position, or an unknown &-marker.
   (&OPTIONAL+&KEY combos accepted since 2026-07-08 — preprocess-params'
   &key→&rest transform handles the combination.)"
  (let ((ps params))
    (loop
      (cond
        ((null ps) (return t))
        ((not (consp ps)) (return (symbolp ps))) ; dotted tail var
        (t
         (let ((p (car ps)))
           (cond
             ((null p) (return nil))
             ((symbolp p)
              (let ((mk (%e2ic-ll-marker p)))
                (when mk
                  (unless (or (string-equal mk "&OPTIONAL")
                              (string-equal mk "&REST")
                              (string-equal mk "&KEY")
                              (string-equal mk "&AUX")
                              (string-equal mk "&ALLOW-OTHER-KEYS")
                              (string-equal mk "&WHOLE")
                              (string-equal mk "&ENVIRONMENT")
                              (string-equal mk "&BODY"))
                    (return nil)))))             ; unknown &-marker
             ((consp p) nil)   ; nested pattern / spec — compile side handles
             (t (return nil)))
           (setq ps (cdr ps))))))))

(defun %e2ic-ll-var-names-1 (params out)
  "Extend OUT with the NAME string of every variable PARAMS binds — FULL
   macro-lambda-list grammar: nested required patterns (recursive), dotted
   tail vars, &whole/&environment vars, spec vars and supplied-p vars.
   Section-aware: a cons in the REQUIRED section is a sub-pattern to
   recurse into; the same cons after an &-marker is a (var init
   [supplied-p]) / ((:kw var) …) spec.  Precision matters both ways: a
   MISSED name leaves a symbol-macrolet env entry colliding with the
   real parameter binding; an EXTRA name silently drops a live captured
   cell (body reads an unbound global instead)."
  (let ((ps params)
        (in-required t))
    (loop
      (cond
        ((null ps) (return out))
        ((not (consp ps))                        ; dotted tail var
         (let ((nm (%eval-sym-name ps)))
           (when nm (setq out (cons nm out))))
         (return out))
        (t
         (let ((p (car ps)))
           (cond
             ((and (symbolp p) (%e2ic-ll-marker p))
              (let ((mk (%e2ic-ll-marker p)))
                (if (or (string-equal mk "&WHOLE")
                        (string-equal mk "&ENVIRONMENT"))
                    ;; The NEXT element is the bound var — consume it here.
                    (progn
                      (setq ps (cdr ps))
                      (when (and (consp ps) (symbolp (car ps)))
                        (let ((nm (%eval-sym-name (car ps))))
                          (when nm (setq out (cons nm out))))))
                    (setq in-required nil))))
             ((symbolp p)
              (let ((nm (%eval-sym-name p)))
                (when nm (setq out (cons nm out)))))
             ((consp p)
              (if in-required
                  (setq out (%e2ic-ll-var-names-1 p out))
                  (progn
                    (let ((v (car p)))
                      (let ((var (if (consp v) (car (cdr v)) v)))
                        (let ((nm (%eval-sym-name var)))
                          (when nm (setq out (cons nm out))))))
                    (when (and (cdr p) (cdr (cdr p))
                               (symbolp (car (cdr (cdr p)))))
                      (let ((snm (%eval-sym-name (car (cdr (cdr p))))))
                        (when snm (setq out (cons snm out)))))))))
           (setq ps (cdr ps))))))))

(defun %e2ic-ll-var-names (params)
  "NAME strings of every variable a lambda list binds (params, nested
   pattern vars, dotted tails, &whole/&environment vars, spec vars,
   supplied-p vars) — used to drop captured-env bindings a parameter
   shadows."
  (reverse (%e2ic-ll-var-names-1 params nil)))

(defun %e2ic-env-pairs (env params)
  "Captured-env binding conses to expose in the compiled unit: dedup by NAME
   keeping the FIRST (innermost) occurrence, drop names a lambda param
   shadows.  Returns (VALUE-PAIRS . FN-PAIRS): FN-PAIRS are bindings whose
   value is an %interp-closure (what FLET/LABELS store in the walker's env —
   it conflates the namespaces, guarding call-position lookups by the
   interp-closure shape; see cl-eval's %eval-funcall).  FN-PAIRS get BOTH a
   symbol-macrolet entry (value refs, matching the walker's unguarded
   variable lookup) AND an flet wrapper (call position + #'NAME).  Returns
   the marker symbol :E2IC-BAD when a binding's name is unresolvable."
  (let ((pnames (%e2ic-ll-var-names params))
        (seen nil)
        (vout nil)
        (fout nil)
        (bad nil))
    (dolist (pair env)
      (when (and (not bad) (consp pair))
        (let ((nm (%eval-sym-name (car pair))))
          (cond
            ((null nm) (setq bad t))
            ((member nm seen :test (function string-equal)) nil)
            ((member nm pnames :test (function string-equal))
             (setq seen (cons nm seen)))
            ((%interp-closure-p (cdr pair))
             (setq seen (cons nm seen))
             (setq fout (cons pair fout)))
            (t
             (setq seen (cons nm seen))
             (setq vout (cons pair vout)))))))
    (if bad (quote :e2ic-bad) (cons (reverse vout) (reverse fout)))))

(defun %e2ic-sm-bindings (pairs)
  "symbol-macrolet bindings: NAME → (cdr 'PAIR), PAIR by identity via the
   mvm-eval quote pool."
  (let ((out nil))
    (dolist (pair pairs (reverse out))
      (setq out (cons (list (car pair)
                            (list (quote cdr) (list (quote quote) pair)))
                      out)))))

(defun %e2ic-flet-bindings (pairs)
  "flet bindings exposing captured %interp-closure env bindings as LOCAL
   FUNCTIONS: (NAME (&rest A) (apply (cdr \'PAIR) A)).  The (cdr \'PAIR)
   read happens at CALL time, so a setq of the same name (via its
   symbol-macrolet entry) redirects subsequent local calls too — exactly
   the walker\'s live-env behavior.  APPLY dispatches interp-closures
   through %call-interp-closure (cl-printer apply), so the callee gets its
   own %e2ic compile+cache on first call; recursion (LABELS) terminates
   because each level is one cached wrapper hop."
  (let ((out nil))
    (dolist (pair pairs (reverse out))
      (let ((av (gensym "%E2ICA")))
        ;; Tail shape (values-list (multiple-value-list …)): APPLY's
        ;; interp-closure fast path preserves the callee's multiple values,
        ;; but a bare (apply …) tail is not values-shaped, so the compiled
        ;; wrapper's epilogue would set-mv-count 1 and truncate them (probe
        ;; F7).  VALUES-LIST at the tail makes tail-form-is-values-p skip
        ;; that epilogue — MV parity with the walker holds through the
        ;; wrapper.
        (setq out (cons (list (car pair)
                              (list (quote &rest) av)
                              (list (quote values-list)
                                    (list (quote multiple-value-list)
                                          (list (quote apply)
                                                (list (quote cdr)
                                                      (list (quote quote) pair))
                                                av))))
                        out))))))

(defun %e2ic-compile (params body env)
  "Compile an interp-closure\'s PARAMS/BODY/ENV to a native re-entrant
   trampoline via mvm-eval, or NIL when the shape needs the walker.  Only the
   COMPILE step is guarded by handler-case — the body does not run here, so
   falling back cannot double side effects.  Captured env: value bindings
   become symbol-macrolet entries over the live env conses; interp-closure
   bindings (flet/labels locals) get BOTH an SM entry and an flet wrapper
   (see %e2ic-env-pairs / %e2ic-flet-bindings)."
  (if (not (%e2ic-simple-ll-p params))
      nil
      (let ((pairs (%e2ic-env-pairs env params)))
        (cond
          ((eq pairs (quote :e2ic-bad)) nil)
          (t
           (let* ((vpairs (car pairs))
                  (fpairs (cdr pairs))
                  (inner (if fpairs
                             (list (cons (quote flet)
                                         (cons (%e2ic-flet-bindings fpairs)
                                               body)))
                             body))
                  (form (if (or vpairs fpairs)
                            (list (quote lambda) params
                                  (cons (quote symbol-macrolet)
                                        (cons (%e2ic-sm-bindings
                                                (append vpairs fpairs))
                                              inner)))
                            (cons (quote lambda) (cons params body)))))
             (handler-case
                 (let ((tramp (%e2ic-mvm-eval-nocache form)))
                   (if (functionp tramp) tramp nil))
               ;; A compile failure falls back; a THROW in flight (a macroexpand
               ;; hook leaving the expansion) goes on -- see %MVM-EVAL-RUN-TUPLE.
               (t (c) (if *catch-active* (%hc-longjmp) nil)))))))))

(defun %e2ic-cached (fn)
  "The per-closure compile cache: slot 5 of the %interp-closure list
   (NIL = untried, :E2IC-WALKER = known-fallback, else the trampoline).
   Walker readers touch only slots 1-3, so the extension is invisible."
  (let ((tail (cdr (cdr (cdr (cdr fn))))))
    (if (consp tail) (car tail) nil)))

(defun %e2ic-cache-set (fn val)
  (let ((tail (cdr (cdr (cdr fn)))))
    (when (consp tail)
      (set-cdr tail (cons val nil))))
  val)

(defun %e2ic-apply (tramp args)
  "Apply the compiled trampoline and re-emit the interpret run's multiple
   values (same *mvm-last-mv* protocol as %mvm-eval-run-tuple) so MV parity
   with production mvm-eval holds through the closure boundary."
  (let* ((%r (apply tramp args))
         (%mv *mvm-last-mv*)
         ;; Cleared as soon as latched — see the sibling seams above.
         (%mvclr (setq *mvm-last-mv* nil)))
    (if %mv
        (if (eql (car %mv) 0)
            (values)
            (values-list (cons %r (cdr %mv))))
        %r)))

(defvar *e2ic-fallback-count* 0
  "Number of interp-closure / deftype-expander invocations %e2ic-compile
   could NOT serve.  Historical: counted tree-walker fallbacks until the
   walker was DELETED (the deletion census measured ZERO hits across the
   full ANSI corpus + gauntlet); now counts SIGNALED unsupported-shape
   errors — any nonzero value marks a fresh mvm-eval capability gap.
   BOOTS AS NIL, not 0: defvar init-thunks never run in the ANSI image
   (CLAUDE.md Active Limitation 7) — increment ONLY via %e2ic-bump-fallback.")

(defun %e2ic-bump-fallback ()
  "NIL-safe increment of *e2ic-fallback-count*.  The defvar's `0' init-form
   never runs (init-all-globals is skipped in the ANSI image), so the
   counter boots as NIL.  A bare (+ 1 NIL) tag-checks into GENERIC-ADD,
   whose (t (%fixnum-+ a b)) clause silently returns NIL+2 = #xDEAD0003;
   further bumps walk the garbage to #xDEAD0009 — OBJECT tag 9 — after
   which the first obj-subtag predicate (bignump etc.) dereferences the
   unmapped #xDEAD0000 header → SIGSEGV inside the walker-fallback /
   deftype-expansion path (i.e. mid-macroexpansion or mid-typep during
   handler-case condition matching), which leaks signal-dispatch state and
   let conditions escape the per-form handler-case → the CHUNK-CRASH
   regression on the fallback families (format-b/d/o/x, macrolet, some,
   notany, times, defmacro, handler-case…)."
  (setq *e2ic-fallback-count*
        (if *e2ic-fallback-count* (+ 1 *e2ic-fallback-count*) 1)))

(defun %call-interp-closure (fn args)
  "The ONLY interp-closure engine (the tree-walker is DELETED): compiles
   the closure body against its captured env ONCE (cached on the closure),
   applies the trampoline.  An unsupported shape / compile failure SIGNALS
   an honest error (cached as :e2ic-fail; *e2ic-fallback-count* bumps as
   the diagnostic — the deletion census measured zero such shapes)."
  (let ((c (%e2ic-cached fn)))
    (cond
      ((eq c (quote :e2ic-fail))
       (%e2ic-bump-fallback)
       (error "mvm-eval: interp-closure shape unsupported (cached compile failure)"))
      (c (%e2ic-apply c args))
      (t
       (let ((tramp (%e2ic-compile (cadr fn) (caddr fn) (cadddr fn))))
         (%e2ic-cache-set fn (if tramp tramp (quote :e2ic-fail)))
         (if tramp
             (%e2ic-apply tramp args)
             (progn
               (%e2ic-bump-fallback)
               (error "mvm-eval: interp-closure compile failed (params=~S)"
                      (cadr fn)))))))))

(defun %deftype-cache-key (head nm)
  "*E2IC-DEFTYPE-CACHE*'s key for deftype HEAD: its package and name.  Keyed by
   the bare NAME, two libraries' same-named deftypes (natrium's U32 and
   secp256k1-fast's) shared one slot and evicted each other at every use -- and
   an eviction refilled on a WORKER is a store into the shared table, which the
   shared-store guard refuses: (natrium:sha256 ...) failed on a worker whenever
   main had last used the other U32."
  (let ((p (and (symbolp head) (symbol-package head))))
    (if p (%narrow-copy (concatenate (quote string) (package-name p) "::" nm)) nm)))

(defun %deftype-expander (head entry)
  "The compiled expander trampoline for deftype HEAD whose registered
   (params . body) is ENTRY, or :E2IC-FAIL; compiled once per registration
   and cached by package and name (a re-registered deftype has a new ENTRY and
   recompiles)."
  (let* ((nm0 (%eval-sym-name head))
         (nm (and nm0 (%deftype-cache-key head nm0)))
         (hit (if (and nm *e2ic-deftype-cache*)
                  (gethash nm *e2ic-deftype-cache*)
                  nil)))
    (if (and hit (eq (car hit) entry))
        (cdr hit)
        (let* ((tramp (%e2ic-compile (car entry) (cdr entry) nil))
               (val (if tramp tramp (quote :e2ic-fail))))
          (unless *e2ic-deftype-cache*
            (setq *e2ic-deftype-cache* (make-hash-table :test (quote equal))))
          (when nm
            (puthash nm *e2ic-deftype-cache* (cons entry val)))
          val))))

(defun %deftype-warm (tname)
  "OVERRIDE of cl-eval's no-op: compile and cache TNAME's expander now, on the
   thread that defines it (a load, normally the main thread).  Expanding later
   on an ACTOR then only reads the cache: compiling there, and storing the
   actor's trampoline into the shared table, trips the shared-store guard --
   COERCE to a deftype'd array type inside an operandi turn did exactly that.
   A deftype whose body cannot be compiled yet still fails at its first use,
   as before, not at its definition.  One registered with its expander, a closure,
   has nothing to compile: %EXPAND-DEFTYPE calls that."
  (let ((entry (%deftype-lookup tname)))
    (when (and entry (not (and (hash-table-p *%deftype-closures*)
                               (gethash entry *%deftype-closures*))))
      (ignore-errors (%deftype-expander tname entry))))
  tname)

(defun %expand-deftype (type)
  "The deftype engine (mvm-eval images):
   route the deftype body eval through the mvm-eval lambda-body entry, cached
   per registration (%DEFTYPE-EXPANDER).  A deftype body mvm-eval can't
   compile SIGNALS (the tree-walker is deleted)."
  (let* ((head (if (consp type) (car type) type))
         (args (if (consp type) (cdr type) nil))
         (entry (%deftype-lookup head)))
    (if (null entry)
        nil
        (let ((tramp (let ((c (and (hash-table-p *%deftype-closures*)
                                   (gethash entry *%deftype-closures*))))
                       (or c (%deftype-expander head entry)))))
          (if (eq tramp (quote :e2ic-fail))
              (progn (%e2ic-bump-fallback)
                     (error "mvm-eval: deftype expander compile failed (type=~S)"
                            type))
              (%e2ic-apply tramp args))))))

;;; ============================================================
;;; DISASSEMBLE — the real one (overrides cl-eval.lisp's fallback)
;;; ============================================================
;;;
;;; POSITION IS LOAD-BEARING.  This must live AFTER *compiler-source* in the
;;; build's source assembly (bridge -> mvm.lisp -> interp -> compiler.lisp ->
;;; mvm-eval.lisp).  Calls are resolved BY NAME AT BUILD TIME, so the same code
;;; placed in cl-eval.lisp (inside the bridge) binds make-mvm-buffer and
;;; mvm-compile-toplevel to %%unresolved-fn, which returns NIL, and the
;;; disassembler then dies with a TYPE-ERROR on the NIL buffer.  That is not a
;;; hypothetical: it is what the first attempt did, and the build log named it
;;; ("1 x MODUS.MVM::MAKE-MVM-BUFFER" under "unresolved calls").
;;;
;;; Modus prints MVM BYTECODE, not native code, and that is the honest choice:
;;; native code exists only for forms the JIT has translated, which happens on
;;; EXECUTION, not definition, and the image's baked functions retain no
;;; bytecode at all.  Bytecode is also arch-independent, so this same output
;;; appears on x64, aarch64 and i386.

(defun %disassemble-form (form)
  "Compile FORM (a DEFUN form) through the SAME pipeline mvm-eval uses --
   mvm-compile-toplevel -> emit-bytecode-for-ir -- and print the resulting
   MVM bytecode symbolically.  Returns T if anything was printed.

   Reusing the production pipeline is the point: a disassembler on its own
   private path could disagree with what actually executes, which would make
   it worse than no disassembler at all."
  (let ((all-ir nil) (ok nil))
    (let ((result (mvm-compile-toplevel form)))
      (cond
        ((null result) nil)
        ((and (consp result) (eq (car result) :multi-result))
         (dolist (sub (cdr result))
           (when (and (car sub) (cdr sub))
             (setq all-ir (cons (cons (car sub) (cdr sub)) all-ir)))))
        (t (when (and (car result) (cdr result))
             (setq all-ir (cons (cons (car result) (cdr result)) all-ir))))))
    (setq all-ir (reverse all-ir))
    ;; Size-aware gc-checks, as the image build has them (FUSE-GC-CHECKS): before
    ;; anything sizes the IR.  Runtime-compiled code otherwise checks only that
    ;; the pointer is under the limit, so a big array overshoots by its size.
    (when *gc-check-fusion-enabled*
      (dolist (e all-ir) (setf (cdr e) (fuse-gc-checks (cdr e)))))
    (dolist (e all-ir)
      (let* ((info (car e))
             (ir (cdr e))
             (size (let ((s 0))
                     (dolist (insn ir) (setq s (+ s (ir-instruction-size insn))))
                     s))
             (buf (make-mvm-buffer :bytes (make-array (+ size 256) :element-type '(unsigned-byte 8))))
             (lp (compute-label-positions ir)))
        (emit-bytecode-for-ir buf ir lp)
        (format t "; ~A  (~D bytes of MVM bytecode)~%"
                (string (function-info-name info)) size)
        (disassemble-mvm (mvm-buffer-used-bytes buf))
        (setq ok t)))
    ok))

(defun disassemble (fn)
  "CLHS DISASSEMBLE.  FN is an extended function designator OR a lambda
   expression.  Output format is implementation-defined; the return is NIL.

   A LAMBDA EXPRESSION is compiled fresh and fully disassembled to MVM
   bytecode.  For a named function there is no retained source or bytecode,
   so we say so plainly instead of printing something misleading."
  (unless (or (functionp fn) (symbolp fn)
              (and (consp fn) (or (eq (car fn) 'setf) (eq (car fn) 'lambda))))
    (error 'type-error :datum fn
                       :expected-type '(or function symbol (cons (eql setf) (cons symbol null)))))
  (let ((done nil))
    (when (and (consp fn) (symbolp (car fn))
               (string-equal (string (car fn)) "LAMBDA"))
      (setq done (%disassemble-form
                  (cons (quote defun)
                        (cons (quote %disassembled-lambda) (cdr fn))))))
    (unless done
      (format t "; disassemble: no bytecode retained for this object.~%")
      (format t ";   Pass a lambda expression to see compiler output, e.g.~%")
      (format t ";   (disassemble '(lambda (x) (* x x)))~%")))
  nil)

;;; PERF (#306): compiler.lisp's COMPUTE-NAME-HASH (the HOST definition, which
;;; upcases a fresh copy of the name with STRING-UPCASE and walks it with the
;;; generic AREF) is spliced into the image AFTER prelude.lisp's raw version,
;;; so last-defun-wins made every in-image name hash allocate a string —
;;; ~650k calls per alexandria quickload; STRING-UPCASE was 29% of the PC
;;; profile.  This override (spliced after compiler.lisp) restores the raw
;;; %PRIM-AREF loop with inline ASCII upcasing.  Bit-identical result.
(declaim (overridable compute-name-hash))
(defun compute-name-hash (name-string)
  ;; A wrapped (multi-dimensional / adjustable / base-char) string stores its
  ;; characters behind a #x34 header: %PRIM-AREF would read the wrapper's
  ;; slots (find-symbol.17 / shadow.8 build names with MAKE-ARRAY
  ;; :element-type 'base-char).  Flatten it first.
  (when (%mda-p name-string) (setq name-string (%flat-string name-string)))
  ;; TYPED, and each character read by its string's own primitive: the state is
  ;; 16 bits, the index below the length.  Untyped, with %PRIM-AREF's dispatch
  ;; per character, a 16-character name took 52 ns -- and FIND-SYMBOL hashes the
  ;; name and the package's name on every miss (%FIND-SYMBOL-BAKED), the
  ;; compiler on every NAME-EQ of a fresh string.
  (let ((h1 40389) (h2 48879)          ; #x9DC5 / #xBEEF
        (len (array-length name-string))
        (i 0)
        (kind (cond ((%prim-simple-string-p name-string) 0)
                    ((%prim-base-string-p name-string) 1)
                    (t 2))))
    (declare (type (unsigned-byte 16) h1 h2) (type (unsigned-byte 56) len i) (type fixnum kind)
             (optimize (speed 3) (safety 0)))
    (loop
      (when (>= i len) (return nil))
      (let ((c (cond ((eql kind 0) (the (unsigned-byte 32) (%word-aref name-string i)))
                     ((eql kind 1) (the (unsigned-byte 32) (%u8-ref name-string i)))
                     (t (the (unsigned-byte 32) (%prim-aref name-string i))))))
        (declare (type (unsigned-byte 32) c))
        ;; CHAR-UPCASE of the code, Unicode as the host's (SBCL's STRING-UPCASE in
        ;; cross.lisp): ASCII inline, the rest by table.  ASCII-only here hashed a name
        ;; holding a lower-case non-ASCII letter differently from the build host.
        (setq c (if (< c 128)
                    (if (and (>= c 97) (<= c 122)) (- c 32) c)
                    (%code-upcase c)))
        (setq c (logand c 65535))
        ;; %FIXNUM-* (raw), as prelude.lisp's version: every product is below
        ;; 2^25 (16-bit state x 9-bit prime), but plain * cannot prove that, and
        ;; each character went through GENERIC-MULTIPLY -- this override ran no
        ;; faster than the allocating one it replaced (1.95 us for an 18-char
        ;; name on the Pi 5; a native clone with the raw multiply: 0.7 us).
        (setq h1 (logand (%fixnum-* (logxor h1 c) 403) 65535))
        (setq h2 (logand (%fixnum-* (logxor h2 c) 89) 65535)))
      (setq i (+ i 1)))
    (let ((combined (logior (ash (logand h1 +name-hash-hi-mask+) +name-hash-shift+)
                            (logand h2 +name-hash-lo-mask+))))
      (if (= combined 0) 1 combined))))

;;; PERF: NORMALIZE-NAME / NAME-EQ in-image.  compiler.lisp's versions hash
;;; (SYMBOL-NAME SYM), and every symbol already CARRIES that hash in slot 0: a
;;; CL symbol [hash package name] (%MAKE-CL-SYMBOL stores
;;; COMPUTE-NAME-HASH of the name), a native MVM symbol or keyword [hash].
;;; Recovering the name first -- a table lookup, or for a hash the table lacks a
;;; walk of every package's symbols hashing each -- made NAME-EQ, which the
;;; compiler's analysis passes call constantly, about 30% of loading kiln-zero
;;; on the Pi 5 (perf -g).  NIL and T are immediates, not slotted objects.
(defun normalize-name (sym)
  (cond
    ((integerp sym) sym)
    ((null sym) (compute-name-hash "NIL"))
    ((eq sym t) (compute-name-hash "T"))
    ((symbolp sym) (%word-aref sym 0))    ; one load: AREF of a symbol is %AREF-SLOW
    ((stringp sym) (compute-name-hash sym))
    (t 0)))

(defun name-eq (sym name-string)
  (and (symbolp sym)
       (= (normalize-name sym) (compute-name-hash name-string))))

;;; PERF: the macroexpansion memo's epoch check, in-image.  compiler.lisp's
;;; host-safe version asks (FBOUNDP '%GC-EPOCH) and FUNCALLs it by name on EVERY
;;; memo lookup; in the image that is a symbol resolution through
;;; %SYM-NAME-OR-HASH -> COMPUTE-NAME-HASH each time (3.6% of loading kiln-zero
;;; on the Pi 5).  %GC-EPOCH always exists here.
(defun %mexp-memo-epoch () (%gc-epoch))

;;; PERF: in-image identity key for the macroexpansion memo (compiler.lisp's
;;; host stub uses SXHASH).  The tagged word of the form object; entries are
;;; EQ-validated so a GC-moved form simply misses.
(defun %form-key (form) (%val->word form))

;;; THE QUOTE POOL ON A WORKER (compiler.lisp's %E2-CONST-REGISTER is the host
;;; and single-threaded definition).  The pool is shared memory.  A value the
;;; worker does not own -- a symbol, anything main made -- goes in it as
;;; before, under the runtime lock so a grown vector is shared too.  A value it
;;; DOES own -- a string or list its own reader made: every literal of a form a
;;; REPL thread reads and EVALs -- may not: the shared-store guard refuses the
;;; store, and nothing could keep the entry valid once the worker's region
;;; collects.  It goes in the thread's own pool (*E2-THREAD-POOL*, indices from
;;; %E2-THREAD-POOL-BASE).  The JIT bakes or vectors constants from the SHARED
;;; pool only; a worker's modules are interpreted (%MVM-EVAL-FORMS-WORKER).
;;;
;;; A COROUTINE IS MAIN HERE, NOT A WORKER.  It has a binding block, so the
;;; %DYNB-BLOCK test alone took it for a worker and sent it down the locked
;;; path, where the pool's doubled vector is made in the lock arena.  The arena
;;; is 32 MB and a locked section must not outgrow its slice: a pool of a
;;; million entries doubles to 16 MB, which fits only an empty arena, and the
;;; next doubling never fits.  cortez booting TI's machine in a coroutine died
;;; "heap exhausted" with 7 GB of region 0 free, the slice being collected again
;;; and again.  A coroutine runs on the main OS thread and allocates in region 0
;;; exactly as main does, so it registers exactly as main does.
(defun %e2-const-register (value)
  (cond ((or (eql (mem-ref #x10000DB8 :u32) 0) (eql (modus.runtime::%dynb-block) 0)
             (%mvm-on-main-thread-p))
         (%e2-const-register-1 value))
        ((modus.runtime::%own-region-object-p value)
         (%e2-thread-const-register value))
        (t
         (%rt-enter)
         (unwind-protect
              (progn
                ;; room for the pool's first vector, or a doubling of it
                (%rt-reserve (+ 16384 (if (consp *e2-const-pool*)
                                          (* 16 (length (car *e2-const-pool*)))
                                          0)))
                (%e2-const-register-1 value))
           (%rt-leave)))))

(defun %e2-thread-const-register (value)
  (let ((holder *e2-thread-pool*))
    (unless holder
      (setq holder (cons (make-array 64 :initial-element nil) 0))
      (setq *e2-thread-pool* holder))
    (let ((idx (cdr holder)) (vec (car holder)))
      (when (>= idx (length vec))
        (let ((new (make-array (* 2 (length vec)) :initial-element nil)) (i 0))
          (loop
            (when (>= i idx) (return nil))
            (setf (aref new i) (aref vec i))
            (setq i (+ i 1)))
          (setq vec new)
          (setf (car holder) new)))
      (setf (aref vec idx) value)
      (setf (cdr holder) (+ idx 1))
      (+ idx (%e2-thread-pool-base)))))
