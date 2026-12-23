;;;; cross.lisp - Universal Cross-Compilation for Modus
;;;;
;;;; The endgame: a running Modus instance on any architecture can
;;;; build kernel images for any other architecture.
;;;;
;;;; Pipeline:
;;;;   1. Read embedded source (plain Lisp text)
;;;;   2. Compile through MVM compiler (target-independent)
;;;;   3. Select target descriptor for desired architecture
;;;;   4. Translate MVM bytecode to native code via target translator
;;;;   5. Emit bootable kernel image with target's boot code
;;;;   6. Embed same source text in new image (for self-replication)

(in-package :modus.mvm)

;;; ============================================================
;;; Compilation Module
;;; ============================================================

(defstruct mvm-module
  name              ; module name (keyword)
  bytecode          ; byte vector of MVM bytecode
  function-table    ; list of function-info structs
  constant-table    ; list of constant values
  source-text       ; original source text (for embedding)
  metadata)         ; plist of additional info

(defstruct mvm-function-info
  name              ; function name (symbol or string)
  name-hash         ; hash of function name (for runtime lookup)
  param-count       ; number of parameters
  bytecode-offset   ; offset into module bytecode
  bytecode-length   ; length of this function's bytecode
  native-offset     ; offset in native code (filled by translator)
  native-length     ; length of native code (filled by translator)
  prepack-req)      ; required count when callers may PRE-PACK its &rest list
                    ; (compile-call's static-rest path: nargs slot = 255), else NIL

(defvar *fn-prepack-req* nil
  "While a translator runs: bytecode offset -> PREPACK-REQ for each function
   whose callers may pre-pack its &rest list.  The translators record it in the
   function's call pad, so a run-time redefinition can route those calls
   through an adapter that understands the convention (mvm-eval.lisp).")

;;; ============================================================
;;; Image Builder
;;; ============================================================

(defstruct kernel-image
  target            ; target descriptor
  boot-code         ; byte vector of boot code (architecture-specific)
  native-code       ; byte vector of translated native code
  constant-data     ; byte vector of constant pool
  source-blob       ; embedded source text (for next-generation compilation)
  symbol-table      ; NFN table data
  gc-metadata       ; GC root information
  image-bytes       ; final assembled image (byte vector)
  entry-point       ; offset of kernel-main in native code
  native-image-offset ; byte offset of native-code start within raw image bytes
                      ; (i.e. (length boot-code) + jmp-size).  Used by ELF wrappers
                      ; to compute correct virtual addresses for the symbol table.
  constant-pool-offset ; byte offset of constant-pool start within raw image
                       ; bytes, after the 16-byte-virtual-address alignment pad.
                       ; Used by apply-li-const-patches to compute pool vaddr.
  metadata)         ; plist of image metadata

;;; ============================================================
;;; Cross-Compilation Pipeline
;;; ============================================================

(defvar *ppc-export-marker-offset* nil
  "Set while translating for PowerPC: the bytecode offset of %NPPC-EXPORT-TABLE,
   in front of which translate-ppc.lisp writes the native tier's export table.")

(defvar *arm32-export-marker-offset* nil
  "Set while translating for arm32: the bytecode offset of %NARM-EXPORT-TABLE, in front
   of which translate-arm32.lisp writes the native tier's export table.")

(defvar *late-source-fills* nil
  "Alist (PLACEHOLDER . FUNCTION): before a compilation reads its source, each
   PLACEHOLDER string in it is replaced by FUNCTION's text, called THEN -- after
   the build script and the target's boot descriptor have set every flag, which
   is when a value the image must carry about its own translation is final
   (jit-68k-native.lisp's emitter settings).  NIL: nothing to fill.")

(defun late-source-fill (text)
  (dolist (f *late-source-fills* text)
    (let ((p (search (car f) text)))
      (when p
        (setq text (concatenate 'string (subseq text 0 p) (funcall (cdr f))
                                (subseq text (+ p (length (car f))))))))))

(defun %read-image-source (source)
  "The forms of SOURCE -- a source text, or a cell (BUILD-IMAGE's
   :SOURCE-CELL) whose text is taken and the cell emptied -- after the target's
   width-constant block: a fresh list (FORMS LINES BLOB-TEXT), LINES the
   vector of each form's line, BLOB-TEXT the text for the source blob (\"\"
   unless *EMBED-SOURCE-BLOB*).

   A FUNCTION OF ITS OWN SO THE TEXT DIES WITH ITS FRAME.  A modus frame keeps
   every value it computed in a slot until it returns, and a conservative stack
   scan reads all of them, so text held in COMPILE-SOURCE-TO-MODULE's frame --
   even in a temporary -- would live through the whole compile.

   THE TWO TEXTS ARE READ ONE AFTER THE OTHER, NOT CONCATENATED.  Reading the
   block and then the source gives the forms and lines reading their
   concatenation gives (the block ends with a newline and changes no package;
   each line of the source's forms is offset by the block's newline count),
   without a third copy of an ~9 M-character text.  The concatenation is made
   only for the source blob, and only when one is embedded."
  (let ((text (if (consp source)
                  (prog1 (car source) (setf (car source) nil))
                  source)))
    (setq text (late-source-fill text))
    (let* ((width-text (width-constants-source))
           (wfl (read-all-forms-with-locations width-text))
           (sfl (read-all-forms-with-locations text))
           (shift (count #\Newline width-text))
           (wl (cdr wfl)) (sl (cdr sfl))
           (lines (make-array (+ (length wl) (length sl)))))
      (replace lines wl)
      (dotimes (i (length sl))
        (setf (aref lines (+ (length wl) i)) (+ shift (aref sl i))))
      (list (nconc (car wfl) (car sfl))
            lines
            (if *embed-source-blob* (concatenate 'string width-text text) "")))))

(defun compile-source-to-module (source-text &key (name :kernel))
  "Phase 1: Compile Lisp source text to an MVM module.
   This is 100% target-independent.
   Delegates to the MVM compiler (compiler.lisp) for the actual
   compilation, then converts the result to an mvm-module for
   the image building pipeline.
   SOURCE-TEXT may be a cell (BUILD-IMAGE's :SOURCE-CELL): its text is taken
   and the cell emptied."
  ;; Read source forms with line numbers.  Phase markers (gated on
  ;; *static-build-p*, i.e. the self-host --compile) name the phase a fatal
  ;; came from — read vs compile vs module-conversion — so a bare
  ;; `#(TYPE-ERROR NIL)` is no longer phase-anonymous.
  (when *static-build-p* (format t "  PHASE read~%"))
  ;; WS5 Phase 2b: the target's numeric-width DEFCONSTANT block goes first.
  ;; Done HERE, not in each build script, so no script can forget it — 13
  ;; scripts bake the numeric tower and a missing constant would NOT fail
  ;; loudly: compile-variable-ref falls through to a global SYMBOL-VALUE read
  ;; returning NIL, silently miscompiling the tower.  Central + unconditional
  ;; removes that failure mode by construction.  (%READ-IMAGE-SOURCE.)
  ;;
  ;; THE FORMS ARE HANDED OVER, NOT SHARED: the read list is MVM-COMPILE-ALL's
  ;; alone, which drops each form as it compiles it; held here as well, all of
  ;; it would stay live to the end.
  (let* ((rd (%read-image-source source-text))
         (forms (pop rd))
         (source-lines (pop rd))
         (blob-text (pop rd))
         ;; Compile all forms through the MVM compiler
         (compiled-mod (progn
                         (setq source-text nil)
                         (when *static-build-p*
                           (format t "  PHASE compile (~D forms)~%" (length forms)))
                         (mvm-compile-all (prog1 forms (setq forms nil))
                                          :source-lines source-lines)))
         ;; Convert to mvm-module for the image pipeline
         (module (progn
                   (when *static-build-p* (format t "  PHASE module-convert~%"))
                   (compiled-module-to-mvm-module compiled-mod blob-text))))
    (when *static-build-p* (format t "  PHASE module-done~%"))
    (setf (mvm-module-name module) name)
    (maybe-dump-mvm-function module)
    module))

(defun maybe-dump-mvm-function (module)
  "Print one function's MVM bytecode when MODUS_MVM_DUMP names it.  Inert
   otherwise: an env knob, like MODUS_SYMMAP.

   WHY THIS IS WORTH A PERMANENT INSTRUMENT.  Every back-end bug found in this
   port was found by comparing WHAT THE MVM SAID to WHAT THE TARGET EMITTED —
   and until now only one of those two was readable.  MODUS_SYMMAP plus gdb
   gives the native side; this gives the side it has to agree with, so a
   disagreement can be pointed at instead of inferred.  Name substrings match,
   so MODUS_MVM_DUMP=%GV-CELL prints %GV-CELL and %GV-CELL-SLOW both."
  (let ((want (sb-posix-getenv-safe "MODUS_MVM_DUMP")))
    (when (and want (plusp (length want)))
      (let ((bytes (mvm-module-bytecode module)))
        (dolist (fi (mvm-module-function-table module))
          (let ((nm (string (mvm-function-info-name fi))))
            (when (search want nm)
              (format t "~&=== MVM ~A  bytecode ~D..~D (~D bytes), params ~D~%"
                      nm (mvm-function-info-bytecode-offset fi)
                      (+ (mvm-function-info-bytecode-offset fi)
                         (mvm-function-info-bytecode-length fi))
                      (mvm-function-info-bytecode-length fi)
                      (mvm-function-info-param-count fi))
              (disassemble-mvm bytes
                               :start (mvm-function-info-bytecode-offset fi)
                               :end (+ (mvm-function-info-bytecode-offset fi)
                                       (mvm-function-info-bytecode-length fi))))))))))

(defun sb-posix-getenv-safe (var)
  "Read an environment variable without assuming the host package is loaded."
  (let ((f (find-symbol "POSIX-GETENV" "SB-EXT")))
    (and f (funcall f var))))

(defun translate-module-to-native (module target &key into-buf)
  "Phase 2: Translate MVM bytecode to native code for TARGET.
   Calls the target's bulk translator with (bytecode function-table),
   extracts native bytes from the architecture-specific buffer,
   and maps native offsets back to mvm-function-info structs.

   When INTO-BUF is an a64-buffer (AArch64 only), the translator appends
   into that buffer instead of creating a fresh one, and we return the
   buffer itself (so the caller can append more — e.g. handler-stack
   helpers, deferred boot-side fixups — before resolving fixups once)."
  (let ((translator (target-translate-fn target))
        (modus.mvm::*aarch64-translate-into-buf* into-buf))
    ;; SETQ, not a LET binding: the self-hosted builds bake this function and
    ;; rewrite the LET above for the same reason (build-modus-selfhost #210).
    (setq *fn-prepack-req*
          (let ((h (make-hash-table :test 'eql)))
            (dolist (fi (mvm-module-function-table module) h)
              (when (mvm-function-info-prepack-req fi)
                (setf (gethash (mvm-function-info-bytecode-offset fi) h)
                      (mvm-function-info-prepack-req fi))))))
    (unless translator
      (error "No translator installed for target ~A" (target-name target)))
    (let* ((fn-list (mvm-module-function-table module))
           (bytecode (mvm-module-bytecode module))
           ;; Build function table in the format each translator expects
           (fn-table (build-translator-fn-table fn-list target)))
      ;; 68k threaded cold code with a HOT list (MODUS_68K_HOT): the named
      ;; functions stay native.  The translator is given their bytecode offsets.
      (when (and (boundp 'modus.mvm::*68k-hot-names*)
                 (symbol-value 'modus.mvm::*68k-hot-names*)
                 (symbol-value 'modus.mvm::*68k-threaded*))
        (let ((names (symbol-value 'modus.mvm::*68k-hot-names*))
              (h (make-hash-table :test 'eql)))
          (dolist (fi fn-list)
            (when (gethash (string (mvm-function-info-name fi)) names)
              (setf (gethash (mvm-function-info-bytecode-offset fi) h) t)))
          (format t "~&;; 68k threaded: ~D hot functions stay native~%" (hash-table-count h))
          (setf (symbol-value 'modus.mvm::*68k-threaded*) h)))
      ;; Call the bulk translator — returns (values buf fn-map)
      ;; fn-map maps function-name → label (x86-64/i386/arm32)
      ;; or bytecode-offset → native-byte-offset (aarch64/riscv/ppc/68k)
      (multiple-value-bind (buf fn-map)
          (let ((table fn-table)
                ;; The checked-arith slow paths' targets (riscv; aarch64 binds
                ;; its own three offsets in the unified path below).
                (modus.mvm::*riscv-genarith-offsets*
                  (let ((acc nil))
                    (dolist (fi fn-list acc)
                      (let ((nm (string (mvm-function-info-name fi))))
                        (when (member nm '("GENERIC-ADD" "GENERIC-SUBTRACT" "GENERIC-MULTIPLY")
                                      :test #'string-equal)
                          (push (cons (string-upcase nm) (mvm-function-info-bytecode-offset fi))
                                acc)))))))
            ;; the PowerPC native tier's export table goes in front of this
            ;; function (translate-ppc.lisp *PPC-EXPORT-MARKER-OFFSET*)
            ;; ... and the arm32 tier's (translate-arm32.lisp *ARM32-EXPORT-MARKER-OFFSET*)
            (setq modus.mvm::*arm32-export-marker-offset*
                  (let ((fi (find "%NARM-EXPORT-TABLE" fn-list
                                  :key (lambda (fi) (string (mvm-function-info-name fi)))
                                  :test #'string-equal)))
                    (and fi (mvm-function-info-bytecode-offset fi))))
            (setq modus.mvm::*ppc-export-marker-offset*
                  (let ((fi (find "%NPPC-EXPORT-TABLE" fn-list
                                  :key (lambda (fi) (string (mvm-function-info-name fi)))
                                  :test #'string-equal)))
                    (and fi (mvm-function-info-bytecode-offset fi))))
            (handler-case (funcall translator bytecode table)
              (error (e)
                (format t "  translator error: ~A~%" e)
                ;; in modus, a fault's condition carries the stack it happened at: say where
                (let* ((p (find-package "MODUS-INT"))
                       (f (and p (find-symbol "%PRINT-FAULT-BACKTRACE" p))))
                  (when (and f (fboundp f))
                    (ignore-errors (funcall f *standard-output* e))))
                ;; FAIL CLOSED: an image missing the rest of its code is not a build.  (This
                ;; used to return an empty buffer and go on with a "partial result"; the
                ;; attested builder then signed a manifest over what came of it.)
                (error "translator failed (~A): ~A" (target-name target) e))))
        ;; WS4-S3 DIAG: how many out-of-module (synthetic) CALL relocs did the
        ;; image-build translation produce?  Should be 0 for a self-contained
        ;; image module — a nonzero count means unpatched `movabs rax,0;call rax`
        ;; sites are baked into the image and would crash at boot.
        (when (and (boundp 'modus.mvm.x64::*x64-call-relocs*)
                   (symbol-value 'modus.mvm.x64::*x64-call-relocs*))
          (format t "  WS4-S3 DIAG: image-build produced ~D out-of-module call relocs~%"
                  (length (symbol-value 'modus.mvm.x64::*x64-call-relocs*))))
        ;; x64: the fixup list (a list per rel32 reference -- millions for the CLI) was
        ;; resolved inside the translator; drop it BEFORE the bytes are copied out, or the
        ;; copy's allocation finds it still live.  The attested builder (a 316 MB semispace)
        ;; ran out of heap there building the x64 CLI, and the copy came back empty.
        (when (and (not into-buf) (eq (target-name target) :x86-64)
                   (typep buf 'modus.asm::code-buffer))
          (setf (modus.asm::code-buffer-fixups buf) nil))
        (let ((native-bytes
               ;; When appending into a shared a64-buffer, fixups aren't
               ;; resolved yet — extracting bytes now would yield placeholder
               ;; bytes for unresolved BL/B targets.  The caller resolves
               ;; and slices afterwards.  Return a length-only fake so
               ;; fn-info native-offset proportional fallback math still
               ;; works for arches that need it.
               (if into-buf
                   (make-array 0 :element-type '(unsigned-byte 8))
                   (extract-native-bytes buf target))))
          ;; x64: the code buffer (3x the bytecode) is done with once the bytes
          ;; are out; drop it rather than leave it to whatever stack slot still
          ;; names BUF.
          (when (and (not into-buf) (eq (target-name target) :x86-64)
                     (typep buf 'modus.asm::code-buffer))
            (setf (modus.asm::code-buffer-bytes buf) (make-array 0 :element-type '(unsigned-byte 8))))
          (if (and fn-map (hash-table-p fn-map))
              ;; Accurate mapping from translator
              (dolist (fn-info fn-list)
                (let* ((name (string (mvm-function-info-name fn-info)))
                       ;; Try name-keyed lookup first (x86-64/i386/arm32)
                       (entry (gethash name fn-map))
                       ;; Fall back to bytecode-offset-keyed (aarch64 etc)
                       (bc-entry (unless entry
                                   (gethash (mvm-function-info-bytecode-offset fn-info)
                                            fn-map))))
                  (let ((pos (cond
                               ((integerp entry) entry)
                               ((and entry (typep entry 'modus.asm::label))
                                (modus.asm:label-position entry))
                               ((integerp bc-entry) bc-entry)
                               (t nil))))
                    (if pos
                        (setf (mvm-function-info-native-offset fn-info) pos)
                        ;; Fallback for functions not in fn-map
                        (let ((total-bc (max 1 (length bytecode)))
                              (total-native (length native-bytes)))
                          ;; WS5 DIAG: a fn missing from fn-map gets a PROPORTIONAL
                          ;; offset that can land in the constant-data region → boot
                          ;; entry / by-name calls jump into data → SIGILL.  Log every
                          ;; miss so the in-image self-compile's mislocated tail
                          ;; (KERNEL-MAIN etc.) is named.
                          (format t "  WS5-FNMAP-MISS ~A bc-off=~D~%"
                                  name (mvm-function-info-bytecode-offset fn-info))
                          (setf (mvm-function-info-native-offset fn-info)
                                (truncate (* (mvm-function-info-bytecode-offset fn-info)
                                             total-native) total-bc)))))
                  ;; Native length: distance to next function or end of code
                  (setf (mvm-function-info-native-length fn-info) 0)))
              ;; Proportional mapping (fallback for architectures without fn-map)
              (let ((total-bc (max 1 (length bytecode)))
                    (total-native (length native-bytes)))
                (dolist (fn-info fn-list)
                  (let* ((bc-off (mvm-function-info-bytecode-offset fn-info))
                         (bc-len (mvm-function-info-bytecode-length fn-info))
                         (native-off (truncate (* bc-off total-native) total-bc))
                         (native-len (truncate (* bc-len total-native) total-bc)))
                    (setf (mvm-function-info-native-offset fn-info) native-off)
                    (setf (mvm-function-info-native-length fn-info) native-len)))))
          native-bytes)))))

(defun build-translator-fn-table (fn-list target)
  "Build a function table in the format the target's translator expects.
   x86-64 and i386 want a list of (name offset length).
   Others want a hash-table of index → bytecode-offset."
  (let ((name (target-name target)))
    (if (member name '(:x86-64 :i386 :arm32 :armv7 :armv7-rpi))
        ;; List of (name offset length)
        (mapcar (lambda (fi)
                  (list (string (mvm-function-info-name fi))
                        (mvm-function-info-bytecode-offset fi)
                        (mvm-function-info-bytecode-length fi)))
                fn-list)
        ;; Hash-table of index → bytecode-offset (riscv64, aarch64, ppc64, ppc32, 68k)
        (let ((ht (make-hash-table)))
          (loop for fi in fn-list
                for i from 0
                do (setf (gethash i ht)
                         (mvm-function-info-bytecode-offset fi)))
          ht))))

(defun extract-native-bytes (buf target)
  "Extract a byte vector from an architecture-specific native code buffer."
  (cond
    ;; If it's already a byte vector, return as-is
    ((and (typep buf 'vector)
          (or (zerop (length buf))
              (integerp (aref buf 0))))
     buf)
    ;; Try known buffer types by target name
    (t
     (let ((name (target-name target)))
       (handler-case
           (ecase name
             ((:riscv64 :riscv32)
              ;; rv-buffer has bytes slot with position tracking fill
              (rv-buffer-to-bytes buf))
             (:aarch64  (a64-buffer-to-bytes buf))
             ((:ppc64 :ppc32) (ppc-buffer-to-bytes buf))
             (:i386     (modus.mvm.i386:i386-buffer-to-bytes buf))
             (:68k      (m68k-buffer-to-bytes buf))
             ((:arm32 :armv7 :armv7-rpi) (arm32-buffer-to-bytes buf))
             (:x86-64
              ;; x64 translator uses code-buffer from modus.asm
              (let* ((raw (modus.asm:code-buffer-bytes buf))
                     (len (modus.asm:code-buffer-position buf))
                     (result (make-array len :element-type '(unsigned-byte 8))))
                (dotimes (i len result)
                  (setf (aref result i) (aref raw i))))))
         ;; never an empty result: that is an image with no code ("native 0")
         (error (e)
           (error "extract-native-bytes (~A): ~A" name e)))))))

;;; A 32-bit target whose collector sizes #x13 as bytes (68k under
;;; MODUS_NARROW_STRINGS) pools a narrow literal as bytes too: header, the
;;; target's padding words (none on 68k), a byte per character.
(defvar *pool-narrow-strings* nil)

;;; INIT-ONLY LITERALS (the bare Mac's saved core): an EQUAL table of strings
;;; only boot reads -- the boot tables' packed text.  BUILD-CONSTANT-POOL lays
;;; them out LAST, after an 8-byte "modusINI" marker at *POOL-INIT-START*
;;; (pool-relative), and the image assembly moves that tail past the NFN table
;;; and the footer, to the very end of the resident image; mac68k-core.lisp then
;;; starts the static heap at the marker, over text a core boot never reads.
;;; NIL: one pool, as always.
(defvar *pool-init-only* nil)
(defvar *pool-align* 16
  "A pooled object's alignment.  The bare Mac's 8-byte granule (translate-68k
   *68K-TAGS3*) needs 8: a sixth of its pool was padding.")
(defvar *pool-coalesce* nil
  "T: one pooled object per distinct string, however many constants name it --
   the bare Mac's pool held 4,921 strings, 2,773 distinct (38 KB).  A narrow
   literal is copied at each evaluation (%FRESH-STRING), so none is mutated in
   place, and CL lets a compiler coalesce similar literals.")
(defvar *pool-init-start* nil)
(defvar *pool-init-base* nil
  "NIL: the pool's init-only tail is linked where it lies, last in the resident
   image.  An address: it is LINKED there (16-aligned), though the file still
   carries it last -- the bare Mac's 1 MB map, whose runtime-data region sits
   where the tail would; scripts/mac68k-core.lisp puts the bytes at this address
   for the core run, and a core boot never reads them.")

(defun build-constant-pool (module target)
  "Build the constant pool for the image.
   Lays out compound constants (currently: strings) as full heap objects
   so that LI-CONST can load tagged pointers into them directly.
   Returns (values pool-bytes addr-table) where ADDR-TABLE is a vector
   indexed by constant-pool index, holding a POOL-RELATIVE tagged offset
   (with object/cons tag already OR'd in).  Image-assembly adds the pool's
   image-relative base to each entry to compute the final tagged address
   used when patching LI-CONST instructions in native code.

   Currently only STRING constants are laid out as real heap objects;
   other compound types keep falling through compile-quote's inline
   emit path and never reach the constant table.  Primitives also do
   not reach here — compile-quote handles them directly.  Any constant
   that does land here without a heap-object layout gets a single zero
   word and addr-table[idx] = 0 (LI-CONST will load tag-0, which the
   patch step leaves unmodified — caller code must not rely on it)."
  (let* ((buf (make-mvm-buffer-sized (* 1024 1024)))
         (word-size (target-word-size target))
         (constants (mvm-module-constant-table module))
         (n (length constants))
         (addr-table (make-array n :initial-element 0))
         (big (target-big-endian-p target))
         (seen (and *pool-coalesce* (make-hash-table :test 'equal))))
    ;; POOL WORDS ARE WRITTEN IN THE TARGET'S BYTE ORDER.  mvm-emit-u32/u64 are
    ;; little-endian, which is right for seven targets and byte-swaps every
    ;; header and character of a pooled string on ppc and 68k -- found when
    ;; li-const was first implemented for PowerPC.
    (flet ((emit-word (val)
             (let ((nbytes word-size))
               (if big
                   (loop for i from (1- nbytes) downto 0
                         do (mvm-emit-byte buf (logand (ash val (* -8 i)) #xFF)))
                   (loop for i from 0 below nbytes
                         do (mvm-emit-byte buf (logand (ash val (* -8 i)) #xFF)))))))
    ;; MODUS_POOL_STATS: what the pool holds, largest first.
    (when (sb-ext:posix-getenv "MODUS_POOL_STATS")
      (let ((rows nil) (kinds (make-hash-table :test 'equal)))
        (dolist (c constants)
          (let ((k (type-of c)) (n (if (stringp c) (length c) 0)))
            (incf (gethash (if (consp k) (car k) k) kinds 0) (max n 1))
            (when (stringp c) (push (cons n c) rows))))
        (maphash (lambda (k v) (format t "~&;; pool: ~A ~D~%" k v)) kinds)
        (dolist (r (subseq (sort rows #'> :key #'car) 0 (min 30 (length rows))))
          (format t ";; pool string ~8D ~A ~S~%" (car r)
                  (if (every (lambda (c) (< (char-code c) 256)) (cdr r)) "n" "W")
                  (substitute #\Space #\Newline (subseq (cdr r) 0 (min 70 (car r))))))))
    (labels ((emit-one (constant idx)
             (typecase constant
               (string
                (let ((prev (and seen (gethash constant seen))))
                  (when prev
                    (setf (aref addr-table idx) prev)
                    (return-from emit-one nil)))
                ;; Each heap object is 16-byte aligned at its header.
                (loop while (/= 0 (mod (mvm-buffer-position buf) *pool-align*))
                      do (mvm-emit-byte buf 0))
                (let* ((obj-offset (mvm-buffer-position buf))
                       (len (length constant))
                       ;; THE LAYOUT AND THE TAG ARE TARGET FACTS, not x64's.
                       ;; This function baked `header | padding | slots' with tag
                       ;; #x09 for every target, which is right on x64 and
                       ;; AArch64 and wrong on the other seven: i386/ppc/68k put
                       ;; the first slot one word after the header (no padding),
                       ;; and riscv/arm32 additionally tag objects with 2 rather
                       ;; than 9, because tag 9 needs 16-byte alignment and a
                       ;; 32-bit granule is 8.
                       ;;
                       ;; Measured before the fix: a pooled string read on RISC-V
                       ;; reported length 0 — the header was looked for one word
                       ;; before where it sat, through the wrong tag.
                       (tag (target-object-tag target))
                       (data-off (target-object-data-offset target))
                       (pad-words (1- (/ data-off word-size))))
                  (if (and (or (and (= word-size 8) (= data-off 16))
                               *pool-narrow-strings*)
                           (every (lambda (c) (< (char-code c) 256)) constant))
                      ;; NARROW (compiler.lisp +SUBTAG-BASE-STRING+): header
                      ;; (count << 8) | #x13, the pad word, then a BYTE per
                      ;; character -- an eighth of the wide form.  x64 and AArch64
                      ;; only (8-byte words, data at +16): their collectors size
                      ;; #x13 as bytes.  A pooled string is a literal, which CL
                      ;; leaves immutable.
                      (progn
                        (emit-word (logior #x13 (ash len 8)))
                        (dotimes (i pad-words)
                          (emit-word 0))
                        (loop for c across constant
                              do (mvm-emit-byte buf (char-code c))))
                      (progn
                        ;; Header: (count << 8) | subtag-string (#x31), matching
                        ;; alloc-obj's runtime header format, then however many
                        ;; padding words this target's layout puts before the data.
                        (emit-word (logior #x31 (ash len 8)))
                        (dotimes (i pad-words)
                          (emit-word 0))
                        ;; One TAGGED character code per word, as every target's
                        ;; :alloc-string does.
                        (loop for c across constant
                              do (emit-word (ash (char-code c) 1)))))
                  (loop while (/= 0 (mod (mvm-buffer-position buf) *pool-align*))
                        do (mvm-emit-byte buf 0))
                  (setf (aref addr-table idx) (logior obj-offset tag))
                  (when seen (setf (gethash constant seen) (logior obj-offset tag)))))
               (keyword
                ;; STATIC KEYWORD (compile-keyword under *static-keywords-p*):
                ;; the same object :ALLOC-OBJ 1 +SUBTAG-KEYWORD+ builds at
                ;; runtime -- header (1 << 8) | #x53, the target's padding
                ;; words, then slot 0 = the tagged name hash.  It holds no heap
                ;; pointer, so it can live outside the heap: the collector never
                ;; moves it and never needs to scan it (pooled strings rely on
                ;; the same facts).  Boot seeds the keyword table with it
                ;; (%seed-static-keywords), so runtime interning returns it.
                (loop while (/= 0 (mod (mvm-buffer-position buf) *pool-align*))
                      do (mvm-emit-byte buf 0))
                (let* ((obj-offset (mvm-buffer-position buf))
                       (tag (target-object-tag target))
                       (data-off (target-object-data-offset target))
                       (pad-words (1- (/ data-off word-size))))
                  (emit-word (logior #x53 (ash 1 8)))
                  (dotimes (i pad-words)
                    (emit-word 0))
                  (emit-word (ash (normalize-name constant) 1))
                  (loop while (/= 0 (mod (mvm-buffer-position buf) *pool-align*))
                        do (mvm-emit-byte buf 0))
                  (setf (aref addr-table idx) (logior obj-offset tag))))
               (symbol
                ;; STATIC SYMBOL (compile-quote under *static-symbols-full*,
                ;; lean images): what %ALLOC-SYM3 builds -- header (3 << 8) |
                ;; #x50, padding, slot 0 the tagged name hash, slots 1 (package)
                ;; and 2 (name) NIL.  NIL lives at a fixed address outside the
                ;; heap, so the object holds no heap pointer and the collector
                ;; never needs to see it.
                (loop while (/= 0 (mod (mvm-buffer-position buf) *pool-align*))
                      do (mvm-emit-byte buf 0))
                (let* ((obj-offset (mvm-buffer-position buf))
                       (tag (target-object-tag target))
                       (data-off (target-object-data-offset target))
                       (pad-words (1- (/ data-off word-size))))
                  (emit-word (logior #x50 (ash 3 8)))
                  (dotimes (i pad-words)
                    (emit-word 0))
                  (emit-word (ash (normalize-name constant) 1))
                  (emit-word (ct-nil-value))
                  (emit-word (ct-nil-value))
                  (loop while (/= 0 (mod (mvm-buffer-position buf) *pool-align*))
                        do (mvm-emit-byte buf 0))
                  (setf (aref addr-table idx) (logior obj-offset tag))))
               (t
                ;; Non-string constants in the table are unexpected for now —
                ;; primitives are inlined by compile-quote, and other
                ;; compound types haven't been routed through yet.  Emit a
                ;; single zero so subsequent layout doesn't drift if such an
                ;; entry creeps in; addr-table[idx] stays 0.
                (emit-word 0)))))
      (setq *pool-init-start* nil)
      (flet ((init-p (c) (and *pool-init-only* (stringp c) (gethash c *pool-init-only*))))
        (loop for constant in constants for idx from 0
              unless (init-p constant) do (emit-one constant idx))
        (when (some #'init-p constants)
          (loop while (/= 0 (mod (mvm-buffer-position buf) 16))
                do (mvm-emit-byte buf 0))
          (setq *pool-init-start* (mvm-buffer-position buf))
          (loop for c across "modusINI" do (mvm-emit-byte buf (char-code c)))
          (loop for constant in constants for idx from 0
                when (init-p constant) do (emit-one constant idx)))))
    (values (mvm-buffer-take-bytes buf) addr-table))))

(defvar *nfn-table-p* t
  "NIL: the NFN table is emitted empty (count 0).  Nothing reads it at run time
   (NFN-LOOKUP is a stub); the bare Mac sets it, for 52 KB of resident image.")

(defun build-nfn-table (module target)
  "Build the NFN (Name-to-Function-Number) table.
   Maps name hashes to native code offsets."
  (let ((buf (make-mvm-buffer-sized
              (* 2 (target-word-size target)
                 (1+ (length (mvm-module-function-table module))))))
        (word-size (target-word-size target)))
    ;; Table format: [count:word] [hash:word addr:word]*
    (let ((functions (and *nfn-table-p* (mvm-module-function-table module))))
      (if (= word-size 8)
          (mvm-emit-u64 buf (length functions))
          (mvm-emit-u32 buf (length functions)))
      (dolist (fn-info functions)
        (if (= word-size 8)
            (progn
              (mvm-emit-u64 buf (mvm-function-info-name-hash fn-info))
              (mvm-emit-u64 buf (mvm-function-info-native-offset fn-info)))
            (progn
              (mvm-emit-u32 buf (mvm-function-info-name-hash fn-info))
              (mvm-emit-u32 buf (mvm-function-info-native-offset fn-info))))))
    (mvm-buffer-take-bytes buf)))

(defvar *embed-source-blob* nil
  "When NIL (the default since 2026-11-05), emit the MVMS header with a ZERO-length body
   instead of the whole source text.  A build that wants the blob sets it T: the
   build scripts do for MODUS_SOURCE_BLOB=1 (build-cli-common, build-cl-repl-common).
   It is a quarter of a board kernel -- 8.86 MB of a 38.4 MB Pi Zero image, loaded into
   RAM whole -- and nothing reads it.

   WHY THIS EXISTS.  Measured on the bare-metal RPi CL image: the blob is
   3,742,336 bytes of verbatim ASCII, 22% of a 17 MB image, and NOTHING READS
   IT AT RUNTIME — the only consumer, `read-embedded-source', is commented out
   at the one call site (see the `Get source' branch of build-image).  It is
   carried so an image can compile its NEXT generation (the WS5 self-hosting
   work: modus2/modus3).  A board that boots a REPL and loads a library never
   needs it, and over a 1 KB/s UART chain-load those bytes cost ~an hour.

   The header is still emitted with length 0 so the image metadata footer's
   source-blob offset arithmetic stays valid — that offset is computed from
   (length source-blob), so removing the field entirely would silently corrupt
   the footer rather than fail loudly.")

(defun embed-source-blob (source-text target)
  "Prepare the source text for embedding in the kernel image.
   The source is stored as plain ASCII text, readable by the
   self-contained reader (Phase 1a).  Suppressed by *EMBED-SOURCE-BLOB* = NIL."
  (let ((buf (make-mvm-buffer-sized 0))
        (source-text (if *embed-source-blob* source-text "")))
    ;; Source blob header: [magic:4 | length:4 (BYTES) | utf-8 text...]
    ;; UTF-8, not one truncated byte per char: the host reads the source as
    ;; UTF-8 (an em dash in a docstring is ONE char, code #x2014) and used to
    ;; emit its low byte, while an image reading the same file saw three
    ;; Latin-1 chars and emitted three bytes -- the two blobs differed by two
    ;; bytes per non-ASCII char (11178 bytes over the UEFI CL image) and the
    ;; host's copy was lossy.  Encoding here and decoding on the image side
    ;; (%selfhost-slurp-text) makes the blob the file's own bytes on both.
    (let ((nbytes 0))
      (loop for c across source-text
            do (let ((code (char-code c)))
                 (setq nbytes (+ nbytes (cond ((< code #x80) 1) ((< code #x800) 2)
                                              ((< code #x10000) 3) (t 4))))))
      (setf (mvm-buffer-bytes buf)
            (make-array (+ 8 nbytes (target-word-size target)) :element-type '(unsigned-byte 8)))
      (mvm-emit-u32 buf #x4D564D53)  ; "MVMS" magic
      (mvm-emit-u32 buf nbytes))
    (loop for c across source-text
          do (let ((code (char-code c)))
               (cond ((< code #x80) (mvm-emit-byte buf code))
                     ((< code #x800)
                      (mvm-emit-byte buf (logior #xC0 (ash code -6)))
                      (mvm-emit-byte buf (logior #x80 (logand code #x3F))))
                     ((< code #x10000)
                      (mvm-emit-byte buf (logior #xE0 (ash code -12)))
                      (mvm-emit-byte buf (logior #x80 (logand (ash code -6) #x3F)))
                      (mvm-emit-byte buf (logior #x80 (logand code #x3F))))
                     (t
                      (mvm-emit-byte buf (logior #xF0 (ash code -18)))
                      (mvm-emit-byte buf (logior #x80 (logand (ash code -12) #x3F)))
                      (mvm-emit-byte buf (logior #x80 (logand (ash code -6) #x3F)))
                      (mvm-emit-byte buf (logior #x80 (logand code #x3F)))))))
    ;; Align to word boundary
    (loop while (/= 0 (mod (mvm-buffer-position buf) (target-word-size target)))
          do (mvm-emit-byte buf 0))
    (mvm-buffer-take-bytes buf)))

;;; ============================================================
;;; ELF Wrappers (for QEMU -kernel loading)
;;; ============================================================

(defun emit-elf-be16 (buf val)
  "Emit 16-bit value in big-endian order."
  (mvm-emit-byte buf (logand (ash val -8) #xFF))
  (mvm-emit-byte buf (logand val #xFF)))

(defun emit-elf-be32 (buf val)
  "Emit 32-bit value in big-endian order."
  (mvm-emit-byte buf (logand (ash val -24) #xFF))
  (mvm-emit-byte buf (logand (ash val -16) #xFF))
  (mvm-emit-byte buf (logand (ash val -8) #xFF))
  (mvm-emit-byte buf (logand val #xFF)))

(defun emit-elf-be64 (buf val)
  "Emit 64-bit value in big-endian order."
  (emit-elf-be32 buf (logand (ash val -32) #xFFFFFFFF))
  (emit-elf-be32 buf (logand val #xFFFFFFFF)))

(defun wrap-in-elf32-be (raw-bytes load-addr e-machine)
  "Wrap raw image bytes in a minimal big-endian ELF32 executable.
   The entire raw image is loaded at LOAD-ADDR. Entry point is LOAD-ADDR
   (first byte of raw image = boot code entry stub)."
  (let* ((buf (make-mvm-buffer))
         (ehdr-size 52)
         (phdr-size 32)
         (hdr-total (+ ehdr-size phdr-size))
         (total-size (+ hdr-total (length raw-bytes)))
         (entry-addr (+ load-addr hdr-total)))
    ;; ---- ELF header (52 bytes) ----
    ;; e_ident: magic
    (mvm-emit-byte buf #x7F)
    (mvm-emit-byte buf (char-code #\E))
    (mvm-emit-byte buf (char-code #\L))
    (mvm-emit-byte buf (char-code #\F))
    ;; EI_CLASS=1 (32-bit), EI_DATA=2 (big-endian), EI_VERSION=1
    (mvm-emit-byte buf 1) (mvm-emit-byte buf 2) (mvm-emit-byte buf 1)
    ;; EI_OSABI + padding (9 bytes)
    (dotimes (i 9) (mvm-emit-byte buf 0))
    ;; e_type = ET_EXEC (2)
    (emit-elf-be16 buf 2)
    ;; e_machine
    (emit-elf-be16 buf e-machine)
    ;; e_version = 1
    (emit-elf-be32 buf 1)
    ;; e_entry = entry point (after ELF headers)
    (emit-elf-be32 buf entry-addr)
    ;; e_phoff = 52
    (emit-elf-be32 buf ehdr-size)
    ;; e_shoff = 0
    (emit-elf-be32 buf 0)
    ;; e_flags = 0
    (emit-elf-be32 buf 0)
    ;; e_ehsize = 52
    (emit-elf-be16 buf ehdr-size)
    ;; e_phentsize = 32
    (emit-elf-be16 buf phdr-size)
    ;; e_phnum = 1
    (emit-elf-be16 buf 1)
    ;; e_shentsize=0, e_shnum=0, e_shstrndx=0
    (emit-elf-be16 buf 0)
    (emit-elf-be16 buf 0)
    (emit-elf-be16 buf 0)
    ;; ---- Program header (32 bytes) ----
    ;; p_type = PT_LOAD (1)
    (emit-elf-be32 buf 1)
    ;; p_offset = 0 (load from start of file, including headers)
    (emit-elf-be32 buf 0)
    ;; p_vaddr = load_addr
    (emit-elf-be32 buf load-addr)
    ;; p_paddr = load_addr
    (emit-elf-be32 buf load-addr)
    ;; p_filesz = total file size
    (emit-elf-be32 buf total-size)
    ;; p_memsz = file size + 1MB extra for BSS/stack
    (emit-elf-be32 buf (+ total-size #x100000))
    ;; p_flags = PF_R|PF_W|PF_X (7)
    (emit-elf-be32 buf 7)
    ;; p_align = 4096
    (emit-elf-be32 buf #x1000)
    ;; ---- Raw image data ----
    (loop for b across raw-bytes do (mvm-emit-byte buf b))
    (mvm-buffer-used-bytes buf)))

(defun wrap-in-elf64-be (raw-bytes load-addr e-machine &optional (e-flags 0))
  "Wrap raw image bytes in a minimal big-endian ELF64 executable."
  (let* ((buf (make-mvm-buffer))
         (ehdr-size 64)
         (phdr-size 56)
         (hdr-total (+ ehdr-size phdr-size))
         (total-size (+ hdr-total (length raw-bytes)))
         (entry-addr (+ load-addr hdr-total)))
    ;; ---- ELF header (64 bytes) ----
    (mvm-emit-byte buf #x7F)
    (mvm-emit-byte buf (char-code #\E))
    (mvm-emit-byte buf (char-code #\L))
    (mvm-emit-byte buf (char-code #\F))
    ;; EI_CLASS=2 (64-bit), EI_DATA=2 (big-endian), EI_VERSION=1
    (mvm-emit-byte buf 2) (mvm-emit-byte buf 2) (mvm-emit-byte buf 1)
    (dotimes (i 9) (mvm-emit-byte buf 0))
    ;; e_type = ET_EXEC (2)
    (emit-elf-be16 buf 2)
    ;; e_machine
    (emit-elf-be16 buf e-machine)
    ;; e_version = 1
    (emit-elf-be32 buf 1)
    ;; e_entry (64-bit)
    (emit-elf-be64 buf entry-addr)
    ;; e_phoff = 64
    (emit-elf-be64 buf ehdr-size)
    ;; e_shoff = 0
    (emit-elf-be64 buf 0)
    ;; e_flags (e.g. 2 for PPC64 ELFv2 ABI)
    (emit-elf-be32 buf e-flags)
    ;; e_ehsize = 64
    (emit-elf-be16 buf ehdr-size)
    ;; e_phentsize = 56
    (emit-elf-be16 buf phdr-size)
    ;; e_phnum = 1
    (emit-elf-be16 buf 1)
    ;; e_shentsize=0, e_shnum=0, e_shstrndx=0
    (emit-elf-be16 buf 0)
    (emit-elf-be16 buf 0)
    (emit-elf-be16 buf 0)
    ;; ---- Program header (56 bytes) ----
    ;; p_type = PT_LOAD (1)
    (emit-elf-be32 buf 1)
    ;; p_flags = PF_R|PF_W|PF_X (7) — note: flags at offset 4 in ELF64
    (emit-elf-be32 buf 7)
    ;; p_offset = 0
    (emit-elf-be64 buf 0)
    ;; p_vaddr = load_addr
    (emit-elf-be64 buf load-addr)
    ;; p_paddr = load_addr
    (emit-elf-be64 buf load-addr)
    ;; p_filesz
    (emit-elf-be64 buf total-size)
    ;; p_memsz
    (emit-elf-be64 buf (+ total-size #x100000))
    ;; p_align = 4096
    (emit-elf-be64 buf #x1000)
    ;; ---- Raw image data ----
    (loop for b across raw-bytes do (mvm-emit-byte buf b))
    (mvm-buffer-used-bytes buf)))

;;; ============================================================
;;; Image Assembly
;;; ============================================================

(defun wrap-header-size-for-boot (boot-descriptor)
  "Return the byte size of any wrapper headers prepended to raw-bytes
   when wrapping the image for the given boot descriptor.  This is
   added to load-addr to compute virtual addresses for raw-bytes
   content (boot code, native code, constant pool, etc.).
   Returns 0 for un-wrapped (bare-metal) builds."
  (cond
    ((null boot-descriptor) 0)
    ;; Linux x64 ELF64: ELF header (64) + 1 program header (56) = 120
    ((eq (getf boot-descriptor :elf-format) :linux-x64) 120)
    ;; Windows PE32+: the PE headers and padding (boot/boot-win64.lisp).
    ((eq (getf boot-descriptor :elf-format) :win64) #x1000)
    ;; Linux AArch64 ELF64: same 64+56 layout as x64.
    ((eq (getf boot-descriptor :elf-format) :linux-aarch64) 120)
    ;; Linux i386 ELF32: ELF header (52) + 1 program header (32) = 84.
    ((eq (getf boot-descriptor :elf-format) :linux-i386) 84)
    ;; UEFI PE wrap: complex, no LI-CONST support yet
    ((getf boot-descriptor :uefi) 0)
    ;; Generic ELF32-be / ELF64-be wraps
    ((and (getf boot-descriptor :elf-machine)
          (= (getf boot-descriptor :elf-class 32) 32))
     (+ 52 32))    ; ELF32 ehdr (52) + 1 phdr (32)
    ((and (getf boot-descriptor :elf-machine)
          (= (getf boot-descriptor :elf-class 32) 64))
     (+ 64 56))    ; ELF64 ehdr (64) + 1 phdr (56)
    (t 0)))

(defun apply-aarch64-fn-addr-patches (raw-bytes image module boot-descriptor)
  "Walk *aarch64-fn-addr-patches* and write the runtime address of each
   target function into the MOVZ + MOVK immediate fields that the
   translator emitted as placeholders.

   Each patch entry is (native-byte-offset . target-bytecode-offset):
   the byte position of the MOVZ in the native code, and the bytecode
   offset of the target function.  We look up the function's
   native-offset (in mvm-function-info), compute its runtime virtual
   address, and write the low 16 bits into the MOVZ imm16 field and
   the high 16 bits into the MOVK imm16 field (4 bytes later).

   AArch64 MOVZ/MOVK encoding has imm16 at bits [20:5] of the 32-bit
   instruction word.  We read the existing instruction word, clear
   bits [20:5], OR in the new imm16, write back.

   ARCH GUARD: these are AArch64 MOVZ/MOVK patches — they are meaningless
   for any other target and CORRUPT it (a stale *aarch64-fn-addr-patches*
   from an earlier translation would otherwise stamp imm16 fields onto x64
   code, e.g. turning a `jne rel32` into a wild branch).  Only apply when
   the image target is AArch64/RPi."
  (let ((patches (and (member (getf boot-descriptor :arch) '(:aarch64 :rpi))
                      (boundp '*aarch64-fn-addr-patches*)
                      *aarch64-fn-addr-patches*)))
    (when patches
      (let* ((native-image-offset (or (kernel-image-native-image-offset image) 0))
             (declared-load-addr
              (or (and boot-descriptor (getf boot-descriptor :load-addr)) 0))
             ;; QEMU virt's `-kernel` loads AArch64 binaries at PA
             ;; load-addr + 0x80000 (Linux Image convention).  After
             ;; the boot stub enables MMU with offset mapping, native
             ;; code runs at identity-mapped VAs which equal those PAs.
             ;; So function-address constants must use load-addr + 0x80000.
             (arch (and boot-descriptor (getf boot-descriptor :arch)))
             (elf-fmt (and boot-descriptor (getf boot-descriptor :elf-format)))
             ;; Bare-metal QEMU AArch64 / RPi loads the kernel at
             ;; load-addr+0x80000 (Linux Image convention), so fn-addr
             ;; constants must point at load-addr+0x80000+offset.
             ;; Linux/AArch64 (`:linux-aarch64` elf-format) goes through
             ;; the normal ELF loader — no 0x80000 offset.
             (image-load-offset
              (if (and (member arch '(:aarch64 :rpi))
                       (not (eq elf-fmt :linux-aarch64)))
                  #x80000
                  0))
             ;; ELF wrapping prepends an ehdr+phdr (120 bytes for both
             ;; Linux/x64 and Linux/AArch64) ahead of the raw image
             ;; bytes.  native-image-offset is measured from the start
             ;; of raw-bytes (which doesn't include the ELF header), but
             ;; the runtime sees the file mapped at p_vaddr with file
             ;; offset 0 → raw byte K lives at vaddr load-addr+120+K.
             ;; So fn-addr constants must add the wrap header too.
             (wrap-header (wrap-header-size-for-boot boot-descriptor))
             ;; :code-vaddr-base (when set) relinks native code at a fixed
             ;; canonical VA independent of the physical load address; the
             ;; boot stub MMU-maps that VA onto wherever the image landed, so
             ;; ONE image runs at any load address.  Unset => VA=PA as before.
             (load-addr (or (getf boot-descriptor :code-vaddr-base)
                            (+ declared-load-addr image-load-offset wrap-header)))
             ;; Build bytecode-offset → native-offset lookup.
             (bc-to-native (make-hash-table :test 'eql)))
        (dolist (fn-info (mvm-module-function-table module))
          (when (mvm-function-info-native-offset fn-info)
            (setf (gethash (mvm-function-info-bytecode-offset fn-info) bc-to-native)
                  (mvm-function-info-native-offset fn-info))))
        (dolist (patch patches)
          (let* ((movz-byte-pos (car patch))
                 (target-bc-offset (cdr patch))
                 (target-native-offset (gethash target-bc-offset bc-to-native))
                 (movz-file-pos (+ native-image-offset movz-byte-pos))
                 (movk-file-pos (+ movz-file-pos 4)))
            (when target-native-offset
              ;; OR with +tag-function+ (3) at patch time so the
              ;; loaded value carries the function tag, matching the
              ;; x64 emit-or-reg-imm-3 path.  CALL-IND strips the
              ;; tag via SUB-3 before BLR.  Function entries are
              ;; 16-byte aligned (NOP pad after fn-addr alignment
              ;; loop) so the OR-3 produces a clean tag value.
              (let* ((target-vaddr (logior (+ load-addr
                                              native-image-offset
                                              target-native-offset)
                                           3))
                     (lo16 (logand target-vaddr #xFFFF))
                     (hi16 (logand (ash target-vaddr -16) #xFFFF)))
                (declare (ignore lo16 hi16))
                (patch-aarch64-mov-address raw-bytes movz-file-pos target-vaddr
                                           "function address"
                                           (+ load-addr movz-file-pos))))))))))

(defun apply-aarch64-code-bounds-patches (raw-bytes image boot-descriptor)
  "Patch the MOVZ+MOVK pairs that emit-aarch64-code-bounds-init left
   as placeholders in the boot stub.  The cross-link writes:
     code_base = load-addr + 0x80000 (image_load_offset for AArch64)
                  + native-image-offset
     code_end  = code_base + native-code-length
   into slots 0x10000160 / 0x10000168, matching the x64 emit-code-
   bounds-init contract that functionp (cl-eval.lisp) consumes."
  ;; ARCH GUARD (same class as apply-aarch64-fn-addr-patches): only apply to
  ;; an AArch64/RPi target — a stale patch-offset must never touch x64 code.
  (let ((cb-off (and (member (getf boot-descriptor :arch) '(:aarch64 :rpi))
                     (boundp 'modus.mvm::*aarch64-code-base-patch-offset*)
                     modus.mvm::*aarch64-code-base-patch-offset*))
        (ce-off (and (member (getf boot-descriptor :arch) '(:aarch64 :rpi))
                     (boundp 'modus.mvm::*aarch64-code-end-patch-offset*)
                     modus.mvm::*aarch64-code-end-patch-offset*)))
    (when (and cb-off ce-off boot-descriptor)
      (let* ((declared-load-addr (or (getf boot-descriptor :load-addr) 0))
             (arch (getf boot-descriptor :arch))
             (elf-fmt (getf boot-descriptor :elf-format))
             (image-load-offset
              (if (and (member arch '(:aarch64 :rpi))
                       (not (eq elf-fmt :linux-aarch64)))
                  #x80000
                  0))
             (wrap-header (wrap-header-size-for-boot boot-descriptor))
             (load-addr (or (getf boot-descriptor :code-vaddr-base)
                            (+ declared-load-addr image-load-offset wrap-header)))
             (native-image-offset (or (kernel-image-native-image-offset image) 0))
             (native-code-length (length (kernel-image-native-code image)))
             (code-base (+ load-addr native-image-offset))
             (code-end  (+ code-base native-code-length)))
        ;; Each patch site is a MOVZ at offset N (lo16) and a MOVK at
        ;; offset N+4 (hi16 lsl 16) — same convention the fn-addr
        ;; patcher uses.
        (patch-aarch64-mov-address raw-bytes cb-off code-base "code_base"
                                   (+ load-addr cb-off))
        (patch-aarch64-mov-address raw-bytes ce-off code-end "code_end"
                                   (+ load-addr ce-off))
        ;; Reset for next build.
        (setf modus.mvm::*aarch64-code-base-patch-offset* nil)
        (setf modus.mvm::*aarch64-code-end-patch-offset*  nil)))))

(defun %aarch64-word-at (raw-bytes file-pos)
  (logior (aref raw-bytes file-pos) (ash (aref raw-bytes (+ file-pos 1)) 8)
          (ash (aref raw-bytes (+ file-pos 2)) 16) (ash (aref raw-bytes (+ file-pos 3)) 24)))

(defun %aarch64-set-word-at (raw-bytes file-pos w)
  (dotimes (i 4)
    (setf (aref raw-bytes (+ file-pos i)) (logand (ash w (* i -8)) #xFF))))

(defun patch-aarch64-pcrel-address (raw-bytes file-pos site-va value what)
  "Fill the ADRP Xd ; ADD Xd,Xd,#lo12 pair at FILE-POS (whose VA is SITE-VA)
   so it forms VALUE (translate-aarch64 *A64-PCREL*).  VALUE 0 — a pool entry
   that does not exist — cannot be PC-relative, so the pair becomes
   MOVZ Xd,#0 ; NOP."
  (let* ((w0 (%aarch64-word-at raw-bytes file-pos))
         (w1 (%aarch64-word-at raw-bytes (+ file-pos 4)))
         (rd (logand w0 #x1F)))
    (unless (and (= (logand w0 #x9F000000) #x90000000)
                 (= (logand w1 #xFFC00000) #x91000000)
                 (= (logand w1 #x1F) rd) (= (logand (ash w1 -5) #x1F) rd))
      (error "cross-link: ~A: no ADRP/ADD pair at file offset #x~X" what file-pos))
    (unless site-va
      (error "cross-link: ~A: a PC-relative site at #x~X needs its VA" what file-pos))
    (if (zerop value)
        (progn (%aarch64-set-word-at raw-bytes file-pos (logior #xD2800000 rd))
               (%aarch64-set-word-at raw-bytes (+ file-pos 4) #xD503201F))
        (let ((pages (- (ash value -12) (ash site-va -12))))
          (unless (and (>= pages (- (ash 1 20))) (< pages (ash 1 20)))
            (error "cross-link: ~A: #x~X is out of ADRP reach of #x~X" what value site-va))
          (%aarch64-set-word-at raw-bytes file-pos
                                (logior (logand w0 #x9F00001F)
                                        (ash (logand pages 3) 29)
                                        (ash (logand (ash pages -2) #x7FFFF) 5)))
          (%aarch64-set-word-at raw-bytes (+ file-pos 4)
                                (logior (logand w1 #xFFC003FF)
                                        (ash (logand value #xFFF) 10)))))))

(defun patch-aarch64-mov-address (raw-bytes file-pos value what &optional site-va)
  "Fill the MOVZ (lsl 0) at FILE-POS and the MOVKs (lsl 16, 32, 48) that
   directly follow it FOR THE SAME REGISTER with successive halfwords of
   VALUE — two for an image linked below 4 GB, three when the translator was
   told the code lives higher (*A64-CODE-ADDR-WIDE*, docs/macos-hosting.md),
   four for a full quad.  An address that does not fit the placeholder is a
   BUILD error naming WHAT: silently truncating it would branch into the
   void at run time, which is how a missed site would otherwise show up.
   An ADRP at FILE-POS is the *A64-PCREL* placeholder: filled relative to
   SITE-VA, the VA of FILE-POS, instead (PATCH-AARCH64-PCREL-ADDRESS)."
  (when (= (logand (%aarch64-word-at raw-bytes file-pos) #x9F000000) #x90000000)
    (return-from patch-aarch64-mov-address
      (patch-aarch64-pcrel-address raw-bytes file-pos site-va value what)))
  (let* ((w0 (%aarch64-word-at raw-bytes file-pos))
         (rd (logand w0 #x1F))
         (n 1))
    (unless (= (logand w0 #xFFE00000) #xD2800000)
      (error "cross-link: ~A: no MOVZ Xd,#imm,LSL 0 at file offset #x~X" what file-pos))
    (loop
      (unless (and (< n 4)
                   (<= (+ file-pos (* 4 n) 4) (length raw-bytes))
                   (let ((w (%aarch64-word-at raw-bytes (+ file-pos (* 4 n)))))
                     (and (= (logand w #xFF800000) #xF2800000)         ; MOVK X
                          (= (logand (ash w -21) 3) n)                 ; LSL 16*n
                          (= (logand w #x1F) rd))))
        (return))
      (setq n (+ n 1)))
    (when (< n 2)
      (error "cross-link: ~A: MOVZ at #x~X has no MOVK after it" what file-pos))
    (unless (< value (ash 1 (* 16 n)))
      (error "cross-link: ~A: address #x~X needs more than the ~D halfwords the ~
              placeholder at #x~X has (link the code low, or build with the wide ~
              placeholders the hosted layout's :code-base turns on)"
             what value n file-pos))
    (dotimes (i n)
      (patch-aarch64-mov-imm16 raw-bytes (+ file-pos (* 4 i))
                               (logand (ash value (* i -16)) #xFFFF)))))

(defun patch-aarch64-mov-imm16 (raw-bytes file-pos imm16)
  "Patch the imm16 field of an AArch64 MOVZ or MOVK instruction at
   FILE-POS in RAW-BYTES.  imm16 lives at bits [20:5] of the 32-bit
   instruction word (little-endian).  We read 4 bytes, clear bits
   [20:5], OR in (imm16 << 5), write back."
  (let* ((b0 (aref raw-bytes file-pos))
         (b1 (aref raw-bytes (+ file-pos 1)))
         (b2 (aref raw-bytes (+ file-pos 2)))
         (b3 (aref raw-bytes (+ file-pos 3)))
         (insn (logior b0 (ash b1 8) (ash b2 16) (ash b3 24)))
         ;; Clear bits [20:5] (16 bits starting at position 5)
         (cleared (logand insn (lognot (ash #xFFFF 5))))
         (patched (logior cleared (ash (logand imm16 #xFFFF) 5))))
    (setf (aref raw-bytes file-pos)       (logand patched #xFF))
    (setf (aref raw-bytes (+ file-pos 1)) (logand (ash patched -8) #xFF))
    (setf (aref raw-bytes (+ file-pos 2)) (logand (ash patched -16) #xFF))
    (setf (aref raw-bytes (+ file-pos 3)) (logand (ash patched -24) #xFF))))

(defun rv-or1k-mode-p ()
  "Is the RISC-V translator emitting OpenRISC (translate-or1k.lisp)?"
  (let ((s (find-symbol "*RV-OR1K*" "MODUS.MVM")))
    (and s (boundp s) (symbol-value s))))

(defun patch-riscv-addi-imm12 (raw-bytes pos imm12)
  "Write IMM12 into the I-type immediate field of the 4-byte little-endian
   RISC-V instruction at POS.  The immediate is bits 31..20; everything below is
   left alone, so this rewrites only the field."
  (let ((w (logior (aref raw-bytes pos)
                   (ash (aref raw-bytes (+ pos 1)) 8)
                   (ash (aref raw-bytes (+ pos 2)) 16)
                   (ash (aref raw-bytes (+ pos 3)) 24))))
    (setf w (logior (logand w #x000FFFFF)
                    (ash (logand imm12 #xFFF) 20)))
    (dotimes (i 4)
      (setf (aref raw-bytes (+ pos i)) (logand (ash w (* i -8)) #xFF)))))

(defvar *68k-tail-move* nil
  "A paged 68k image (translate-68k *68K-PAGED-LAYOUT*): (SECTION END . RAW)
   when its stream section [SECTION, END) of the native code was written LAST,
   at raw offset RAW, after the constant pool, the NFN table and the footer
   -- so everything a small Mac keeps resident is one contiguous low block
   and the streams are the image's tail (on disk, loaded on demand).  NIL
   otherwise.  Native offsets in the section map through NATIVE-RAW-POS.")

(defun native-raw-pos (native-image-offset native-pos)
  "The raw-file offset of native byte NATIVE-POS (see *68K-TAIL-MOVE*)."
  (let ((m *68k-tail-move*))
    (if (and m (cddr m) (>= native-pos (first m)))
        (+ (cddr m) (- native-pos (first m)))
        (+ native-image-offset native-pos))))

(defun apply-68k-abs-patches (raw-bytes image boot-descriptor)
  "Write each 68000 absolute code address (translate-68k *68K-ABS-PATCHES*:
   native byte offset of the 32-bit word, native offset of its target) as the
   target's runtime address: load address + wrap header + the native code's
   image offset + the target's offset, big-endian.  The same address the
   li-const patches compute for the constant pool."
  (when (and (eq (getf boot-descriptor :arch) :68k)
             (boundp 'modus.mvm::*68k-abs-patches*)
             (symbol-value 'modus.mvm::*68k-abs-patches*))
    (let* ((native-image-offset (or (kernel-image-native-image-offset image) 0))
           (base (or (getf boot-descriptor :code-vaddr-base)
                     (+ (or (getf boot-descriptor :load-addr) 0)
                        (wrap-header-size-for-boot boot-descriptor)))))
      (dolist (p (symbol-value 'modus.mvm::*68k-abs-patches*))
        (let ((pos (native-raw-pos native-image-offset (car p)))
              (addr (+ base (native-raw-pos native-image-offset (cdr p)))))
          (dotimes (i 4)
            (setf (aref raw-bytes (+ pos i)) (ldb (byte 8 (* 8 (- 3 i))) addr))))))))

(defun apply-li-const-patches (raw-bytes image module boot-descriptor
                                pool-addr-table native-code)
  "Walk the architecture-specific LI-CONST patch list and write tagged
   constant-pool addresses into the placeholder MOVABS immediates that
   the translator emitted.  The patches were collected during translation
   (one per LI-CONST instruction, holding the native-byte-offset of the
   8-byte immediate field and the pool index it should resolve to).
   We compute the absolute virtual address of each pool slot from the
   final image layout and write it as little-endian into raw-bytes."
  (declare (ignore module))
  (let* ((arch (and boot-descriptor (getf boot-descriptor :arch)))
         (aarch64-p (member arch '(:aarch64 :rpi)))
         (patches (cond
                    ((member arch '(:x86-64 :linux-x64))
                     (and (boundp 'modus.mvm.x64::*x64-li-const-patches*)
                          (symbol-value 'modus.mvm.x64::*x64-li-const-patches*)))
                    (aarch64-p
                     (and (boundp 'modus.mvm::*aarch64-li-const-patches*)
                          (symbol-value 'modus.mvm::*aarch64-li-const-patches*)))
                    ;; WS5: i386 emits a 5-byte `MOV r32, imm32` placeholder;
                    ;; the immediate is a plain 4-byte LE address.
                    ((member arch '(:i386 :linux-i386))
                     (and (find-package :modus.mvm.i386)
                          (let ((s (find-symbol "*I386-LI-CONST-PATCHES*"
                                                :modus.mvm.i386)))
                            (and s (boundp s) (symbol-value s)))))
                    ;; RISC-V (both widths): a five-instruction shift-and-add
                    ;; chain with three patchable ADDI immediates.
                    ((member arch '(:riscv64 :riscv32))
                     (and (boundp 'modus.mvm::*riscv-li-const-patches*)
                          (symbol-value 'modus.mvm::*riscv-li-const-patches*)))
                    ;; PowerPC (both widths): a LIS / ORI pair.
                    ((member arch '(:ppc64 :ppc32))
                     (and (boundp 'modus.mvm::*ppc-li-const-patches*)
                          (symbol-value 'modus.mvm::*ppc-li-const-patches*)))
                    ;; ARM32: an inline literal word (translate-arm32's
                    ;; arm32-emit-literal-load).
                    ((member arch '(:arm32 :armv7 :armv7-rpi))
                     (and (boundp 'modus.mvm::*arm32-li-const-patches*)
                          (symbol-value 'modus.mvm::*arm32-li-const-patches*)))
                    ;; 68k: MOVE.L #imm32,D0.
                    ((eq arch :68k)
                     (and (boundp 'modus.mvm::*68k-li-const-patches*)
                          (symbol-value 'modus.mvm::*68k-li-const-patches*)))
                    (t nil))))
    (when patches
      (let* ((native-image-offset (or (kernel-image-native-image-offset image) 0))
             (native-code-length (length native-code))
             ;; The pool may have been padded for 16-byte VADDR alignment;
             ;; use the recorded offset if present.
             (pool-offset-in-raw (or (kernel-image-constant-pool-offset image)
                                     (+ native-image-offset native-code-length)))
             (load-addr (or (getf boot-descriptor :load-addr) 0))
             ;; Bare-metal AArch64/RPi images load at load-addr + 0x80000
             ;; (image_load_offset) — same adjustment as
             ;; apply-aarch64-code-bounds-patches.  Linux-AArch64 and all
             ;; x64 formats load at the declared address.
             (image-load-offset
              (if (and aarch64-p
                       (not (eq (getf boot-descriptor :elf-format)
                                :linux-aarch64)))
                  #x80000
                  0))
             (wrap-header (wrap-header-size-for-boot boot-descriptor))
             (pool-vaddr (+ (or (getf boot-descriptor :code-vaddr-base)
                                (+ load-addr image-load-offset wrap-header))
                            pool-offset-in-raw)))
        (dolist (patch patches)
          (let* ((native-pos (car patch))
                 (idx (cdr patch))
                 (file-pos (native-raw-pos native-image-offset native-pos))
                 (offset (if (and pool-addr-table
                                  (< idx (length pool-addr-table)))
                             (aref pool-addr-table idx)
                             0))
                 (tagged-addr (if (zerop offset) 0 (+ pool-vaddr offset))))
            (cond
              ((and aarch64-p
                    (= (logand (%aarch64-word-at raw-bytes file-pos) #x9F000000)
                       #x90000000))
               ;; *A64-PCREL*: an ADRP/ADD pair, relative to its own VA.
               (patch-aarch64-pcrel-address
                raw-bytes file-pos
                (+ (- pool-vaddr pool-offset-in-raw) file-pos)
                tagged-addr "constant-pool address"))
              (aarch64-p
               ;; AArch64: MOVZ+MOVKx3 quad — patch the four imm16
               ;; fields with successive 16-bit slices of tagged-addr.
               (dotimes (i 4)
                 (patch-aarch64-mov-imm16
                  raw-bytes (+ file-pos (* i 4))
                  (logand (ash tagged-addr (* i -16)) #xFFFF))))
              ((member arch '(:i386 :linux-i386))
               ;; i386: little-endian 4-byte MOV r32,imm32 immediate.
               (dotimes (i 4)
                 (setf (aref raw-bytes (+ file-pos i))
                       (logand (ash tagged-addr (* i -8)) #xFF))))
              ((member arch '(:riscv64 :riscv32))
               ;; RISC-V: three ADDI immediates at +0, +8 and +16, holding
               ;; bits 31..21, 20..10 and 9..0 of the address.  Each chunk is
               ;; NON-NEGATIVE and under 2048, so ADDI's sign-extension never
               ;; fires -- which is the whole reason for this shape rather than
               ;; LUI+ADDI (LUI sign-extends on RV64, and every bare-metal DRAM
               ;; address has bit 31 set).
               ;;
               ;; FAIL LOUDLY rather than truncate: the chain carries exactly 32
               ;; bits, and every RISC-V image in this tree loads well inside
               ;; that.  A target that someday does not must change the chain,
               ;; not discover a silently wrong constant.
               (unless (< tagged-addr (ash 1 32))
                 (error "riscv li-const: pool address #x~X exceeds the 32 bits ~
                         the patch chain carries" tagged-addr))
               (if (rv-or1k-mode-p)
                   ;; OpenRISC: the chain translated one-for-one, so the three
                   ;; l.addi words are at the same +0/+8/+16, imm16 in bits 15..0.
                   (loop for (off val) in (list (list 0 (logand (ash tagged-addr -21) #x7FF))
                                                (list 8 (logand (ash tagged-addr -10) #x7FF))
                                                (list 16 (logand tagged-addr #x3FF)))
                         do (let ((pos (+ file-pos off)))
                              (setf (aref raw-bytes pos) (logand val #xFF)
                                    (aref raw-bytes (+ pos 1)) (ash val -8))))
               (progn
               (patch-riscv-addi-imm12 raw-bytes file-pos
                                       (logand (ash tagged-addr -21) #x7FF))
               (patch-riscv-addi-imm12 raw-bytes (+ file-pos 8)
                                       (logand (ash tagged-addr -10) #x7FF))
               (patch-riscv-addi-imm12 raw-bytes (+ file-pos 16)
                                       (logand tagged-addr #x3FF)))))
              ((member arch '(:ppc64 :ppc32))
               ;; PowerPC: LIS rT,hi16 at +0 and ORI rT,rT,lo16 at +4.  Both
               ;; immediates are the LOW halfword of a BIG-ENDIAN instruction
               ;; word, i.e. bytes +2 and +3.  ORI is a plain OR, so no @ha
               ;; carry adjustment -- but LIS sign-extends on ppc64, so the
               ;; address must stay below 2^31 or the constant comes out
               ;; negative.  Fail loudly rather than load the wrong address.
               (unless (< tagged-addr (ash 1 31))
                 (error "ppc li-const: pool address #x~X is not below 2^31, ~
                         which LIS would sign-extend" tagged-addr))
               (let ((hi (logand (ash tagged-addr -16) #xFFFF))
                     (lo (logand tagged-addr #xFFFF)))
                 (setf (aref raw-bytes (+ file-pos 2)) (ash hi -8)
                       (aref raw-bytes (+ file-pos 3)) (logand hi #xFF)
                       (aref raw-bytes (+ file-pos 6)) (ash lo -8)
                       (aref raw-bytes (+ file-pos 7)) (logand lo #xFF))))
              ((member arch '(:arm32 :armv7 :armv7-rpi))
               ;; ARM32: the literal holds a PC-RELATIVE distance, not an address
               ;; (see translate-arm32's li-const: qemu's raspi2b and the real Pi
               ;; firmware load the same image at different addresses).  The ADD
               ;; after the literal reads PC = literal + 4 + 8, so the distance is
               ;; slot - (literal + 12), and with both in raw-byte offsets the load
               ;; address cancels.  A slot with no heap layout (offset 0) keeps 0.
               ;; A POOLED literal (translate-arm32's *ARM32-LITERAL-POOLS*) is not
               ;; right before its ADD: the translator preset the word to the
               ;; correction (word + 12) - (ADD + 8), added here (0 for inline ones).
               (let ((delta (if (zerop offset)
                                0
                                (+ (- (+ pool-offset-in-raw offset) (+ file-pos 12))
                                   (loop for i below 4
                                         sum (ash (aref raw-bytes (+ file-pos i)) (* 8 i)))))))
                 (dotimes (i 4)
                   (setf (aref raw-bytes (+ file-pos i))
                         (logand (ash delta (* -8 i)) #xFF)))))
              ((eq arch :68k)
               ;; 68k: the 32-bit immediate of MOVE.L #imm32,D0, big-endian,
               ;; at bytes +2..+5 after the opcode word.
               (dotimes (i 4)
                 (setf (aref raw-bytes (+ file-pos 2 i))
                       (logand (ash tagged-addr (* -8 (- 3 i))) #xFF))))
              (t
               ;; x64: little-endian 8-byte MOVABS immediate write.
               (dotimes (i 8)
                 (setf (aref raw-bytes (+ file-pos i))
                       (logand (ash tagged-addr (* i -8)) #xFF)))))))))))

(defun assemble-kernel-image (module target &key boot-descriptor)
  "Assemble a complete bootable kernel image for TARGET."
  (let* ((boot-arch (and boot-descriptor (getf boot-descriptor :arch)))
         (aarch64-unified-p (member boot-arch '(:aarch64 :rpi)))
         ;; Phase 2b unification: for AArch64/RPi we create ONE a64-buffer,
         ;; emit boot into it, then call translate-module-to-native with
         ;; :into-buf to append translated code into the same buffer.
         ;; That lets boot's BL/B-to-kernel-main and translator-side BLs
         ;; (handler-stack helpers from IRQ entries etc.) share one fixup
         ;; pass.  After translation we patch boot's placeholder B with
         ;; the kernel-main offset, resolve all fixups, and slice bytes.
         (aarch64-unified-buf
          (when aarch64-unified-p (modus.mvm::make-a64-buffer)))
         (aarch64-boot-end-instr nil)
         ;; Allocate fresh label IDs for the per-fork handler-stack
         ;; push/pop helpers.  Bound dynamically around the translate
         ;; call so emit-aarch64-handler-helpers knows to emit them
         ;; and so any future trap/boot BL site can a64-add-fixup
         ;; against the same IDs.  At Phase 3(a) the helpers are
         ;; emitted but unreferenced (dead code).
         (aarch64-push-label
          (when aarch64-unified-p (incf modus.mvm::*mvm-label-counter*)))
         (aarch64-pop-label
          (when aarch64-unified-p (incf modus.mvm::*mvm-label-counter*)))
         (aarch64-gc-label
          (when aarch64-unified-p (incf modus.mvm::*mvm-label-counter*)))
         ;; Look up %gc-collect's bytecode-offset from the module's
         ;; function table.  Returns NIL if not present (then the GC
         ;; trampoline emit is skipped and +op-gc-check+ falls back
         ;; to legacy BRK #1 — i.e., no behaviour change from earlier
         ;; builds that didn't include gc.lisp).
         (gc-collect-bc-offset
          (when aarch64-unified-p
            (let ((found nil))
              (dolist (fi (mvm-module-function-table module))
                (when (string-equal (mvm-function-info-name fi) "%GC-COLLECT")
                  (setf found (mvm-function-info-bytecode-offset fi))))
              found)))
         ;; GENERIC-ADD / GENERIC-MULTIPLY bytecode offsets for the
         ;; +op-add-checked+ / +op-mul-checked+ overflow slow paths
         ;; (same wiring as gc-collect-bc-offset; x64 does the analogous
         ;; lookup in translate-mvm-module-to-x64 via *x64-genadd-label*).
         ;; NIL when the image has no generic arith — the checked ops
         ;; then degrade to plain wrapping add/mul.
         (genadd-bc-offset
          (when aarch64-unified-p
            (let ((found nil))
              (dolist (fi (mvm-module-function-table module))
                (when (string-equal (mvm-function-info-name fi) "GENERIC-ADD")
                  (setf found (mvm-function-info-bytecode-offset fi))))
              found)))
         (genmul-bc-offset
          (when aarch64-unified-p
            (let ((found nil))
              (dolist (fi (mvm-module-function-table module))
                (when (string-equal (mvm-function-info-name fi) "GENERIC-MULTIPLY")
                  (setf found (mvm-function-info-bytecode-offset fi))))
              found)))
         (gensub-bc-offset
          (when aarch64-unified-p
            (let ((found nil))
              (dolist (fi (mvm-module-function-table module))
                (when (string-equal (mvm-function-info-name fi) "GENERIC-SUBTRACT")
                  (setf found (mvm-function-info-bytecode-offset fi))))
              found)))
         (native-code
          (cond
            (aarch64-unified-p
             ;; Bind handler-stack helper labels for the entire AArch64
             ;; unified emit.  Phase 3(e) lets boot's IRQ entry 4/5
             ;; emit BL fixups against the pop label too, so the
             ;; dynamic binding now wraps entry-fn AND translate-mvm.
             (let ((modus.mvm::*aarch64-handler-push-label* aarch64-push-label)
                   (modus.mvm::*aarch64-handler-pop-label*  aarch64-pop-label)
                   (modus.mvm::*aarch64-gc-trampoline-label* aarch64-gc-label)
                   (modus.mvm::*aarch64-gc-collect-bytecode-offset*
                    gc-collect-bc-offset)
                   (modus.mvm::*aarch64-genadd-bytecode-offset*
                    genadd-bc-offset)
                   (modus.mvm::*aarch64-genmul-bytecode-offset*
                    genmul-bc-offset)
                   (modus.mvm::*aarch64-gensub-bytecode-offset*
                    gensub-bc-offset))
               ;; #248: dynamic in the self-host image too, where a DEFVAR
               ;; alone leaves a LET lexical -- the translator, a different
               ;; function, reads these globals
               (declare (special modus.mvm::*aarch64-handler-push-label*
                                 modus.mvm::*aarch64-handler-pop-label*
                                 modus.mvm::*aarch64-gc-trampoline-label*
                                 modus.mvm::*aarch64-gc-collect-bytecode-offset*
                                 modus.mvm::*aarch64-genadd-bytecode-offset*
                                 modus.mvm::*aarch64-genmul-bytecode-offset*
                                 modus.mvm::*aarch64-gensub-bytecode-offset*))
               ;; Phase A: emit boot preamble into the unified buffer first.
               (let ((entry-fn (getf boot-descriptor :entry-fn)))
                 (when entry-fn (funcall entry-fn aarch64-unified-buf)))
               ;; Phase B: remember the position before the entry-jump
               ;; placeholder.  Normally ONE word (a B to kernel-main, patched
               ;; below).  Under the gate long-range flag the image exceeds B's
               ;; +/-128MB reach and kernel-main sits ~200MB away, so we instead
               ;; reserve THREE words (MOVZ/MOVK x16, km-VA; BR x16 — absolute,
               ;; unlimited reach), patched below.  x16 is dead at the entry.
               ;; Sub-128MB images keep the 1-word B → byte-identical.
               (setf aarch64-boot-end-instr
                     (modus.mvm::a64-buffer-position aarch64-unified-buf))
               (if modus.mvm::*aarch64-force-absolute-inmodule-calls*
                   (progn
                     ;; 2 halfwords, or 3 when the code is linked above 4 GB
                     ;; (docs/macos-hosting.md) — see ENTRY-JUMP-WORDS below.
                     (modus.mvm::a64-emit-code-addr-placeholder aarch64-unified-buf
                                                                modus.mvm::+a64-x16+)
                     (modus.mvm::a64-br   aarch64-unified-buf modus.mvm::+a64-x16+))
                   (modus.mvm::a64-emit aarch64-unified-buf 0))  ; placeholder B
               ;; Phase C: translate into the same buffer.
               (translate-module-to-native module target
                                           :into-buf aarch64-unified-buf)))
            (t
             ;; Original path for other arches: translate first, then boot.
             (translate-module-to-native module target)))))
    (multiple-value-bind (constant-pool pool-addr-table)
        (build-constant-pool module target)
      (let* ((nfn-table (build-nfn-table module target))
             (source-blob (embed-source-blob
                           (mvm-module-source-text module) target))
             (image (make-kernel-image
                     :target target
                     :native-code native-code
                     :constant-data constant-pool
                     :source-blob source-blob
                     :symbol-table nfn-table)))
    ;; Emit boot code (architecture-specific)
    (when (and boot-descriptor (not aarch64-unified-p))
      (let* ((boot-buf (make-mvm-buffer-sized 65536)))
        ;; x86-64 has a multi-stage boot: multiboot header → 32-bit stub → 64-bit entry
        (let ((mb-fn  (getf boot-descriptor :multiboot-header-fn))
              (b32-fn (getf boot-descriptor :boot32-fn))
              (k64-fn (getf boot-descriptor :kernel64-entry-fn))
              (entry-fn (getf boot-descriptor :entry-fn)))
          (when mb-fn  (funcall mb-fn boot-buf))
          (when b32-fn (funcall b32-fn boot-buf))
          (when k64-fn (funcall k64-fn boot-buf))
          ;; Generic entry-fn (RISC-V, ARM32, …)
          (when entry-fn (funcall entry-fn boot-buf)))
        (setf (kernel-image-boot-code image)
              (mvm-buffer-used-bytes boot-buf))))
    ;; Find kernel-main entry point (native offset within code buffer)
    ;; Use LAST match — "last-defun-wins" means the last kernel-main is the real one.
    (dolist (fn-info (mvm-module-function-table module))
      (when (string-equal (string (mvm-function-info-name fn-info)) "KERNEL-MAIN")
        (setf (kernel-image-entry-point image)
              (mvm-function-info-native-offset fn-info))))

    ;; AArch64 unified emit: patch placeholder B with kernel-main offset,
    ;; resolve all fixups, slice the unified buffer's bytes into boot+B
    ;; and native code parts.  Set both on the kernel-image so the
    ;; downstream final-buf assembly works unchanged (except for skipping
    ;; the explicit JMP emission since our B is already inside boot-code).
    (when aarch64-unified-p
      (let* ((b-instr-idx aarch64-boot-end-instr)
             ;; Entry-jump placeholder is 3 words (MOVZ/MOVK/BR) under the gate
             ;; long-range flag, else 1 word (B).
             (addr-halfwords (if modus.mvm::*a64-code-addr-wide* 3 2))
             (entry-jump-words
              (if modus.mvm::*aarch64-force-absolute-inmodule-calls*
                  (+ addr-halfwords 1)
                  1))
             ;; kernel-image-entry-point is kernel-main's offset in BYTES
             ;; within the translated region (Phase 2a kept it relative).
             (km-byte-offset (or (kernel-image-entry-point image) 0))
             ;; Translated region starts immediately after the entry jump.
             (km-instr-idx (+ b-instr-idx entry-jump-words (/ km-byte-offset 4))))
        (if modus.mvm::*aarch64-force-absolute-inmodule-calls*
            ;; ABSOLUTE entry jump: patch MOVZ x16,#lo (b-instr-idx) + MOVK
            ;; x16,#hi (b-instr-idx+1) with kernel-main's runtime VA (BR x16 at
            ;; b-instr-idx+2 is fixed).  Unlimited reach — no imm26 horizon.
            (let* ((declared (or (getf boot-descriptor :load-addr) 0))
                   (wrap (wrap-header-size-for-boot boot-descriptor))
                   (km-va (+ declared wrap (* 4 km-instr-idx)))
                   (code (modus.mvm::a64-buffer-code aarch64-unified-buf)))
              ;; A truncated entry VA jumps into the void at boot — the moved
              ;; gate did exactly that (PC 0x1070A470) before this counted
              ;; its halfwords.  Refuse at build time instead.
              (unless (< km-va (ash 1 (* 16 addr-halfwords)))
                (error "cross-link: kernel-main VA #x~X needs more than ~D halfwords"
                       km-va addr-halfwords))
              (dotimes (h addr-halfwords)
                (setf (aref code (+ b-instr-idx h))
                      (logior (aref code (+ b-instr-idx h))
                              (ash (logand (ash km-va (* h -16)) #xFFFF) 5)))))
            ;; Short B: imm26 = target_pc - current_pc (instruction units).
            (let ((b-insn (logior #x14000000
                                  (logand (- km-instr-idx b-instr-idx) #x3FFFFFF))))
              (setf (aref (modus.mvm::a64-buffer-code aarch64-unified-buf) b-instr-idx)
                    b-insn)))
        ;; Resolve all fixups across boot + native + helpers.  Pass the
        ;; runtime VA of buffer word 0 so a64-resolve-fixups can build
        ;; long-branch veneers for any :bl call that exceeds BL's +/-128MB
        ;; reach (the >128MB baked GC-on gate).  base-va = declared-load-addr
        ;; + image-load-offset + wrap-header — identical to the fn-addr /
        ;; code-bounds VA formula; the unified buffer's byte layout IS
        ;; raw-bytes (boot stub at word 0), so target word W → VA base+4W.
        ;; Sub-128MB images (CLI/bare-metal) create zero veneers → byte-
        ;; identical output; passing base-va is harmless there.
        (let* ((declared-load-addr (or (getf boot-descriptor :load-addr) 0))
               (arch (getf boot-descriptor :arch))
               (elf-fmt (getf boot-descriptor :elf-format))
               (image-load-offset
                (if (and (member arch '(:aarch64 :rpi))
                         (not (eq elf-fmt :linux-aarch64)))
                    #x80000 0))
               (wrap-header (wrap-header-size-for-boot boot-descriptor))
               (veneer-base-va (or (getf boot-descriptor :code-vaddr-base)
                                   (+ declared-load-addr image-load-offset wrap-header))))
          (modus.mvm::a64-resolve-fixups aarch64-unified-buf veneer-base-va))
        ;; Extract bytes and split.  boot-code includes the entry jump (1 word
        ;; B, or 3 words MOVZ/MOVK/BR under the long-range flag) at its tail;
        ;; native-code starts at the byte right after.
        ;; The fixups are applied, and the words become bytes: let both go.  (The
        ;; buffer stays reachable -- its labels are read below, and a builder's
        ;; *AARCH64-TRANSLATE-INTO-BUF* holds it -- so its slots are what free them.)
        (setf (modus.mvm::a64-buffer-fixups aarch64-unified-buf) nil)
        (let ((boot-end-words (+ b-instr-idx entry-jump-words)))
          (setf (kernel-image-boot-code image)
                (modus.mvm::a64-buffer-bytes-range aarch64-unified-buf 0 boot-end-words))
          (setf native-code
                (modus.mvm::a64-buffer-bytes-range aarch64-unified-buf boot-end-words
                                                   (modus.mvm::a64-buffer-position aarch64-unified-buf)))
          (setf (kernel-image-native-code image) native-code)
          (setf (modus.mvm::a64-buffer-code aarch64-unified-buf) nil))))
    ;; Assemble final image
    ;; Sized for what goes in it -- boot code, entry jump, native code, pool,
    ;; NFN table, source blob, padding and footer -- instead of the 128 MB
    ;; default; it grows if this is short.
    (let ((final-buf (make-mvm-buffer-sized
                      (+ (let ((b (kernel-image-boot-code image))) (if b (length b) 0))
                         (length native-code) (length constant-pool)
                         (length nfn-table) (length source-blob) 4096))))
      ;; Boot code (architecture-specific preamble)
      (when (kernel-image-boot-code image)
        (loop for b across (kernel-image-boot-code image)
              do (mvm-emit-byte final-buf b)))
      ;; Emit JMP to kernel-main after boot code (x86-64).
      ;; Boot code falls through here; we need to jump past any functions
      ;; defined before kernel-main in source order.
      ;; JMP rel32 = E9 + 4-byte signed offset (relative to next instruction).
      ;; After the JMP, native code starts, so rel32 = kernel-main native offset.
      (let ((entry-native-offset (kernel-image-entry-point image))
            (jmp-size 0))
        (when (and entry-native-offset boot-descriptor)
          (let ((arch (getf boot-descriptor :arch)))
            (cond
              ((member arch '(:x86-64 :i386))
               ;; x86/x86-64 JMP rel32 (5 bytes)
               (mvm-emit-byte final-buf #xE9)
               (mvm-emit-u32 final-buf (logand #xFFFFFFFF entry-native-offset))
               (setq jmp-size 5))
              ((member arch '(:arm32 :armv7 :armv7-rpi))
               ;; ARM32 B (unconditional branch, 4 bytes)
               ;; offset in instruction words: (entry_native_offset - 4) / 4
               ;; -4 because ARM reads PC as current+8, and native code starts
               ;; 4 bytes after this instruction (1 instruction unit)
               ;; ...plus PAD bytes of NOPs so the native code starts on a
               ;; 16-byte boundary (the translator 16-aligns every function
               ;; entry relative to it; see translate-mvm-to-arm32).  The
               ;; payload loads at the ELF32 header size past a page boundary.
               ;; B reaches +-32 MB; past that (a 34 MB arm32 CLI) it wrapped
               ;; and the image jumped to #xFE012950 at startup.  Then:
               ;;   LDR ip,[pc,#0] ; ADD pc,pc,ip ; .word OFF
               ;; ADD reads pc = its own address + 8 = the code start, so OFF
               ;; is PAD + entry offset.  Images that fit keep the 4-byte B.
               (let* ((hdr (if (eq (getf boot-descriptor :elf-format) :linux-arm32) 84 0))
                      (long-p (>= (+ entry-native-offset 32) (ash 1 25)))
                      (jlen (if long-p 12 4))
                      (pad (mod (- 16 (mod (+ hdr (mvm-buffer-position final-buf) jlen) 16)) 16))
                      (byte-offset (+ entry-native-offset pad))
                      (arm-offset (ash (- byte-offset 4) -2))  ; instruction units, adjusted for PC+8
                      (words (if long-p
                                 (list #xE59FC000 #xE08FF00C byte-offset)
                                 (list (logior #xEA000000 (logand arm-offset #xFFFFFF))))))
                 (dolist (w (append words (make-list (floor pad 4) :initial-element #xE1A00000)))
                   (mvm-emit-byte final-buf (logand w #xFF))
                   (mvm-emit-byte final-buf (logand (ash w -8) #xFF))
                   (mvm-emit-byte final-buf (logand (ash w -16) #xFF))
                   (mvm-emit-byte final-buf (logand (ash w -24) #xFF)))
                 (setq jmp-size (+ jlen pad))))
              ((and (member arch '(:aarch64 :rpi))
                    (not aarch64-unified-p))
               ;; AArch64 B (unconditional branch, 4 bytes)
               ;; B target = PC + imm26*4 (PC = this instruction).
               ;; Native code starts 4 bytes after this B instruction,
               ;; so imm26 = (byte-offset + 4) / 4 to skip past the B itself.
               (let* ((byte-offset entry-native-offset)
                      (a64-offset (ash (+ byte-offset 4) -2))  ; +4 for B instruction size
                      (insn (logior #x14000000 (logand a64-offset #x3FFFFFF))))
                 (mvm-emit-byte final-buf (logand insn #xFF))
                 (mvm-emit-byte final-buf (logand (ash insn -8) #xFF))
                 (mvm-emit-byte final-buf (logand (ash insn -16) #xFF))
                 (mvm-emit-byte final-buf (logand (ash insn -24) #xFF))
                 (setq jmp-size 4)))
              ;; AArch64 unified path: the B is already inside boot-code
              ;; (emitted into the unified a64-buffer as a placeholder
              ;; and patched after translation in the block above).
              ;; jmp-size stays 0 — native-image-offset = boot-code-length.
              ((and (member arch '(:aarch64 :rpi)) aarch64-unified-p)
               nil)
              ;; RISC-V / PPC / 68k had NO entry jump at all.  The boot stub
              ;; fell straight through into whichever function the module
              ;; happened to emit FIRST, which is kernel-main only when
              ;; kernel-main is the only function -- with a second defun ahead
              ;; of it the image quietly ran the wrong code and then off the
              ;; end.  (That is why a one-function probe reached its stores on
              ;; ppc32 and a two-function one did not.)  Each arch gets the
              ;; same single PC-relative branch x86 and ARM already had.
              ;; OpenRISC (the RISC-V translator's or1k mode, translate-or1k.lisp):
              ;; one l.j, whose 26-bit word offset reaches +/-128 MB, then l.nop
              ;; padding to the 16-byte boundary native code starts on.
              ((and (member arch '(:riscv32)) (rv-or1k-mode-p))
               (let* ((hdr (wrap-header-size-for-boot boot-descriptor))
                      (pad (mod (- 16 (mod (+ hdr (mvm-buffer-position final-buf) 4) 16)) 16))
                      (n (/ (+ entry-native-offset 4 pad) 4)))
                 (dolist (insn (cons (logand n #x3FFFFFF)
                                     (make-list (floor pad 4) :initial-element #x15000000)))
                   (mvm-emit-byte final-buf (logand insn #xFF))
                   (mvm-emit-byte final-buf (logand (ash insn -8) #xFF))
                   (mvm-emit-byte final-buf (logand (ash insn -16) #xFF))
                   (mvm-emit-byte final-buf (logand (ash insn -24) #xFF)))
                 (setq jmp-size (+ 4 pad))))
              ((member arch '(:riscv64 :riscv32))
               ;; (Native code must START on a 16-byte boundary: the translator
               ;; aligns every function entry to 16 relative to it, so that a
               ;; tagged function pointer never ends in the collector's forward
               ;; tag F.  PAD NOPs go between this jump and the code, and the
               ;; jump skips them; the payload's load address is the ELF
               ;; header size past a page boundary.)
               ;; AUIPC t0, hi20 ; JALR x0, lo12(t0) — a PC-relative jump that
               ;; reaches +/-2 GB.
               ;;
               ;; THIS WAS A SINGLE `JAL x0, imm' AND THAT IS A 1 MB CLIFF.  JAL's
               ;; J-type immediate is 21 bits signed, so it reaches +/-1 MB; the
               ;; real CL image puts kernel-main about 1.5 MB into 31 MB of native
               ;; code, the immediate WRAPPED, and the boot stub's last instruction
               ;; jumped BACKWARD out of the image:
               ;;
               ;;     0x400108:  j  -571748   # 0x3747a4   <- unmapped, SIGSEGV
               ;;
               ;; Every ladder image is a few KB, so every one of them was inside
               ;; the cliff and this was invisible until the first big image.  Note
               ;; the shape of the failure: not a diagnostic, a wild branch — the
               ;; whole boot stub traces perfectly and then leaves.
               ;;
               ;; The 0x800 in the split is the standard AUIPC+lo12 correction:
               ;; JALR's offset is SIGN-extended, so a lo12 >= 0x800 must be
               ;; borrowed from the high part.  t0 is free here — the stub has
               ;; finished with it and translated code has not started.
               (let* ((hdr (case (getf boot-descriptor :elf-format)
                             (:linux-riscv 120) (:linux-riscv32 84) (t 0)))
                      (pad (mod (- 16 (mod (+ hdr (mvm-buffer-position final-buf) 8) 16)) 16))
                      (off (+ entry-native-offset 8 pad))   ; two instructions + pad
                      (hi20 (ash (+ off #x800) -12))
                      (lo12 (- off (ash hi20 12)))
                      (auipc (logior #x17 (ash 5 7)          ; rd = x5 = t0
                                     (ash (logand hi20 #xFFFFF) 12)))
                      (jalr (logior #x67 (ash 0 7)           ; rd = x0
                                    (ash 0 12)               ; funct3 = 0
                                    (ash 5 15)               ; rs1 = t0
                                    (ash (logand lo12 #xFFF) 20))))
                 (dolist (insn (append (list auipc jalr)
                                       (make-list (floor pad 4) :initial-element #x00000013)))
                   (mvm-emit-byte final-buf (logand insn #xFF))
                   (mvm-emit-byte final-buf (logand (ash insn -8) #xFF))
                   (mvm-emit-byte final-buf (logand (ash insn -16) #xFF))
                   (mvm-emit-byte final-buf (logand (ash insn -24) #xFF)))
                 (setq jmp-size (+ 8 pad))))
              ((member arch '(:ppc64 :ppc32))
               ;; A PC-RELATIVE jump that reaches +/-2 GB:
               ;;   bl .+4 ; mflr r12 ; addis r12,r12,@ha ; addi r12,r12,@l
               ;;   mtctr r12 ; bctr ; PAD
               ;; It was a single `b', which reaches +/-32 MB -- RISC-V's 1 MB
               ;; cliff above, one size up.  The CL image is 34 MB of native code
               ;; with kernel-main near its end, and the `b' wrapped backward out
               ;; of the image.  r12 and LR are free here: the stub has finished
               ;; and translated code has not started.
               ;; PAD (NOPs, skipped) puts native code on a 16-byte boundary, as
               ;; on RISC-V: the translator aligns function entries to 16 relative
               ;; to ITS buffer.  HDR is the ELF header the wrapper puts in front
               ;; (one program header), which is mapped at the load address.
               (let* ((hdr (case (getf boot-descriptor :elf-class) (32 84) (64 120) (t 0)))
                      (pad (mod (- 16 (mod (+ hdr (mvm-buffer-position final-buf) 24) 16)) 16))
                      (r (+ entry-native-offset 20 pad))   ; from the mflr r12
                      (ha (logand (ash (+ r #x8000) -16) #xFFFF))
                      (lo (logand r #xFFFF)))
                 (dolist (insn (append (list #x48000005 #x7D8802A6
                                             (logior #x3D8C0000 ha) (logior #x398C0000 lo)
                                             #x7D8903A6 #x4E800420)
                                       (make-list (floor pad 4) :initial-element #x60000000)))
                   (mvm-emit-byte final-buf (logand (ash insn -24) #xFF))
                   (mvm-emit-byte final-buf (logand (ash insn -16) #xFF))
                   (mvm-emit-byte final-buf (logand (ash insn -8) #xFF))
                   (mvm-emit-byte final-buf (logand insn #xFF)))
                 (setq jmp-size (+ 24 pad))))
              ((eq arch :68k)
               ;; BRA.L (0x60FF + 32-bit displacement, 68020+/ColdFire).
               ;; The displacement is measured from the EXTENSION WORD at
               ;; +2, and native code starts at +6+PAD, so it is offset+4+PAD.
               ;;
               ;; PAD (NOPs) puts native code on a 16-byte VIRTUAL boundary.
               ;; translate-68k pads every function entry to 16 relative to
               ;; ITS buffer, which is 16 in memory only if the buffer starts
               ;; on one.  The hosted CL image's larger boot stub left it at 12
               ;; mod 16, so every #'NAME tagged as #x...F -- the FORWARDING
               ;; tag -- and the first collection took the car of a cons
               ;; holding one for a forwarding pointer: *GF-STUB-CLOSURES*
               ;; became a pointer into code and every FUNCTIONP after it
               ;; signalled.  Same fix as RISC-V's above.
               (let* ((base (+ (or (getf boot-descriptor :load-addr) 0)
                               (wrap-header-size-for-boot boot-descriptor)))
                      (pad (mod (- 16 (mod (+ base (mvm-buffer-position final-buf) 6) 16)) 16))
                      (disp (+ entry-native-offset 4 pad))
                      ;; a 68000 has no BRA.L: JMP abs.L, the same six bytes
                      (abs-entry (+ base (mvm-buffer-position final-buf) 6 pad
                                    entry-native-offset))
                      (word (if (symbol-value 'modus.mvm::*68k-cpu-68000*) abs-entry disp)))
                 (mvm-emit-byte final-buf (if (symbol-value 'modus.mvm::*68k-cpu-68000*) #x4E #x60))
                 (mvm-emit-byte final-buf (if (symbol-value 'modus.mvm::*68k-cpu-68000*) #xF9 #xFF))
                 (mvm-emit-byte final-buf (logand (ash word -24) #xFF))
                 (mvm-emit-byte final-buf (logand (ash word -16) #xFF))
                 (mvm-emit-byte final-buf (logand (ash word -8) #xFF))
                 (mvm-emit-byte final-buf (logand word #xFF))
                 (dotimes (i (floor pad 2))
                   (mvm-emit-byte final-buf #x4E)
                   (mvm-emit-byte final-buf #x71))
                 (setq jmp-size (+ 6 pad)))))))
        ;; Native code
        (let ((code-offset (mvm-buffer-position final-buf)))
          (setf (kernel-image-native-image-offset image) code-offset)
          ;; a paged 68k image: the stream section goes LAST (*68K-TAIL-MOVE*)
          (setf *68k-tail-move*
                (let ((l (and (eq (and boot-descriptor (getf boot-descriptor :arch)) :68k)
                              (boundp 'modus.mvm::*68k-paged-layout*)
                              (symbol-value 'modus.mvm::*68k-paged-layout*))))
                  (cond (l (list (getf l :section) (getf l :end)))
                        ;; the boot-only functions (translate-68k *68K-BOOT-TAIL*):
                        ;; last, past the pool and the init-only text, where the
                        ;; static heap is laid over them once the core is saved
                        ((and (eq (and boot-descriptor (getf boot-descriptor :arch)) :68k)
                              (boundp 'modus.mvm::*68k-boot-tail*)
                              (symbol-value 'modus.mvm::*68k-boot-tail*))
                         (copy-list (symbol-value 'modus.mvm::*68k-boot-tail*))))))
          (loop for b across native-code
                for i from 0
                while (or (null *68k-tail-move*) (< i (first *68k-tail-move*)))
                do (mvm-emit-byte final-buf b))
          ;; Update entry point to absolute offset
          (when (kernel-image-entry-point image)
            (incf (kernel-image-entry-point image) code-offset))
          ;; Patch the boot stub's code-bounds init block (if the
          ;; entry stub emitted one).  See translate-x64.lisp's
          ;; emit-code-bounds-init.  The patch offsets are recorded
          ;; in *x64-code-base-patch-offset* / *x64-code-end-patch-offset*
          ;; relative to the boot-code buffer; here we have the boot
          ;; code at the START of final-buf so the patch offsets are
          ;; the same as image offsets.  The values written are
          ;; load_addr + code-offset (code_base) and load_addr +
          ;; code-offset + native-code-length (code_end).
          (let* ((load-addr (and boot-descriptor
                                 (getf boot-descriptor :load-addr)))
                 (cb-off (and (boundp 'modus.mvm.x64::*x64-code-base-patch-offset*)
                              modus.mvm.x64::*x64-code-base-patch-offset*))
                 (ce-off (and (boundp 'modus.mvm.x64::*x64-code-end-patch-offset*)
                              modus.mvm.x64::*x64-code-end-patch-offset*)))
            (when (and load-addr cb-off ce-off)
              (let ((code-base (+ load-addr code-offset))
                    (code-end  (+ load-addr code-offset (length native-code)))
                    (raw       (mvm-buffer-bytes final-buf)))
                (dotimes (i 8)
                  (setf (aref raw (+ cb-off i))
                        (logand (ash code-base (- (* i 8))) #xFF))
                  (setf (aref raw (+ ce-off i))
                        (logand (ash code-end (- (* i 8))) #xFF)))
                ;; Reset for next build (they're SBCL-side dynamic state).
                (setf modus.mvm.x64::*x64-code-base-patch-offset* nil)
                (setf modus.mvm.x64::*x64-code-end-patch-offset*  nil))))))
      ;; Pad to 16-byte alignment of the constant pool's VIRTUAL ADDRESS,
      ;; not just the buffer position.  Pool entries are heap-format objects
      ;; whose tagged addresses must be 16-byte-aligned for OBJ-REF/OBJ-SET
      ;; (offset = idx*8 + 7 with object tag #x09 expects header at addr&-16).
      (let* ((load-addr (or (and boot-descriptor (getf boot-descriptor :load-addr)) 0))
             (wrap-header (wrap-header-size-for-boot boot-descriptor))
             (cur-pos (mvm-buffer-position final-buf))
             (cur-vaddr (+ load-addr wrap-header cur-pos))
             (pad (mod (- cur-vaddr) 16)))
        (dotimes (i pad) (mvm-emit-byte final-buf 0))
        ;; Record where the pool actually starts so the patcher uses
        ;; the right offset.
        (setf (kernel-image-constant-pool-offset image)
              (mvm-buffer-position final-buf)))
      (format t "~&;; image sections: native ~D, constant pool ~D, NFN table ~D, source blob ~D bytes~%"
              (length native-code) (length constant-pool) (length nfn-table) (length source-blob))
      ;; Constant pool (without its init-only tail, *POOL-INIT-START*: below)
      (loop for b across constant-pool
            for i from 0 below (or *pool-init-start* (length constant-pool))
            do (mvm-emit-byte final-buf b))
      ;; NFN table
      (loop for b across nfn-table
            do (mvm-emit-byte final-buf b))
      ;; Source blob (for next-generation self-hosting)
      (loop for b across source-blob
            do (mvm-emit-byte final-buf b))
      ;; Image metadata footer
      (let ((word-size (target-word-size target)))
        ;; Total image size
        (if (= word-size 8)
            (mvm-emit-u64 final-buf (mvm-buffer-position final-buf))
            (mvm-emit-u32 final-buf (mvm-buffer-position final-buf)))
        ;; Source blob offset (for self-hosting reader)
        (if (= word-size 8)
            (mvm-emit-u64 final-buf (- (mvm-buffer-position final-buf)
                                        (length source-blob) 8))
            (mvm-emit-u32 final-buf (- (mvm-buffer-position final-buf)
                                        (length source-blob) 4))))
      ;; THE POOL'S INIT-ONLY TAIL (*POOL-INIT-ONLY*): last in the resident
      ;; image, 16-aligned in memory; its constants' addresses move with it
      (when *pool-init-start*
        (let* ((load-addr (or (and boot-descriptor (getf boot-descriptor :load-addr)) 0))
               (wrap-header (wrap-header-size-for-boot boot-descriptor)))
          (loop until (zerop (mod (+ load-addr wrap-header (mvm-buffer-position final-buf)) 16))
                do (mvm-emit-byte final-buf 0))
          (let ((delta (if *pool-init-base*
                           (- *pool-init-base* load-addr wrap-header
                              (+ (kernel-image-constant-pool-offset image) *pool-init-start*))
                           (- (mvm-buffer-position final-buf)
                              (+ (kernel-image-constant-pool-offset image) *pool-init-start*)))))
            (when (and *pool-init-base* (/= 0 (mod *pool-init-base* 16)))
              (error "*POOL-INIT-BASE* #x~X is not 16-aligned" *pool-init-base*))
            (loop for i from 0 below (length pool-addr-table)
                  for e = (aref pool-addr-table i)
                  when (and (integerp e) (>= e *pool-init-start*))
                    do (setf (aref pool-addr-table i) (+ e delta)))
            (loop for i from *pool-init-start* below (length constant-pool)
                  do (mvm-emit-byte final-buf (aref constant-pool i)))
            (format t "~&;; init-only literals: ~D bytes, last in the resident image (moved ~D)~@[, linked at #x~X~]~%"
                    (- (length constant-pool) *pool-init-start*) delta *pool-init-base*))))
      ;; a paged 68k image's stream section, last, 16-aligned in memory
      (when *68k-tail-move*
        (let* ((load-addr (or (and boot-descriptor (getf boot-descriptor :load-addr)) 0))
               (wrap-header (wrap-header-size-for-boot boot-descriptor)))
          (loop until (zerop (mod (+ load-addr wrap-header (mvm-buffer-position final-buf)) 16))
                do (mvm-emit-byte final-buf 0))
          (setf (cddr *68k-tail-move*) (mvm-buffer-position final-buf))
          (loop for i from (first *68k-tail-move*) below (second *68k-tail-move*)
                do (mvm-emit-byte final-buf (aref native-code i)))
          (format t "~&;; 68k paged: resident ~D bytes, then the stream section ~D bytes at raw ~D~%"
                  (cddr *68k-tail-move*) (- (second *68k-tail-move*) (first *68k-tail-move*))
                  (cddr *68k-tail-move*))))
      (let ((raw-bytes (mvm-buffer-take-bytes final-buf)))
        ;; LI-CONST patches: walk the per-arch patch list and write
        ;; tagged constant-pool addresses into the placeholder MOVABS
        ;; immediates that the translator emitted.  The translator's
        ;; patch list holds (native-byte-offset . pool-index) pairs;
        ;; we add native-image-offset to land in raw-bytes, and compute
        ;; tagged-addr from pool-vaddr + addr-table[idx].
        (apply-li-const-patches raw-bytes image module boot-descriptor
                                pool-addr-table native-code)
        ;; 68000: the absolute native-code addresses its long branches, calls
        ;; and LEAs carry (translate-68k *68K-ABS-PATCHES*).
        (apply-68k-abs-patches raw-bytes image boot-descriptor)
        ;; AArch64 fn-addr patches: write the absolute runtime address
        ;; of each target function into the MOVZ + MOVK placeholder
        ;; pair that +op-fn-addr+ emitted.  See translate-aarch64.lisp
        ;; *aarch64-fn-addr-patches* docstring.
        (apply-aarch64-fn-addr-patches raw-bytes image module boot-descriptor)
        ;; AArch64 code-bounds patches: fill in slot 0x10000160 (code_base)
        ;; and 0x10000168 (code_end) so functionp's range arm classifies
        ;; raw fn-addrs correctly.  See translate-aarch64.lisp's
        ;; emit-aarch64-code-bounds-init.
        (apply-aarch64-code-bounds-patches raw-bytes image boot-descriptor)
        ;; AArch64 native-MCGC x28-trampoline patch: emit-linux-aarch64-entry
        ;; left a MOVZ+MOVK placeholder pair loading the GC trampoline's VA into
        ;; the reserved gc-check call register x28 (so each fire site is a single
        ;; range-unlimited `BLR x28`).  Now that a64-resolve-fixups has run and
        ;; the trampoline label's word-index is known, fill it in.  The unified
        ;; a64-buffer's byte layout IS raw-bytes (boot stub at the front), so the
        ;; label word-index * 4 is the absolute raw-bytes byte position, and its
        ;; runtime VA = load-addr + wrap-header + label-word*4 (no function tag —
        ;; BLR takes a raw address).  See *aarch64-x28-load-patch-offset*.
        (when (and (boundp '*aarch64-gc-native-mcgc*) *aarch64-gc-native-mcgc*
                   (boundp '*aarch64-x28-load-patch-offset*)
                   *aarch64-x28-load-patch-offset*
                   aarch64-unified-buf aarch64-gc-label boot-descriptor)
          (let ((label-word (gethash aarch64-gc-label
                                     (a64-buffer-labels aarch64-unified-buf))))
            (unless label-word
              (error "x28-trampoline-patch: GC trampoline label ~A unresolved"
                     aarch64-gc-label))
            (let* ((declared-load-addr (or (getf boot-descriptor :load-addr) 0))
                   (arch (getf boot-descriptor :arch))
                   (elf-fmt (getf boot-descriptor :elf-format))
                   (image-load-offset
                    (if (and (member arch '(:aarch64 :rpi))
                             (not (eq elf-fmt :linux-aarch64)))
                        #x80000 0))
                   (wrap-header (wrap-header-size-for-boot boot-descriptor))
                   (tramp-va (+ (or (getf boot-descriptor :code-vaddr-base)
                                    (+ declared-load-addr image-load-offset
                                       wrap-header))
                                (* label-word 4)))
                   (off *aarch64-x28-load-patch-offset*))
              (patch-aarch64-mov-address raw-bytes off tramp-va
                                         "x28 GC-trampoline VA"
                                         (+ (- tramp-va (* label-word 4)) off))
              ;; Reset for next build.
              (setf *aarch64-x28-load-patch-offset* nil))))
        ;; #307 AArch64 handler-helper VA patches: the boot stub
        ;; (emit-aarch64-handler-va-init) left two MOVZ+MOVK placeholder pairs
        ;; that store the handler-stack PUSH/POP helpers' absolute VAs into the
        ;; convention slots 0x10000F90/F98.  A RUNTIME-JIT page has no labels,
        ;; so that slot is the ONLY way it can reach the same frame push/pop the
        ;; baked code BLs to; without it the JIT has to reject every page
        ;; containing an unwind-protect / handler-case / dynamic binding.
        ;; Address arithmetic is identical to the x28 trampoline patch above —
        ;; the unified a64-buffer's byte layout IS raw-bytes, so a resolved
        ;; label's word-index * 4 is its image offset, and no function tag is
        ;; applied because BLR takes a raw code address.
        (when (and (boundp 'modus.mvm::*aarch64-handler-push-va-patch-offset*)
                   modus.mvm::*aarch64-handler-push-va-patch-offset*
                   modus.mvm::*aarch64-handler-pop-va-patch-offset*
                   aarch64-unified-buf aarch64-push-label aarch64-pop-label
                   boot-descriptor)
          (let ((push-word (gethash aarch64-push-label
                                    (a64-buffer-labels aarch64-unified-buf)))
                (pop-word  (gethash aarch64-pop-label
                                    (a64-buffer-labels aarch64-unified-buf))))
            ;; An unresolved label here would leave a ZERO in the slot, which
            ;; the runtime reads as "helpers not wired up" and degrades to
            ;; interpreting — safe, but silently slow, so say so loudly.
            (unless (and push-word pop-word)
              (error "handler-va-patch: handler helper labels ~A/~A unresolved"
                     aarch64-push-label aarch64-pop-label))
            (let* ((declared-load-addr (or (getf boot-descriptor :load-addr) 0))
                   (arch (getf boot-descriptor :arch))
                   (elf-fmt (getf boot-descriptor :elf-format))
                   (image-load-offset
                    (if (and (member arch '(:aarch64 :rpi))
                             (not (eq elf-fmt :linux-aarch64)))
                        #x80000 0))
                   (wrap-header (wrap-header-size-for-boot boot-descriptor))
                   (base-va (or (getf boot-descriptor :code-vaddr-base)
                                (+ declared-load-addr image-load-offset
                                   wrap-header)))
                   (push-va (+ base-va (* push-word 4)))
                   (pop-va  (+ base-va (* pop-word 4)))
                   (p-off modus.mvm::*aarch64-handler-push-va-patch-offset*)
                   (q-off modus.mvm::*aarch64-handler-pop-va-patch-offset*))
              (patch-aarch64-mov-address raw-bytes p-off push-va
                                         "handler PUSH helper VA"
                                         (+ base-va p-off))
              (patch-aarch64-mov-address raw-bytes q-off pop-va
                                         "handler POP helper VA"
                                         (+ base-va q-off))
              ;; Reset for next build.
              (setf modus.mvm::*aarch64-handler-push-va-patch-offset* nil)
              (setf modus.mvm::*aarch64-handler-pop-va-patch-offset* nil))))
        ;; AArch64 absolute in-module call patches (gate long-range): each
        ;; +op-call+ site that emitted MOVZ/MOVK x16,VA; BLR x16 under
        ;; *aarch64-force-absolute-inmodule-calls* recorded (movz-abs-word-index
        ;; . target-label).  Resolve the label to its final word-index and write
        ;; the raw target VA (base-va + 4*label-word — no function tag; BLR takes
        ;; a raw code address) into the 4 MOVZ/MOVK imm16 fields.  The unified
        ;; buffer's byte layout IS raw-bytes, so movz-abs-word-index*4 is the
        ;; MOVZ's byte position and label-word*4 is the target's image offset.
        (when (and (boundp '*aarch64-inmodule-call-patches*)
                   *aarch64-inmodule-call-patches*
                   aarch64-unified-buf boot-descriptor)
          (let* ((declared-load-addr (or (getf boot-descriptor :load-addr) 0))
                 (arch (getf boot-descriptor :arch))
                 (elf-fmt (getf boot-descriptor :elf-format))
                 (image-load-offset
                  (if (and (member arch '(:aarch64 :rpi))
                           (not (eq elf-fmt :linux-aarch64)))
                      #x80000 0))
                 (wrap-header (wrap-header-size-for-boot boot-descriptor))
                 (base-va (or (getf boot-descriptor :code-vaddr-base)
                              (+ declared-load-addr image-load-offset wrap-header)))
                 (labels (a64-buffer-labels aarch64-unified-buf)))
            (dolist (patch *aarch64-inmodule-call-patches*)
              (let* ((movz-word (car patch))
                     (label-id (cdr patch))
                     (label-word (gethash label-id labels)))
                (unless label-word
                  (error "inmodule-call-patch: label ~A unresolved" label-id))
                (let ((target-va (+ base-va (* 4 label-word)))
                      (pos (* 4 movz-word)))
                  (patch-aarch64-mov-imm16 raw-bytes pos
                                           (logand target-va #xFFFF))
                  (patch-aarch64-mov-imm16 raw-bytes (+ pos 4)
                                           (logand (ash target-va -16) #xFFFF))
                  (patch-aarch64-mov-imm16 raw-bytes (+ pos 8)
                                           (logand (ash target-va -32) #xFFFF))
                  (patch-aarch64-mov-imm16 raw-bytes (+ pos 12)
                                           (logand (ash target-va -48) #xFFFF)))))
            ;; Reset for next build.
            (setf *aarch64-inmodule-call-patches* nil)))
        ;; The unified buffer's last reader was above.  A hosted builder's
        ;; *AARCH64-TRANSLATE-INTO-BUF* outlives the build (a SETQ, see
        ;; TRANSLATE-MODULE-TO-NATIVE), and with it the labels table.
        (when aarch64-unified-buf
          (setf (modus.mvm::a64-buffer-labels aarch64-unified-buf) nil)
          (setq modus.mvm::*aarch64-translate-into-buf* nil))
        ;; UEFI: patch stub with kernel data offset/size, then wrap in PE32+
        (when (and boot-descriptor (getf boot-descriptor :uefi))
          (patch-uefi-stub raw-bytes
                           (length (kernel-image-boot-code image))))
        ;; Wrap in target-appropriate format
        (setf (kernel-image-image-bytes image)
              (if boot-descriptor
                  (cond
                    ((getf boot-descriptor :uefi)
                     (wrap-in-pe32plus raw-bytes))
                    ((eq (getf boot-descriptor :elf-format) :win64)
                     (wrap-in-pe64-win raw-bytes))
                    ((eq (getf boot-descriptor :elf-format) :linux-x64)
                     (wrap-in-elf64-le raw-bytes
                                       (or (getf boot-descriptor :load-addr) #x400000)
                                       :function-table
                                       (mvm-module-function-table module)
                                       :native-image-offset
                                       (or (kernel-image-native-image-offset image) 0)
                                       :native-code-length
                                       (length (kernel-image-native-code image))))
                    ((eq (getf boot-descriptor :elf-format) :linux-i386)
                     (wrap-in-elf32-le-i386
                       raw-bytes
                       (or (getf boot-descriptor :load-addr) #x08048000)
                       :bss-end (getf boot-descriptor :bss-end)))
                    ((eq (getf boot-descriptor :elf-format) :linux-arm32)
                     (wrap-in-elf32-le-arm
                       raw-bytes
                       (or (getf boot-descriptor :load-addr) #x10000)
                       :bss-end (getf boot-descriptor :bss-end)))
                    ((eq (getf boot-descriptor :elf-format) :linux-riscv32)
                     ;; RV32 is ELF32, so it goes through the ELF32 wrapper and
                     ;; carries no symbol/function table -- the ELF64 writer is
                     ;; what emits those, and nothing on this port reads them.
                     (wrap-in-elf32-le-riscv
                       raw-bytes
                       (or (getf boot-descriptor :load-addr) #x10000)
                       :bss-end (getf boot-descriptor :bss-end)))
                    ((eq (getf boot-descriptor :elf-format) :linux-riscv)
                     (wrap-in-elf64-le-riscv raw-bytes
                                             (or (getf boot-descriptor :load-addr) #x400000)
                                             :function-table
                                             (mvm-module-function-table module)
                                             :native-image-offset
                                             (or (kernel-image-native-image-offset image) 0)
                                             :native-code-length
                                             (length (kernel-image-native-code image))))
                    ((eq (getf boot-descriptor :elf-format) :linux-aarch64)
                     (wrap-in-elf64-le-aa64 raw-bytes
                                            (or (getf boot-descriptor :load-addr) #x400000)
                                            :function-table
                                            (mvm-module-function-table module)
                                            :native-image-offset
                                            (or (kernel-image-native-image-offset image) 0)
                                            :native-code-length
                                            (length (kernel-image-native-code image))
                                            :layout-syms
                                            (linux-aarch64-layout-syms)))
                    (t (let ((elf-machine (getf boot-descriptor :elf-machine))
                             (load-addr (or (getf boot-descriptor :load-addr) 0))
                             (elf-class (getf boot-descriptor :elf-class 32))
                             (elf-flags (getf boot-descriptor :elf-flags 0)))
                         (cond
                           ((and elf-machine (= elf-class 32))
                            (wrap-in-elf32-be raw-bytes load-addr elf-machine))
                           ((and elf-machine (= elf-class 64))
                            (wrap-in-elf64-be raw-bytes load-addr elf-machine elf-flags))
                           (t raw-bytes)))))
                  raw-bytes))))
    ;; Side-channel symbol map: tab-separated, easy to grep/awk.
    ;; Independent of the ELF .symtab — useful for non-ELF targets too,
    ;; and for resolving RIPs without parsing the binary.
    (when *write-symmap-path*
      (write-symmap *write-symmap-path*
                    (mvm-module-function-table module)
                    image
                    boot-descriptor))
    image))))

(defun write-symmap (path function-table image boot-descriptor)
  "Write a tab-separated symbol map to PATH.
   Columns: virtual-addr<TAB>size<TAB>native-offset<TAB>name
   Rows are sorted by virtual-addr ascending."
  (let* ((load-addr (or (and boot-descriptor (getf boot-descriptor :load-addr))
                        #x400000))
         ;; ehdr+phdr for the ELF wrapper -- from WRAP-HEADER-SIZE-FOR-BOOT, the
         ;; one rule the li-const and fn-addr patchers already use.  This used
         ;; to be a private copy that knew only x64, aarch64 and i386, so every
         ;; other ELF target (riscv32, ppc, 68k, arm32) got 0 and its symbol map
         ;; was shifted by the header size -- 84 bytes on RV32, which put every
         ;; name 84 bytes before its function and made gdb's frame names lie.
         (elf-header (if boot-descriptor
                         (wrap-header-size-for-boot boot-descriptor)
                         0))
         (nio (or (kernel-image-native-image-offset image) 0))
         (ncl (length (kernel-image-native-code image)))
         ;; (native-offset . name): the functions, and the unnamed runtime code a translator
         ;; appended after them (aarch64's *A64-RUNTIME-MARKS*), so a PC in the collector is
         ;; not charged to the last function
         (marks (let ((sym (find-symbol "*A64-RUNTIME-MARKS*" "MODUS.MVM")))
                  (and sym (boundp sym)
                       (prog1 (mapcar (lambda (m) (cons (cdr m) (car m))) (symbol-value sym))
                         (setf (symbol-value sym) nil)))))
         (sorted (stable-sort (append (mapcar (lambda (fi)
                                                (cons (or (mvm-function-info-native-offset fi) 0)
                                                      (string (mvm-function-info-name fi))))
                                              function-table)
                                      marks)
                              #'< :key #'car)))
    (with-open-file (out path :direction :output :if-exists :supersede
                              :if-does-not-exist :create)
      (format out "# virtual-addr~Csize~Cnative-offset~Cname~%"
              #\Tab #\Tab #\Tab)
      (loop for (nat-off . name) in sorted
            for rest = (cdr sorted) then (cdr rest)
            for next-off = (if rest (car (first rest)) ncl)
            for size = (max 0 (- next-off nat-off))
            for vaddr = (+ load-addr elf-header nio nat-off)
            do (format out "~16,'0X~C~D~C~D~C~A~%"
                       vaddr #\Tab size #\Tab nat-off #\Tab name))
      (format t "  Wrote symbol map: ~A~%" path))
    ;; beside it, PATH.bc: each function's MVM bytecode length (name<TAB>bytes),
    ;; to weigh a function's native code against its bytecode
    (with-open-file (out (concatenate 'string (namestring path) ".bc") :direction :output
                         :if-exists :supersede :if-does-not-exist :create)
      (dolist (fi function-table)
        (format out "~A~C~D~%" (string (mvm-function-info-name fi)) #\Tab
                (or (mvm-function-info-bytecode-length fi) 0))))))

;;; ============================================================
;;; Top-Level API
;;; ============================================================

(defun resolve-target-arch (target)
  "Resolve a target keyword to its underlying architecture keyword.
   Board-specific targets (e.g. :rpi) map to their base architecture."
  (case target
    (:rpi :aarch64)
    (:fixpoint :aarch64)
    (:uefi-x64 :x86-64)
    (:uefi-x64-cl :x86-64)
    (:linux-x64 :x86-64)
    (:win64 :x86-64)
    (:linux-aarch64 :aarch64)
    (:linux-riscv :riscv64)
    (:linux-riscv32 :riscv32)
    ;; HX-Tech HX3302B (OpenRISC, little-endian): the RV32 translator's or1k
    ;; mode, boot/boot-hx3302b.lisp.
    (:hx3302b :riscv32)
    ;; The big-endian hosted ports.  No new ELF wrapper: their descriptors
    ;; carry :elf-machine/:elf-class and fall through to the GENERIC arm of the
    ;; wrapper dispatch, which is big-endian already.
    (:linux-ppc64 :ppc64)
    (:linux-ppc32 :ppc32)
    ;; The bare PowerPC Mac CL image (boot/boot-ppcmac.lisp): the hosted
    ;; ppc32 picture under BATs, the same translator in its Mac mode.
    (:ppcmac-cl :ppc32)
    (:linux-68k :68k)
    (:mac68k :68k)
    ;; ARMv7, not the ARMv5 :arm32 descriptor: INSTALL-ARMV7-TRANSLATOR is what
    ;; the hosted build installs (movw/movt make 32-bit immediates one pair of
    ;; instructions instead of a literal pool), and it is what qemu-arm and any
    ;; ARM Linux worth targeting emulate.
    (:linux-arm32 :armv7)
    ;; The bare ARM CL image (MMU-remapped): the same ARMv7 translator on QEMU
    ;; virt, the ARMv5 one on an ARM926 board (boot-arm32-cl.lisp's boards).
    (:armv7-cl (if (funcall 'arm32-cl-v7-p) :armv7 :arm32))
    ;; The bare i386 CL image (paging over the hosted picture): same translator.
    (:i386-cl :i386)
    (:linux-i386 :i386)
    (:x64-console :x86-64)
    (:i386-console :i386)
    (otherwise target)))

(defun build-image (&key (target :x86-64) (source nil) (source-text nil) (source-cell nil))
  "Build a bootable kernel image for TARGET.

   TARGET: keyword naming the target architecture or board
           (:x86-64, :riscv64, :aarch64, :ppc64, :ppc32, :i386, :68k,
            :arm32, :rpi)

   SOURCE: list of Lisp forms to compile (alternative to source-text)

   SOURCE-TEXT: raw Lisp source text string (alternative to source)

   SOURCE-CELL: a cons whose car is the source text, handed over: the
           compile empties it once it has the text, so no caller keeps a copy
           of the source alive through the compile (a hosted builder's heap)

   Returns a KERNEL-IMAGE struct with the assembled image.

   Usage:
     (build-image :target :riscv64)     ; from any running Modus
     (build-image :target :x86-64)      ; cross-compile back
     (build-image :target :aarch64)     ; or to ARM
     (build-image :target :rpi)         ; Raspberry Pi (AArch64)"
  (let* ((arch (resolve-target-arch target))
         (target-desc (find-target arch)))
    (unless target-desc
      (error "Unknown target architecture: ~A~%Known targets: ~{~A~^, ~}"
             target (list-targets)))
    ;; WS5 Phase 2b: the numeric width follows the TARGET's word size —
    ;; 62-bit fixnums on a 64-bit target, 30-bit on a 32-bit one.  i386 gets
    ;; a coherent 30-bit tower automatically from (target-word-size ...) = 4;
    ;; no per-target special-casing anywhere.
    ;; W32 M1: the descriptor of THIS compilation, in force for all of it --
    ;; compile, assemble, translate.  Compiler-side code reads it through the
    ;; CT- functions (compiler.lisp), so an image building for another target
    ;; decides by that target, not by its own folded widths.  Lexical save +
    ;; SETQ + UNWIND-PROTECT, not a special LET: that is unreliable in-image
    ;; (*MVM-EMIT-HALVES*), and this runs in modus-sh.
    (let ((saved-ct *compile-target*))
     (unwind-protect
      (progn
       (setq *compile-target* (set-target-fixnum-bits-for target-desc))
    ;; Get source
    (let ((src-text (or source-text
                       source-cell     ; handed over below, never held here
                       (when source
                         (with-output-to-string (s)
                           (dolist (form source)
                             (prin1 form s)
                             (terpri s))))
                       ;; In a running Modus kernel, read embedded source
                       ;; (read-embedded-source)
                       (error "No source provided"))))
      ;; Compile
      (let ((module (compile-source-to-module src-text)))
        ;; Get boot descriptor for target
        (let* ((boot-desc (get-boot-descriptor target))
               (serial-base (getf boot-desc :serial-base)))
          ;; Serial base priority: explicit setf > boot descriptor > QEMU virt default
          (let ((*aarch64-serial-base* (or *aarch64-serial-base* serial-base #x09000000)))
            (declare (special *aarch64-serial-base*))   ; #248: the translator reads it
            ;; Assemble image
            (let ((%img (assemble-kernel-image module target-desc
                                               :boot-descriptor boot-desc)))
              ;; DIAG: stash the module's function-table in metadata so callers
              ;; (the --compile driver) can enumerate compiled fns in-image.
              (setf (kernel-image-metadata %img)
                    (list* :fn-table (mvm-module-function-table module)
                           (kernel-image-metadata %img)))
              %img))))))
      (setq *compile-target* saved-ct)))))

(defun get-boot-descriptor (target-name)
  "Get the boot descriptor for the given target architecture.
   Returns a boot descriptor plist, or NIL for architectures
   whose boot code has not yet been implemented."
  (case target-name
    (:x86-64  (x64-boot-descriptor))
    (:riscv64 (riscv-boot-descriptor))
    (:aarch64 (aarch64-boot-descriptor))
    (:ppc64   (ppc64-boot-descriptor))
    (:ppc32   (ppc32-boot-descriptor))
    (:i386    (i386-boot-descriptor))
    (:68k     (m68k-boot-descriptor))
    (:arm32   (arm32-boot-descriptor))
    (:armv7   (armv7-boot-descriptor))
    (:armv7-rpi (armv7-rpi-boot-descriptor))
    ;; boot/boot-arm32-cl.lisp is loaded by its build (it needs the arm32
    ;; translator and boot-linux-arm32's geometry), so resolve it by name.
    (:armv7-cl (funcall 'armv7-cl-boot-descriptor))
    ;; boot/boot-i386-cl.lisp, loaded by its build, as boot-arm32-cl.lisp is.
    (:i386-cl (funcall 'i386-cl-boot-descriptor))
    ;; boot/boot-ppcmac.lisp, loaded by its build.
    (:ppcmac-cl (funcall 'ppcmac-cl-boot-descriptor))
    (:rpi     (rpi-boot-descriptor))
    (:fixpoint (aarch64-fixpoint-boot-descriptor))
    (:uefi-x64 (uefi-x64-boot-descriptor))
    (:uefi-x64-cl (uefi-x64-cl-boot-descriptor))
    (:linux-x64 (linux-x64-boot-descriptor))
    (:win64 (win64-boot-descriptor))
    (:linux-aarch64 (linux-aarch64-boot-descriptor))
    (:linux-riscv (linux-riscv-boot-descriptor))
    (:linux-riscv32 (linux-riscv32-boot-descriptor))
    (:hx3302b (funcall 'hx3302b-boot-descriptor))
    (:linux-ppc64 (linux-ppc64-boot-descriptor))
    (:linux-ppc32 (linux-ppc32-boot-descriptor))
    (:linux-68k (linux-68k-boot-descriptor))
    (:mac68k (funcall 'mac68k-boot-descriptor))
    (:linux-arm32 (linux-arm32-boot-descriptor))
    (:linux-i386 (linux-i386-boot-descriptor))
    (:x64-console (x64-console-boot-descriptor))
    (:i386-console (i386-console-boot-descriptor))
    (otherwise nil)))

(defun write-kernel-image (image pathname)
  "Write a kernel image to disk as a flat binary."
  (let ((bytes (kernel-image-image-bytes image)))
    (with-open-file (out pathname :direction :output
                                  :element-type '(unsigned-byte 8)
                                  :if-exists :supersede)
      (write-sequence bytes out))
    (format t "Wrote ~D bytes to ~A~%" (length bytes) pathname)
    pathname))

;;; ============================================================
;;; Cross-Compilation Matrix Test
;;; ============================================================

(defun test-cross-compilation ()
  "Test that cross-compilation works for all target pairs.
   Each architecture should be able to produce images for every other."
  (let ((targets (list-targets))
        (test-source '((defun add1 (x) (+ x 1))
                       (defun kernel-main () (add1 41)))))
    (dolist (target targets)
      (format t "~%Building for ~A...~%" target)
      (handler-case
          (let ((image (build-image :target target :source test-source)))
            (format t "  Success: ~D bytes~%"
                    (length (kernel-image-image-bytes image))))
        (error (e)
          (format t "  FAILED: ~A~%" e))))))

;;; ============================================================
;;; Self-Hosting Support
;;; ============================================================

(defun read-all-forms (source-text)
  "Read all Lisp forms from SOURCE-TEXT string.
   Returns a list of forms."
  (let ((*readtable* (or (%image-source-readtable) *readtable*))
        (*features* (%image-source-features)))
    (with-input-from-string (stream source-text)
      (loop for form = (read stream nil :eof)
            until (eq form :eof)
            collect form))))

(defun %skip-blank-and-comments (text pos)
  "The index of the first character at or after POS in TEXT that is not
   whitespace, a ; comment or a #| |# block -- where the next form starts."
  (let ((n (length text)))
    (loop
      (cond ((>= pos n) (return pos))
            ((member (char text pos) '(#\Space #\Tab #\Newline #\Return #\Page))
             (incf pos))
            ((char= (char text pos) #\;)
             (let ((nl (position #\Newline text :start pos)))
               (setq pos (if nl (1+ nl) n))))
            ((and (char= (char text pos) #\#) (< (1+ pos) n)
                  (char= (char text (1+ pos)) #\|))
             (let ((end (search "|#" text :start2 (+ pos 2))))
               (setq pos (if end (+ end 2) n))))
            (t (return pos))))))

;;; THE IMAGE SOURCE'S BACKQUOTE, ON EVERY HOST.  The compiler expands backquote
;;; itself, from either of two shapes: SBCL's (SB-INT:QUASIQUOTE x) with comma
;;; structs, or modus's own reader's (BACKQUOTE x) with (COMMA x) / (COMMA-AT x) /
;;; (COMMA-DOT x) -- and the self-hosted DDCs prove the two compile alike.  Other
;;; hosts' readers EXPAND backquote at read time instead (CCL into LIST* / APPEND,
;;; ABCL into its own BACKQ- operators), so the compiler would see different code
;;; for the same text.  So a host that is neither reads image source with modus's
;;; shape: this readtable, bound only where the image source is read.  SBCL and
;;; modus keep their own readers (NIL here).
(defun %image-source-readtable ()
  #+(or sbcl modus) nil
  #-(or sbcl modus)
  (let ((rt (copy-readtable nil)))
    (set-macro-character
     #\` (lambda (stream char)
           (declare (ignore char))
           (list 'backquote (read stream t nil t)))
     nil rt)
    (set-macro-character
     #\, (lambda (stream char)
           (declare (ignore char))
           (let ((next (peek-char nil stream t nil t)))
             (cond ((char= next #\@) (read-char stream t nil t)
                    (list 'comma-at (read stream t nil t)))
                   ((char= next #\.) (read-char stream t nil t)
                    (list 'comma-dot (read stream t nil t)))
                   (t (list 'comma (read stream t nil t))))))
     nil rt)
    rt))

;;; THE IMAGE SOURCE'S FEATURES, ON EVERY HOST.  #+/#- in image source is decided by
;;; the READER, so it would answer for the HOST: translate-x64's
;;; (let ((v #+sbcl (sb-ext:posix-getenv "MODUS_FAULT_DUMP") #-sbcl nil)) ...) compiled
;;; a call to an SB-EXT function the image does not have when SBCL built it, and NIL
;;; when CCL did.  Image source is read as what it is -- modus -- with this list.
(defun %image-source-features () (list :modus :common-lisp :ansi-cl))

;;; ... and those forms are not only compiled: the build also EVALUATES some of them
;;; on the host (an image macro expands on the host while compiling the image), so
;;; the host must read (BACKQUOTE x) as the backquote it is -- through the compiler's
;;; own EXPAND-BACKQUOTE, which is the expansion the image gets.
#-(or sbcl modus)
(defmacro backquote (template) (expand-backquote template 1))

(defun read-all-forms-with-locations (source-text)
  "Read all Lisp forms from SOURCE-TEXT, tracking line numbers.
   Returns (forms . line-numbers) where line-numbers is a vector
   mapping form index to approximate source line.

   Reader errors SKIP to the next line and continue — needed for ANSI
   test fixtures that contain platform-specific reader syntax (`#<`
   etc.) the SBCL reader rejects. First-party sources should be
   verified via CHECK-PARSES first (see that function's docstring).

   PACKAGE TRACKING (#211).  A file's own (in-package …) is honoured, the
   way a real loader does, so SYMBOL-PACKAGE is authoritative for every
   symbol and not just for explicitly-qualified ones.  That is the
   prerequisite for folding the package into the function-table key (and
   so for letting two build-baked packages define the same name — the
   ceiling behind #210).

   THE SWITCH IS STICKY, AND THAT IS WHY IT NEEDS ITS PARTNER CHANGE.  This
   function binds *package* once around the WHOLE source text, and the gate
   build hands it the entire ~17.7 MB CONCATENATED blob — not one file at a
   time.  So an (in-package …) inside one file would otherwise change the
   read package for everything after it (the harness, the driver, the whole
   ANSI corpus), and nothing would switch back, because corpus files carry
   no in-package of their own.  Measured cost of that leak: NET −23, with
   %loop-parse-cond-clauses binding MODUS.MVM::IT while the corpus read
   MODUS.ASM::IT, so `COLLECT IT` silently became a free variable
   (env-lookup compares binding names with EQUAL on the SYMBOL).  MVM-TEXT
   closes it by wrapping every file's text in %BUILD-PACKAGE-RESET-TEXT, so
   each file both starts and ends in :MODUS.MVM.  Do not land one of these
   two changes without the other.

   The FIND-PACKAGE guard keeps this lenient: an unknown package name
   leaves *package* untouched rather than erroring, which matters because
   this same reader ingests ANSI fixtures whose packages need not exist
   host-side."
  (let ((forms nil)
        (lines nil)
        (line-count 1)
        ;; Newlines counted so far, and the position through which we counted.
        ;; Counting from the string start for EVERY form is O(n^2) over a large
        ;; blob (SBCL/CCL's fast native COUNT hides it; ABCL's does not — 132 s
        ;; on the 5 MB CLI blob).  Advance incrementally instead: same result,
        ;; O(n) total.
        (prev-pos 0)
        ;; Read in :MODUS.MVM so #.<reader-eval> of MVM constants (interp.lisp's
        ;; (#.+op-nop+ ...) case keys) resolves in the package where load-mvm
        ;; bound them.  Symbols are name-hashed by the compiler (package-
        ;; independent), so this doesn't change how the cl-* runtime compiles.
        (*package* (or (find-package :modus.mvm) *package*))
        (*readtable* (or (%image-source-readtable) *readtable*))
        (*features* (%image-source-features)))
    (with-input-from-string (stream source-text)
      (loop
        (let ((pos (%skip-blank-and-comments source-text (file-position stream))))
          ;; The line of the form ITSELF, not of the whitespace and comments
          ;; the reader is about to skip: a DEFUN under a header comment was
          ;; reported at the comment's first line.
          (incf line-count (count #\Newline source-text :start prev-pos :end pos))
          (setf prev-pos pos)
          (let ((form (handler-case (read stream nil :eof)
                        (error (e)
                          (format t "  SKIP read at line ~D: ~A~%" line-count e)
                          (loop for ch = (read-char stream nil nil)
                                while (and ch (char/= ch #\Newline)))
                          :skip))))
            (when (eq form :eof) (return))
            (unless (eq form :skip)
              ;; Honour (in-package …) — see this function's docstring for why
              ;; the FIND-PACKAGE guard and MVM-TEXT's per-file reset are both
              ;; load-bearing.  Compared by NAME, not by symbol identity: the
              ;; form was just read in whatever package is current, so
              ;; (car form) is not EQ to CL:IN-PACKAGE in general.
              (when (and (consp form)
                         (symbolp (car form))
                         (string= (symbol-name (car form)) "IN-PACKAGE")
                         (cdr form))
                (let* ((pname (string (cadr form)))
                       (pkg (find-package pname)))
                  ;; Switch only to a package that really carries that name
                  ;; (name or nickname).  Modus's own FIND-PACKAGE maps
                  ;; "CL-TEST" to CL-USER when no CL-TEST exists, which moved a
                  ;; self-hosting image's reader where the host's (NIL) did not.
                  (when (and pkg
                             (or (string= pname (package-name pkg))
                                 (member pname (package-nicknames pkg) :test #'string=)))
                    (setq *package* pkg))))
              (push form forms)
              (push line-count lines))))))
    (cons (nreverse forms) (coerce (nreverse lines) 'vector))))

;;; ------------------------------------------------------------------
;;; Per-file read-package reset (#211)
;;; ------------------------------------------------------------------

(defvar *build-package-reset-text* "(in-package :modus.mvm)"
  "The reset MVM-TEXT wraps around every first-party source file's text.

   READ-ALL-FORMS-WITH-LOCATIONS honours (in-package …), but it is handed
   the whole CONCATENATED build blob, so a declaration inside one file
   would leak into every file after it — the corpus files carry no
   in-package to switch back.  Wrapping each file makes its text hermetic:
   it begins in :MODUS.MVM whatever the previous file left behind, and it
   ends in :MODUS.MVM whatever it declared itself.

   The compiler treats IN-PACKAGE as a build-time no-op (compiler.lisp,
   'package system is SBCL-side only'), so these cost nothing in the
   compiled output.  The leading copy carries NO trailing newline and the
   trailing copy NO leading one, so the blob's newline count — and hence
   every reported source line — is unchanged.

   NOTE for any build script that TRIMS an mvm-text result (the
   install-x64-translator tail strip, etc.): the trailing reset is cut off
   with the tail, so re-append this after the SUBSEQ.")

(defun %source-file-marker (path)
  "The toplevel form that tells the build compiler which file the forms after
   it came from: %SOURCE-FILE, a no-op that only sets the file a definition and
   a redefinition are reported against.  No newline, so it shares the file's
   first line and every blob line number is unchanged."
  (if path (format nil "(%source-file ~S)" (namestring path)) ""))

(defun %source-file-trailer (path)
  "The marker that closes PATH's text: whatever the blob carries next WITHOUT a
   marker of its own (a string built in a build script, an appended override)
   is reported as \"after:PATH:N\", N counted from here.  Without it such text
   inherited PATH's name and reported lines past PATH's end."
  (if path (format nil "(%source-file ~S)"
                   (concatenate 'string "after:" (namestring path)))
      ""))

(defun %build-package-scoped-source (text &optional path)
  "Wrap TEXT so it reads hermetically in :MODUS.MVM, marked as coming from PATH.
   See *BUILD-PACKAGE-RESET-TEXT* and %SOURCE-FILE-MARKER.  MVM-TEXT is the
   only caller; keep them identical."
  (concatenate 'string *build-package-reset-text* (%source-file-marker path)
               text *build-package-reset-text* (%source-file-trailer path)))

(defun check-parses (path)
  "Verify PATH reads cleanly with SBCL's reader — errors loudly otherwise.
   Build scripts call this on every first-party source file (prelude,
   cl-*, boot, translator, etc.) BEFORE concatenating them into the
   build blob, so a paren mismatch fails fast at a specific file
   instead of getting silently skipped later by
   READ-ALL-FORMS-WITH-LOCATIONS (which must stay lenient for ANSI
   test fixtures). A missing close paren in %format-impl once hid
   behind that leniency for weeks — see ansi-notes.md: 'SOLVED:
   late-cond-branch'."
  (handler-case
      (with-open-file (f path)
        ;; Read in :MODUS.MVM so #.<reader-eval> of MVM constants (e.g.
        ;; interp.lisp's (#.+op-nop+ ...) case keys) resolves the symbol in
        ;; the package where load-mvm bound it, not the build script's
        ;; CL-USER.  Forms are discarded (this only checks parens), so the
        ;; package choice is harmless for the non-#. first-party files.
        (let ((*package* (or (find-package :modus.mvm) *package*)))
          (loop for next = (read f nil :eof)
                until (eq next :eof))))
    (error (e)
      (error "check-parses: ~A failed to parse: ~A" path e))))

(defun compute-name-hash (name-string)
  "Compute dual-FNV-1a hash for a function name.
   Two independent FNV-1a-32 hashes combined into a 60-bit value.
   Same algorithm as compute-hash-chars in build.lisp."
  (let ((name (string-upcase (string name-string)))
        ;; low 16 bits of the FNV-1a-32 offset bases — see the docstring
        (h1 #x9DC5) (h2 #xBEEF))
    (loop for c across name
          do (let ((cc (logand (char-code c) #xFFFF)))
               (setq h1 (logand (* (logxor h1 cc) 403) #xFFFF))
               (setq h2 (logand (* (logxor h2 cc) 89) #xFFFF))))
    (let ((combined (logior (ash (logand h1 +name-hash-hi-mask+) +name-hash-shift+)
                            (logand h2 +name-hash-lo-mask+))))
      (if (zerop combined) 1 combined))))

(defun compiled-module-to-mvm-module (compiled-mod source-text)
  "Convert a compiled-module (from compiler.lisp) to an mvm-module
   (used by the cross-compilation pipeline).
   Bridges the compiler's function-info to mvm-function-info with
   name hashes for the NFN table."
  (make-mvm-module
   :bytecode (compiled-module-bytecode compiled-mod)
   :function-table
   (mapcar (lambda (fi)
             (make-mvm-function-info
              :name (function-info-name fi)
              :name-hash (compute-name-hash (function-info-name fi))
              :param-count (function-info-param-count fi)
              :bytecode-offset (function-info-bytecode-offset fi)
              :bytecode-length (function-info-bytecode-length fi)
              :native-offset nil
              :native-length nil
              ;; compile-call pre-packs exactly when the callee has &rest (or
              ;; &key) and no &optional: see its static-rest pre-pack.
              :prepack-req (and (function-info-rest-param-p fi)
                                (not (let ((oc (function-info-optional-count fi)))
                                       (and oc (> oc 0))))
                                (or (function-info-required-count fi) 0))))
           (compiled-module-function-table compiled-mod))
   :constant-table (compiled-module-constant-table compiled-mod)
   :source-text source-text))
