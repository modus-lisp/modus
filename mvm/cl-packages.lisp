;;;; cl-packages.lisp — Package system
;;;; Part of the Modus CL runtime. Depends on cl-types.lisp.

(in-package :modus.runtime)

;;; ============================================================
;;; Common Lisp Package System — Runtime Implementation
;;; ============================================================
;;;
;;; Package = (cons <pkg-tag> <7-slot-array>)
;;;   slot 0: name (string)
;;;   slot 1: nicknames (list of strings)
;;;   slot 2: internal-symbols (alist: string -> symbol)
;;;   slot 3: external-symbols (alist: string -> symbol)
;;;   slot 4: use-list (list of packages)
;;;   slot 5: used-by-list (list of packages)
;;;   slot 6: shadowing-symbols (list of symbols)
;;;
;;; CL Symbol = heap object (tag=9 / subtag #x50) with 3 slots
;;;   slot 0: name-hash (fixnum, for backward compat)
;;;   slot 1: package (package object or nil)
;;;   slot 2: name (string)
;;;
;;; The symbol's subtag #x50 (+subtag-symbol+) distinguishes it from
;;; cons cells, general arrays, and closures (subtag #x52). This is
;;; the representation tags.lisp has reserved all along; the earlier
;;; (cons <sym-tag> <array-3>) form collided with closures in the
;;; funcall dispatch and needed day-scale cleanup to migrate.


;;; A package is (cons (%marker :package) data).  The marker is a character
;;; above CHAR-CODE-LIMIT, which no user code can construct, so a user list
;;; can never pass for a package.

;;; --- Package predicates and accessors ---

(defun %pkg-p (x)
  "Check if X is a package object."
  (if (consp x)
      (eq (car x) (%marker :package))
      nil))

(defun %pkg-data (pkg) (cdr pkg))
;; FIND-PACKAGE's memo for SYMBOL and STRING designators: 256 buckets of ((name . package) ...)
;; and, last, how many entries there are; NIL before the first.  (It was one list of at most 64:
;; cortez asks after some hundred packages, and all but the first 64 walked, 1.3 us for one there
;; is and 4.4 for one there is not.)  It is dropped whenever any package's name or nicknames change.  (:KEYWORD-style
;; designators are the common case, and each lookup paid STRING-EQUAL against
;; "CL-TEST", a name hash and a verifying STRING-EQUAL: 1.7 us per
;; FIND-SYMBOL.)
(defvar *%find-package-cache* nil)

;;; THE PACKAGE OVERLAY: a second set of packages under the image's own names.
;;; The builder (mvm/builder.lisp %BUILDER-WITH-TREE-COMPILER) loads a release
;;; tree's compiler -- MODUS-INT, MODUS.ASM, MODUS.MVM.X64 ... -- from source, as
;;; SBCL does, while this image's own compiler, evaluator and JIT, homed in
;;; packages of the SAME names, keep running underneath it.  While the overlay
;;; is ON, a package made is made afresh under an internal name ("%TREE%" + its
;;; name), so its symbols, function keys and global cells are its own; and
;;; FIND-PACKAGE, PACKAGE-NAME and PACKAGE-NICKNAMES answer the names the tree
;;; gave it.  FIND-PACKAGE finds those first, and hides this image's own MODUS*
;;; packages (but MODUS-LOOP, whose expander this image's LOOP macro calls): the
;;; tree asks (FIND-PACKAGE "MODUS-INT") before it makes its own, and under SBCL
;;; the answer is NIL.  CL, CL-USER, KEYWORD and the SB-* surfaces are this
;;; image's.  So the tree's source reads, compiles and hashes the names SBCL's does.  The image itself
;;; names its packages by their internal names (%PKG-NAME, the package-by-hash
;;; table), which the overlay does not touch.  Off (the default, and in every
;;; image that never builds): one EQ test per call.
(defvar *%pkg-overlay* nil
  "((PACKAGE NAME . NICKNAMES) ...): the overlay's packages, by the names the tree gave them.")
(defvar *%pkg-overlay-on* nil "T while the overlay is ON.  Tested with EQ T.")

(defun %pkg-overlay-on-p () (eq *%pkg-overlay-on* t))

(defun %overlay-internal-name (s) (concatenate 'string "%TREE%" s))

(defun %overlay-entry (pkg)
  (let ((c *%pkg-overlay*))
    (loop (unless (consp c) (return nil))
          (when (eq (car (car c)) pkg) (return (car c)))
          (setq c (cdr c)))))

(defun %overlay-lookup (str)
  "The overlay's package named (or nicknamed) STR, or NIL."
  (let ((c *%pkg-overlay*))
    (loop (unless (consp c) (return nil))
          (let ((e (car c)))
            (when (string= (cadr e) str) (return (car e)))
            (dolist (n (cddr e))
              (when (string= n str) (return-from %overlay-lookup (car e)))))
          (setq c (cdr c)))))

(defun %overlay-host-visible-p (pkg)
  "Is the image's package PKG one the tree may see while the overlay is on?
   All but this image's own MODUS* packages (MODUS-LOOP aside: the image's LOOP
   macro expands through it) -- those are the tree's to make."
  (or (%overlay-entry pkg)
      (let ((n (%pkg-name pkg)))
        (and (stringp n)
             (or (string= n "MODUS-LOOP")
                 (not (and (>= (length n) 5) (string= (subseq n 0 5) "MODUS"))))
             (not (and (>= (length n) 6) (string= (subseq n 0 6) "%TREE%")))))))

(defun %overlay-find-package (name)
  (if (%pkg-p name)
      name
      (let ((s (%pkg-string-designator name)))
        (or (and (stringp s) (%overlay-lookup s))
            ;; this image's own packages, under the overlay, by a name no tree uses:
            ;; %IMAGE%MODUS-INT (for looking at the builder from a build)
            (and (stringp s) (> (length s) 7) (string= (subseq s 0 7) "%IMAGE%")
                 (find-package-1 (subseq s 7)))
            (let ((p (%find-package-uncached name)))
              (and p (%overlay-host-visible-p p) p))))))

(defun %overlay-sym-p (sym)
  "Is SYM a symbol of one of the overlay's packages (the builder's tree)?"
  (and (consp *%pkg-overlay*) (%cl-sym-p sym)
       (let ((p (%cl-sym-package sym))) (and p (%overlay-entry p) t))))

(defun %find-package-internal (name)
  "FIND-PACKAGE of a name taken from an INTERNAL key (a function or global key,
   PKG::NAME by %PKG-NAME): by the packages' own names, never through the
   overlay.  Under the overlay the tree's MODUS-INT is called MODUS-INT; a key
   saying MODUS-INT means the image's."
  (if (and (%pkg-overlay-on-p) (stringp name))
      (find-package-1 name)
      (find-package name)))

(defun %overlay-register (pkg name nicknames)
  (setq *%pkg-overlay* (cons (cons pkg (cons name nicknames)) *%pkg-overlay*)))

(defun %overlay-start ()
  "Turn the overlay ON, with no packages of its own yet."
  (setq *%pkg-overlay* nil)
  (setq *%find-package-cache* nil)
  (setq *%pkg-overlay-on* t))

(defun %overlay-stop ()
  "Turn it OFF.  Its packages stay, under their internal names."
  (setq *%pkg-overlay-on* nil)
  (setq *%find-package-cache* nil))

(defun %pkg-name (pkg) (aref (%pkg-data pkg) 0))
(defun %pkg-nicknames (pkg) (aref (%pkg-data pkg) 1))
(defun %pkg-internal (pkg) (aref (%pkg-data pkg) 2))
(defun %pkg-external (pkg) (aref (%pkg-data pkg) 3))
(defun %pkg-use-list (pkg) (aref (%pkg-data pkg) 4))
(defun %pkg-used-by (pkg) (aref (%pkg-data pkg) 5))
(defun %pkg-shadowing (pkg) (aref (%pkg-data pkg) 6))
;;; Slot 9 — package-local nicknames: an alist of (NICKNAME-STRING . PACKAGE).
;;; Not ANSI, but de-facto standard (SBCL/CCL/ECL/ABCL) and used by 189 files
;;; across 26 of the 43 modus-lisp org repos, so a library that says
;;;   (defpackage #:foo (:local-nicknames (#:dev #:pagetree.device)))
;;; and then writes `dev:dev-page-size' is unreadable without it.
(defun %pkg-local-nicknames (pkg) (aref (%pkg-data pkg) 9))

(defun %pkg-set-name (pkg v)
  (setq *%find-package-cache* nil)
  (aset (%pkg-data pkg) 7 nil)          ; the name's hash (%PKG-NAME-HASH)
  (aset (%pkg-data pkg) 0 v))

(defun %pkg-name-hash (pkg)
  "COMPUTE-NAME-HASH of PKG's name, kept in its data slot 7 (a fixnum: a
   worker thread may store one into a shared package; %PKG-SET-NAME clears
   it).  %FIND-SYMBOL-BAKED hashed the package's name on every FIND-SYMBOL
   miss -- \"COMMON-LISP-USER\" for each symbol PRINT qualified."
  (let* ((data (%pkg-data pkg)) (h (aref data 7)))
    (if (fixnump h)
        h
        (let ((h2 (compute-name-hash (%pkg-name pkg))))
          (aset data 7 h2)
          h2))))
(defun %pkg-set-nicknames (pkg v)
  (setq *%find-package-cache* nil)
  (aset (%pkg-data pkg) 1 v))
;;; WHERE A NAME WAS FOUND.  The reader asks a package's own two tables and then
;;; those of each package it uses, for every symbol it reads: 690 ns for a symbol
;;; of COMMON-LISP read in a package that uses seven.  *%SYM-CACHE* keeps the last
;;; answers, 2048 of (PACKAGE NAME . SYMBOL) at the name's hash, only names FOUND.
;;; What enters a name in any package's table or removes it forgets the name;
;;; another table or use list for a package forgets all.  Main fills it
;;; (%RD-FIND-SYMBOL-1), any thread reads it; *%SYM-CACHE-EPOCH* tells main that a
;;; worker changed a package while it searched.
(defvar *%sym-cache* nil)
(defvar *%sym-cache-epoch* 0)
(defun %sym-cache-clear ()
  (setq *%sym-cache-epoch* (logand (+ (or *%sym-cache-epoch* 0) 1) #xFFFFFF))
  (setq *%sym-cache* nil))
(defun %sym-cache-forget (name)
  (let ((v *%sym-cache*))
    (setq *%sym-cache-epoch* (logand (+ (or *%sym-cache-epoch* 0) 1) #xFFFFFF))
    (when v (aset v (logand (%string-hash name) 2047) nil))))

(defun %pkg-set-internal (pkg v)
  (let ((same (eq v (aref (%pkg-data pkg) 2))))
    (aset (%pkg-data pkg) 2 v)
    (unless same (%sym-cache-clear))
    v))
(defun %pkg-set-external (pkg v)
  (let ((same (eq v (aref (%pkg-data pkg) 3))))
    (aset (%pkg-data pkg) 3 v)
    (unless same (%sym-cache-clear))
    v))
(defun %pkg-set-use-list (pkg v) (aset (%pkg-data pkg) 4 v) (%sym-cache-clear) v)
(defun %pkg-set-used-by (pkg v) (aset (%pkg-data pkg) 5 v))
(defun %pkg-set-shadowing (pkg v) (aset (%pkg-data pkg) 6 v))
;;; Set once any package acquires a local nickname.  FIND-PACKAGE consults
;;; *PACKAGE* only when this is true — during %init-packages, FIND-PACKAGE runs
;;; BEFORE `(setq *package* …)`, and an unguarded read of an unbound *PACKAGE*
;;; there would break boot (Active Limitation 7).  %init-packages SETQs this
;;; NIL at its start for the same reason.
(defvar *pkg-any-local-nicknames* nil)

(defun %pkg-set-local-nicknames (pkg v)
  (when v (setq *pkg-any-local-nicknames* t))
  (aset (%pkg-data pkg) 9 v))

(defun %pln-free-p ()
  "Does a lookup from here mean the GLOBAL name?  Yes unless *PACKAGE* has local nicknames --
   so FIND-PACKAGE's memo serves any package without them.  It used to turn off for everyone
   once any package had one, and with cl-nostr loaded a board's every FIND-PACKAGE walked."
  (or (not *pkg-any-local-nicknames*)
      (let ((p *package*)) (and (%pkg-p p) (null (%pkg-local-nicknames p))))))

(defun %pkg-lookup-local-nickname (name-str pkg)
  "Resolve NAME-STR against PKG's package-local nicknames.  Returns the target
   package, or NIL.  Case-sensitive on the nickname STRING the way every other
   package lookup here is case-insensitive: we compare with string-equal so
   `(:local-nicknames (#:dev …))' matches a `DEV:' qualifier."
  (if (and pkg (%pkg-p pkg) name-str)
      (let ((cur (%pkg-local-nicknames pkg)) (found nil))
        (loop
          (when (or found (null cur)) (return found))
          (let ((entry (car cur)))
            (when (and (consp entry) (stringp (car entry))
                       (string-equal (car entry) name-str))
              (setq found (cdr entry))))
          (setq cur (cdr cur))))
      nil))

;;; --- CL Symbol predicates and accessors ---
;;;
;;; Symbols are heap objects: tag=9, subtag=#x50, 3 slots. Accessors
;;; read/write those slots directly via aref/aset — the array ops
;;; work uniformly across object subtypes because the header layout
;;; (count + subtag) is shared.

(defun %cl-sym-p (x)
  "Check if X is a CL symbol (tag=object, subtag=#x50, 3 slots).
   Native MVM symbols share subtag #x50 but have 1 slot (hash only) —
   distinguished here by element count."
  (cond
    ((fixnump x) nil)
    ((consp x) nil)
    ((null x) nil)
    ((characterp x) nil)
    ((not (= (obj-subtag x) #x50)) nil)
    (t (>= (array-length x) 3))))

(defun %native-mvm-sym-p (x)
  "Check if X is a native MVM symbol (subtag #x50, single hash slot)."
  (cond
    ((fixnump x) nil)
    ((consp x) nil)
    ((null x) nil)
    ((characterp x) nil)
    ((not (= (obj-subtag x) #x50)) nil)
    (t (= (array-length x) 1))))

(defun %native-mvm-sym-hash (s) (%word-aref s 0))

(defun %cl-sym-data (sym) sym)  ; legacy accessor — slots live directly on sym
(defun %cl-sym-hash (sym) (%word-aref sym 0))
;; The symbol accessors read their slot with %WORD-AREF (one load): a symbol is
;; no array, so AREF went to %AREF-SLOW's chain of type tests at every call --
;; 8.4% of compiling a DEFUN on the 68k (MAME Quadra 950 profile).
(defun %cl-sym-package (sym) (%word-aref sym 1))
(defun %cl-sym-name (sym)
  "Slot 2 holds the name string.  Compile-time `'foo' literals interned
   via %INTERN-SYMBOL-PKG start with slot 2 empty (we don't pass the
   string at intern time — only the hash, to keep the IR small) and
   lazy-fill on first access by reverse-looking up the hash in the
   build-time *SYM-NAME-TABLE*.  Caches the result by writing back to
   slot 2 so subsequent calls are O(1).

   Returns the cached value when slot 2 is already populated; \"\" when
   no reverse-lookup table exists or the hash isn't in it (i.e. for
   genuinely uninterned syms like un-stringified gensyms)."
  (let ((cached (%word-aref sym 2)))
    (cond
      ((and cached (stringp cached) (> (length cached) 0)) cached)
      (t
       (let ((tab (and (boundp '*sym-name-table*) *sym-name-table*)))
         (let ((found (or (and tab (gethash (%word-aref sym 0) tab))
                          (%cold-sym-name (%word-aref sym 0)))))
           (cond
             ((and found (stringp found))
              (aset sym 2 found)
              found)
             (t ""))))))))

(defun %cl-sym-set-package (sym pkg) (aset sym 1 pkg))

(defun %make-cl-symbol (name-string)
  "Create a new CL symbol with NAME-STRING as its name. The returned
   object is tag-9 / subtag-0x50 with three slots [hash, package, name].
   Slot 0 = compute-name-hash(name-string) — used by compile-funcall's
   resolver path so funcall-on-CL-sym can find the function via the
   *native-sym-function-table* mirror that set-symbol-function maintains."
  (let ((sym (%alloc-sym3)))
    (aset sym 0 (compute-name-hash name-string))
    (aset sym 1 nil)         ; package
    ;; name: narrow when it fits (CL forbids modifying a symbol's name)
    (aset sym 2 (%narrow-copy name-string))
    (aset sym 3 nil)         ; property list (see %SYM-PLIST)
    (aset sym 4 nil)         ; qualified-name memo (cl-eval %SYM-QN-REMEMBER)
    sym))

;;; --- Global package registry ---

(defvar *all-packages* nil)
(defvar *package* nil)

;;; Helper: remove all occurrences of ITEM (by eq) from LIST
(defun %remove-eq-item (item list)
  "Non-closure version of (remove-if (lambda (x) (eq x item)) list)."
  (let ((result nil) (cur list))
    (loop
      (when (null cur) (return (nreverse result)))
      (unless (eq (car cur) item)
        (setq result (cons (car cur) result)))
      (setq cur (cdr cur)))))

;;; Helper: remove from list where (string-equal (symbol-name s) name-str)
(defvar *%remove-sym-name* nil)
(defun %remove-sym-by-name (list)
  "Non-closure: remove symbols from LIST where name = *%remove-sym-name*."
  (let ((result nil) (cur list))
    (loop
      (when (null cur) (return (nreverse result)))
      (unless (string-equal (symbol-name (car cur)) *%remove-sym-name*)
        (setq result (cons (car cur) result)))
      (setq cur (cdr cur)))))

;;; Helper: map a function over a list where fn takes the string name of each element
(defun %mapcar-pkg-string-designator (list)
  "Map %pkg-string-designator over each element of LIST."
  (let ((result nil) (cur list))
    (loop
      (when (null cur) (return (nreverse result)))
      (setq result (cons (%pkg-string-designator (car cur)) result))
      (setq cur (cdr cur)))))

;;; --- String coercion for designators ---

(defun %pkg-string-designator (x)
  "Coerce a string designator to a string.

   Handles:
     - string -> the string itself
     - character -> 1-char string
     - CL-symbol (3-slot #x50 with name slot) -> name string
     - native MVM symbol (1-slot #x50, hash-only) -> symbol-name lookup
       through *sym-name-table* / package symtabs
     - native MVM keyword (#x53, hash-only) -> same lookup
     - wrapper array (fill-pointer / displaced over string) -> materialize
     - anything else -> empty string \"\"

   The native-sym and keyword paths matter for the ANSI defpackage and
   make-package suites: `'(\"H\" #:|H| #\\H)` in a test body becomes,
   after Modus compile-quote interns the symbol, a list whose middle
   element is a 1-slot native MVM sym (uninterned #:|H| collapses to
   the interned 'H since hash-keyed intern can't distinguish them).
   Similarly, options like `(:shadow ,s)` where `s` evaluates to a
   keyword (`:|f|`) hand us a #x53 native object.  Without dispatching
   on those subtags here, the designator collapses to \"\" and every
   downstream intern / shadow / find-symbol lookup uses the empty
   string as a name — which silently constructs broken symbols and
   makes (equal (symbol-name sym) \"f\") fail.

   Uses obj-subtag guards mirroring SYMBOL-NAME's predicate."
  (cond
    ((stringp x) x)
    ((characterp x)
     (let ((s (%make-string-array 1)))
       (aset s 0 (char-code x))
       s))
    ((%cl-sym-p x) (%cl-sym-name x))
    ;; T and NIL are symbols, and as string designators they name themselves.  They
    ;; fell to "" below, which was harmless only while the CL package held separate
    ;; symbols under those names; with the real T and NIL there, (FIND-ALL-SYMBOLS T)
    ;; asked for "" (find-all-symbols.1).
    ((null x) "NIL")
    ((eq x t) "T")
    ;; Native MVM sym (#x50) or keyword (#x53), 1-slot hash-only.
    ;; Defer to SYMBOL-NAME which knows how to reverse-lookup the hash
    ;; through *sym-name-table* and the package symtabs.
    ((and (not (null x)) (not (eq x t)) (not (consp x))
          (not (integerp x)) (not (characterp x))
          (let ((st (obj-subtag x)))
            (or (= st 80) (= st 83))))
     (symbol-name x))
    (t (if (stringp x) x ""))))

(defun %pkg-string= (a b)
  "Compare two string designators for equality."
  (let ((sa (%pkg-string-designator a))
        (sb (%pkg-string-designator b)))
    (string-equal sa sb)))

;;; --- Package designator resolution ---

(defun %resolve-package (designator)
  "Resolve a package designator to a package object.
   Package -> itself, string/symbol/character -> find-package.
   Native MVM symbol (carries name-hash only, no name string) ->
   match against package name hashes."
  (cond
    ((%pkg-p designator) designator)
    ((%native-mvm-sym-p designator)
     (%pkg-find-by-hash (%native-mvm-sym-hash designator)))
    (t (find-package designator))))

(defun %pkg-find-by-hash (h)
  "Look up a package by hashing each candidate's primary name OR any
   nickname.  Used when a designator is a native MVM symbol that
   carries only a hash.  Without the nickname walk, `'lisp` as a
   designator never resolves to COMMON-LISP even though LISP is a
   nickname — every `(do-external-symbols (s 'lisp) ...)` call in the
   gcl ansi-test suite then iterates zero symbols and cl-symbols.lsp
   (~981 tests) uniformly fails."
  (let ((cur *all-packages*)
        (found nil))
    (loop
      (when found (return found))
      (when (null cur) (return nil))
      (let ((pkg (car cur)))
        (when (and (%pkg-name pkg)
                   (= (compute-name-hash (%pkg-name pkg)) h))
          (setq found pkg))
        ;; Walk nicknames too — LISP/CL nicknames are how older code
        ;; refers to COMMON-LISP.  Uses an explicit `found` flag rather
        ;; than `return-from` so we don't rely on the implicit block.
        (unless found
          (let ((nicks (%pkg-nicknames pkg)))
            (loop
              (when found (return))
              (when (null nicks) (return))
              (let ((nn (car nicks)))
                (when (and (stringp nn)
                           (= (compute-name-hash nn) h))
                  (setq found pkg)))
              (setq nicks (cdr nicks))))))
      (setq cur (cdr cur)))))

;;; --- A package's symbol tables -------------------------------------------
;;;
;;; A package's internal and external symbols (data slots 2 and 3) are each an
;;; EQUAL HASH TABLE, name -> symbol: a compact dict once it is large, an alist
;;; of (name . symbol) pairs while small -- the same packed table every other
;;; large table is.  They were alists of (name . symbol) cells with a derived
;;; hash index beside them (slots 7 and 8: a hash table of name-hash -> list of
;;; cells), four conses and an index entry a symbol.  An ENTRY is still a
;;; (name . symbol) cons -- %SYMTAB-FIND returns a fresh one -- so callers that
;;; take its CDR are unchanged; one that means to change the table says so
;;; (%SYMTAB-RESEAT).  A table may also be NIL (empty) or, made elsewhere, a
;;; plain alist, which every function here still reads.

(defun %symtab-find (table name-string)
  "TABLE's entry (NAME . SYMBOL) for NAME-STRING, or NIL.  ANSI: symbol-name
   lookup is CASE-SENSITIVE -- 'a' and 'A' are distinct symbol names."
  ;; HASH-TABLE-P FIRST: a hash table is a cons in this runtime too.
  (cond
    ((null table) nil)
    ((hash-table-p table)
     (multiple-value-bind (sym present) (%gethash-string name-string table)
       (if present (cons name-string sym) nil)))
    (t
     (let ((cur table))
       (loop
         (when (null cur) (return nil))
         (let ((entry (car cur)))
           (when (string= (car entry) name-string)
             (return entry)))
         (setq cur (cdr cur)))))))

(defun %symtab-find-in (pkg slot name-string)
  "(%SYMTAB-FIND (the table in PKG's data SLOT) NAME-STRING).  A table is read
   without the lock: GETHASH is safe beside a writer."
  (%symtab-find (aref (%pkg-data pkg) slot) name-string))

(defun %symtab-add (table name-string symbol)
  "Enter SYMBOL in TABLE under NAME-STRING; returns the table (made from NIL
   or an alist when needed).  The key is the symbol's own name when they match
   -- one string per symbol however many packages it is present in -- and
   narrow when it fits."
  ;; Only a symbol that CARRIES its name: a hash-only one's SYMBOL-NAME walks
  ;; every package's table to find it, and a keyword being interned for the
  ;; first time is in none yet -- so the reader paid that walk, for "", on
  ;; every new keyword it met.  Such a symbol's key is NAME-STRING regardless.
  (let* ((sn (and (%cl-sym-p symbol) (%cl-sym-name symbol)))
         (key (%narrow-copy (if (and (stringp sn) (string= sn name-string)) sn name-string)))
         (tab (if (hash-table-p table) table (%symtab-from-alist table))))
    (puthash key tab symbol)
    (%sym-cache-forget key)
    tab))

(defun %symtab-from-alist (alist)
  "A symbol table holding ALIST's entries (the first of a name wins, as in a
   search of the alist)."
  ;; The 0-arg table: its NIL test compares strings by content (EQUAL), and it
  ;; quotes no symbol -- this runs while packages are being made at boot, and
  ;; quoting EQUAL there would intern, i.e. re-enter here.
  (let ((tab (make-hash-table)) (rev nil))
    (dolist (e alist) (setq rev (cons e rev)))
    (dolist (e rev) (puthash (car e) tab (cdr e)))
    tab))

(defun %symtab-remove (table name-string)
  "Remove NAME-STRING from TABLE; returns the table."
  (cond
    ((null table) nil)
    ((hash-table-p table) (remhash name-string table) (%sym-cache-forget name-string) table)
    (t
     (let ((result nil) (cur table))
       (loop
         (when (null cur) (return (nreverse result)))
         ;; STRING=, not STRING-EQUAL: symbol names are case-sensitive, and
         ;; uninterning |a| must not also remove A.
         (if (string= (car (car cur)) name-string)
             (setq cur (cdr cur))
             (progn
               (setq result (cons (car cur) result))
               (setq cur (cdr cur)))))))))

;;; COLD SYMBOLS (vessel kernel/nokia/nokia-cold.lisp): a board whose freeze takes the symbols
;;; only the tables hold out of its core brings them back through these two seams -- before a
;;; walk of a table, and for FIND-SYMBOL of one only the intern table had.  Nothing elsewhere.
(declaim (overridable %symtab-cold-fill %cold-symbol-baked))
(defun %symtab-cold-fill (table) table nil)
(defun %cold-symbol-baked (pkg name) pkg name nil)

(defun %symtab-entries (table)
  "TABLE's entries, a fresh list of (NAME . SYMBOL) conses, newest first --
   what iterating a package's symbols walks."
  (when (hash-table-p table) (%symtab-cold-fill table))
  ;; The table's packed entries are read directly, newest first, with no
  ;; closure: a MAPHASH lambda here, called from inside DO-SYMBOLS' own
  ;; closure, broke two DO-EXTERNAL-SYMBOLS in one form on the 68k (!LDR-FULL,
  ;; measured; one alone worked) -- not understood yet, and not needed.
  (if (hash-table-p table)
      (let* ((holder (%ht-bucket-holder table))
             (dict (and holder (%ht-h-vec holder)))
             (acc nil))
        (if (consp dict)
            (let* ((e (cdr dict)) (used (%word-aref e 0)) (j 0))
              (loop
                (when (>= j used) (return nil))
                (let ((k (%word-aref e (+ 2 (+ j j)))))
                  (unless (eq k e)          ; a removed entry's key is the vector
                    (setq acc (cons (cons k (%word-aref e (+ 3 (+ j j)))) acc))))
                (setq j (+ j 1)))
              ;; ... and the alist's entries (keys the dict cannot hold)
              (let ((cur (car table)))
                (loop (when (null cur) (return nil))
                  (setq acc (cons (car cur) acc))
                  (setq cur (cdr cur))))
              acc)
            ;; a small table: its alist of (name . symbol) pairs, newest first
            (car table)))
      table))

(defun %symtab-reseat (pkg slot name-string symbol)
  "If PKG's table in SLOT holds NAME-STRING, it now holds SYMBOL there."
  (let ((tab (aref (%pkg-data pkg) slot)))
    (when (%symtab-find tab name-string)
      (if (hash-table-p tab)
          (puthash name-string tab symbol)
          (setf (cdr (%symtab-find tab name-string)) symbol))
      (%sym-cache-forget name-string))))

;;; --- Core package functions ---

(defun packagep (x) (%pkg-p x))

(defun package-name (pkg)
  ;; CLHS: PKG is a package designator.  A string/symbol/character that
  ;; names no existing package, or a non-designator (integer), is an
  ;; error — package-name.5/.6/.6a accept type-error or package-error.
  (let ((p (%resolve-package pkg)))
    (if p
        (let ((e (and (%pkg-overlay-on-p) (%overlay-entry p))))
          (if e (cadr e) (%pkg-name p)))
        (%signal-type-error pkg 'package))))

(defun package-nicknames (pkg)
  ;; CLHS: as package-name — a non-package designator signals type-error
  ;; (package-nicknames.9/.9a: (package-nicknames 10) => type-error).
  (let ((p (%resolve-package pkg)))
    (if p
        (let ((e (and (%pkg-overlay-on-p) (%overlay-entry p))))
          (if e (cddr e) (%pkg-nicknames p)))
        (%signal-type-error pkg 'package))))







(declaim (overridable %deferred-package-hook))
(defun %deferred-package-hook (name-str)
  "A FIND-PACKAGE miss on NAME-STR: install whatever DEFERS that package and
   answer T, or answer NIL.  NIL here; the CLI image overrides it (last defun
   wins -- build-cli-common.lisp's *DEFERRED-SURFACES-SOURCE*), so every other
   image is unchanged."
  (declare (ignore name-str))
  nil)

(declaim (overridable %force-deferred-installs))
(defun %force-deferred-installs ()
  "Install everything still deferred.  NIL here; see %DEFERRED-PACKAGE-HOOK."
  nil)

(declaim (overridable %deferred-pending-p))
(defun %deferred-pending-p ()
  "Is any surface still deferred?  NIL here; see %DEFERRED-PACKAGE-HOOK."
  nil)

(defun list-all-packages ()
  ;; A deferred surface's packages are part of the image's package set; they
  ;; just have not been built yet.  LIST-ALL-PACKAGES must not be the one
  ;; observer that can tell.
  (%force-deferred-installs)
  (if (%pkg-overlay-on-p)
      (remove-if-not (function %overlay-host-visible-p) *all-packages*)
      *all-packages*))

(defun %cl-test-alias-installed-p ()
  "T only when %INIT-ANSI-TEST-SCAFFOLDING (the BAKED ANSI gate runners) has
   spliced CL-TEST -> COMMON-LISP-USER into the package-by-hash table.  In a
   generic image there is no such entry, so the real ansi-test's own
   (make-package :cl-test) creates a real package; with the alias it
   returned CL-USER, every DEFTEST it read was Modus's built-in one, and its
   DO-TESTS found 0 tests.  No special variable and no BOUNDP here: this is
   FIND-PACKAGE, reached before globals are initialised, and BOUNDP can
   itself look packages up."
  (let ((tab (mem-ref #x10000170 :u64)))
    (and tab
         (let ((hit (gethash (compute-name-hash "CL-TEST") tab)))
           (and hit (%pkg-p hit)
                (let ((nm (%pkg-name hit)))
                  (and nm (string= nm "COMMON-LISP-USER"))))))))

(defun find-package (name)
  "Find package by name or nickname.

   CL-TEST hidden alias: the build script reads ANSI test source with
   *package*=CL-USER, so every `'foo' literal is stamped CL-USER at
   compile time.  The original ANSI test source assumes the reader's
   *package* was CL-TEST and asserts
       (eqlt (symbol-package 'foo) (find-package :cl-test)).
   We resolve \"CL-TEST\" specially HERE — without adding it to
   CL-USER's nicknames list — so `(package-nicknames CL-USER)` still
   returns the ANSI-expected `(\"CL-USER\")`.  The cl-symbols.lsp
   suite has an explicit
       (deftest common-lisp-user-package-nicknames
         (package-nicknames (find-package \"COMMON-LISP-USER\"))
         (\"CL-USER\"))
   which would regress if we polluted the nicknames slot."
  (cond
    ((%pkg-p name) name)
    ((%pkg-overlay-on-p) (%overlay-find-package name))
    ((and name (or (symbolp name) (stringp name)) (%pln-free-p))
     (let ((c (let ((v *%find-package-cache*)) (and v (svref v (%find-package-bucket name)))))
           (cell nil) (str (stringp name)))
       (loop (unless (consp c) (return))
         (let ((k (car (car c))))
           (when (if str (and (stringp k) (string= k name)) (eq k name))
             (setq cell (car c)) (return)))
         (setq c (cdr c)))
       (let ((hit (and cell (cdr cell))))
         (cond
           ;; A remembered MISS, (:MISS . the *ALL-PACKAGES* it missed against): a package made
           ;; since conses a new head (renames drop the whole memo), so the same head = still
           ;; none.  The gateway asks on every input for a package a lean build does not have.
           ((and (consp hit) (eq (car hit) :miss))
            (if (eq (cdr hit) *all-packages*) nil (%find-package-fill name cell)))
           (hit hit)
           (t (%find-package-fill name nil))))))
    (t (%find-package-uncached name))))

(defun %find-package-bucket (name)
  "Of the memo's 256, NAME's: of a string by its length and three of its characters."
  (if (stringp name)
      (let ((n (length name)))
        (if (= n 0)
            0
            (logand 255 (+ n (* 7 (char-code (char name 0))) (* 31 (char-code (char name (ash n -1))))
                           (* 3 (char-code (char name (- n 1))))))))
      (let ((h (aref name 0))) (if (fixnump h) (logand h 255) 0))))

(defun %find-package-fill (name cell)
  "The walk's answer for NAME, remembered.  CELL is NAME's stale miss entry, if any: it is
   updated in place, so a DEFPACKAGE's miss-then-make does not use up the memo's entries."
  (let ((p (%find-package-uncached name)))
    (cond
      (cell
       (%rt-enter)                     ; the miss cons belongs in the shared heap
       (rplacd cell (or p (cons :miss *all-packages*)))
       (%rt-leave))
      ;; Not CL-TEST: the gate image's alias for it is spliced in later.
      ((and (or (null *%find-package-cache*) (< (svref *%find-package-cache* 256) 2048))
            (not (string-equal (if (stringp name) name (symbol-name name)) "CL-TEST")))
       (%find-package-cache-add name p)))
    p))

(defun %find-package-cache-add (name p)
  "Remember NAME -> P.  A STRING name too, matched by STRING= -- a subset of the walk's
   STRING-EQUAL, so a hit is the walk's answer: a run-time package (SB-SYS, made by a shim) is
   in no build-time index, and seal asked for it by string on every poll of a relay, walking
   every package.  P NIL remembers a miss.  The string is copied: the caller's may be mutated.
   Under the runtime lock,
   which makes the shared heap the active one: a worker thread's conses must not be what a
   global holds."
  (%rt-enter)
  (let ((v *%find-package-cache*) (i (%find-package-bucket name)))
    (unless v
      (setq v (make-array 257 :initial-element nil))
      (setf (svref v 256) 0))
    (setf (svref v i) (cons (cons (if (stringp name) (copy-seq name) name) (or p (cons :miss *all-packages*)))
                            (svref v i)))
    (setf (svref v 256) (+ (svref v 256) 1))
    (setq *%find-package-cache* v))
  (%rt-leave))

(defun %find-package-uncached (name)
  (cond
    ((%pkg-p name) name)
    (t
     (let ((name-str (%pkg-string-designator name)))
       ;; Package-local nicknames win over global names (SBCL semantics): a
       ;; PLN shadows a same-named global package for code read in that
       ;; package, which is the whole point of the feature.
       (when *pkg-any-local-nicknames*
         (let ((local (%pkg-lookup-local-nickname name-str *package*)))
           (when local (return-from %find-package-uncached local))))
       (when (and name-str
                  (string-equal name-str "CL-TEST")
                  (%cl-test-alias-installed-p))
         (let ((clu (find-package-1 "COMMON-LISP-USER")))
           (when clu (return-from %find-package-uncached clu))))
       (or (find-package-1 name-str)
           ;; A package whose defining surface is installed ON DEMAND (the
           ;; CLI's SB-*, Genera and ASDF layers): the first lookup builds it.
           (and name-str (%deferred-package-hook name-str)
                (find-package-1 name-str)))))))

(defun %pkg-name-or-nickname-p (pkg name-str)
  "T iff NAME-STR is PKG's primary name or one of its nicknames, under
   STRING-EQUAL — i.e. exactly what the %ALL-PACKAGES walk below accepts."
  (let ((nm (%pkg-name pkg)))
    (and nm
         (or (string-equal nm name-str)
             (let ((cur (%pkg-nicknames pkg)) (found nil))
               (loop
                 (when (or (null cur) found) (return found))
                 (when (string-equal (car cur) name-str) (setq found t))
                 (setq cur (cdr cur))))))))

(defun %find-package-indexed (name-str)
  "FIND-PACKAGE-1's fast path: the pkg-by-hash table at #x10000170.

   That table already exists and is already a GC root — %INTERN-SYMBOL-PKG
   uses it to turn a compile-time package-hash into a package object without
   walking *ALL-PACKAGES*.  It is keyed by COMPUTE-NAME-HASH of the primary
   name AND of every nickname, which is precisely the key FIND-PACKAGE-1
   needs, so the walk had no reason to be a walk.

   THE HIT IS VERIFIED, and the verification is not belt-and-braces.  Three
   things can put a package in that table that the walk would not return,
   and the NAME check rejects all three:

     - the CL-TEST alias.  %INIT-PACKAGES deliberately splices
       hash of CL-TEST -> COMMON-LISP-USER so compiled ANSI-test symbol
       literals resolve, WITHOUT adding CL-TEST to the nickname list of
       CL-USER (cl-symbols.lsp asserts that list holds CL-USER alone).
       Public FIND-PACKAGE handles that alias itself, above; FIND-PACKAGE-1
       must not.
     - DELETE-PACKAGE, which sets the package's name and nicknames to NIL
       and drops it from *ALL-PACKAGES* but leaves the hash entries behind.
       %PKG-NAME-OR-NICKNAME-P requires a non-NIL name, the same guard the
       walk applies.
     - RENAME-PACKAGE, which moves the name without touching the table.
       The old key no longer matches; the new one is simply not indexed and
       falls through to the walk.

   Plus the ordinary one: COMPUTE-NAME-HASH is a hash, so a collision must
   not be allowed to answer.  A miss is never a wrong answer — it costs the
   walk that used to happen unconditionally."
  (let ((tab (mem-ref #x10000170 :u64)))
    (when tab
      (let ((pkg (gethash (compute-name-hash name-str) tab)))
        (when (and pkg (%pkg-p pkg) (%pkg-name-or-nickname-p pkg name-str))
          pkg)))))

(defun find-package-1 (name-str)
  "Internal find-package: walks *all-packages* matching primary name
   then nicknames against NAME-STRING via string-equal.  Split out so
   the public FIND-PACKAGE can short-circuit the CL-TEST alias check
   without polluting CL-USER's nickname list.

   Indexed first (see %FIND-PACKAGE-INDEXED); the walk is the fallback for
   anything the index does not carry."
  (when (null name-str) (return-from find-package-1 nil))
  (let ((hit (%find-package-indexed name-str)))
    (when hit (return-from find-package-1 hit)))
  (let ((cur *all-packages*))
    (loop
      (when (null cur) (return nil))
      (let ((pkg (car cur)))
        (when (%pkg-name pkg)
          (when (string-equal (%pkg-name pkg) name-str)
            (return pkg))
          (let ((nicks (%pkg-nicknames pkg))
                (found nil))
            (let ((ncur nicks))
              (loop
                (when (null ncur) (return nil))
                (when (string-equal (car ncur) name-str)
                  (setq found t)
                  (return nil))
                (setq ncur (cdr ncur))))
            (when found (return pkg)))))
      (setq cur (cdr cur)))))

(defvar *runtime-born-pkgs* nil
  "Hash-table (pkg-name-hash -> t) of packages created at RUNTIME (via
   mvm-eval make-package / %defpackage-impl, i.e. while *mvm-eval-runtime-p*).
   Function-table keys fold in the package hash ONLY for these packages
   (see the %cl-sym-p branch of %sym-name-or-hash in cl-eval.lisp, which
   keys by the package-qualified name for runtime-born packages).
   Build-baked packages
   (COMMON-LISP, COMMON-LISP-USER, the ANSI test packages) mix native and
   wrapper symbol flavors — the native #x50 flavor carries no package, so
   it cannot fold — and MUST stay on the bare name-hash key or a
   define-via-native / call-via-wrapper pair would key to two cells and
   miss.  A runtime-loaded LIBRARY (trivial-garbage, alexandria, ...) only
   ever sees wrapper-flavor symbols, so folding its package hash is
   consistent and gives its symbols DISTINCT function cells.  Without this
   a library that shadows a CL name (e.g. TRIVIAL-GARBAGE:MAKE-HASH-TABLE)
   clobbers CL:MAKE-HASH-TABLE's function cell -> #'cl:make-hash-table now
   resolves to the shadow -> make-weak-hash-table -> #'cl:make-hash-table
   -> the shadow -> ... infinite recursion -> stack-overflow SIGSEGV at
   load time.  Defvar-init doesn't run at boot (limitation #7) so this is
   NIL until the first runtime package is created; the table is built
   lazily by %mark-runtime-born-pkg.")

(defvar *runtime-born-answers* nil
  "%RUNTIME-BORN-PKG-P's answers: an alist (NAME-STRING . T-or-NIL) keyed by
   the IDENTITY of the package's name string, emptied whenever a package is
   marked runtime-born.  A renamed package has a new name string, so it
   misses.  The answer cost a COMPUTE-NAME-HASH of the package name, five
   STRING= and a GETHASH on every BOUNDP / SYMBOL-VALUE of a symbol once any
   library had made a package: 200 ns, most of a (RANDOM 1d0) (cl-bench
   MRG32K3A 54x SBCL).  EQ and CAR/CDR only -- see the RE-ENTRANCY note on
   %SYM-GLOBAL-PKG-KEY.")

(defun %fn-key-system-pkg-name-p (name-string)
  "T if NAME-STRING is a system / build-baked package whose symbols must
   keep the BARE function-table key (native #x50 boot syms live here and
   carry no package to fold).  Guards against a runtime DEFPACKAGE with
   (:use #:cl) accidentally marking COMMON-LISP itself as runtime-born."
  (or (string= name-string "COMMON-LISP")
      (string= name-string "COMMON-LISP-USER")
      (string= name-string "KEYWORD")
      (string= name-string "CL")
      (string= name-string "CL-USER")))

(defun %mark-runtime-born-pkg (name-string)
  "Record NAME-STRING as a runtime-born package when compiling under
   *mvm-eval-runtime-p* (runtime mvm-eval load), so its symbols get
   package-folded function-table keys.  A no-op at image-build time
   (*mvm-eval-runtime-p* is NIL there) — that is what keeps the ANSI gate
   byte-identical — and a no-op for system packages."
  (when (and *mvm-eval-runtime-p*
             (not (%fn-key-system-pkg-name-p name-string)))
    (unless *runtime-born-pkgs*
      (setq *runtime-born-pkgs* (make-hash-table)))
    (puthash (compute-name-hash name-string) *runtime-born-pkgs* t)
    (setq *sym-key-cache* nil)
    (setq *sym-cell-cache* nil)
    (setq *runtime-born-answers* nil)))

(defun %any-runtime-born-pkg-p ()
  "T once ANY runtime-born package exists in this image.  A zero-deref
   pre-gate for the per-package key folds: while this is NIL — the whole ANSI
   gate, every baked build, every image that has not yet loaded a library —
   no fold can possibly apply, so the callers must not pay (nor risk) a
   %PKG-NAME deref to find that out.  See the RE-ENTRANCY note on
   %SYM-GLOBAL-PKG-KEY."
  (if *runtime-born-pkgs* t nil))

(defvar *%runtime-born-last* nil
  "(ANSWERS . ENTRY): the entry of *RUNTIME-BORN-ANSWERS* the main thread found last, while
   that list is still ANSWERS.  A load asks about one package's symbols many times over,
   and the list is every package yet asked about.")

(defun %runtime-born-pkg-p (name-string)
  "T if package NAME-STRING was born at runtime (fold its symbols' fn
   keys), NIL for system / build-baked packages (bare keys)."
  (and *runtime-born-pkgs*
       (let ((cur *runtime-born-answers*) (last *%runtime-born-last*))
         (when (and last cur (eq (car last) cur) (eq (car (cdr last)) name-string))
           (return-from %runtime-born-pkg-p (cdr (cdr last))))
         (loop
           (when (null cur)
             (let ((ans (and (not (%fn-key-system-pkg-name-p name-string))
                             (gethash (compute-name-hash name-string) *runtime-born-pkgs*)
                             t)))
               ;; memoised by the MAIN thread only: the memo is a shared global, and a
               ;; worker's cons stored there is the store bare metal's shared-store guard
               ;; refuses (a card's desk thread read a special first, before main had --
               ;; the board reset).  A worker computes the answer every time instead.
               (when (modus-int::%mvm-on-main-thread-p)
                 (setq *runtime-born-answers*
                       (cons (cons name-string ans) *runtime-born-answers*)))
               (return ans)))
           (when (eq (car (car cur)) name-string)
             ;; a fresh cons, published whole: a worker reading it sees one or the other
             (when (modus-int::%mvm-on-main-thread-p)
               (setq *%runtime-born-last* (cons *runtime-born-answers* (car cur))))
             (return (cdr (car cur))))
           (setq cur (cdr cur))))))

(defun %make-package-object (name-string)
  "Allocate and initialize an empty package object."
  (%mark-runtime-born-pkg name-string)
  (let ((data (make-array 10)))
    (aset data 0 name-string) ; name
    (aset data 1 nil)         ; nicknames
    (aset data 2 nil)         ; internal-symbols (alist)
    (aset data 3 nil)         ; external-symbols (alist)
    (aset data 4 nil)         ; use-list
    (aset data 5 nil)         ; used-by-list
    (aset data 6 nil)         ; shadowing-symbols
    (aset data 7 nil)         ; the name's COMPUTE-NAME-HASH, once asked (%PKG-NAME-HASH)
    (aset data 8 nil)         ; external-symbols hash index (slot 3 + 5)
    (aset data 9 nil)         ; package-local nicknames: ((NAME . PKG) ...)
    (cons (%marker :package) data)))

(defun make-package (name &rest args)
  "Create a new package with NAME.
   Per CLHS: signals PROGRAM-ERROR on odd-length plist or unknown
   keyword unless :allow-other-keys is non-nil.

   CL-TEST alias: find-package short-circuits \"CL-TEST\" lookups to
   the CL-USER package, so cl-conditions:1669's
       (make-package \"CL-TEST\" :use (list \"CL\"))
   hits the existing-package branch below and returns CL-USER without
   creating a second package.  This way (symbol-package 'foo) (which
   is the CL-USER package — compile-time stamp from a CL-USER-read
   test source) equals (find-package :cl-test).  Avoids polluting
   CL-USER's nicknames list — cl-symbols.lsp asserts an exact
   (\"CL-USER\") nickname list."
  (let ((name-str (%pkg-string-designator name))
        (nicknames nil)
        (use-list nil)
        (allow-other-keys nil)
        (aok-set nil)
        (a args))
    ;; Probe :allow-other-keys (leftmost wins per CLHS §3.4.1.4.1.1.2).
    (let ((p args))
      (loop (when (null p) (return))
        (when (and (not aok-set) (eq (car p) :allow-other-keys))
          (setq allow-other-keys (and (consp (cdr p)) (cadr p)))
          (setq aok-set t))
        (setq p (cdr p))))
    ;; Parse keyword args
    (loop
      (when (null a) (return nil))
      (when (null (cdr a)) (%signal-program-error))
      (cond
        ((eq (car a) :nicknames)         (setq nicknames (cadr a)))
        ((eq (car a) :use)               (setq use-list (cadr a)))
        ((eq (car a) :allow-other-keys)  nil)
        (t (unless allow-other-keys (%signal-program-error))))
      (setq a (cddr a)))
    ;; A name or nickname already in use is a correctable PACKAGE-ERROR
    ;; (CLHS MAKE-PACKAGE; upstream MAKE-PACKAGE.ERROR.1-4): CONTINUE answers
    ;; the existing package -- what this always returned silently, and still
    ;; does for the CL-TEST alias above.
    (let ((existing (or (find-package name-str)
                        (let ((hit nil))
                          (dolist (n (%mapcar-pkg-string-designator nicknames) hit)
                            (unless hit (setq hit (find-package n))))))))
      (when existing
        (if (string= name-str "CL-TEST")
            (return-from make-package existing)
            (restart-case
                (error 'package-error :package name-str)
              (continue ()
                :report "Use the existing package."
                (return-from make-package existing))))))
    ;; Create package
    (let* ((overlay (%pkg-overlay-on-p))
           (nick-strs (%mapcar-pkg-string-designator nicknames))
           (pkg (%make-package-object (if overlay (%overlay-internal-name name-str) name-str))))
      ;; Set nicknames (coerce to strings)
      (%pkg-set-nicknames pkg
        (if overlay (mapcar (function %overlay-internal-name) nick-strs) nick-strs))
      (when overlay (%overlay-register pkg name-str nick-strs))
      ;; Register
      (setq *all-packages* (cons pkg *all-packages*))
      ;; Setup use-list
      (when use-list
        (dolist (u use-list)
          (%use-package-impl u pkg)))
      pkg)))

(defun delete-package (pkg)
  "Delete package PKG."
  (let ((p (%resolve-package pkg)))
    ;; A designator naming no package: a correctable PACKAGE-ERROR whose
    ;; CONTINUE returns NIL (DELETE-PACKAGE.6).  A deleted package object
    ;; just returns NIL.
    (when (and (null p) (not (packagep pkg)))
      (restart-case (error 'package-error :package pkg)
        (continue () :report "Return NIL." (return-from delete-package nil))))
    (when (and p (%pkg-name p))
      ;; Packages that use it: a correctable PACKAGE-ERROR, then they stop
      ;; using it (DELETE-PACKAGE.5).
      (when (%pkg-used-by p)
        (restart-case (error 'package-error :package p)
          (continue () :report "Delete it anyway." nil))
        (dolist (user (%pkg-used-by p))
          (%pkg-set-use-list user (%remove-eq-item p (%pkg-use-list user))))
        (%pkg-set-used-by p nil))
      ;; Remove from used-by lists
      (dolist (used (%pkg-use-list p))
        (%pkg-set-used-by used
          (%remove-eq-item p (%pkg-used-by used))))
      ;; Unuse all packages
      (%pkg-set-use-list p nil)
      ;; Unintern all symbols in this package (set home package to nil)
      (dolist (entry (%symtab-entries (%pkg-internal p)))
        (let ((sym (cdr entry)))
          (when (and (%cl-sym-p sym) (eq (%cl-sym-package sym) p))
            (%intern-key-forget sym p)
            (%cl-sym-set-package sym nil))))
      (dolist (entry (%symtab-entries (%pkg-external p)))
        (let ((sym (cdr entry)))
          (when (and (%cl-sym-p sym) (eq (%cl-sym-package sym) p))
            (%intern-key-forget sym p)
            (%cl-sym-set-package sym nil))))
      ;; Clear the package
      (%pkg-set-name p nil)
      (%pkg-set-nicknames p nil)
      (%pkg-set-internal p nil)
      (%pkg-set-external p nil)
      (%pkg-set-shadowing p nil)
      ;; Remove from global registry
      (setq *all-packages* (%remove-eq-item p *all-packages*))
      ;; and from the builder's package overlay, whose names FIND-PACKAGE asks first
      (when (consp *%pkg-overlay*)
        (let ((e (%overlay-entry p)))
          (when e (setq *%pkg-overlay* (%remove-eq-item e *%pkg-overlay*)))))
      (setq *%find-package-cache* nil)
      t)))

(defun rename-package (pkg new-name &rest new-nicknames-arg)
  "Rename PKG to NEW-NAME with optional new nicknames.  CLHS:
   (package new-name &optional new-nicknames) — a fourth positional
   arg (i.e. more than one rest element) signals program-error
   (rename-package.error.3)."
  (when (and new-nicknames-arg (cdr new-nicknames-arg))
    (%signal-program-error))
  (let ((p (%resolve-package pkg))
        (new-nicks (if new-nicknames-arg (car new-nicknames-arg) nil)))
    (when p
      (let ((e (%overlay-entry p))
            (nm (%pkg-string-designator new-name))
            (nicks (%mapcar-pkg-string-designator new-nicks)))
        (if e
            (progn
              (setf (cdr e) (cons nm nicks))
              (%pkg-set-name p (%overlay-internal-name nm))
              (%pkg-set-nicknames p (mapcar (function %overlay-internal-name) nicks)))
            (progn
              (%pkg-set-name p nm)
              (%pkg-set-nicknames p nicks))))
      (setq *%find-package-cache* nil)
      p)))

;;; --- Symbol operations ---

(defun %native-mvm-sym-name-lookup (h &optional sym)
  "Walk every interned-package symbol table looking for a symbol whose
   slot-0 hash equals H.  Returns the matching name string or NIL.
   Used by SYMBOL-NAME for native-MVM symbols (which carry only a hash,
   no name slot of their own).  The hash folds case, so an entry whose
   symbol IS SYM wins over one that merely hashes alike: once :|abc| had
   an entry, :ABC was answered \"abc\" (KEYWORD-BEHAVIOR)."
  (let ((cur *all-packages*) (loose nil) (exact nil))
    (loop
      (when (or (null cur) exact) (return nil))
      (let ((p (car cur)))
        (when (%pkg-p p)
          (dolist (entries (list (%symtab-entries (%pkg-internal p))
                                 (%symtab-entries (%pkg-external p))))
            (let ((c2 entries))
              (loop
                (when (or (null c2) exact) (return nil))
                (let ((entry (car c2)))
                  (when (and (consp entry) (stringp (car entry))
                             (= (compute-name-hash (car entry)) h))
                    (cond ((and sym (eq (cdr entry) sym)) (setq exact (car entry)))
                          ;; another KEYWORD's entry names that keyword only
                          ((and sym (keywordp (cdr entry))) nil)
                          ((null loose) (setq loose (car entry))))))
                (setq c2 (cdr c2)))))))
      (setq cur (cdr cur)))
    (values (or exact loose) (and exact t))))

;; *SYM-NAME-MEMO* — hash -> ((sym . name) ...) for names the walk above found EXACTLY.  A
;; keyword interned at run time is in no build-time table, so every SYMBOL-NAME of it -- every
;; time FORMAT printed it -- walked every package hashing every name: 2-3 s to save a small
;; plist file on a Pi.  Keyed on the hash, matched by EQ, so the case-folding rule above holds.
(defvar *sym-name-memo* nil)

(defun %sym-name-memo-get (h sym)
  (let ((tab *sym-name-memo*))
    (and tab (cdr (assoc sym (gethash h tab) :test #'eq)))))

(defun %sym-name-memo-put (h sym name)
  (%rt-enter)
  (unless *sym-name-memo* (setq *sym-name-memo* (make-hash-table :test 'eql)))
  (setf (gethash h *sym-name-memo*) (acons sym name (gethash h *sym-name-memo*)))
  (%rt-leave)
  name)

;; *sym-name-table* — hash → name string, populated at boot by
;; %init-sym-name-auto.  Lets symbol-name recover names for native MVM
;; syms (#x50, hash-only) that aren't in any package symbol table.
(defvar *sym-name-table* nil)

(declaim (overridable %static-symbol-tableless-p))
(defun %static-symbol-tableless-p ()
  "With no *SYM-NAME-TABLE*, can a static-symbol slot (compiler.lisp
   %STATIC-SYMBOL-FILL) cache a symbol whose own name slot is empty?  Not by
   default: the table is missing only early in boot, when such a symbol may be
   a placeholder INTERN later replaces.  A bare Mac's core drops the table for
   COLD NAMES and says yes (mvm/mac68k-cold.lisp) -- or every quoted kernel
   symbol re-interned at each evaluation (measured on MAME's SE/30: 35% of a
   floppy MOUNT in %STATIC-SYMBOL-REF and -MISS)."
  nil)

;; The name for hash H that *SYM-NAME-TABLE* would have given, from wherever an
;; image keeps them instead (the bare Mac: on disk, mvm/mac68k-cold.lisp).
(declaim (overridable %cold-sym-name))
(defun %cold-sym-name (h) h nil)

(defun %keyword-key-name (key)
  "The name *SYM-NAME-TABLE* (or the image's cold names) gives KEY, or NIL."
  (or (and (hash-table-p *sym-name-table*) (gethash key *sym-name-table*))
      (%cold-sym-name key)))

(defun %keyword-key-probe (name-str hashed register)
  "The keyword table key for NAME-STR, whose hashed form is HASHED: the name
   hash of HASHED -- unless *SYM-NAME-TABLE* gives that key to ANOTHER name;
   then of HASHED behind one #\Stx, two, ... (no name read from source holds
   one), the first whose name is NAME-STR or none.  REGISTER records NAME-STR
   under a key that had no name.

   WHY: a keyword carries only its key, and the 29-bit name hash has collisions:
   \"HELLO\" and \"FOLDED2\" both hash to 247655597, so in a net build (which
   bakes :FOLDED2) reading :HELLO gave :FOLDED2 itself.  The plain hash stays the
   key of the name the table holds for it -- the build's keyword literals ask
   for their keyword by that hash alone -- and a colliding name moves on."
  (let ((s hashed))
    (loop
      (let* ((key (compute-name-hash s))
             (nm (%keyword-key-name key)))
        (cond ((null nm)
               (when (and register (hash-table-p *sym-name-table*))
                 (setf (gethash key *sym-name-table*) (%narrow-copy name-str)))
               (return key))
              ((string= nm name-str) (return key)))
        (setq s (concatenate 'string (string (code-char 2)) s))))))

(defun %keyword-hashed-name (name-str)
  "NAME-STR as the keyword key hashes it: the name hash folds case (the whole
   compiler relies on that), so a name with a lower-case letter is hashed with
   a #\Soh marking each such letter, which no upper-case name can collide with
   -- (intern \"qwerty\" :keyword) answered :QWERTY itself, and renamed it
   (DEFPACKAGE.6).  NAME-STR itself when it has none."
  ;; Codes throughout: whatever string representation NAME-STR has (a
  ;; wrapped base-string's CHAR may hand back the code), the key must not
  ;; depend on it -- two keys for one name made two :|abc| (KEYWORD-BEHAVIOR).
  (let ((n (length name-str)) (lower nil) (i 0))
    (loop
      (when (>= i n) (return nil))
      (let ((c (%ensure-char-code (char name-str i))))
        (when (/= (%code-upcase c) c) (setq lower t)))   ; the letters the hash folds
      (setq i (+ i 1)))
    (if (not lower)
        name-str
        (let ((out (make-string-output-stream)) (j 0))
          (loop
            (when (>= j n) (return nil))
            (let ((c (%ensure-char-code (char name-str j))))
              (when (/= (%code-upcase c) c) (write-char (code-char 1) out))
              (write-char (code-char c) out))
            (setq j (+ j 1)))
          (get-output-stream-string out)))))

(defun %keyword-key (name-str)
  "The keyword table key for NAME-STR (%KEYWORD-KEY-PROBE), with NAME-STR
   recorded for SYMBOL-NAME under it.  Without the record SYMBOL-NAME of any
   keyword interned at run time walked every package's table -- (STRING :LISPM)
   in cortez's #+ test, on every conditional the corpus reads."
  (%keyword-key-probe name-str (%keyword-hashed-name name-str) t))

(defun %keyword-key-find (name-str)
  "NAME-STR's keyword key as %KEYWORD-KEY gives it, recording nothing."
  (%keyword-key-probe name-str (%keyword-hashed-name name-str) nil))


(defun %check-symbol (x)
  "X, or a TYPE-ERROR when X is not a symbol (the symbol functions' argument
   check, CLHS SYMBOL-NAME &c.)."
  (if (symbolp x) x (error 'type-error :datum x :expected-type 'symbol)))

(defun symbol-name (sym)
  "Return the name of a symbol as a string. For Modus's integer-valued
   gensyms (sym is an integer), produce a unique 'G<N>' name so tests
   like (string= (symbol-name (gensym)) (symbol-name (gensym))) → NIL.
   For native-MVM symbols (subtag #x50, 1 slot — hash only), look the
   hash up in *sym-name-table* (populated at boot from build-time scan
   of every quoted symbol in the source tree), then fall back to
   walking *all-packages*' symbol tables, then \"\"."
  (cond
    ((null sym) "NIL")
    ((eq sym t) "T")
    ((%cl-sym-p sym) (%cl-sym-name sym))
    ;; Native MVM symbol (#x50) or keyword (#x53): both single-slot, hash only.
    ((and (not (consp sym)) (not (characterp sym)) (not (stringp sym))
          (let ((st (obj-subtag sym))) (or (= st 80) (= st 83))))
     (let ((h (aref sym 0)))
       ;; First try the build-time reverse table — covers symbols that
       ;; appear ANYWHERE in the source tree (defuns, quoted refs, etc.).
       (let ((nm (or (and *sym-name-table* (gethash h *sym-name-table*))
                     ;; where the table was dropped, its names on disk
                     (%cold-sym-name h))))
         (cond
           (nm nm)
           (t
            ;; Fall back to walking package symtabs (for runtime-interned
            ;; symbols whose name was registered via package machinery).
            (or (%sym-name-memo-get h sym)
                (multiple-value-bind (pn exact) (%native-mvm-sym-name-lookup h sym)
                  (cond ((null pn) "")
                        (exact (%sym-name-memo-put h sym pn))
                        (t pn)))))))))
    (t (error 'type-error :datum sym :expected-type 'symbol))))

(defun symbol-package (sym)
  "Return the home package of a symbol.  Native MVM keywords (#x53)
   are always in the KEYWORD package; native MVM symbols (#x50) carry
   no package slot — return NIL for them (callers that care can walk
   *all-packages* via %native-mvm-sym-name-lookup)."
  (cond
    ((null sym) (find-package "COMMON-LISP"))
    ((eq sym t) (find-package "COMMON-LISP"))
    ((%cl-sym-p sym) (%cl-sym-package sym))
    ((not (symbolp sym)) (error 'type-error :datum sym :expected-type 'symbol))
    ((= (obj-subtag sym) 83) (%keyword-package))   ; #x53 keyword
    (t nil)))

(defun make-symbol (name)
  "Create an uninterned symbol with NAME."
  (unless (stringp name) (error 'type-error :datum name :expected-type 'string))
  (let ((sym (%make-cl-symbol (%pkg-string-designator name))))
    sym))

(defun copy-symbol (sym &optional copy-props)
  "A fresh uninterned symbol named as SYM; with COPY-PROPS, it also gets a
   copy of SYM's property list and SYM's value and function, if any
   (CLHS COPY-SYMBOL; COPY-SYMBOL.2/.3)."
  (let ((new (%make-cl-symbol (symbol-name sym))))
    (when copy-props
      (setf (symbol-plist new) (copy-list (symbol-plist sym)))
      (when (boundp sym) (setf (symbol-value new) (symbol-value sym)))
      (when (fboundp sym) (setf (symbol-function new) (symbol-function sym))))
    new))

;;; --- gensym (override prelude.lisp's integer-returning stub) ---
;;;
;;; ANSI gensym must return a fresh uninterned symbol — not an integer —
;;; so (funcall (gensym) ...), (symbol-name (gensym)), and the eval/funcall
;;; pattern in defmethod tests work.  The earlier integer-returning stub
;;; was here because %make-cl-symbol predated this file; now it doesn't.
(defun %gensym-name (p n)
  "P followed by N's decimal digits, as (FORMAT NIL \"~A~D\" P N) writes them,
   without FORMAT for a string P and a non-negative fixnum N: the compiler
   makes gensyms in every macro it expands, and FORMAT is 60 KB of cold code
   on a small Mac."
  (if (and (stringp p) (fixnump n) (>= n 0))
      (let ((nd 1) (m n))
        (loop (when (< m 10) (return nil)) (setq m (floor m 10) nd (+ nd 1)))
        (let* ((lp (length p)) (s (make-string (+ lp nd))) (k (+ lp nd -1)))
          (dotimes (i lp) (setf (char s i) (char p i)))
          (setq m n)
          (loop (setf (char s k) (code-char (+ 48 (mod m 10))))
                (setq m (floor m 10) k (- k 1))
                (when (= m 0) (return nil)))
          s))
      (format nil "~A~D" p n)))

(defun gensym (&optional (prefix nil prefix-p))
  ;; CLHS GENSYM: an INTEGER argument is the suffix itself and leaves
  ;; *GENSYM-COUNTER* alone (upstream GENSYM.12/.13).
  (unless (or (not prefix-p) (stringp prefix) (and (integerp prefix) (>= prefix 0)))
    (error 'type-error :datum prefix :expected-type '(or string unsigned-byte)))
  (if (integerp prefix)
      (%make-cl-symbol (%gensym-name "G" prefix))
      (let ((p (cond ((stringp prefix) prefix)
                     ((null prefix) "G")
                     (t "G")))
            (n *gensym-counter*))
        (unless (and (integerp n) (>= n 0))
          (error 'type-error :datum n :expected-type 'unsigned-byte))
        (let ((name (%gensym-name p n)))
          (setq *gensym-counter* (+ n 1))
          (%make-cl-symbol name)))))

;;; --- gentemp ---
(defvar *gentemp-counter* 0)



;;; --- find-symbol / intern ---

(defun %find-symbol-baked (pkg name-str)
  "A symbol baked into the image -- a quoted literal compiled in a build
   package such as MODUS-INT -- lives in the global intern table under its
   (name, package) key and is not in PKG's own symbol tables until something
   INTERNs it.  It is PRESENT in its home package all the same, so answer it
   :INTERNAL here.  Same key, same case-sensitive name check and same home
   check as %CL-INTERN-IN; reads only, so no lock."
  (let* ((g (mem-ref #x10000088 :u64))
         (e (and g (gethash (%symbol-pkg-key (compute-name-hash name-str)
                                             (%pkg-name-hash pkg))
                            g))))
    (cond
      ((and e (symbolp e) (string= (symbol-name e) name-str)
            (eq (symbol-package e) pkg))
       (values e :internal))
      ;; A KERNEL DEFINITION NOTHING QUOTED has no symbol object at all: the image
      ;; keys its functions and globals by name (bare, for MODUS-INT), and a symbol
      ;; is made only when something reads or interns the name.  So
      ;; (find-symbol "W32-CALL*" "MODUS-INT") answered NIL in an image that has
      ;; W32-CALL*, until the reader had seen modus-int::w32-call* -- and code that
      ;; finds an optional kernel function by name (seal's Windows trust store) never
      ;; found it.  MODUS-INT is the internals' home (SB-INT's role), so a name the
      ;; kernel defines is present there: intern it, which is the symbol the reader
      ;; would have made, and answer :INTERNAL.
      ((and (string= (%pkg-name pkg) "MODUS-INT")
            (or (and *kernel-fn-names* (gethash name-str *kernel-fn-names*))
                (and *kernel-global-names* (gethash name-str *kernel-global-names*))))
       (values (intern name-str pkg) :internal))
      (t (let ((c (%cold-symbol-baked pkg name-str)))
           (if c (values c :internal) (values nil nil)))))))

(defun find-symbol (name &rest pkg-arg)
  "Find symbol named NAME in package PKG.
   Returns (values symbol status) or (values nil nil).
   CLHS: one or two args; a third positional arg signals program-error
   (find-symbol.error.2)."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (name-str (%pkg-string-designator name)))
    (if (null pkg)
        (values nil nil)
        ;; Check external symbols
        (let ((ext-entry (%symtab-find-in pkg 3 name-str)))
          (if ext-entry
              (values (cdr ext-entry) :external)
            ;; KEYWORD package: `:foo' literals from compiled code are
            ;; minted via %INTERN-KEYWORD into the keyword table at
            ;; #x10000148 (keyed by name-hash) but are NOT added to the
            ;; KEYWORD package external symtab.  So a keyword that exists
            ;; in the running image is "present" in KEYWORD per CLHS, yet
            ;; the symtab scan above misses it.  Consult the keyword table
            ;; by hash; if present, return it :external (find-symbol.10).
            ;; A name never minted as a keyword (find-symbol.4) is absent
            ;; from the table → falls through to (values nil nil).
            (let ((kw-existing
                    (and (eq pkg (%keyword-package))
                         (let ((kt (mem-ref #x10000148 :u64)))
                           ;; the key INTERN would use: a name whose hash another
                           ;; keyword's name holds is not that keyword
                           (and kt (gethash (%keyword-key-find name-str) kt))))))
            (if kw-existing
                (values kw-existing :external)
              ;; Check internal symbols
              (let ((int-entry (%symtab-find-in pkg 2 name-str)))
                (if int-entry
                    (values (cdr int-entry) :internal)
                    ;; Check inherited (use-list external symbols)
                    (let ((found nil) (found-p nil)
                          (use (%pkg-use-list pkg)))
                      (loop
                        (when (null use) (return nil))
                        (let ((uext (%symtab-find-in (car use) 3 name-str)))
                          (when uext
                            (setq found (cdr uext))
                            (setq found-p t)    ; FOUND may be NIL itself
                            (return nil)))
                        (setq use (cdr use)))
                      (if found-p
                          (values found :inherited)
                          (%find-symbol-baked pkg name-str))))))))))))

(defun %cl-intern-in (pkg name-str)
  "The body of CL:INTERN, run UNDER THE RUNTIME-TABLE LOCK by the wrapper
   below.  Returns (LIST symbol status) — a list, not VALUES, so the wrapper
   can release the lock between computing the answer and returning it.

   WHY THE LOCK, measured rather than argued: this create branch allocates the
   CL symbol, its name string's symtab entry and the package-symtab cons in
   the CALLING thread's active region and links them into region-0 structures
   (the shared intern table at 0x10000088 AND the package object's own
   symtab).  On a worker, that is the campaign's D1 — `region 0 -> worker'
   +44 at K=20, every run, test/hosted-intern-layers.lisp — and the pointers
   dangle at the worker's first collection.  Under the lock, every one of
   those allocations lands in the lock arena (net/hosted-sync.lisp, B-LITE):
   region-0 address space, immortal, co-located with the tables that point at
   it.  An earlier note recorded that bracketing a CL:INTERN call site with
   %RT-ENTER/%RT-LEAVE by hand reproduced the lethal signature at K=1 — that
   was the two-mutators-one-frontier collision the arena has since removed,
   not a property of the bracketing.

   NOTHING IN HERE MAY SIGNAL: a longjmp out of a held lock leaves it held
   and the region hopped.  The three things that CAN signal on this path —
   the arg-count check, package resolution and the string designator — run in
   the WRAPPER, before the lock."
  (progn
        ;; Check if already present
        (let ((ext-entry (%symtab-find-in pkg 3 name-str)))
          (if ext-entry
              (list (cdr ext-entry) :external)
              (let ((int-entry (%symtab-find-in pkg 2 name-str)))
                (if int-entry
                    (list (cdr int-entry) :internal)
                    ;; Check inherited
                    (let ((found nil) (found-p nil)
                          (use (%pkg-use-list pkg)))
                      (loop
                        (when (null use) (return nil))
                        (let ((uext (%symtab-find-in (car use) 3 name-str)))
                          (when uext
                            (setq found (cdr uext))
                            (setq found-p t)    ; FOUND may be NIL itself
                            (return nil)))
                        (setq use (cdr use)))
                      (if found-p
                          (list found :inherited)
                          ;; Create new symbol.
                          ;;
                          ;; THE NAME IS COPIED FIRST, AND THE COPY IS THE
                          ;; POINT, NOT A TIDINESS: NAME-STR was allocated by
                          ;; the CALLER, in the caller's region — a worker's,
                          ;; when a worker interns — and every branch below
                          ;; STORES it into region-0-side structures (the
                          ;; symbol's name slot, the package symtabs' keys).
                          ;; Stored uncopied, each fresh worker intern left ~2
                          ;; region-0 -> worker references (measured: +41 at
                          ;; K=20 with the lock alone), which dangle at the
                          ;; worker's first collection.  We are UNDER THE
                          ;; RUNTIME LOCK here, so this COPY-SEQ allocates in
                          ;; the lock arena beside everything that points at
                          ;; it.  The found/inherited paths above store
                          ;; nothing and stay copy-free — copying on the hot
                          ;; found path would burn immortal arena per lookup.
                          (let ((name-str (copy-seq name-str)))
                          (if (and (%keyword-package)
                                   (eq pkg (%keyword-package)))
                              ;; Keyword package: route through %INTERN-KEYWORD
                              ;; so the resulting object is the same #x53 native
                              ;; keyword that compile-keyword's `:foo' literals
                              ;; resolve to.  Eq across reader and compile-time
                              ;; references.  Add to the KEYWORD package's
                              ;; external symtab so find-symbol / symbol-name /
                              ;; do-external-symbols still see it.
                              (let ((kw (%intern-keyword
                                          (%keyword-key name-str))))
                                (%pkg-set-external pkg
                                  (%symtab-add (%pkg-external pkg) name-str kw))
                                (list kw :external))
                              ;; Regular (non-keyword) package: per-CLHS
                              ;; per-package distinct symbols.  See
                              ;; SYMBOLS_PLAN.md.  We allocate a fresh
                              ;; CL-symbol for this (name, pkg) pair and
                              ;; register it under a composite key in the
                              ;; global intern table at #x10000088 so that
                              ;; (eq (intern "X" pkg) (intern "X" pkg)) holds
                              ;; but (eq (intern "X" pkg1) (intern "X" pkg2))
                              ;; is NIL when pkg1 ≠ pkg2.  Compile-quote's
                              ;; %INTERN-SYMBOL-PKG uses the same composite
                              ;; key (in mvm/prelude.lisp) so 'foo from
                              ;; source resolves to the same object as
                              ;; (intern "FOO" *package*).
                              (let* ((name-hash (compute-name-hash name-str))
                                     (pkg-hash (compute-name-hash (%pkg-name pkg)))
                                     ;; %fixnum-+ / %fixnum-* (raw wrapping :add /
                                     ;; :mul), NOT + / * — both now promote on
                                     ;; overflow to a bignum, and in-image
                                     ;; (logand <bignum> mask) is lossy, yielding an
                                     ;; inconsistent intern key (must match prelude
                                     ;; %INTERN-SYMBOL-PKG exactly).
                                     ;; prelude's %SYMBOL-PKG-KEY: the one
                                     ;; definition of this key, width-safe.
                                     (key (%symbol-pkg-key name-hash pkg-hash))
                                     ;; compute-name-hash UPPERCASES before
                                     ;; hashing, so "A" and "a" share KEY.
                                     ;; Only reuse a globally-keyed symbol when
                                     ;; its actual name matches case-sensitively
                                     ;; — otherwise it's a hash collision and we
                                     ;; must mint a fresh symbol (whose
                                     ;; within-package identity is then carried
                                     ;; by the package symtab, checked first on
                                     ;; the next intern).  Without this, reading
                                     ;; "\\A" / "|A|" returned the pre-interned
                                     ;; "a" symbol (symbol-name "a"), breaking
                                     ;; syntax.escaped.* and case round-trips.
                                     (existing
                                       (let ((g (mem-ref #x10000088 :u64)))
                                         (let ((e (and g (gethash key g))))
                                           (and e (string= (symbol-name e) name-str) e))))
                                     ;; A symbol found under THIS (name, pkg)
                                     ;; key belongs to PKG by construction.  Its
                                     ;; package slot can still be stale: a
                                     ;; compile-time literal ('a in code compiled
                                     ;; in MODUS.MVM) was interned at boot under
                                     ;; (A . MODUS.MVM-hash) while no package of
                                     ;; that name existed yet, so the slot fell
                                     ;; back to CL-USER.  Re-home it to PKG so
                                     ;; SYMBOL-PACKAGE and the package hash a
                                     ;; later compile bakes agree (a self-hosting
                                     ;; image creating MODUS.MVM at runtime read
                                     ;; 475 quoted symbols as CL-USER's).
                                     (sym (or (and existing
                                                   (progn
                                                     (unless (eq (%cl-sym-package existing) pkg)
                                                       (%cl-sym-set-package existing pkg))
                                                     existing))
                                              (let ((s (%make-cl-symbol name-str)))
                                                (%cl-sym-set-package s pkg)
                                                ;; Re-read after alloc — GC may
                                                ;; have moved the table.  Claim
                                                ;; the KEY slot if it is free —
                                                ;; OR if the current occupant's
                                                ;; name is UNRESOLVABLE ("").
                                                ;; A name-less occupant is an
                                                ;; early-boot %INTERN-SYMBOL-PKG
                                                ;; native (a compiled literal
                                                ;; that ran before
                                                ;; *sym-name-table* was
                                                ;; populated, e.g. the '&REST
                                                ;; in %register-defpackage-
                                                ;; macro's lambda list).  If we
                                                ;; DON'T replace it, identity
                                                ;; splits permanently: EXPORT
                                                ;; keys the CL seeding entry by
                                                ;; symbol-name (""), so CL:&REST
                                                ;; stays stuck :INTERNAL, the
                                                ;; reader's inherited lookup
                                                ;; misses, CL-USER mints a
                                                ;; shadowing internal &REST, and
                                                ;; the self-hosted compiler's
                                                ;; (eq p '&rest) never matches a
                                                ;; read symbol — every mvm-eval
                                                ;; &rest param compiled as a
                                                ;; positional (asdf gauntlet
                                                ;; define-package TYPE-ERROR
                                                ;; cluster).  Replacing makes
                                                ;; every later compiled-literal
                                                ;; lookup converge on this
                                                ;; properly-named wrapper.  A
                                                ;; colliding-CASE occupant (|a|
                                                ;; vs A) has a NON-empty name
                                                ;; and keeps the slot as before.
                                                (let ((g (mem-ref #x10000088 :u64)))
                                                  (when g
                                                    (let ((old (gethash key g)))
                                                      (when (or (null old)
                                                                (= (length (symbol-name old)) 0))
                                                        (puthash key g s)))))
                                                s))))
                                ;; A reused EXISTING symbol may have been
                                ;; created earlier (by %INTERN-SYMBOL-PKG at
                                ;; read/compile time, or a 'foo literal) BEFORE
                                ;; package PKG existed — its package slot is then
                                ;; NIL even though its composite key already
                                ;; binds it to PKG.  Adopt PKG as its home now,
                                ;; so (symbol-package (intern "FOO" pkg)) and the
                                ;; find-symbol.12 / import.* third value
                                ;; (package-name (symbol-package sym)) are PKG,
                                ;; not NIL.
                                (when (and (%cl-sym-p sym)
                                           (null (%cl-sym-package sym)))
                                  (%cl-sym-set-package sym pkg))
                                (%pkg-set-internal pkg
                                  (%symtab-add (%pkg-internal pkg) name-str sym))
                                (list sym nil))))))))))))

(defun intern (name &rest pkg-arg)
  "Intern symbol named NAME in package PKG.
   Returns (values symbol status).
   CLHS: one or two args; a third positional arg signals program-error
   (intern.error.2).

   LOCKED, like %INTERN-SYMBOL-PKG and for the same reason — see
   %CL-INTERN-IN above.  Everything that can SIGNAL (the arg-count check,
   package resolution, the string designator) runs HERE, before the lock, so
   no longjmp can escape a held lock.

   A SYMBOL THAT ALREADY EXISTS IS FOUND WITHOUT THE LOCK — external, then
   internal, then inherited, the order %CL-INTERN-IN checks, through
   %SYMTAB-FIND-IN's lock-free probe.  Only a miss takes the lock, and
   %CL-INTERN-IN looks again before it creates anything."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (name-str (%pkg-string-designator name)))
    (if (null pkg)
        (values nil nil)
        (let ((ext (%symtab-find-in pkg 3 name-str)))
          (if ext
              (values (cdr ext) :external)
              (let ((int (%symtab-find-in pkg 2 name-str)))
                (if int
                    (values (cdr int) :internal)
                    (let ((inh (%cl-intern-inherited pkg name-str)))
                      (if inh
                          (values (cdr inh) :inherited)
                          (progn
                            (%rt-enter)
                            (let ((r (%cl-intern-in pkg name-str)))
                              (%rt-leave)
                              (values (car r) (car (cdr r))))))))))))))

(defun %pkg-accessible-sym (pkg name-str)
  "The symbol named NAME-STR accessible in PKG (external, internal, then
   inherited -- INTERN's lookup, creating nothing), or NIL."
  (let ((e (or (%symtab-find-in pkg 3 name-str)
               (%symtab-find-in pkg 2 name-str)
               (%cl-intern-inherited pkg name-str))))
    (if e (cdr e) nil)))

(defun %cl-intern-inherited (pkg name-str)
  "The external entry for NAME-STR in the first package PKG uses that has
   one, or NIL — %CL-INTERN-IN's inherited check, without the lock."
  (let ((use (%pkg-use-list pkg)) (found nil))
    (loop
      (when (or found (null use)) (return found))
      (setq found (%symtab-find-in (car use) 3 name-str))
      (setq use (cdr use)))))

;;; --- export / unexport ---

(defun export (symbols &rest pkg-arg)
  "Export SYMBOLS from PKG.  CLHS: a third positional arg signals
   program-error (export.error.2)."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (sym-list (if (and (consp symbols) (not (%cl-sym-p symbols)))
                      symbols
                      (list symbols))))
    (dolist (sym sym-list)
      (let ((name-str (symbol-name sym)))
        ;; CLHS EXPORT: a symbol not accessible in PKG is a correctable
        ;; PACKAGE-ERROR (CONTINUE imports it, EXPORT.4) ...
        ;; (Only for a real CL symbol: a native MVM symbol literal of the
        ;; image is not EQ to the package's symbol of its name.)
        ;; The primary value alone: SYM itself found means accessible.
        (unless (or (null sym) (not (%cl-sym-p sym))
                    (eq (%pkg-accessible-sym pkg name-str) sym))
          (restart-case (error 'package-error :package pkg)
            (continue ()
              :report "Import the symbol first."
              (import (list sym) pkg))))
        ;; ... and so is a name conflict in a package that uses PKG: a
        ;; different symbol of that name present there and not shadowing it
        ;; (EXPORT.5).
        (dolist (user (if (%cl-sym-p sym) (package-used-by-list pkg) nil))
          (multiple-value-bind (other ostatus) (find-symbol name-str user)
            (when (and ostatus (not (eq other sym))
                       (not (member other (package-shadowing-symbols user))))
              (restart-case (error 'package-error :package user)
                (continue ()
                  :report "Export it anyway."
                  nil)))))
        ;; If in internal, move to external
        (let ((int-entry (%symtab-find (%pkg-internal pkg) name-str)))
          (when int-entry
            (%pkg-set-internal pkg (%symtab-remove (%pkg-internal pkg) name-str))))
        ;; Add to external if not already there
        (unless (%symtab-find (%pkg-external pkg) name-str)
          (%pkg-set-external pkg
            (%symtab-add (%pkg-external pkg) name-str sym)))))
    t))

(defun unexport (symbols &rest pkg-arg)
  "Unexport SYMBOLS from PKG (move to internal).  CLHS: a third
   positional arg signals program-error (unexport.error.2)."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (sym-list (if (and (consp symbols) (not (%cl-sym-p symbols)))
                      symbols
                      (list symbols))))
    (dolist (sym sym-list)
      (let ((name-str (symbol-name sym)))
        ;; a symbol not accessible in PKG is a PACKAGE-ERROR (CLHS UNEXPORT;
        ;; upstream UNEXPORT.5)
        (multiple-value-bind (found status) (find-symbol name-str pkg)
          (unless (and status (eq found sym))
            (error 'package-error :package pkg)))
        ;; If in external, move to internal
        (let ((ext-entry (%symtab-find (%pkg-external pkg) name-str)))
          (when ext-entry
            (%pkg-set-external pkg (%symtab-remove (%pkg-external pkg) name-str))
            (unless (%symtab-find (%pkg-internal pkg) name-str)
              (%pkg-set-internal pkg
                (%symtab-add (%pkg-internal pkg) name-str sym)))))))
    t))

;;; --- import ---

(defun import (symbols &rest pkg-arg)
  "Import SYMBOLS into PKG.  Per CLHS the call takes one or two args:
   the symbol designator and an optional package.  Extra positional
   args signal program-error.  (import.error.2)"
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (sym-list (if (and (consp symbols) (not (%cl-sym-p symbols)))
                      symbols
                      (list symbols))))
    (dolist (sym sym-list)
      (let ((name-str (symbol-name sym)) (skip nil))
        (multiple-value-bind (existing status) (find-symbol name-str pkg)
          ;; CLHS IMPORT: a DIFFERENT symbol of that name already accessible is
          ;; a name conflict -- a correctable PACKAGE-ERROR; CONTINUE leaves
          ;; this symbol out (upstream IMPORT.ERROR.4/5: it was added over the
          ;; other silently).
          (when (and status (not (eq existing sym)))
            (restart-case
                (error 'package-error :package pkg)
              (continue ()
                :report "Do not import the symbol."
                (setq skip t))))
          (unless skip
            ;; present now, unless it already was (an inherited one becomes
            ;; present too)
            (unless (and status (not (eq status :inherited)))
              (%pkg-set-internal pkg
                (%symtab-add (%pkg-internal pkg) name-str sym)))
            ;; an uninterned symbol gets PKG as its home (IMPORT.5)
            (when (and (%cl-sym-p sym) (null (symbol-package sym)))
              (%sym-into-package sym pkg))))))
    t))

;;; --- unintern ---

(defun %intern-key-forget (sym pkg)
  "SYM is PKG's no more: the intern table keyed by name and package gives it up, or the next
   INTERN of its name in PKG got SYM back, its value and all, where CLHS has a new symbol."
  (let ((name (symbol-name sym)) (pn (%pkg-name pkg)))
    (when (and (stringp name) (> (length name) 0) (stringp pn))
      (let ((key (%symbol-pkg-key (compute-name-hash name) (compute-name-hash pn))))
        (%rt-enter)
        (let ((g (mem-ref #x10000088 :u64)))
          (when (and g (eq (gethash key g) sym)) (remhash key g)))
        (%rt-leave)))
    nil))

(defun unintern (sym &rest pkg-arg)
  "Remove SYM from PKG.  CLHS: a third positional arg signals
   program-error (unintern.error.2)."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (name-str (symbol-name sym))
        (removed nil))
    ;; Uninterning a SHADOWING symbol uncovers the used packages' symbols of
    ;; its name: two different ones are a name conflict, a correctable
    ;; PACKAGE-ERROR (CLHS UNINTERN; UNINTERN.8).
    (when (member sym (%pkg-shadowing pkg) :test #'eq)
      (let ((seen nil))
        (dolist (used (%pkg-use-list pkg))
          (let ((e (%symtab-find (%pkg-external used) name-str)))
            (when (and e (not (member (cdr e) seen :test #'eq)))
              (setq seen (cons (cdr e) seen)))))
        (when (cdr seen)
          (restart-case (error 'package-error :package pkg)
            (continue () :report "Unintern it anyway." nil)))))
    (when (%symtab-find (%pkg-internal pkg) name-str)
      (%pkg-set-internal pkg (%symtab-remove (%pkg-internal pkg) name-str))
      (setq removed t))
    (when (%symtab-find (%pkg-external pkg) name-str)
      (%pkg-set-external pkg (%symtab-remove (%pkg-external pkg) name-str))
      (setq removed t))
    ;; Remove from shadowing symbols
    (%pkg-set-shadowing pkg
      (%remove-eq-item sym (%pkg-shadowing pkg)))
    ;; If this was the symbol's home package, set to nil
    (when (and removed (%cl-sym-p sym) (eq (%cl-sym-package sym) pkg))
      (%sym-leaving-package sym)
      (%intern-key-forget sym pkg)
      (%cl-sym-set-package sym nil))
    removed))

;;; --- use-package / unuse-package ---

(defun %use-package-impl (packages-to-use using-pkg)
  "Internal: add PACKAGES-TO-USE to USING-PKG's use-list."
  (let ((to-use (%resolve-package packages-to-use)))
    (when (and to-use (not (eq to-use using-pkg)))
      (unless (member to-use (%pkg-use-list using-pkg) :test #'eq)
        (%pkg-set-use-list using-pkg
          (cons to-use (%pkg-use-list using-pkg)))
        (%pkg-set-used-by to-use
          (cons using-pkg (%pkg-used-by to-use)))))))

(defun use-package (packages &rest pkg-arg)
  "Add PACKAGES to the use-list of PKG.  CLHS: a third positional arg
   signals program-error (use-package.error.2)."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (pkg-list (if (and (consp packages) (not (%pkg-p packages)))
                      packages
                      (list packages))))
    (dolist (p pkg-list)
      (%use-package-impl p pkg))
    t))

(defun unuse-package (packages &rest pkg-arg)
  "Remove PACKAGES from the use-list of PKG.  CLHS: a third positional
   arg signals program-error (unuse-package.error.2)."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (pkg-list (if (and (consp packages) (not (%pkg-p packages)))
                      packages
                      (list packages))))
    (dolist (p-designator pkg-list)
      (let ((p (%resolve-package p-designator)))
        (when p
          (%pkg-set-use-list pkg
            (%remove-eq-item p (%pkg-use-list pkg)))
          (%pkg-set-used-by p
            (%remove-eq-item pkg (%pkg-used-by p))))))
    t))

;;; --- shadow / shadowing-import ---

(defun shadow (names &rest pkg-arg)
  "Create shadowing symbols in PKG.  CLHS: a third positional arg
   signals program-error (shadow.error.2)."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (name-list (if (or (stringp names) (%cl-sym-p names) (characterp names))
                       (list names)
                       (if (consp names) names (list names)))))
    (dolist (name name-list)
      (let ((name-str (%pkg-string-designator name)))
        ;; Find or create symbol
        (let ((ext-entry (%symtab-find (%pkg-external pkg) name-str))
              (int-entry (%symtab-find (%pkg-internal pkg) name-str)))
          (let ((sym (cond (ext-entry (cdr ext-entry))
                           (int-entry (cdr int-entry))
                           (t ;; Create new internal symbol
                            (let ((new-sym (%make-cl-symbol name-str)))
                              (%cl-sym-set-package new-sym pkg)
                              (%pkg-set-internal pkg
                                (%symtab-add (%pkg-internal pkg) name-str new-sym))
                              new-sym)))))
            ;; Add to shadowing symbols if not already there
            (unless (member sym (%pkg-shadowing pkg) :test #'eq)
              (%pkg-set-shadowing pkg
                (cons sym (%pkg-shadowing pkg))))))))
    t))

(defun shadowing-import (symbols &rest pkg-arg)
  "Import SYMBOLS into PKG as shadowing symbols.  CLHS: a third
   positional arg signals program-error (shadowing-import.error.2)."
  (when (and pkg-arg (cdr pkg-arg))
    (%signal-program-error))
  (let ((pkg (%resolve-package (if pkg-arg (car pkg-arg) *package*)))
        (sym-list (if (and (consp symbols) (not (%cl-sym-p symbols)))
                      symbols
                      (list symbols))))
    (dolist (sym sym-list)
      (let ((name-str (symbol-name sym)))
        ;; Remove any existing symbol with this name
        (%pkg-set-internal pkg (%symtab-remove (%pkg-internal pkg) name-str))
        (%pkg-set-external pkg (%symtab-remove (%pkg-external pkg) name-str))
        ;; Remove old shadowing symbols with same name
        (setq *%remove-sym-name* name-str)
        (%pkg-set-shadowing pkg
          (%remove-sym-by-name (%pkg-shadowing pkg)))
        ;; Add the symbol as internal
        (%pkg-set-internal pkg
          (%symtab-add (%pkg-internal pkg) name-str sym))
        ;; Add to shadowing list
        (%pkg-set-shadowing pkg
          (cons sym (%pkg-shadowing pkg)))))
    t))

;;; --- find-all-symbols ---

(defun find-all-symbols (name)
  "Find all symbols with NAME in all packages."
  ;; T and NIL are string designators for "T" and "NIL" (they answered NIL
  ;; through %PKG-STRING-DESIGNATOR; upstream FIND-ALL-SYMBOLS.1)
  (let ((name-str (if (and (symbolp name) (or (null name) (eq name t)))
                      (symbol-name name)
                      (%pkg-string-designator name)))
        (result nil))
    (dolist (pkg *all-packages*)
      (when (%pkg-name pkg)
        (let ((ext (%symtab-find (%pkg-external pkg) name-str)))
          (when ext
            (unless (member (cdr ext) result :test #'eq)
              (setq result (cons (cdr ext) result)))))
        (let ((int (%symtab-find (%pkg-internal pkg) name-str)))
          (when int
            (unless (member (cdr int) result :test #'eq)
              (setq result (cons (cdr int) result)))))))
    result))

;;; --- defpackage ---

(defun %defpkg-missing-symbol (from-pkg)
  "DEFPACKAGE :IMPORT-FROM / :SHADOWING-IMPORT-FROM named a symbol FROM-PKG
   does not have: a correctable PACKAGE-ERROR (CLHS), CONTINUE skipping it.
   (It was skipped silently: upstream DEFPACKAGE.24/25.)"
  (restart-case (error 'package-error :package from-pkg)
    (continue () :report "Skip the missing symbol." nil)))

(defun %defpkg-pool-contains (pool s)
  "True if string S (case-sensitive) is already in POOL (list of strings).
   Used by %defpackage-impl's disjointness checks."
  (let ((cur pool) (found nil))
    (loop
      (when (or found (null cur)) (return found))
      (when (string= (car cur) s) (setq found t))
      (setq cur (cdr cur)))))

(defun %signal-package-error ()
  "Runtime helper: signal a PACKAGE-ERROR condition for handler-case.
   Mirrors %signal-program-error's shape — a 2-elt condition object with
   the type symbol in slot 0.  Used by %defpackage-impl for nickname
   conflicts (CLHS 11.1.1.1) and for disjointness violations whose CLHS
   spec calls for PACKAGE-ERROR rather than PROGRAM-ERROR."
  (let ((c (make-array 3)))
    (aset c 2 '%condition-marker)
    (aset c 0 'package-error)
    (aset c 1 nil)
    (setq *current-condition* c)
    (if (%error-handler-active-p) (%hc-longjmp) nil)))

(defun %defpackage-impl (name options)
  "Create/modify a package with options (options is a list).

   Implements the CLHS 11.1.1.1 options:
     :nicknames, :documentation, :use, :shadow, :shadowing-import-from,
     :import-from, :export, :intern, :size

   Signals PROGRAM-ERROR for:
     - duplicate :size or :documentation
     - names in :shadow / :shadowing-import-from / :import-from / :intern
       not disjoint (one symbol-name appearing in more than one of these)
     - names in :export and :intern not disjoint
   Signals PACKAGE-ERROR for:
     - a nickname that already names (or is a nickname of) a different
       existing package"
  (let ((name-str (%pkg-string-designator name))
        (nicknames nil)
        (use-list nil)
        (use-provided nil)
        (export-names nil)
        (import-from nil)
        (shadow-names nil)
        (shadowing-import-from nil)
        (intern-names nil)
        (size-seen nil)
        (doc-seen nil)
        (doc-string nil)
        (local-nicknames nil))
    ;; --- Parse options ---
    (dolist (opt options)
      (when (consp opt)
        (let ((key (car opt)))
          (cond
            ((eq key :nicknames)
             (setq nicknames (append nicknames (cdr opt))))
            ((eq key :use)
             (setq use-provided t)
             (setq use-list (append use-list (cdr opt))))
            ((eq key :export)
             (setq export-names (append export-names (cdr opt))))
            ((eq key :import-from)
             (setq import-from (cons (cdr opt) import-from)))
            ((eq key :shadow)
             (setq shadow-names (append shadow-names (cdr opt))))
            ((eq key :shadowing-import-from)
             (setq shadowing-import-from (cons (cdr opt) shadowing-import-from)))
            ((eq key :intern)
             (setq intern-names (append intern-names (cdr opt))))
            ((eq key :documentation)
             ;; Duplicate :documentation → program-error (CLHS).
             (when doc-seen (%signal-program-error))
             (setq doc-seen t)
             (when (cdr opt) (setq doc-string (cadr opt))))
            ((eq key :local-nicknames)
             ;; (:local-nicknames (LOCAL-NAME TARGET-PACKAGE) ...) — the
             ;; de-facto-standard extension.  Collected here as raw specs;
             ;; resolved to package objects AFTER the package is built, so a
             ;; nickname may name a package defined later in the same file.
             (setq local-nicknames (append local-nicknames (cdr opt))))
            ((eq key :size)
             ;; Duplicate :size → program-error (CLHS).  Value ignored
             ;; otherwise — Modus packages don't pre-allocate symbol
             ;; tables.
             (when size-seen (%signal-program-error))
             (setq size-seen t))
            (t nil)))))

    ;; --- Disjointness pool 1: :shadow, :shadowing-import-from (sym
    ;; names), :import-from (sym names), :intern.  CLHS 11.1.1.1 says
    ;; these must be disjoint or a program-error is signalled.
    (let ((pool nil))
      (dolist (n shadow-names)
        (let ((s (%pkg-string-designator n)))
          (when (%defpkg-pool-contains pool s) (%signal-program-error))
          (setq pool (cons s pool))))
      (dolist (spec shadowing-import-from)
        (dolist (n (cdr spec))
          (let ((s (%pkg-string-designator n)))
            (when (%defpkg-pool-contains pool s) (%signal-program-error))
            (setq pool (cons s pool)))))
      (dolist (spec import-from)
        (dolist (n (cdr spec))
          (let ((s (%pkg-string-designator n)))
            (when (%defpkg-pool-contains pool s) (%signal-program-error))
            (setq pool (cons s pool)))))
      (dolist (n intern-names)
        (let ((s (%pkg-string-designator n)))
          (when (%defpkg-pool-contains pool s) (%signal-program-error))
          (setq pool (cons s pool)))))

    ;; A name repeated across (or within) :export clauses is a UNION, not a
    ;; program-error: CLHS 11.1.1.1's disjointness rule is about CROSS-option
    ;; overlap (:export vs :intern), not repetition inside one option.  The
    ;; unmodified Quicklisp client's QL-DIST defpackage exports DIST and
    ;; RELEASE in three thematic :export clauses (PREFERENCE in two) and is
    ;; legal CL.  Dedupe both lists by name, keeping first occurrence, BEFORE
    ;; the cross-option check below.
    (let ((seen nil) (out nil))
      (dolist (n export-names)
        (let ((s (%pkg-string-designator n)))
          (unless (%defpkg-pool-contains seen s)
            (setq seen (cons s seen))
            (setq out (cons n out)))))
      (setq export-names (reverse out)))
    (let ((seen nil) (out nil))
      (dolist (n intern-names)
        (let ((s (%pkg-string-designator n)))
          (unless (%defpkg-pool-contains seen s)
            (setq seen (cons s seen))
            (setq out (cons n out)))))
      (setq intern-names (reverse out)))

    ;; --- Disjointness pool 2: :export and :intern must be disjoint.
    (let ((pool nil))
      (dolist (n intern-names)
        (let ((s (%pkg-string-designator n)))
          (setq pool (cons s pool))))
      (dolist (n export-names)
        (let ((s (%pkg-string-designator n)))
          (when (%defpkg-pool-contains pool s) (%signal-program-error))
          (setq pool (cons s pool)))))

    ;; --- Nickname conflict: each nickname must not be the primary
    ;; name or an existing nickname of any OTHER package.  (CLHS:
    ;; defpackage may rename the package itself, but reusing some
    ;; other package's nickname is a package-error.)  We resolve
    ;; conflicts against find-package before an existing package is
    ;; updated in place below, since defpackage may of course redefine
    ;; ITS OWN earlier definition.
    (dolist (nk nicknames)
      (let ((nk-str (%pkg-string-designator nk)))
        (let ((existing (find-package nk-str)))
          (when (and existing
                     (not (%pkg-string= (%pkg-name existing) name-str)))
            (%signal-package-error)))))

    ;; --- An EXISTING package is brought up to date IN PLACE, not rebuilt ---
    ;; CLHS 11.1.1.1: DEFPACKAGE of a name that already refers to a package
    ;; leaves the name-to-package mapping unchanged and modifies that package
    ;; to agree with the options.  This used to DELETE it and make a new one,
    ;; so every symbol interned before was lost: a system whose DEFPACKAGE was
    ;; evaluated again (reloading it) lost its functions' symbols, and a build
    ;; running on modus that evaluated mvm.lisp's (DEFPACKAGE :MODUS-INT ...)
    ;; deleted the running kernel's own package -- FIND-SYMBOL of a name
    ;; interned a moment earlier answered NIL.  Kept, as SBCL keeps them: the
    ;; symbols, the nicknames (new ones are added) and the use list (new ones
    ;; are used); the options below then apply to it as to a new package.
    (let* ((existing (find-package name-str))
           (pkg (if existing
                    (progn
                      (let ((add (remove-if (lambda (nk)
                                              (member (%pkg-string-designator nk)
                                                      (cons (package-name existing)
                                                            (package-nicknames existing))
                                                      :test (function string=)))
                                            nicknames)))
                        (when add
                          (rename-package existing (package-name existing)
                                          (append (package-nicknames existing)
                                                  (mapcar (function %pkg-string-designator) add)))))
                      (when use-provided
                        (dolist (u use-list)
                          (let ((up (find-package u)))
                            (when (and up (not (member up (package-use-list existing))))
                              (use-package up existing)))))
                      existing)
                    (make-package name-str
                                  :nicknames nicknames
                                  :use (if use-provided use-list nil)))))
      ;; Shadow
      (when shadow-names
        (shadow shadow-names pkg))
      ;; Shadowing-import-from: ((pkg-name sym-name ...) ...)
      (dolist (spec shadowing-import-from)
        (let ((from-pkg (%resolve-package (car spec))))
          (when from-pkg
            (dolist (sname (cdr spec))
              (let ((sname-str (%pkg-string-designator sname)))
                (multiple-value-bind (found status) (find-symbol sname-str from-pkg)
                  (if status
                      (shadowing-import found pkg)
                      (%defpkg-missing-symbol from-pkg))))))))
      ;; Import-from: ((pkg-name sym-name ...) ...)
      (dolist (spec import-from)
        (let ((from-pkg (%resolve-package (car spec))))
          (when from-pkg
            (dolist (sname (cdr spec))
              (let ((sname-str (%pkg-string-designator sname)))
                (multiple-value-bind (found status) (find-symbol sname-str from-pkg)
                  (if status
                      (import found pkg)
                      (%defpkg-missing-symbol from-pkg))))))))
      ;; Intern
      (dolist (sname intern-names)
        (intern (%pkg-string-designator sname) pkg))
      ;; Export
      (dolist (sname export-names)
        (let ((sname-str (%pkg-string-designator sname)))
          (let ((sym (intern sname-str pkg)))
            (export sym pkg))))
      ;; Documentation: store via the ANSI-bridge documentation registry
      ;; so (documentation pkg t) returns the string.  Stored only when
      ;; a non-nil value was supplied.
      (when doc-string
        (set-documentation pkg t doc-string))
      ;; Package-local nicknames.  Each spec is (LOCAL-NAME TARGET); a spec
      ;; whose TARGET does not exist yet is skipped rather than fatal — the
      ;; ANSI-ish rule would be an error, but a skipped nickname degrades to
      ;; the pre-existing "unknown package" reader error at the use site,
      ;; which is a far better diagnostic than aborting the defpackage.
      (dolist (spec local-nicknames)
        (when (consp spec)
          (let ((local (%pkg-string-designator (car spec)))
                (target (and (consp (cdr spec))
                             (%resolve-package (cadr spec)))))
            (when (and local target)
              (%pkg-set-local-nicknames
               pkg (cons (cons local target) (%pkg-local-nicknames pkg)))))))
      pkg)))

;;; --- package-local nickname API (SBCL calls these SB-EXT:…) ---

(defun package-local-nicknames (&optional pkg)
  "An alist of (NICKNAME-STRING . PACKAGE) local to PKG (default *package*)."
  (let ((p (if pkg (%resolve-package pkg) *package*)))
    (if p (%pkg-local-nicknames p) nil)))

(defun add-package-local-nickname (local-nickname actual-package &optional pkg)
  "Make LOCAL-NICKNAME resolve to ACTUAL-PACKAGE inside PKG (default *package*).
   Replaces any existing local nickname of the same name.  Returns PKG."
  (let ((p (if pkg (%resolve-package pkg) *package*))
        (target (%resolve-package actual-package))
        (name (%pkg-string-designator local-nickname)))
    (when (and p target name)
      (remove-package-local-nickname name p)
      (%pkg-set-local-nicknames
       p (cons (cons name target) (%pkg-local-nicknames p))))
    p))

(defun remove-package-local-nickname (old-nickname &optional pkg)
  "Drop OLD-NICKNAME from PKG's local nicknames.  T if one was removed."
  (let ((p (if pkg (%resolve-package pkg) *package*))
        (name (%pkg-string-designator old-nickname)))
    (if (and p name)
        (let ((acc nil) (cur (%pkg-local-nicknames p)) (hit nil))
          (loop
            (when (null cur) (return nil))
            (let ((entry (car cur)))
              (if (and (consp entry) (stringp (car entry))
                       (string-equal (car entry) name))
                  (setq hit t)
                  (setq acc (cons entry acc))))
            (setq cur (cdr cur)))
          (when hit (%pkg-set-local-nicknames p (nreverse acc)))
          hit)
        nil)))

(defun package-locally-nicknamed-by-list (pkg)
  "The packages that have a local nickname for PKG."
  (let ((target (%resolve-package pkg))
        (acc nil))
    (when target
      (dolist (p *all-packages*)
        (let ((cur (%pkg-local-nicknames p)) (hit nil))
          (loop
            (when (or hit (null cur)) (return nil))
            (when (and (consp (car cur)) (eq (cdr (car cur)) target))
              (setq hit t))
            (setq cur (cdr cur)))
          (when hit (setq acc (cons p acc))))))
    acc))

;;; --- in-package ---

(defun %in-package-1 (name)
  "Worker for IN-PACKAGE: resolve the package designator NAME (string,
   symbol — interned or uninterned — or package object) and make it the
   current *package*.  This is what the IN-PACKAGE macro expands to, so
   the designator arrives QUOTED (unevaluated) per CLHS 11.1.2.1.2."
  (let ((pkg (find-package name)))
    ;; No such package: a PACKAGE-ERROR (CLHS IN-PACKAGE; IN-PACKAGE.5).
    (unless pkg
      (error 'package-error :package name))
    (setq *package* pkg)
    pkg))

(defun in-package (name)
  "Set *package* to the package named NAME.  Retained as a function for
   programmatic callers that pass an already-evaluated designator; the
   IN-PACKAGE macro (compiler.lisp) routes source `(in-package foo)` to
   %in-package-1 so FOO is not evaluated as a variable."
  (%in-package-1 name))

;;; --- Iteration: do-symbols, do-external-symbols, do-all-symbols ---

(defun %do-symbols-fn (fn pkg)
  "Call FN on each symbol accessible in PKG (internal + external + inherited)."
  (let ((p (%resolve-package pkg))
        (seen nil))
    (when p
      ;; Internal symbols
      (dolist (entry (%symtab-entries (%pkg-internal p)))
        (let ((sym (cdr entry)))
          (unless (member sym seen :test #'eq)
            (setq seen (cons sym seen))
            (funcall fn sym))))
      ;; External symbols
      (dolist (entry (%symtab-entries (%pkg-external p)))
        (let ((sym (cdr entry)))
          (unless (member sym seen :test #'eq)
            (setq seen (cons sym seen))
            (funcall fn sym))))
      ;; Inherited
      (dolist (used (%pkg-use-list p))
        (dolist (entry (%symtab-entries (%pkg-external used)))
          (let ((sym (cdr entry))
                (name-str (car entry)))
            ;; Only if not shadowed
            (unless (or (member sym seen :test #'eq)
                        (%symtab-find (%pkg-internal p) name-str)
                        (%symtab-find (%pkg-external p) name-str))
              (setq seen (cons sym seen))
              (funcall fn sym))))))))

(defun %do-external-symbols-fn (fn pkg)
  "Call FN on each external symbol in PKG."
  (let ((p (%resolve-package pkg)))
    (when p
      (dolist (entry (%symtab-entries (%pkg-external p)))
        (funcall fn (cdr entry))))))

(defun %do-all-symbols-fn (fn)
  "Call FN on each symbol in all packages."
  (let ((seen nil))
    (dolist (pkg *all-packages*)
      (when (%pkg-name pkg)
        (dolist (entry (%symtab-entries (%pkg-internal pkg)))
          (let ((sym (cdr entry)))
            (unless (member sym seen :test #'eq)
              (setq seen (cons sym seen))
              (funcall fn sym))))
        (dolist (entry (%symtab-entries (%pkg-external pkg)))
          (let ((sym (cdr entry)))
            (unless (member sym seen :test #'eq)
              (setq seen (cons sym seen))
              (funcall fn sym))))))))

;;; --- safely-delete-package (test helper) ---

(defun safely-delete-package (package-designator)
  "Delete package if it exists, first removing use relationships."
  (let ((package (find-package package-designator)))
    (when package
      (let ((used-by (package-used-by-list package)))
        (dolist (using-package used-by)
          (unuse-package package using-package)))
      (delete-package package))))

;;; --- Override symbolp/keywordp for CL symbols ---

(defun symbolp (x)
  "True if X is a symbol (MVM native, MVM keyword, or CL symbol).
   Subtag #x50 = native symbol; #x53 = native keyword (compile-keyword
   routes :foo through %INTERN-KEYWORD into a #x53 object).  Both are
   symbols per ANSI."
  (or (null x) (eq x t) (%cl-sym-p x)
      (and (not (integerp x)) (not (consp x)) (not (characterp x))
           (not (stringp x)) (not (null x))
           (let ((st (obj-subtag x)))
             (or (= st 80)     ; #x50 symbol
                 (= st 83))))))  ; #x53 keyword

(defvar *%keyword-package* nil)

(defun %keyword-package ()
  "The KEYWORD package, looked up once: the object never changes once it
   exists, and (FIND-PACKAGE \"KEYWORD\") per call was 400 ns of every
   KEYWORDP and FIND-SYMBOL.  (%PKG-P, not a NIL test: this can run before
   globals are initialised, when the cell need not read as NIL.)"
  (let ((c *%keyword-package*))
    (if (%pkg-p c) c (setq *%keyword-package* (find-package "KEYWORD")))))

(defun keywordp (x)
  "True if X is a keyword symbol.  CL-symbol path: package eq KEYWORD.
   Native path: object with subtag #x53 (allocated by %INTERN-KEYWORD)."
  (cond
    ((%cl-sym-p x)
     ;; The KEYWORD package object never changes once it exists: look it
     ;; up once (FIND-PACKAGE per call was 400 ns of every KEYWORDP).
     (let ((kw-pkg (%keyword-package)))
       (and kw-pkg (eq (%cl-sym-package x) kw-pkg))))
    ((or (null x) (eq x t)) nil)
    ((or (integerp x) (consp x) (characterp x) (stringp x)) nil)
    (t (= (obj-subtag x) 83))))   ; #x53 keyword

;;; ------------------------------------------------------------------
;;; PER-PACKAGE special variables (task #241, registry 6 of 6)
;;;
;;; The global value store at #x10000080 is keyed by a symbol's BARE slot-0
;;; name hash, so DA::*V* and DB::*V* are ONE cell: two libraries that each
;;; define a special of the same name share storage and silently overwrite
;;; each other.  CLHS 11.1 again — and the same defect as the #211 fn table.
;;;
;;; The fix mirrors #211 exactly rather than inventing a new scheme: fold the
;;; package into the key ONLY for RUNTIME-BORN packages (a runtime-loaded
;;; library's own package), leaving every system / build-baked package on the
;;; bare key.  So every build-time-compiled reference, every CL special, and
;;; every symbol without a resolvable package is byte-for-byte unchanged, and
;;; a runtime-born package's specials get their own cells.
;;;
;;; EVERY entry point into the store must agree on the key or the fix is
;;; worse than the bug (a compiled read would find a cell that BOUNDP says is
;;; unbound).  They are: the compiler's emitted key (%GLOBAL-NAME-KEY, both
;;; the host definition and the in-image override), SYMBOL-VALUE, BOUNDP,
;;; %EVAL-SET-GLOBAL, %PROGV-HASH, and the (setf (symbol-value …)) place.
;;; All of them route through %SYM-GLOBAL-PKG-KEY.
;;;
;;; RE-ENTRANCY (the hazard that bit 0c00bd9): SYMBOL-VALUE and BOUNDP sit on
;;; nearly every code path, including inside the compiler and the condition
;;; system, and %PKG-NAME is (AREF (CDR P) 0) followed by STRINGP — runtime
;;; functions that can themselves route back through TYPEP.  A guard that
;;; called %PKG-NAME on a deep stack from %COND-REG-FIND closed exactly such a
;;; loop and killed an ANSI fork with NO marker.  So %SYM-GLOBAL-PKG-KEY tests
;;; *RUNTIME-BORN-PKGS* FIRST, before it touches the symbol at all: with no
;;; runtime-born package in the image — the whole ANSI gate, every baked build
;;; — the answer can only ever be "bare key", and it is answered without a
;;; single package deref.  The folding path only ever runs once a runtime
;;; library has actually created a package.
;;; ------------------------------------------------------------------

(defvar *kernel-global-names* nil
  "The names the image's own source defines with DEFVAR / DEFPARAMETER /
   DEFCONSTANT (EQUAL hash), from the build's SCAN-GLOBAL-NAMES.  A symbol of a
   non-kernel package with one of these names -- CL-USER::*JIT-HOT-ONLY* --
   gets its own global cell, keyed \"PKG::NAME\", so setting or binding it
   cannot change the kernel's variable (builder packages, globals by package).")

(defvar *kernel-global-shadow-p* t
  "T (the default): such a symbol gets its own cell.  NIL: it shares the
   kernel's again, as before globals had packages, and each reference is
   counted in *KERNEL-GLOBAL-SHADOW-HITS* -- the census that found the
   callers to qualify.")

(defvar *kernel-global-shadow-hits* nil
  "Census: \"PKG::NAME\" -> references that share a kernel global's cell
   through a non-kernel symbol (EQUAL hash).")

(defun %snapshot-kernel-global-names (text)
  (let ((h (make-hash-table :test (function equal)))
        (n (length text))
        (i 0))
    (loop
      (when (>= i n) (return))
      (let ((j (or (position #\Space text :start i) n)))
        (when (> j i) (puthash (subseq text i j) h t))
        (setq i (+ j 1))))
    (setq *sym-key-cache* nil)
    (setq *sym-cell-cache* nil)
    (setq *kernel-global-names* h)))

(defun %kernel-global-shadow-p (pn nm)
  "True when the global named NM of a symbol homed in package PN must not
   share the kernel's cell: NM is a kernel global's name and PN is neither a
   kernel package nor KEYWORD.  In the census stage it answers NIL and counts."
  (and *kernel-global-names* pn nm
       (gethash nm *kernel-global-names*)
       (not (%kernel-home-pkg-name-p pn))
       (not (string= pn "KEYWORD"))
       (if *kernel-global-shadow-p*
           t
           (let ((k (concatenate 'string pn "::" nm)))
             (when (null *kernel-global-shadow-hits*)
               (setq *kernel-global-shadow-hits* (make-hash-table :test (function equal))))
             (puthash k *kernel-global-shadow-hits*
                      (+ 1 (or (gethash k *kernel-global-shadow-hits*) 0)))
             nil))))

(defvar *sym-key-cache* nil
  "1024 entries (SYMBOL PACKAGE PACKAGE-NAME . KEY), by the symbol's name hash: what
   %SYM-GLOBAL-PKG-KEY answered.  An entry whose symbol has moved to another package, or whose
   package has another name, does not match.")

(defvar *sym-kept-keys* nil
  "EQ hash table: a symbol UNINTERN left without a package -> the key its value was stored under.
   Code compiled before goes on using that key, and so must SYMBOL-VALUE.")

(defun %uninterned-global-key (sym)
  "The globals key of SYM, a CL symbol with no package: its own (%UNINTERNED-FN-KEY's), so that
   two of one name -- each expansion's (MAKE-SYMBOL \"CELL\") -- are two variables, not one, and
   neither is the interned variable so named.  NIL, the bare name, for one with no name yet."
  (or (and *sym-kept-keys* (gethash sym *sym-kept-keys*))
      (and (stringp (%word-aref sym 2))
           (let ((k (%uninterned-fn-key sym))) (and k (cdr k))))))

(defun %sym-leaving-package (sym)
  "Before UNINTERN takes SYM's package away: keep the key of a variable it names."
  (when (%cl-sym-p sym)
    (let ((k (%sym-global-key sym)))
      (when (and k (%boundp-by-hash k))
        (unless *sym-kept-keys* (setq *sym-kept-keys* (make-hash-table :test 'eq)))
        (puthash sym *sym-kept-keys* k)))))

(defun %sym-into-package (sym pkg)
  "Give SYM, which has no package, the package PKG; its variable's value goes with it."
  (if (and (%cl-sym-p sym) (or *runtime-born-pkgs* *kernel-global-names*) (stringp (%word-aref sym 2)))
      (let* ((k (%sym-global-key sym)) (b (and k (%boundp-by-hash k))) (v (if b (symbol-value sym) nil)))
        (%cl-sym-set-package sym pkg)
        (when (and b (not (eql k (%sym-global-key sym)))) (set sym v)))
      (%cl-sym-set-package sym pkg)))

(defun %sym-global-pkg-key (sym)
  "%SYM-GLOBAL-PKG-KEY-1 through *SYM-KEY-CACHE*.  SYMBOL-VALUE, SET and BOUNDP of a symbol known
   at run time built the string PKG::NAME and hashed it at every call, ~450 ns (SBCL: 4).  Filled
   on the main thread only: a worker's cons lives in its own region."
  (if (and (or *runtime-born-pkgs* *kernel-global-names*) (%cl-sym-p sym))
     (if (null (%word-aref sym 1))
      (%uninterned-global-key sym)
      (let* ((c *sym-key-cache*)
             (p (%cl-sym-package sym))
             (h (%word-aref sym 0))
             (i (if (fixnump h) (logand h 1023) 0))
             (e (if c (svref c i) nil)))
        (if (and e (eq (car e) sym) (eq (car (cdr e)) p)
                 (eq (car (cdr (cdr e))) (%word-aref (%pkg-data p) 0)))   ; %PKG-NAME
            (cdr (cdr (cdr e)))
            (let ((key (%sym-global-pkg-key-1 sym)))
              ;; a name not filled in yet is answered as a kernel literal's: not kept
              (when (and p (%pkg-p p) (stringp (%word-aref sym 2)) (%mvm-on-main-thread-p))
                (unless c
                  (setq c (make-array 1024 :initial-element nil))
                  (setq *sym-key-cache* c))
                (setf (svref c i) (cons sym (cons p (cons (%pkg-name p) key)))))
              key))))
      nil))

(defvar *sym-cell-cache* nil
  "1024 entries (SYMBOL PACKAGE PACKAGE-NAME . PAIR), beside *SYM-KEY-CACHE*: the symbol's pair in
   the globals table.  A pair is never dropped or re-consed (%HT-PINNED-P; MAKUNBOUND keeps it).")

(defun %sym-cell (sym)
  "SYM's (KEY . VALUE) pair, or NIL when it has none yet or this cannot say: not a CL symbol, or a
   keyword, whose name hash is some variable's.  The thread's own bindings are the caller's to ask."
  (if (%cl-sym-p sym)
      (let* ((c *sym-cell-cache*)
             (p (%word-aref sym 1))
             (h (%word-aref sym 0))
             (i (if (fixnump h) (logand h 1023) 0))
             (e (if c (svref c i) nil)))
        (if (and e (eq (car e) sym) (eq (car (cdr e)) p)
                 (or (null p) (eq (car (cdr (cdr e))) (%word-aref (%pkg-data p) 0))))
            (cdr (cdr (cdr e)))
            (if (and (stringp (%word-aref sym 2)) (or (null p) (%pkg-p p))
                     (not (and p (eq p (%keyword-package))))
                     (%mvm-on-main-thread-p))
                (let* ((key (%sym-global-key sym))
                       (cell (if key (%gv-cell key) nil)))
                  (when (consp cell)
                    (unless c
                      (setq c (make-array 1024 :initial-element nil))
                      (setq *sym-cell-cache* c))
                    (setf (svref c i) (cons sym (cons p (cons (if p (%pkg-name p) nil) cell))))
                    cell))
                nil)))
      nil))

(defun %sym-cell-value (cell)
  "What this thread reads through CELL, a pair %SYM-CELL answered: its own binding of the pair's
   key when it has one (threads on), else the pair's value.  Either may be the unbound marker."
  (let ((a (if (eql (mem-ref #x10000DB8 :u32) 0) 0 (%dynb-value-addr (car cell)))))
    (if (eql a 0) (cdr cell) (mem-ref a :u64))))

(defun %sym-global-pkg-key-1 (sym)
  "Package-qualified global-value key for SYM, or NIL meaning 'use the
   historic bare key'.  NIL — with no package deref at all — whenever the
   image has no runtime-born packages.  The runtime-side twin of
   compiler.lisp's %GLOBAL-VAR-PKG-KEY; the two must stay in lockstep."
  (and (or *runtime-born-pkgs* *kernel-global-names*)
       sym
       (%cl-sym-p sym)
       (let ((p (%cl-sym-package sym)))
         (and p
              (%pkg-p p)
              (let ((pn (%pkg-name p)))
                (and pn
                     (stringp pn)
                     ;; a runtime-born package's own special (task #241), or a
                     ;; non-kernel symbol named like a kernel global (globals
                     ;; by package).  The second test reads the RAW name slot:
                     ;; %CL-SYM-NAME's lazy fill calls BOUNDP, which is here
                     ;; again.  A symbol the reader made has its name; one
                     ;; without is a baked kernel literal, never shadowed.
                     (let ((nm (if (%runtime-born-pkg-p pn)
                                   (%cl-sym-name sym)
                                   ;; the package first (%KERNEL-HOME-PKG-P,
                                   ;; an EQ test): a kernel package's symbol
                                   ;; is never shadowed, and the name test
                                   ;; hashes a string
                                   (and (not (%kernel-home-pkg-p p))
                                        (let ((raw (aref sym 2)))
                                          (and (stringp raw)
                                               (%kernel-global-shadow-p pn raw)
                                               raw))))))
                       (and nm (stringp nm) (> (length nm) 0)
                            (compute-name-hash
                             (%narrow-copy (concatenate 'string pn "::" nm)))))))))))

(defun %symbol-value-key (x)
  "The global-value store key (SET-SYMBOL-VALUE) for (SETF (SYMBOL-VALUE X) V)."
  (let ((q (%sym-global-pkg-key (%check-symbol x))))
    (if q q (compute-name-hash (symbol-name x)))))

(defun %sym-global-key (sym)
  "Global-value store KEY for SYM: the package-qualified name hash when SYM's
   home package is runtime-born, else the historic bare slot-0 hash.
   Integers pass through (the compiler already emits a computed key).

   Every non-runtime-born branch answers EXACTLY what it answered before this
   fix — that is the whole safety argument.  In particular the KEYWORD branch
   is not decoration: keywords are subtag #x53, so %CL-SYM-P and
   %NATIVE-MVM-SYM-P (both #x50) reject them, and dropping them to NIL would
   silently change what prelude's SYMBOL-VALUE returned for a keyword
   argument.  Same set of shapes, same order, as build-ansi-common's in-image
   %GLOBAL-NAME-KEY."
  (cond
    ((null sym) nil)
    ((eq sym t) nil)
    ((integerp sym) sym)
    ;; A STRING answers NIL, not (COMPUTE-NAME-HASH s): prelude's
    ;; SYMBOL-VALUE did (AREF s 0), i.e. read a CHARACTER and missed the
    ;; table, so NIL is the observably-identical answer.  Keying strings by
    ;; name-hash would be a real behaviour change, and this fix has already
    ;; been bitten once by a "harmless" alignment of a key (see
    ;; %GLOBAL-VAR-BIND-KEY).
    ((or (consp sym) (characterp sym) (stringp sym)) nil)
    ((%cl-sym-p sym)
     (let ((q (%sym-global-pkg-key sym)))
       (if q q (aref sym 0))))
    ((%native-mvm-sym-p sym) (aref sym 0))
    ((keywordp sym) (aref sym 0))
    (t nil)))

(defun symbol-value (name-or-hash)
  "OVERRIDE of prelude.lisp's SYMBOL-VALUE (last-defun-wins) that keys a
   SYMBOL argument through %SYM-GLOBAL-KEY so a runtime-born package's
   special resolves to its OWN cell (task #241).  Anything but a symbol is a
   TYPE-ERROR: an integer once passed for a precomputed key, but compiled
   global reads go through the GV cache now and nothing in the image or the
   org's libraries passes one (MODUS_LENIENT_LOG census).

   The override lives here rather than in prelude.lisp because prelude ships
   in builds that have NO package system at all (build-mvm,
   build-compiler-test, build-fixpoint); putting a %CL-SYM-P / %PKG-NAME call
   there would leave an unresolved call in those images.  cl-packages.lisp
   loads after prelude in every build that has one.

   Keeps prelude's contract exactly: NIL/T self-evaluate, and the result is
   truncated to ONE value with (VALUES …) — GETHASH's second value leaking
   through a tail position corrupted BOOLE's MV count."
  (when (null name-or-hash) (return-from symbol-value nil))
  (when (eq name-or-hash t) (return-from symbol-value t))
  ;; the pair itself, found before, or this thread's own binding of its key
  (let ((cell (%sym-cell name-or-hash)))
    (when (consp cell)
      (let ((v (%sym-cell-value cell)))
        (unless (eq v (%word->val #x0BADB0B5))
          (return-from symbol-value v)))))
  ;; A keyword is a constant naming itself (it has no table entry).
  (when (keywordp name-or-hash)
    (return-from symbol-value name-or-hash))
  (let ((key (%sym-global-key (%check-symbol name-or-hash))))
    ;; THIS THREAD'S OWN DYNAMIC BINDINGS COME FIRST.  Prelude's SYMBOL-VALUE
    ;; carries the same three lines and the same comment; BOTH need them,
    ;; because this override is the one that actually runs in any image with a
    ;; package system (last-defun-wins) and prelude's is the one that runs in
    ;; the images without one.  Gate = the word %RT-ENTER tests, so an image
    ;; that never declared itself threaded pays one 32-bit load and a branch;
    ;; the main thread of a threaded image has window base 0 and pays two more
    ;; before reaching the identical code.  See PER-THREAD DYNAMIC BINDINGS in
    ;; mvm/prelude.lisp for why a worker's binding may not go in the table.
    ;; KEY CAN BE NIL HERE (%SYM-GLOBAL-KEY answers NIL for a non-symbol), and
    ;; NIL is the immediate #xDEAD0001, which a value slot could legitimately
    ;; hold — so a NIL key must never be handed to the scan or it could match
    ;; some other binding's value word and return that binding's value.
    (unless (or (null key) (eql (mem-ref #x10000DB8 :u32) 0))
      (let ((blk (%dynb-bblk)))
        (unless (eql blk 0)
          (let ((a (%dynb-lookup blk key)))
            (unless (eql a 0)
              (let ((v (mem-ref a :u64)))
                (return-from symbol-value
                  (if (eq v (%word->val #x0BADB0B5))
                      (if (integerp name-or-hash)
                          nil
                          (%unbound-variable-error name-or-hash))
                      (values v)))))))))
    ;; The unbound marker (prelude %UNBOUND-MARKER) reads as an absent pair.
    (let ((tbl (%globals-table)))
      (if (and tbl key)
          (multiple-value-bind (v found) (gethash key tbl)
            ;; A SYMBOL with no value is UNBOUND-VARIABLE (CLHS SYMBOL-VALUE;
            ;; upstream SYMBOL-VALUE.ERROR.5), and a pair holding the unbound
            ;; marker has no value.  The INTEGER path -- every compiled
            ;; global read -- keeps answering NIL.
            (if (and found (not (eq v (%word->val #x0BADB0B5))))
                v
                (if (integerp name-or-hash)
                    nil
                    (%unbound-variable-error name-or-hash))))
          nil))))

(defun %unbound-variable-error (sym)
  "SYMBOL-VALUE of an unbound SYM: UNBOUND-VARIABLE with the restarts SBCL
   gives it -- CONTINUE reads it again, USE-VALUE answers with a value this
   once, STORE-VALUE sets it and answers with it (see
   %E2-SYMBOL-VALUE-CHECKED, the compiled read's twin)."
  (restart-case (error 'unbound-variable :name sym)
    (continue () :report "Read the variable again." (symbol-value sym))
    (use-value (v) :report "Use a value this time." v)
    (store-value (v) :report "Set the variable and use its new value." (set sym v) v)))

(defun boundp (sym)
  "True if SYM has a value in the global symbol-value alist (#x10000080).
   Walks the same alist that symbol-value/set-symbol-value use; finds
   the entry by SYM's hash even if the bound value happens to be NIL
   (a symbol-value lookup that returns NIL conflates 'not bound' with
   'bound to NIL', so boundp can't just chain through it).

   Defensive about argument type: only attempts a hash-based lookup if
   SYM is provably a symbol (CL or native MVM) via the existing
   %cl-sym-p / %native-mvm-sym-p predicates, which do all the safe
   pre-checks (fixnum/cons/null/character) before touching obj-subtag.
   Returns NIL for anything else.  An earlier version's inline subtag
   check crashed forks when called on closures/streams (tagged objects
   whose obj-subtag landed on memory that read as #x50 by accident)."
  (cond
    ((null sym) t)                     ; NIL is bound to itself (CLHS)
    ((eq sym t) t)
    ((let ((cell (%sym-cell sym)))
       (and (consp cell) (not (eq (%sym-cell-value cell) (%word->val #x0BADB0B5)))))
     t)
    ((keywordp sym) t)
    ;; %SYM-GLOBAL-KEY, not (aref sym 0): must agree with the key
    ;; SYMBOL-VALUE and the compiler use, or BOUNDP would report a
    ;; runtime-born package's special unbound while a compiled read of it
    ;; returns a value (task #241).
    ((%cl-sym-p sym)
     (%boundp-by-hash (%sym-global-key sym)))
    ((%native-mvm-sym-p sym)
     (%boundp-by-hash (aref sym 0)))
    (t (error 'type-error :datum sym :expected-type 'symbol))))

(defun %boundp-by-hash (key)
  "Look KEY up in the global symbol-value HASH TABLE (#x10000080).  Returns
   T if KEY is present, NIL otherwise — distinguishes 'present, bound to
   NIL' from 'absent'.  A fresh-cons sentinel (never EQ to any stored value)
   is used as the gethash default so a global bound to NIL still reads as
   bound, and a pair holding the unbound marker reads as unbound.  (The store is a hash table since the O(n²) globals-alist fix;
   see symbol-value in prelude.lisp.)"
  ;; This thread's own binding first (a worker binds in its own storage, not
  ;; in the table); then the table, where a pair holding the unbound marker
  ;; (prelude %UNBOUND-MARKER) is unbound.
  (let ((a (if (eql (mem-ref #x10000DB8 :u32) 0) 0 (%dynb-value-addr key))))
    (if (not (eql a 0))
        (not (eq (mem-ref a :u64) (%unbound-marker)))
        (let ((tbl (%globals-table))
              ;; the compiled read's own probe first (%GV-CELL): GETHASH's
              ;; generality was most of a BOUNDP
              (c (%gv-cell key)))
          (if (consp c)
              (not (eq (cdr c) (%unbound-marker)))
          (if (null tbl)
              nil
              (let* ((miss (cons nil nil))
                     (v (gethash key tbl miss)))
                (not (or (eq v miss) (eq v (%unbound-marker)))))))))))

;; Runtime registry of symbols named by DEFCONSTANT.  CLHS: (constantp 'name)
;; is true when NAME names a constant variable.  Populated by the mvm-eval
;; DEFCONSTANT handler (compiler.lisp) via %mark-constant-var; keyed the same
;; name-or-hash way symbol-function uses so all symbol flavors resolve.  Lazy-
;; init (defvars don't run their initform at boot — see limitation #7).
;; NOTE: only RUNTIME defconstants register here; boot/build-time constants
;; (pi, most-positive-fixnum, …) are a separate, pre-existing constantp gap.
(defvar *constant-var-names* nil)
(defun %constant-var-key (sym)
  (let ((nh (%sym-name-or-hash sym)))
    (and nh (if (> (length (car nh)) 0) (car nh) (cdr nh)))))
(defun %mark-constant-var (sym)
  (unless *constant-var-names*
    (setq *constant-var-names* (make-hash-table :test 'equal)))
  (let ((k (%constant-var-key sym)))
    (when k (puthash k *constant-var-names* t)))
  sym)
(defun %constant-var-p (sym)
  (and *constant-var-names*
       (let ((k (%constant-var-key sym)))
         ;; One value: GETHASH's second leaked through CONSTANTP
         ;; (upstream DEFCONSTANT.2: (constantp 'x) => T, T).
         (and k (if (gethash k *constant-var-names*) t nil)))))



;;; --- Collect package symbols for with-package-iterator ---

(defun %collect-package-symbols (packages symbol-types)
  "Collect all (symbol access package) triples for WITH-PACKAGE-ITERATOR."
  (let ((result nil))
    (let ((pkg-list (if (and (consp packages) (not (%pkg-p packages)))
                        packages
                        (list packages))))
      (dolist (pkg-designator pkg-list)
        (let ((pkg (%resolve-package pkg-designator)))
          (when pkg
            ;; Internal
            (when (member :internal symbol-types)
              (dolist (entry (%symtab-entries (%pkg-internal pkg)))
                (setq result (cons (list (cdr entry) :internal pkg) result))))
            ;; External
            (when (member :external symbol-types)
              (dolist (entry (%symtab-entries (%pkg-external pkg)))
                (setq result (cons (list (cdr entry) :external pkg) result))))
            ;; Inherited
            (when (member :inherited symbol-types)
              (dolist (used (%pkg-use-list pkg))
                (dolist (entry (%symtab-entries (%pkg-external used)))
                  (let ((name-str (car entry)))
                    ;; Only if not shadowed by internal/external
                    (unless (or (%symtab-find (%pkg-internal pkg) name-str)
                                (%symtab-find (%pkg-external pkg) name-str))
                      (setq result
                        ;; the package iterated over, not the one the
                        ;; symbol came from (CLHS; WITH-PACKAGE-ITERATOR.3)
                        (cons (list (cdr entry) :inherited pkg) result)))))))))))
    result))

;;; --- Test helper functions from packages00-aux ---

(defun %defpackage-expansion (name &rest options)
  (list '%defpackage-impl (list 'quote name) (list 'quote options)))

(defun %register-defpackage-macro ()
  "Install DEFPACKAGE as a runtime macro that expands to %DEFPACKAGE-IMPL.

   Without this, `(eval `(defpackage ,n))` (heavily used by the ANSI
   defpackage.lsp / make-package.lsp suites) signals UNDEFINED-FUNCTION:
   Modus's build-time rewriter rewrites *literal* `(defpackage NAME …)`
   forms at SBCL compile time, but the rewriter never sees the form
   constructed at runtime via `(list 'defpackage n)`.  The runtime
   macro fills that gap.

   Its expander is a function of the image: the %INTERP-CLOSURE it was could not
   be called, and MACROEXPAND-1 of a DEFPACKAGE signalled PROGRAM-ERROR.

   Key: we register under the literal string \"DEFPACKAGE\".
   %macro-sym-key normalises CL syms and non-empty-name native MVM syms
   down to a name string before consulting *macro-function-table*, so
   passing the string here matches all symbol shapes the test code may
   present to macroexpand-1.  Passing a native MVM sym would route
   through (symbol-name sym), which at the moment %register-defpackage-macro
   runs (called from %init-packages via set-up-packages, BEFORE
   %init-sym-name-auto populates *sym-name-table*) returns \"\" — and
   %macro-sym-key then falls back to the symbol object itself.  Later
   when test code looks up the macro, *sym-name-table* IS populated,
   so the lookup returns \"DEFPACKAGE\" and misses our by-symbol entry.
   The string registration sidesteps that boot-order edge."
  (set-macro-function "DEFPACKAGE" (%make-argfn-expander (function %defpackage-expansion))))

(defun set-up-packages ()
  "Set up test packages A and B.

   This runs once at boot (called from %init-packages in
   cl-conditions.lisp) and again on demand from test code via
   the explicit ansi-aux helper.  Boot is the only place where we
   can guarantee set-macro-function has run before test code runs,
   so this is also where we install the runtime DEFPACKAGE macro.

   Note: ansi-aux's packages00-aux.lsp ALSO defines set-up-packages
   (without our DEFPACKAGE macro registration); last-defun-wins makes
   that one shadow ours.  Critical setup that must survive is hooked
   into make-package instead (see CL-TEST alias)."
  (safely-delete-package "A")
  (safely-delete-package "B")
  (safely-delete-package "Q")
  (%defpackage-impl "A" (list (list :use) (list :nicknames "Q") (list :export "FOO")))
  (%defpackage-impl "B" (list (list :use "A") (list :export "BAR")))
  (%register-defpackage-macro))

;;; Non-closure counter/collector for do-symbols traversal
(defvar *%sym-count* 0)
(defvar *%sym-list* nil)
(defun %count-sym (s) (setq *%sym-count* (+ *%sym-count* 1)))
(defun %collect-sym (s) (setq *%sym-list* (cons s *%sym-list*)))
(defun %sym-string< (a b) (string< (symbol-name a) (symbol-name b)))
(defun %sym-name-pkg< (x y)
  (or (string< (symbol-name x) (symbol-name y))
      (and (string-equal (symbol-name x) (symbol-name y))
           (let ((px (symbol-package x))
                 (py (symbol-package y)))
             (if (and px py)
                 (string< (package-name px) (package-name py))
                 nil)))))

;; What DO-SYMBOLS and its like walk.
(defun %do-symbols-list (pkg)
  (let ((l nil)) (%do-symbols-fn (lambda (s) (setq l (cons s l))) pkg) l))
(defun %do-external-symbols-list (pkg)
  (let ((l nil)) (%do-external-symbols-fn (lambda (s) (setq l (cons s l))) pkg) l))
(defun %do-all-symbols-list ()
  (let ((l nil)) (%do-all-symbols-fn (lambda (s) (setq l (cons s l)))) l))

(defun num-symbols-in-package (p)
  "Count all accessible symbols in package P."
  (setq *%sym-count* 0)
  (%do-symbols-fn #'%count-sym p)
  *%sym-count*)

(defun num-external-symbols-in-package (p)
  "Count external symbols in package P."
  (setq *%sym-count* 0)
  (%do-external-symbols-fn #'%count-sym p)
  *%sym-count*)

(defun external-symbols-in-package (p)
  "List external symbols in package P, sorted."
  (setq *%sym-list* nil)
  (%do-external-symbols-fn #'%collect-sym p)
  (sort *%sym-list* #'%sym-string<))

(defun sort-symbols (sl)
  "Sort a list of symbols by name, then by package name."
  (sort (copy-list sl) #'%sym-name-pkg<))

(defun %pkg-name< (a b) (string< (package-name a) (package-name b)))

(defun sort-package-list (x)
  "Sort packages by name."
  (sort (copy-list x) #'%pkg-name<))

(defun collect-symbols (pkg)
  "Collect all symbols accessible in PKG, sorted."
  (remove-duplicates
    (sort-symbols
      (progn
        (setq *%sym-list* nil)
        (%do-symbols-fn #'%collect-sym pkg)
        *%sym-list*))))

;;; --- LOOP `being the SYMBOL[S]/EXTERNAL-SYMBOL[S]/PRESENT-SYMBOL[S] of pkg`
;;; helpers.  The compiler emits a call to one of these to materialize the
;;; symbol list before iteration; bare-metal code can't host a closure-based
;;; iterator state.

(defun %loop-package (pkg)
  "LOOP's FOR x BEING EACH SYMBOL / EXTERNAL-SYMBOL / PRESENT-SYMBOL OF PKG:
   the package PKG names, or PACKAGE-ERROR when there is none (CLHS 6.1.2.1.7
   requires a package designator; LOOP.7.18-20)."
  (or (%resolve-package pkg) (error 'package-error :package pkg)))

(defun %loop-collect-symbols (pkg)
  "All symbols accessible in PKG (internal + external + inherited)."
  (setq pkg (%loop-package pkg))
  (setq *%sym-list* nil)
  (%do-symbols-fn #'%collect-sym pkg)
  *%sym-list*)

(defun %loop-collect-external-symbols (pkg)
  "External symbols of PKG."
  (setq pkg (%loop-package pkg))
  (setq *%sym-list* nil)
  (%do-external-symbols-fn #'%collect-sym pkg)
  *%sym-list*)

(defun %loop-collect-present-symbols (pkg)
  "Present (= directly interned: internal + external) symbols of PKG."
  (let ((p (%loop-package pkg))
        (acc nil))
    (when p
      (dolist (entry (%symtab-entries (%pkg-internal p)))
        (setq acc (cons (cdr entry) acc)))
      (dolist (entry (%symtab-entries (%pkg-external p)))
        (setq acc (cons (cdr entry) acc))))
    acc))

(defun collect-external-symbols (pkg)
  "Collect external symbols in PKG, sorted."
  (remove-duplicates
    (sort-symbols
      (progn
        (setq *%sym-list* nil)
        (%do-external-symbols-fn #'%collect-sym pkg)
        *%sym-list*))))

(defvar *fail-count-limit* 20)

;;; documentation lives in cl-eval.lisp with a real registry.
;;; The cl-packages stub here returned NIL always and shadowed the real
;;; impl via last-defun-wins ordering — now just a forwarding comment.

;;; ============================================================
;;; PROGV runtime support
;;; ============================================================
;;;
;;; PROGV needs to dynamically bind a list of vars to a list of vals,
;;; run a body, and restore the previous values on (any) exit. The
;;; compile-time expansion in compiler.lisp wraps the body in
;;; unwind-protect and uses these helpers for save/set/restore.
;;;
;;; Each "var" in the var-list is a symbol designator. We canonicalize
;;; to a name-hash (the same key the global alist at #x10000080 uses),
;;; so the same key is used in save and restore.

(defun %progv-hash (sym)
  "Canonicalize a symbol designator to a name-hash key.

   PROGV is a SIXTH entry point into the same store, and although its own
   save/set/restore triple is internally symmetric, an asymmetry against the
   key a COMPILED read of the same variable uses would make a PROGV binding
   of a runtime-born package's special invisible — the same defect shape the
   LET save/restore had (battery row special.after-rebind).  So the
   package-qualified key wins when there is one; everything else keeps the
   historic bare hash exactly."
  ;; A SYMBOL keys exactly as SYMBOL-VALUE keys it, %SYM-GLOBAL-KEY: its
  ;; stored hash, not a hash of its NAME.  The two differ for a symbol the
  ;; image interned before its name was known (SYMBOL-NAME "") -- the ANSI
  ;; runner's corpus symbols -- and PROGV then bound a different variable
  ;; from the one the code read (misc 29278, 29289, 29329, 29331).
  (cond
    ((integerp sym) sym)
    ((%cl-sym-p sym)
     (let ((k (%sym-global-key sym)))
       (if k k (compute-name-hash (%cl-sym-name sym)))))
    ((stringp sym) (compute-name-hash sym))
    ;; Native MVM symbol: hash already lives in slot 0.
    ((and (not (consp sym)) (not (null sym)) (not (characterp sym))
          (= (obj-subtag sym) 80))
     (aref sym 0))
    (t 0)))

(defun %progv-save (vars)
  "For each VAR in VARS, return (hash . current-value) pairs.
   Order is preserved (we will restore in this order at exit)."
  (let ((result nil) (cur vars))
    (loop
      (when (null cur) (return (nreverse result)))
      (let ((h (%progv-hash (car cur))))
        ;; %GV-SAVE: an unbound variable saves as the unbound marker, so
        ;; the restore makes it unbound again.
        (setq result (cons (cons h (%gv-save h)) result)))
      (setq cur (cdr cur)))))

(defun %progv-set (vars vals)
  "Bind successive VARS to successive VALS.  Extra VALS are ignored; VARS
   left without a value are bound and made UNBOUND (CLHS PROGV)."
  (let ((vc vars) (vlc vals))
    (loop
      (when (null vc) (return nil))
      ;; %DYNBIND, not SET-SYMBOL-VALUE: PROGV establishes a dynamic BINDING,
      ;; so on a worker thread it must land in that thread's own storage
      ;; rather than in region 0's globals table — the same reason
      ;; COMPILE-LET-WITH-SPECIALS emits it.  Identical to the old call on
      ;; every unarmed thread.
      ;; LOG MODE (prelude, THE MAIN THREAD'S BINDING STACK): record the
      ;; shallow binding with the value it replaces, as a compiled LET does.
      (unless (eql (mem-ref #x10000D60 :u8) 0)
        (let ((h (%progv-hash (car vc)))) (%mlog-push h (%gv-save h))))
      ;; the PowerPC Mac's log (net/ppcmac-threads.lisp, BINDINGS)
      (%layout-if :co-log
                  (let ((h (%progv-hash (car vc)))) (modus-int::%co-log-push h (%gv-save h)))
                  nil)
      (if (null vlc)
          (%dynbind (%progv-hash (car vc)) (%unbound-marker))
          (progn (%dynbind (%progv-hash (car vc)) (car vlc))
                 (setq vlc (cdr vlc))))
      (setq vc (cdr vc)))))

(defun %progv-restore (saves)
  "Restore values saved by %progv-save, in REVERSE binding order (see %DYNB-UNWIND)."
  (let ((cur (reverse saves)))
    (loop
      (when (null cur) (return nil))
      (let ((p (car cur)))
        ;; The %DYNBIND above's counterpart.  %DYNUNBIND pops this thread's
        ;; top entry when it is this variable's, so the restores run innermost
        ;; first.
        (unless (eql (mem-ref #x10000D60 :u8) 0) (%mlog-pop (car p)))
        (%dynunbind (car p) (cdr p))
        (%layout-if :co-log (modus-int::%co-log-pop (car p) (cdr p)) nil))
      (setq cur (cdr cur)))))


;;; ============================================================
;;; Property Lists (GET / REMPROP)
;;; ============================================================

;; We implement property lists via a global hash table
;; keyed by EQ identity (symbol hash index)
(defvar *symbol-plists* nil)

(defun %get-plist-ht ()
  ;; An EXPLICIT :TEST table: a bare (MAKE-HASH-TABLE) in image code is the
  ;; legacy alist shape with no bucket index, so every GET scanned every
  ;; symbol that has a plist, calling the test on each (0.34 us a GET;
  ;; cl-bench DDERIV / BOYER live on GET).
  (when (null *symbol-plists*)
    (setq *symbol-plists* (make-hash-table :test 'eq)))
  *symbol-plists*)

;; A direct-mapped cache in front of the plist table (static and native symbols; a heap
;; symbol carries its plist in slot 3, %SYM-PLIST-SLOT-P below): slot (name-hash mod 256)
;; holds one (SYMBOL . PLIST) cons, so a reader sees a whole pair or none.
;; GET through GETHASH was ~39% of cl-bench BOYER on the web image.  The name
;; hash (slot 0) does not move with the symbol, so a symbol's slot is fixed;
;; every writer of the table (SET-GET, REMPROP, SET-SYMBOL-PLIST) clears the
;; cache, and REMPROP's in-place splice is seen through the cached head anyway.
(defvar *plist-cache* nil)

(defun %plist-cache-clear ()
  (let ((c *plist-cache*))
    (when c (dotimes (i 256) (setf (svref c i) 0)))))

(defun %symbol-plist-raw (symbol)
  (let ((h (and (%cl-sym-p symbol) (%word-aref symbol 0))))
    (if (fixnump h)
        (let* ((c (or *plist-cache* (setq *plist-cache* (make-array 256 :initial-element 0))))
               (i (logand h 255))
               (e (svref c i)))
          (if (and (consp e) (eq (car e) symbol))
              (cdr e)
              (let ((p (gethash symbol (%get-plist-ht))))
                (setf (svref c i) (cons symbol p))
                p)))
        (gethash symbol (%get-plist-ht)))))

(declaim (inline %sym-plist-slot-p))
(defun %sym-plist-slot-p (x)
  "True when symbol X carries its property list in slot 3: every symbol the
   heap allocates (%ALLOC-SYM3).  A static symbol (three slots, outside the
   heap) and a native one (one slot) keep theirs in *SYMBOL-PLISTS*."
  (and x (not (fixnump x)) (not (consp x)) (not (characterp x))
       (= (obj-subtag x) #x50) (>= (array-length x) 4)))

(defun %sym-plist (symbol)
  (if (%sym-plist-slot-p symbol)
      (%word-aref symbol 3)
      (%symbol-plist-raw symbol)))

(defun %sym-plist-set (symbol plist)
  (if (%sym-plist-slot-p symbol)
      (aset symbol 3 plist)
      (progn (puthash symbol (%get-plist-ht) plist)
             (%plist-cache-clear)))     ; the table's cache (above)
  plist)

(defun get (symbol indicator &optional default)
  "Get property INDICATOR from SYMBOL's property list."
  (%check-symbol symbol)
  (let ((plist (if (%sym-plist-slot-p symbol)
                   (%word-aref symbol 3)
                   (%symbol-plist-raw symbol))))
    (if (null plist)
        default
        (let ((cur plist))
          (loop
            (when (null cur) (return default))
            (when (eq (car cur) indicator) (return (cadr cur)))
            (setq cur (cddr cur)))))))

(defun %plist-set (plist indicator value)
  "Rebuild plist with indicator=value, or add at front if not present."
  (let ((cur plist)
        (result nil)
        (found nil))
    (loop
      (when (null cur)
        (if found
            (return (nreverse result))
            (return (cons indicator (cons value (nreverse result)))))
        (return nil))
      (let ((k (car cur))
            (v (cadr cur)))
        (if (eq k indicator)
            (progn
              (setq found t)
              (setq result (cons value (cons k result))))
            (setq result (cons v (cons k result))))
        (setq cur (cddr cur))))))

(defun %plist-remove (plist indicator)
  "Return new plist with INDICATOR pair removed."
  (let ((cur plist)
        (result nil)
        (found nil))
    (loop
      (when (null cur) (return (values (nreverse result) found)))
      (let ((k (car cur))
            (v (cadr cur)))
        (if (eq k indicator)
            (setq found t)
            (setq result (cons v (cons k result))))
        (setq cur (cddr cur))))))

(defun set-get (symbol indicator &rest default-and-value)
  "Set property INDICATOR on SYMBOL's property list.
   PUTHASH's lambda list is (KEY HT VALUE) — mvm/prelude.lisp:1226.  Both
   this function and REMPROP used to pass (KEY VALUE HT), so the plist was
   handed to PUTHASH as the *table* and signalled a TYPE-ERROR: EVERY
   `(setf (get sym ind) v)` failed.  cl-annot's set-annotation-options
   goes through `(setf (annotation-real …) …)` → `(setf (get …) …)`, so
   all 16 of its DEFANNOTATION forms died here.
   (setf (get s i DEFAULT) v) reaches here as (SET-GET s i DEFAULT v): the
   value is the LAST argument (upstream GET.6, GET.ORDER.4)."
  (%check-symbol symbol)
  (let ((value (car (last default-and-value))))
    (%sym-plist-set symbol (%plist-set (%sym-plist symbol) indicator value))
    value))

(defun remprop (symbol indicator)
  "Remove the FIRST INDICATOR property from SYMBOL's property list, in place
   (CLHS REMPROP: destructive, first occurrence only; this used to rebuild
   the list without every occurrence -- upstream REMPROP.4).  T if found."
  (%check-symbol symbol)
  (let ((plist (%sym-plist symbol)))
    (cond
      ((null plist) nil)
      ((eq (car plist) indicator)
       (%sym-plist-set symbol (cddr plist))
       t)
      (t
       (let ((prev (cdr plist)) (cur (cddr plist)))
         (loop
           (when (atom cur) (return nil))
           (when (eq (car cur) indicator)
             (rplacd prev (cddr cur))
             (return t))
           (setq prev (cdr cur))
           (setq cur (cddr cur))))))))

(defun symbol-plist (symbol)
  "Return SYMBOL's property list."
  (%sym-plist (%check-symbol symbol)))

;; UPDATE-INSTANCE-FOR-REDEFINED-CLASS and UPDATE-INSTANCE-FOR-
;; DIFFERENT-CLASS are defined as real GFs at the bottom of this file
;; (%init-clos-protocol).  The previous stubs here have been removed
;; so last-defun-wins picks the dispatcher.

;;; ============================================================
;;; WITH-HASH-TABLE-ITERATOR support
;;; ============================================================
;; This is a macro in CL; we provide a function-level stub
;; The macro expansion in tests usually looks like:
;; (with-hash-table-iterator (next ht) body)
;; We provide a do-hash-table helper instead
(defun %ht-to-alist (ht)
  "Convert hash table to alist for iteration."
  ;; a fresh list in MAPHASH's order (insertion order); the iterator pops it
  (%ht-pairs ht))

(defun set-symbol-plist (symbol plist)
  "Set SYMBOL's property list to PLIST."
  ;; PUTHASH is (KEY TABLE VALUE): this passed the PLIST as the table, so
  ;; (setf (symbol-plist s) l) stored nothing and signalled on GET
  ;; (upstream GET.4, REMPROP.2-4, PSETF.30, ROTATEF.30).
  (%sym-plist-set (%check-symbol symbol) plist))

(defun set (symbol value)
  "CLHS SET: set SYMBOL's value cell to VALUE.  Equivalent to
   (setf (symbol-value sym) value).  Per CLHS arity is exactly two —
   zero or one args signal program-error; three+ signal too.  The
   defun's required-count enforces both ends automatically."
  ;; SET is a seventh entry point into the global value store (task #241):
  ;; if it kept a bare key while a compiled read of the same variable uses
  ;; the package-qualified one, (set 'lib::*v* x) would write a cell nobody
  ;; reads.  The pkg-key wins where there is one; every other case keeps the
  ;; historic hash byte-for-byte, so nothing outside a runtime-born package
  ;; changes.
  (let ((hash (cond
                ((%cl-sym-p symbol)
                 (let ((q (%sym-global-pkg-key symbol)))
                   (if q q (compute-name-hash (%cl-sym-name symbol)))))
                ((symbolp symbol) (aref symbol 0))
                (t (%signal-type-error symbol 'symbol) 0))))
    (set-symbol-value hash value))
  value)

;;; ============================================================
;;; GET-PROPERTIES and SET-GETF
;;; ============================================================
(defun get-properties (plist indicators)
  "Search PLIST for first indicator in INDICATORS.
   Returns (values indicator value tail) or (values nil nil nil)."
  (let ((cur plist))
    (loop
      (when (null cur) (return (values nil nil nil)))
      (let ((ind (car cur))
            (val (cadr cur)))
        (when (member ind indicators)
          (return (values ind val cur)))
        (setq cur (cddr cur))))))

(defun set-getf (plist indicator value)
  "Set INDICATOR to VALUE in PLIST, return modified plist."
  (let ((cur plist))
    (loop
      (when (null cur)
        ;; Not found - prepend
        (return (cons indicator (cons value plist))))
      (when (eq (car cur) indicator)
        ;; Found - replace
        (set-car (cdr cur) value)
        (return plist))
      (setq cur (cddr cur)))))

;;; APROPOS — walk the named package's internal+external symbol tables
;;; and collect those whose name contains the search substring.
;;; apropos prints them; apropos-list returns the list.
(defun %symbol-name-of (entry)
  "Internal-symbol-table entries shape varies; pull the name string."
  (cond
    ((stringp entry) entry)
    ((consp entry)
     (cond ((stringp (car entry)) (car entry))
           ((consp (car entry)) (%symbol-name-of (car entry)))
           (t nil)))
    (t nil)))

(defun %string-contains (haystack needle)
  "Case-insensitive substring search."
  (let* ((hlen (length haystack))
         (nlen (length needle)))
    (when (> nlen hlen) (return-from %string-contains nil))
    (let ((i 0) (found nil))
      (loop
        (when (or found (> i (- hlen nlen))) (return found))
        (let ((j 0) (matches t))
          (loop
            (when (or (not matches) (>= j nlen)) (return nil))
            ;; CHAR-EQUAL on the characters AREF returns.  This compared
            ;; them as char CODES, which they stopped being when string
            ;; AREF became conformant, so APROPOS matched nothing but "".
            (unless (char-equal (char haystack (+ i j)) (char needle j))
              (setq matches nil))
            (setq j (+ j 1)))
          (when matches (setq found t))
          (setq i (+ i 1))))
      (if found t nil))))

(defun %apropos-collect (entries needle seen acc)
  "ACC plus every symbol of the symtab ENTRIES ((name . sym) cells) whose
   name contains NEEDLE and that SEEN has not recorded."
  (dolist (entry (%symtab-entries entries) acc)
    (let ((sym (cdr entry)))
      (when (and (symbolp sym) (not (gethash sym seen)))
        (let ((nm (symbol-name sym)))
          (when (and nm (%string-contains nm needle))
            (setf (gethash sym seen) t)
            (setq acc (cons sym acc))))))))

(defun apropos-list (string &optional package)
  "CLHS APROPOS-LIST: the symbols whose names contain STRING (a string
   designator, so a character or symbol too), accessible in PACKAGE -- its
   own and inherited symbols -- or, with no package, in every package.
   Each symbol once.  It used to search CL and CL-USER only, returned the
   symtab CELLS rather than the symbols, and refused a character
   (upstream APROPOS-LIST.1-9)."
  (let* ((needle (cond ((stringp string) string)
                       ((symbolp string) (symbol-name string))
                       ((characterp string) (string string))
                       (t (%signal-type-error string 'string))))
         (seen (make-hash-table :test 'eq))
         (acc nil))
    (if package
        (let ((p (%resolve-package package)))
          (when p
            (setq acc (%apropos-collect (%pkg-internal p) needle seen acc))
            (setq acc (%apropos-collect (%pkg-external p) needle seen acc))
            (dolist (used (%pkg-use-list p))
              (setq acc (%apropos-collect (%pkg-external used) needle seen acc)))))
        (dolist (p (list-all-packages))
          (setq acc (%apropos-collect (%pkg-internal p) needle seen acc))
          (setq acc (%apropos-collect (%pkg-external p) needle seen acc))))
    acc))

(defun apropos (string &optional package)
  "CLHS APROPOS: print each symbol APROPOS-LIST finds to *STANDARD-OUTPUT*
   and return NO values (upstream APROPOS.1-10)."
  (dolist (s (apropos-list string package))
    (let ((out *standard-output*))
      (prin1 s out)
      (when (fboundp s) (write-string " (fbound)" out))
      (when (boundp s) (write-string " (bound)" out))
      (terpri out)))
  (values))

;;; PACKAGE-SHADOWING-SYMBOLS — strict 1-arg arity
(defun package-shadowing-symbols (pkg &rest extra)
  (if extra
      (%program-error "package-shadowing-symbols requires exactly 1 argument")
      (let ((p (%resolve-package pkg)))
        (if p (%pkg-shadowing p) nil))))

;;; PACKAGE-USE-LIST — strict 1-arg arity
(defun package-use-list (pkg &rest extra)
  (if extra
      (%program-error "package-use-list requires exactly 1 argument")
      (let ((p (%resolve-package pkg)))
        (if p (%pkg-use-list p) nil))))

;;; PACKAGE-USED-BY-LIST — strict 1-arg arity
(defun package-used-by-list (pkg &rest extra)
  (if extra
      (%program-error "package-used-by-list requires exactly 1 argument")
      (let ((p (%resolve-package pkg)))
        (if p (%pkg-used-by p) nil))))

;;; COMPUTE-APPLICABLE-METHODS — lives in cl-clos.lisp now with real
;;; GF-array support + #'name reverse lookup via *gf-fn-to-name*.  The
;;; stub here checked `(consp gf)' which never matched our array-shaped
;;; gf-objects, silently returning NIL for every well-formed call.

;;; GENTEMP — strict 0-2 arg arity; also accepts make-symbol result as package
(defun gentemp (&rest args)
  (if (and args (cdr args) (cddr args))
      (%program-error "gentemp requires 0, 1, or 2 arguments")
      (progn
       (when (and args (not (stringp (car args))))
         (error 'type-error :datum (car args) :expected-type 'string))
       (when (and (cdr args) (null (%resolve-package (cadr args))))
         (error 'type-error :datum (cadr args) :expected-type 'package))
      (let ((actual-prefix (if args (%pkg-string-designator (car args)) "T"))
            (actual-pkg (if (cdr args) (%resolve-package (cadr args)) *package*)))
        (loop
          (let* ((name (format nil "~A~D" actual-prefix *gentemp-counter*))
                 (found (find-symbol name actual-pkg)))
            (setq *gentemp-counter* (+ *gentemp-counter* 1))
            (when (null found)
              (let ((sym (%make-cl-symbol name)))
                (%cl-sym-set-package sym actual-pkg)
                (%pkg-set-internal actual-pkg (%symtab-add (%pkg-internal actual-pkg) name sym))
                (return sym)))))))))
