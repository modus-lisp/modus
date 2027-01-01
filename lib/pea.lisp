;;;; pea.lisp -- Portable Executable Archives: one file holding a library as
;;;; source, and as any number of compiled layers, for any image to load.
;;;;
;;;; WHY.  Loading from source is a space/time trade.  An x64 host compiles a
;;;; library from source fast enough that nothing else is worth shipping; an
;;;; arm32 phone cannot compile it in any reasonable time, and arm32 parts are
;;;; too varied (v5/v6/v7, VFP or not, Thumb) for one native build to run on
;;;; all of them.  So a library ships as a PEA: its source, plus the layers that
;;;; pay off where they pay off -- bytecode for a slow and varied family, native
;;;; code for a fixed one -- and each image takes the best layer it can use.
;;;;
;;;; PORTABLE, NOT BUILD-SPECIFIC.  A layer says what it needs in its metadata:
;;;; a format, that format's ABI version, a class or target.  It never names
;;;; the build that wrote it.  The format's handler, in the loading image,
;;;; decides whether it can use the layer and may still decline a single file
;;;; (a name it imports is missing, say), and then the next layer down is
;;;; tried.  Source is the floor and is always there.  The container knows
;;;; nothing about any format: a format is a name, a handler and metadata, and
;;;; an image without a handler for one skips it.
;;;;
;;;; THE CONTAINER (all integers u32 little-endian):
;;;;
;;;;   magic    89 50 45 41 0D 0A 1A 0A      "\x89PEA\r\n\x1a\n", PNG's trick: a
;;;;                                         text-mode copy or a 7-bit channel
;;;;                                         breaks the magic, not the payload
;;;;   version  2
;;;;   count    N
;;;;   N x      name-length, name (UTF-8, /-separated), method, data-length,
;;;;            [raw-length, if method is not 0], data
;;;;
;;;; METHOD 0 stores the data; 1 is LZ (%PEA-LZ-DECOMPRESS: LZ4's block format,
;;;; a byte-copying decoder cheap enough for the slow 32-bit machines bytecode
;;;; is for).  A writer compresses an entry when that saves an eighth of it,
;;;; and never the manifest, which stays text.  The :ID is of the RAW entries,
;;;; so how a pea was compressed is not part of what it is.  Version 1 (no
;;;; method: every entry stored) is still read.
;;;;
;;;; Entries are sorted by name (by octet) and names are unique, so one set of
;;;; files gives one byte string on every Lisp that writes it.  Two kinds of
;;;; entry name are reserved: "manifest", and the roots the manifest gives its
;;;; layers ("source/", "mvm/w32-le/", ...).  A file F of the library is
;;;; source/F in the source layer and ROOT/F in any other layer that carries it.
;;;; ROOT/.packed/F holds F's functions, each compressed by itself, and ROOT/F
;;;; says where in it each one is: an image reads one when it is first called.
;;;; PEA-FOR-PLACE writes that entry stored (method 0), so a pea left in its
;;;; file or its flash (PEA-OPEN) gives any one of them without reading the rest.
;;;;
;;;; THE MANIFEST is one plist, printed by %PEA-PRINT (strings, integers,
;;;; keywords and lists, nothing else) and read back with *READ-EVAL* off into
;;;; the keyword package:
;;;;
;;;;   (:pea 1
;;;;    :name "natrium"
;;;;    :id "1a2b3c4d5e6f7081-91f3a2"     ; hash of every other entry
;;;;    :systems ((:name "natrium" :asd "natrium.asd") ...)
;;;;    :default ("natrium")              ; what PEA-LOAD loads when not told
;;;;    :layers ((:kind :source :root "source/")
;;;;             (:kind :bytecode :format "mvm" :abi 1 :class "w32-le" :root "mvm/w32-le/")
;;;;             (:kind :native :format "arm64" :abi 1 :root "native/arm64/")))
;;;;
;;;; Keys a reader does not know are ignored, so a later writer can add them.
;;;;
;;;; LOADING (PEA-LOAD).  The source layer is unpacked once into a directory
;;;; named by the pea's :id ($MODUS_PEA_DIR, else ~/.cache/modus/pea/), that
;;;; directory goes on ASDF's *CENTRAL-REGISTRY*, and the systems load through
;;;; the image's own loader (net/asdf-interface.lisp) -- the same path as a
;;;; checked-out system, with ASDF:SYSTEM-RELATIVE-PATHNAME and *LOAD-TRUENAME*
;;;; pointing at real files.  For every file that loader is about to read, the
;;;; per-file hook ASDF::*%FILE-LOADER* asks the pea's usable layers, best rank
;;;; first, whether one carries that file; the first whose handler loads it
;;;; wins, and source is read only when none did.
;;;;
;;;; FORMAT HANDLERS (PEA-DEFINE-FORMAT).  ACCEPT is called once per layer with
;;;; the layer's plist and answers whether this image can use the layer at all
;;;; (ABI, class, target).  LOAD is called per file with the octets, the
;;;; unpacked source path and the layer, and answers T when it loaded the file
;;;; or NIL to decline BEFORE running anything -- the next layer is tried.  An
;;;; error inside LOAD is the file's error, as a source load's would be: half a
;;;; file may have run, so nothing falls back silently.
;;;;
;;;; Nothing here is in a package of its own: it is modus library code, as
;;;; lib/tar.lisp and lib/install-tarball.lisp are, under PEA- / %PEA- names.

;;; ------------------------------------------------------------------
;;; Octets
;;; ------------------------------------------------------------------

(defun %pea-magic ()
  (let ((v (make-array 8 :element-type '(unsigned-byte 8))))
    (replace v '(#x89 #x50 #x45 #x41 #x0D #x0A #x1A #x0A))
    v))

(defun %pea-container-version () 2)
(defun %pea-manifest-version () 2)

(defun %pea-octets-of-string (s)
  "S as UTF-8 octets."
  (let ((out (make-array (length s) :element-type '(unsigned-byte 8)
                                    :adjustable t :fill-pointer 0)))
    (dotimes (i (length s))
      (let ((c (char-code (char s i))))
        (cond ((< c #x80) (vector-push-extend c out))
              ((< c #x800)
               (vector-push-extend (logior #xC0 (ash c -6)) out)
               (vector-push-extend (logior #x80 (logand c #x3F)) out))
              ((< c #x10000)
               (vector-push-extend (logior #xE0 (ash c -12)) out)
               (vector-push-extend (logior #x80 (logand (ash c -6) #x3F)) out)
               (vector-push-extend (logior #x80 (logand c #x3F)) out))
              (t
               (vector-push-extend (logior #xF0 (ash c -18)) out)
               (vector-push-extend (logior #x80 (logand (ash c -12) #x3F)) out)
               (vector-push-extend (logior #x80 (logand (ash c -6) #x3F)) out)
               (vector-push-extend (logior #x80 (logand c #x3F)) out)))))
    (let ((r (make-array (length out) :element-type '(unsigned-byte 8))))
      (replace r out)
      r)))

(defun %pea-string-of-octets (v &optional (start 0) (end (length v)))
  "Octets START..END of V decoded as UTF-8 (strictly: names and the manifest
   are written by %PEA-OCTETS-OF-STRING)."
  (let ((out (make-string (- end start))) (i start) (j 0))
    (loop
      (when (>= i end) (return (subseq out 0 j)))
      (let* ((b0 (aref v i))
             (k (cond ((< b0 #x80) 0)
                      ((= (logand b0 #xE0) #xC0) 1)
                      ((= (logand b0 #xF0) #xE0) 2)
                      ((= (logand b0 #xF8) #xF0) 3)
                      (t (error "pea: bad UTF-8 at octet ~d" i))))
             (c (if (= k 0) b0 (logand b0 (ash #x3F (- k))))))
        (when (> (+ i k) (- end 1)) (when (> k 0) (error "pea: truncated UTF-8 at octet ~d" i)))
        (dotimes (m k)
          (let ((b (aref v (+ i m 1))))
            (unless (= (logand b #xC0) #x80) (error "pea: bad UTF-8 at octet ~d" (+ i m 1)))
            (setq c (logior (ash c 6) (logand b #x3F)))))
        (setf (char out j) (code-char c))
        (setq i (+ i k 1) j (+ j 1))))))

(defun %pea-octet< (a b)
  "A before B by octet: the entry order, the same on every Lisp (STRING< on
   characters would agree for ASCII but is not specified for the rest)."
  (let ((n (min (length a) (length b))))
    (dotimes (i n (< (length a) (length b)))
      (let ((x (aref a i)) (y (aref b i)))
        (cond ((< x y) (return t))
              ((> x y) (return nil)))))))

(defun %pea-read-file (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((v (make-array (file-length s) :element-type '(unsigned-byte 8))))
      (let ((n (read-sequence v s)))
        (if (= n (length v)) v (subseq v 0 n))))))

(defun %pea-write-file (path octets)
  (ensure-directories-exist path)
  (with-open-file (s path :direction :output :element-type '(unsigned-byte 8)
                          :if-exists :supersede :if-does-not-exist :create)
    (write-sequence octets s))
  path)

;;; ------------------------------------------------------------------
;;; Hash: SHA-256 (FIPS 180-4), every 32-bit word as two 16-bit halves so no
;;; intermediate passes 2^20 -- fixnum arithmetic on a 30-bit target too (keep
;;; it so: a bignum here is slow everywhere and wrong on bare i386), and
;;; no library: this runs before any is installed.  A pea's :ID and
;;; :SOURCE-ID, and every version a layer is built against, are SHA-256s:
;;; what decides whether compiled code is used must not be forgeable.
;;; ------------------------------------------------------------------

(defvar *pea-sha-k*
  (let ((ks '(#x428a2f98 #x71374491 #xb5c0fbcf #xe9b5dba5 #x3956c25b #x59f111f1 #x923f82a4 #xab1c5ed5
              #xd807aa98 #x12835b01 #x243185be #x550c7dc3 #x72be5d74 #x80deb1fe #x9bdc06a7 #xc19bf174
              #xe49b69c1 #xefbe4786 #x0fc19dc6 #x240ca1cc #x2de92c6f #x4a7484aa #x5cb0a9dc #x76f988da
              #x983e5152 #xa831c66d #xb00327c8 #xbf597fc7 #xc6e00bf3 #xd5a79147 #x06ca6351 #x14292967
              #x27b70a85 #x2e1b2138 #x4d2c6dfc #x53380d13 #x650a7354 #x766a0abb #x81c2c92e #x92722c85
              #xa2bfe8a1 #xa81a664b #xc24b8b70 #xc76c51a3 #xd192e819 #xd6990624 #xf40e3585 #x106aa070
              #x19a4c116 #x1e376c08 #x2748774c #x34b0bcb5 #x391c0cb3 #x4ed8aa4a #x5b9cca4f #x682e6ff3
              #x748f82ee #x78a5636f #x84c87814 #x8cc70208 #x90befffa #xa4506ceb #xbef9a3f7 #xc67178f2))
        (v (make-array 128)))
    (let ((i 0))
      (dolist (k ks v)
        (setf (svref v i) (ash k -16) (svref v (+ i 64)) (logand k 65535))
        (setq i (+ i 1))))))

(defun %pea-sha-block (hv wh wl buf off)
  "One 64-octet block of BUF at OFF into the state HV (16 halves, H0 high,
   H0 low, H1 high ...).  WH / WL: the 64-word schedule's halves (scratch)."
  ;; Its macros are its own: this file, compiled, is loaded by an image that has no compiler yet.
  (macrolet
      (;; The high / low half of ROTR(x, N), x = H:L; N a constant.  Past 16 the halves swap.
       ;; The bits that move to the other half are MASKED BEFORE the shift left: shifted first, a
       ;; half reached 2^30, a bignum on a 30-bit image (and a wrong digest on bare i386).
       (%ps-rh (n h l)
         (if (>= n 16) `(%ps-rh ,(- n 16) ,l ,h)
             `(logior (ash ,h ,(- n)) (ash (logand ,l ,(1- (ash 1 n))) ,(- 16 n)))))
       (%ps-rl (n h l)
         (if (>= n 16) `(%ps-rl ,(- n 16) ,l ,h)
             `(logior (ash ,l ,(- n)) (ash (logand ,h ,(1- (ash 1 n))) ,(- 16 n)))))
       ;; SHR(x, N), N < 16
       (%ps-sh (n h l) (declare (ignore l)) `(ash ,h ,(- n)))
       (%ps-sl (n h l) `(logior (ash ,l ,(- n)) (ash (logand ,h ,(1- (ash 1 n))) ,(- 16 n)))))
    (let ((k *pea-sha-k*))
      (dotimes (i 16)
        (let ((p (+ off (* 4 i))))
          (setf (svref wh i) (logior (ash (aref buf p) 8) (aref buf (+ p 1)))
                (svref wl i) (logior (ash (aref buf (+ p 2)) 8) (aref buf (+ p 3))))))
      (do ((i 16 (+ i 1))) ((>= i 64))
        (let* ((xh (svref wh (- i 15))) (xl (svref wl (- i 15)))
               (yh (svref wh (- i 2))) (yl (svref wl (- i 2)))
               (lo (+ (svref wl (- i 16)) (svref wl (- i 7))
                      (logxor (%ps-rl 7 xh xl) (%ps-rl 18 xh xl) (%ps-sl 3 xh xl))
                      (logxor (%ps-rl 17 yh yl) (%ps-rl 19 yh yl) (%ps-sl 10 yh yl)))))
          (setf (svref wl i) (logand lo 65535)
                (svref wh i) (logand (+ (ash lo -16) (svref wh (- i 16)) (svref wh (- i 7))
                                        (logxor (%ps-rh 7 xh xl) (%ps-rh 18 xh xl) (%ps-sh 3 xh xl))
                                        (logxor (%ps-rh 17 yh yl) (%ps-rh 19 yh yl) (%ps-sh 10 yh yl)))
                                     65535))))
      (let ((ah (svref hv 0)) (al (svref hv 1)) (bh (svref hv 2)) (bl (svref hv 3))
            (ch (svref hv 4)) (cl (svref hv 5)) (dh (svref hv 6)) (dl (svref hv 7))
            (eh (svref hv 8)) (el (svref hv 9)) (fh (svref hv 10)) (fl (svref hv 11))
            (gh (svref hv 12)) (gl (svref hv 13)) (hh (svref hv 14)) (hl (svref hv 15)))
        (dotimes (i 64)
          (let* ((t1l (+ hl (logxor (%ps-rl 6 eh el) (%ps-rl 11 eh el) (%ps-rl 25 eh el))
                         (logxor (logand el fl) (logand (logxor el 65535) gl))
                         (svref k (+ i 64)) (svref wl i)))
                 (t1h (+ (ash t1l -16) hh (logxor (%ps-rh 6 eh el) (%ps-rh 11 eh el) (%ps-rh 25 eh el))
                         (logxor (logand eh fh) (logand (logxor eh 65535) gh))
                         (svref k i) (svref wh i)))
                 (t1l (logand t1l 65535))
                 (t2l (+ (logxor (%ps-rl 2 ah al) (%ps-rl 13 ah al) (%ps-rl 22 ah al))
                         (logxor (logand al bl) (logand al cl) (logand bl cl))))
                 (t2h (+ (ash t2l -16) (logxor (%ps-rh 2 ah al) (%ps-rh 13 ah al) (%ps-rh 22 ah al))
                         (logxor (logand ah bh) (logand ah ch) (logand bh ch))))
                 (t2l (logand t2l 65535)))
            (setq hh gh hl gl gh fh gl fl fh eh fl el)
            (let ((s (+ dl t1l)))
              (setq el (logand s 65535) eh (logand (+ (ash s -16) dh t1h) 65535)))
            (setq dh ch dl cl ch bh cl bl bh ah bl al)
            (let ((s (+ t1l t2l)))
              (setq al (logand s 65535) ah (logand (+ (ash s -16) t1h t2h) 65535)))))
        (macrolet ((add (i h l)
                     `(let ((s (+ (svref hv ,(+ i 1)) ,l)))
                        (setf (svref hv ,(+ i 1)) (logand s 65535)
                              (svref hv ,i) (logand (+ (ash s -16) (svref hv ,i) ,h) 65535)))))
          (add 0 ah al) (add 2 bh bl) (add 4 ch cl) (add 6 dh dl)
          (add 8 eh el) (add 10 fh fl) (add 12 gh gl) (add 14 hh hl))))))

(defun %pea-hash-state ()
  "A SHA-256 in progress: (STATE BLOCK FILL COUNT WH WL)."
  (let ((hv (make-array 16)) (i 0))
    (dolist (w '(#x6a09 #xe667 #xbb67 #xae85 #x3c6e #xf372 #xa54f #xf53a
                 #x510e #x527f #x9b05 #x688c #x1f83 #xd9ab #x5be0 #xcd19))
      (setf (svref hv i) w) (setq i (+ i 1)))
    (list hv (make-array 64 :element-type '(unsigned-byte 8)) 0 0
          (make-array 64) (make-array 64))))

(defvar *pea-sha-native* :unknown)

(defun %pea-sha-native ()
  "The image's own SHA-256 compressions, HV BUF OFF NBLOCKS -> T, or NIL when one cannot run:
   %SHA256-BLOCKS (i386's machine code), %SHA256-BLOCKS-64 (whole words, the 64-bit images), then %SHA256-BLOCKS-LISP (mvm/sha256.lisp, compiled into
   every image since 2026-12-23).  The Lisp below is loaded at run time, so interpreted where
   there is no native tier."
  (when (eq *pea-sha-native* :unknown)
    (setq *pea-sha-native*
          (loop for n in '("%SHA256-BLOCKS" "%SHA256-BLOCKS-64" "%SHA256-BLOCKS-LISP")
                for s = (%pea-int n) when (and s (fboundp s)) collect (symbol-function s))))
  *pea-sha-native*)

(defun %pea-sha-blocks (hv wh wl v i n)
  "Compress N whole blocks of V from I: the image's own compiled code, where it has some.  The Lisp
   of this file is interpreted until it is hot, 8 ms a block."
  (let ((nat (%pea-sha-native)))
    (unless (and nat (typep v '(simple-array (unsigned-byte 8) (*)))
                 (some (lambda (f) (funcall f hv v i n)) nat))
      (dotimes (k n) (%pea-sha-block hv wh wl v (+ i (* 64 k)))))))

(defun %pea-hash-update (st v &optional (start 0) (end (length v)))
  (destructuring-bind (hv blk fill count wh wl) st
    (let ((i start))
      ;; a partial block first, then whole blocks straight from V
      (when (> fill 0)
        (loop (when (or (>= i end) (= fill 64)) (return))
              (setf (aref blk fill) (aref v i)) (setq fill (+ fill 1) i (+ i 1)))
        (when (= fill 64) (%pea-sha-blocks hv wh wl blk 0 1) (setq fill 0)))
      (let ((nb (ash (- end i) -6)))
        (when (> nb 0) (%pea-sha-blocks hv wh wl v i nb) (setq i (+ i (* 64 nb)))))
      (loop (when (>= i end) (return))
            (setf (aref blk fill) (aref v i)) (setq fill (+ fill 1) i (+ i 1))))
    (setf (third st) fill (fourth st) (+ count (- end start)))
    st))

(defun %pea-hash-octets (st)
  "The digest of ST, 32 octets (ST is spent)."
  (let* ((count (fourth st))
         (pad (make-array (+ 9 (mod (- 55 count) 64)) :element-type '(unsigned-byte 8) :initial-element 0))
         (bits (* 8 count))
         (n (length pad)))
    (setf (aref pad 0) #x80)
    (dotimes (k 8) (setf (aref pad (- n 1 k)) (ldb (byte 8 (* 8 k)) bits)))
    (%pea-hash-update st pad)
    (let ((hv (first st)) (out (make-array 32 :element-type '(unsigned-byte 8))))
      (dotimes (i 16 out)
        (setf (aref out (* 2 i)) (ash (svref hv i) -8)
              (aref out (+ (* 2 i) 1)) (logand (svref hv i) 255))))))

(defun %pea-hex (octets)
  (let ((s (make-string (* 2 (length octets)))) (d "0123456789abcdef"))
    (dotimes (i (length octets) s)
      (setf (char s (* 2 i)) (char d (ash (aref octets i) -4))
            (char s (+ (* 2 i) 1)) (char d (logand (aref octets i) 15))))))

(defun %pea-hash-hex (st) (%pea-hex (%pea-hash-octets st)))

(defun pea-sha256 (octets)
  "SHA-256 of OCTETS, 32 octets."
  (%pea-hash-octets (%pea-hash-update (%pea-hash-state) octets)))

(defun %pea-u32-octets (n)
  (let ((v (make-array 4 :element-type '(unsigned-byte 8))))
    (dotimes (k 4 v) (setf (aref v k) (ldb (byte 8 (* 8 k)) n)))))

(defun %pea-signature-entry-p (name) (%pea-prefix-p "sig/" name))

(defun %pea-entries-id (entries)
  "The :ID of a pea with ENTRIES ((name . octets) ..., sorted): every entry's
   name, length and data -- but the signatures (sig/...), which are made of
   the :ID and so come after it."
  (let ((st (%pea-hash-state)))
    (dolist (e entries)
     (unless (%pea-signature-entry-p (car e))
      (let ((nm (%pea-octets-of-string (car e))))
        (%pea-hash-update st (%pea-u32-octets (length nm)))
        (%pea-hash-update st nm)
        (let ((data (%pea-data (cdr e)))) ; read here if it is a place: one entry at a time
          (%pea-hash-update st (%pea-u32-octets (length data)))
          (%pea-hash-update st data)))))
    (%pea-hash-hex st)))

(defun %pea-int (name)
  "The modus runtime's NAME (they live in MODUS-INT), or NIL off modus."
  (and (find-package "MODUS-INT") (find-symbol name "MODUS-INT")))

;;; ------------------------------------------------------------------
;;; LZ: LZ4's block format.  A sequence is a token (literal count in the high
;;; nibble, match length - 4 in the low; 15 means more follow, in bytes of 255
;;; and a last one below), the literals, a 16-bit little-endian offset back into
;;; the output and the match's extra length bytes.  The last sequence is
;;; literals only.  MVM bytecode is ~3.5x smaller this way (json-simple's
;;; layer: 304 KB -> 77 KB); DEFLATE does 4.5x but decodes bit by bit.
;;; ------------------------------------------------------------------

(defun %pea-lz-decompress-here (in start end raw-length)
  "%PEA-LZ-DECOMPRESS off Modus."
  (let ((out (make-array raw-length :element-type '(unsigned-byte 8)))
        (p start) (o 0))
    (flet ((byte1 ()
             (when (>= p end) (error "pea: LZ data truncated"))
             (prog1 (aref in p) (setq p (+ p 1)))))
      (loop
        (let* ((token (byte1)) (lits (ash token -4)))
          (when (= lits 15)
            (loop (let ((b (byte1))) (setq lits (+ lits b)) (unless (= b 255) (return)))))
          (when (or (> (+ p lits) end) (> (+ o lits) raw-length))
            (error "pea: LZ literals overrun"))
          (replace out in :start1 o :start2 p :end2 (+ p lits))
          (setq p (+ p lits) o (+ o lits))
          (when (>= p end)
            (unless (= o raw-length) (error "pea: LZ data is ~d octets, not ~d" o raw-length))
            (return out))
          (let* ((off (+ (byte1) (ash (byte1) 8)))
                 (len (+ 4 (logand token 15)))
                 (from (- o off)))
            (when (= (logand token 15) 15)
              (loop (let ((b (byte1))) (setq len (+ len b)) (unless (= b 255) (return)))))
            (when (or (= off 0) (< from 0) (> (+ o len) raw-length))
              (error "pea: LZ match out of range"))
            ;; byte by byte: a match may overlap the octets it is making
            (dotimes (k len) (setf (aref out (+ o k)) (aref out (+ from k))))
            (setq o (+ o len))))))))

(defun %pea-lz-decompress (in start end raw-length)
  "The RAW-LENGTH octets IN[START, END) encodes.  Signals on a corrupt block.
   A Modus image decodes with its own %LZ4-BLOCK-DECODE (mvm/fasl.lisp): this
   file's DEFUNs stay bytecode there, too slow for a byte loop."
  (let ((native (%pea-int "%LZ4-BLOCK-DECODE")))
    (if (and native (fboundp native))
        (funcall native in start end raw-length)
        (%pea-lz-decompress-here in start end raw-length))))

(defun %pea-lz-compress (in)
  "IN in the block format above: greedy, a 4-octet hash and a chain of 16."
  (let* ((n (length in))
         (head (make-array 4096 :initial-element -1))
         (prev (make-array (max n 1) :initial-element -1))
         (out (make-array (+ 64 n (ash n -4)) :element-type '(unsigned-byte 8)))
         (o 0) (i 0) (start 0))
    (labels ((put (b) (setf (aref out o) b) (setq o (+ o 1)))
             (ext (r) (loop (when (< r 255) (put r) (return)) (put 255) (setq r (- r 255))))
             (h (k) (logand (logxor (aref in k) (ash (aref in (+ k 1)) 3)
                                    (ash (aref in (+ k 2)) 6) (ash (aref in (+ k 3)) 9))
                            4095))
             (insert (k) (when (<= (+ k 4) n)
                           (let ((x (h k))) (setf (aref prev k) (aref head x)) (setf (aref head x) k))))
             (emit (lend off mlen)
               (let ((lits (- lend start)) (m (if mlen (- mlen 4) 0)))
                 (put (logior (ash (min lits 15) 4) (if mlen (min m 15) 0)))
                 (when (>= lits 15) (ext (- lits 15)))
                 (replace out in :start1 o :start2 start :end2 lend)
                 (setq o (+ o lits))
                 (when mlen
                   (put (logand off 255)) (put (ash off -8))
                   (when (>= m 15) (ext (- m 15)))))))
      (loop
        (when (>= i n) (return))
        (let ((best 0) (boff 0))
          (when (<= (+ i 4) n)
            (let ((j (aref head (h i))) (c 0))
              (loop
                (when (or (< j 0) (> (- i j) 65535) (>= c 16)) (return))
                (let ((l 0))
                  (loop (when (or (>= (+ i l) n) (/= (aref in (+ j l)) (aref in (+ i l)))) (return))
                        (setq l (+ l 1)))
                  (when (> l best) (setq best l boff (- i j))))
                (setq j (aref prev j) c (+ c 1)))))
          (if (>= best 4)
              (progn (emit i boff best)
                     (dotimes (k best) (insert (+ i k)))
                     (setq i (+ i best) start i))
              (progn (insert i) (setq i (+ i 1))))))
      (emit n 0 nil)
      (subseq out 0 o))))

;;; ------------------------------------------------------------------
;;; The container
;;; ------------------------------------------------------------------

(defun %pea-sort-entries (entries)
  "ENTRIES sorted by name octets; an error on a duplicate name."
  (let* ((keyed (mapcar (lambda (e) (cons (%pea-octets-of-string (car e)) e)) entries))
         (sorted (sort (copy-list keyed) #'%pea-octet< :key #'car)))
    (do ((l sorted (cdr l))) ((null (cdr l)))
      (when (equalp (car (first l)) (car (second l)))
        (error "pea: two entries named ~s" (car (cdr (first l))))))
    (mapcar #'cdr sorted)))

(defun %pea-stored-form (name octets compress)
  "(METHOD DATA RAW-LENGTH) for an entry.  COMPRESS :IN-PLACE leaves the packed functions
   (%PEA-BODIES-NAME) stored, for PEA-OPEN to read one without the rest."
  (let ((z (and compress (not (string= name "manifest")) (> (length octets) 64)
                (not (and (eq compress :in-place) (search "/.packed/" name)))
                (%pea-lz-compress octets))))
    (if (and z (<= (length z) (- (length octets) (ash (length octets) -3))))
        (list 1 z (length octets))
        (list 0 octets (length octets)))))

(defun pea-encode (entries &key (compress t))
  "The container octets for ENTRIES, a list of (NAME . OCTETS).  The order
   ENTRIES come in does not matter.  COMPRESS NIL stores every entry, :IN-PLACE those that
   hold packed functions (PEA-FOR-PLACE)."
  (let* ((sorted (%pea-sort-entries entries))
         (forms (mapcar (lambda (e) (%pea-stored-form (car e) (cdr e) compress)) sorted))
         (size (+ 16 (let ((n 0))
                       (mapc (lambda (e f)
                               (setq n (+ n 12 (if (eql (first f) 0) 0 4)
                                          (length (%pea-octets-of-string (car e)))
                                          (length (second f)))))
                             sorted forms)
                       n)))
         (out (make-array size :element-type '(unsigned-byte 8)))
         (p 0))
    (flet ((put (v) (replace out v :start1 p) (setq p (+ p (length v))))
           (u32 (n) (replace out (%pea-u32-octets n) :start1 p) (setq p (+ p 4))))
      (put (%pea-magic))
      (u32 (%pea-container-version))
      (u32 (length sorted))
      (mapc (lambda (e f)
              (let ((nm (%pea-octets-of-string (car e))))
                (u32 (length nm)) (put nm)
                (u32 (first f))
                (u32 (length (second f)))
                (unless (eql (first f) 0) (u32 (third f)))
                (put (second f))))
            sorted forms))
    out))

(defun %pea-directory (read n)
  "The entries of the pea of N octets that READ -- a function of a position and a length,
   giving octets -- reads: (NAME METHOD POSITION LENGTH RAW-LENGTH) for each, in order.  Reads
   no entry's data.  Signals on a bad magic, an unknown version or method, a truncated file,
   an out-of-order or duplicate name."
  (let ((p 0) (version-1 nil))
    (labels ((need (k what)
               (when (> (+ p k) n) (error "pea: truncated (~a at octet ~d)" what p)))
             (take (k what)
               (need k what)
               (prog1 (funcall read p k) (setq p (+ p k))))
             (u32 (what)
               (let ((o (take 4 what)) (v 0))
                 (dotimes (k 4) (setq v (logior v (ash (aref o k) (* 8 k)))))
                 v)))
      (unless (equalp (take 8 "magic") (%pea-magic))
        (error "pea: not a PEA (bad magic)"))
      (let ((version (u32 "version")))
        (unless (<= 1 version (%pea-container-version))
          (error "pea: container version ~d; this image reads up to ~d"
                 version (%pea-container-version)))
        (setq version-1 (= version 1)))
      (let ((count (u32 "count")) (acc nil) (prev nil))
        (dotimes (i count)
          (let* ((nm (take (u32 "name length") "name"))
                 (method (if version-1 0 (u32 "method")))
                 (len (u32 "data length"))
                 (raw (if (eql method 0) len (u32 "raw length"))))
            (unless (member method '(0 1)) (error "pea: unknown method ~d" method))
            (need len "data")
            (when (and prev (not (%pea-octet< prev nm)))
              (error "pea: entries out of order or repeated at ~s"
                     (%pea-string-of-octets nm)))
            (setq prev nm)
            (push (list (%pea-string-of-octets nm) method p len raw) acc)
            (setq p (+ p len))))
        (unless (= p n) (error "pea: ~d octets after the last entry" (- n p)))
        (nreverse acc)))))

(defun pea-decode (octets)
  "The entries of a container, in file order: a list of (NAME . OCTETS)."
  (mapcar (lambda (d)
            (destructuring-bind (name method p len raw) d
              (cons name (if (eql method 0)
                             (subseq octets p (+ p len))
                             (%pea-lz-decompress octets p (+ p len) raw)))))
          (%pea-directory (lambda (p k) (subseq octets p (+ p k))) (length octets))))

;;; ------------------------------------------------------------------
;;; The manifest: a plist of strings, integers, keywords and lists.
;;; ------------------------------------------------------------------

(defun %pea-print (x out)
  "X to stream OUT in the one syntax the manifest uses, independent of the
   printer variables and of the Lisp."
  (cond ((null x) (write-string "()" out))
        ((stringp x)
         (write-char #\" out)
         (dotimes (i (length x))
           (let ((c (char x i)))
             (when (or (char= c #\") (char= c #\\)) (write-char #\\ out))
             (write-char c out)))
         (write-char #\" out))
        ((integerp x) (format out "~d" x))
        ((keywordp x)
         (let ((nm (symbol-name x)))
           (dotimes (i (length nm))
             (let ((c (char nm i)))
               (unless (or (upper-case-p c) (digit-char-p c) (member c '(#\- #\/ #\. #\_ #\%)))
                 (error "pea: keyword ~s cannot go in a manifest" x))))
           (write-char #\: out)
           (write-string (string-downcase nm) out)))
        ((consp x)
         (write-char #\( out)
         (let ((first t))
           (dolist (e x)
             (unless first (write-char #\Space out))
             (setq first nil)
             (%pea-print e out)))
         (write-char #\) out))
        (t (error "pea: ~s cannot go in a manifest" x))))

(defun %pea-manifest-text (plist)
  "PLIST as manifest text: one key and its value per line."
  (with-output-to-string (out)
    (write-char #\( out)
    (do ((l plist (cddr l)) (first t nil)) ((null l))
      (unless first (write-char #\Newline out) (write-char #\Space out))
      (%pea-print (first l) out)
      (write-char #\Space out)
      (%pea-print (second l) out))
    (write-char #\) out)
    (write-char #\Newline out)))

(defun %pea-check-manifest-datum (x)
  (cond ((or (null x) (stringp x) (integerp x) (keywordp x)) t)
        ((consp x) (dolist (e x t) (%pea-check-manifest-datum e)))
        (t (error "pea: the manifest holds ~s" x))))

(defun %pea-read-manifest (text)
  (let ((m (let ((*package* (find-package "KEYWORD"))
                 (*read-eval* nil)
                 (*read-base* 10))
             (read-from-string text))))
    (unless (and (consp m) (eq (first m) :pea))
      (error "pea: the manifest does not begin with :PEA"))
    (%pea-check-manifest-datum m)
    (unless (and (integerp (getf m :pea)) (= (getf m :pea) (%pea-manifest-version)))
      (error "pea: manifest version ~s; this image reads ~d (version 1 named its contents by FNV, which is forgeable: rebuild it)"
             (getf m :pea) (%pea-manifest-version)))
    m))

;;; ------------------------------------------------------------------
;;; Reading a pea
;;; ------------------------------------------------------------------

;; An entry's data is its octets or, in a pea that stays where it is (PEA-OPEN), a place:
;; (READ METHOD POSITION LENGTH RAW-LENGTH).
(defstruct (pea (:constructor %make-pea))
  manifest   ; plist
  places     ; (name . data), sorted
  table)     ; name -> data

(defun %pea-data (data)
  "The octets of an entry's DATA."
  (if (consp data)
      (destructuring-bind (read method p len raw) data
        (let ((o (funcall read p len)))
          (if (eql method 0) o (%pea-lz-decompress o 0 len raw))))
      data))

(defun pea-entries (pea)
  "PEA's entries, sorted: a list of (NAME . OCTETS)."
  (mapcar (lambda (e) (cons (car e) (%pea-data (cdr e)))) (pea-places pea)))

(defun pea-from-octets (octets &key (verify t))
  "The pea in OCTETS.  Its :ID and :SOURCE-ID are recomputed and must match;
   VERIFY NIL skips that, for octets already checked as a whole against a
   hash from somewhere trusted (a vouched pod's members)."
  (%pea-of-entries (pea-decode octets) verify))

(defun %pea-of-entries (entries verify)
  (let ((table (make-hash-table :test 'equal)))
    (dolist (e entries) (setf (gethash (car e) table) (cdr e)))
    (let ((m (gethash "manifest" table)))
      (unless m (error "pea: no manifest entry"))
      (let ((manifest (%pea-read-manifest (%pea-string-of-octets (%pea-data m)))))
        ;; WHAT IT SAYS IT IS: the :ID and :SOURCE-ID are what decide whether its compiled
        ;; layers are used and what it satisfies, so they are recomputed, never taken on trust
        (when verify
          (let ((body (%pea-sort-entries (remove "manifest" entries :key #'car :test #'string=))))
            (unless (equal (getf manifest :id) (%pea-id manifest body))
              (error "pea: ~a's contents do not hash to its :id" (getf manifest :name)))
            (unless (equal (getf manifest :source-id) (%pea-source-id body))
              (error "pea: ~a's source does not hash to its :source-id" (getf manifest :name)))))
        (%make-pea :manifest manifest :places entries :table table)))))

(defun pea-read (path)
  "The pea in the file at PATH."
  (pea-from-octets (%pea-read-file path)))

(defun %pea-raw-file-reader (path)
  "A reader of the file PATH that uses no streams, or NIL where the image has none (SBCL)."
  (flet ((fn (name)
           (let ((s (%pea-int name))) (and s (fboundp s) (symbol-function s)))))
    (let ((open (fn "%SYS-OPEN-RDONLY")) (octets (fn "%FASL-FD-OCTETS")) (close (fn "%SYS-CLOSE")))
      (when (and open octets close)
        (let* ((name (namestring (truename path))) (fd (funcall open name)))
          (when (and (integerp fd) (>= fd 0))
            (funcall close fd)
            (lambda (p len)
              (let ((fd (funcall open name)))
                (unless (>= fd 0) (error "pea: ~a cannot be opened any more" path))
                (or (unwind-protect (funcall octets fd p len)
                      (funcall close fd))
                    (error "pea: ~a is shorter than it was" path))))))))))

(defun %pea-file-reader (path)
  ;; NOT WITH STREAMS where that can be: the gray streams replace STREAMP, which the image's own
  ;; OPEN calls, and when they are packed in this very pea, reading one would take reading it first
  (or (%pea-raw-file-reader path)
      (let ((open #'open) (close #'close) (seek #'file-position) (fill #'read-sequence))
        (lambda (p len)
          (let ((s (funcall open path :element-type '(unsigned-byte 8)))
                (v (make-array len :element-type '(unsigned-byte 8))))
            (unwind-protect
                 (progn (funcall seek s p)
                        (unless (= (funcall fill v s) len)
                          (error "pea: ~a is shorter than it was" path)))
              (funcall close s))
            v)))))

(defun pea-open (source &key length (verify t))
  "The pea in SOURCE, left there: an entry is read when it is wanted, and a compiled function
   when it is first called, so what is loaded and not run takes no memory.  SOURCE must stay
   as it is for as long as the image runs.  It is a file's path, or a function of a position
   and a length that gives those octets (a flash chip, a card), the pea being LENGTH octets
   long.  VERIFY as PEA-FROM-OCTETS has it: it reads every entry once, one at a time."
  (let ((read (if (functionp source) source (%pea-file-reader source)))
        (n (or length
               (if (functionp source)
                   (error "pea-open: how long is it?  (:LENGTH)")
                   (with-open-file (s source :element-type '(unsigned-byte 8)) (file-length s))))))
    (%pea-of-entries (mapcar (lambda (d) (list* (car d) read (cdr d))) (%pea-directory read n))
                     verify)))

(defun pea-for-place (source out)
  "Write the pea SOURCE (a path, octets, or a PEA) to the file OUT laid out for PEA-OPEN: its
   packed functions stored, so that one is read without the rest.  It is the same pea, with the
   same :ID and signatures, a quarter or so longer; one laid out for the wire can be opened too,
   but a file's functions are then all in memory once it loads."
  (%pea-write-file out
                   (pea-encode (pea-entries (cond ((pea-p source) source)
                                                  ((stringp source) (pea-read source))
                                                  ((pathnamep source) (pea-read source))
                                                  (t (pea-from-octets source))))
                               :compress :in-place)))

(defun pea-entry (pea name) (%pea-data (gethash name (pea-table pea))))
(defun pea-name (pea) (getf (pea-manifest pea) :name))
(defun pea-id (pea) (getf (pea-manifest pea) :id))
(defun pea-source-id (pea) (getf (pea-manifest pea) :source-id))
(defun pea-depends-on (pea) (getf (pea-manifest pea) :depends-on))
(defun pea-layers (pea) (getf (pea-manifest pea) :layers))

(defun %pea-prefix-p (prefix s)
  (and (>= (length s) (length prefix)) (string= prefix s :end2 (length prefix))))

(defun %pea-bodies-name (root rel)
  "The entry with the functions of file REL that the layer at ROOT leaves packed: its record
   (ROOT/REL) gives each by its place there."
  (concatenate 'string root ".packed/" rel))

(defun pea-layer-files (pea layer)
  "The library-relative paths LAYER carries."
  (let ((root (getf layer :root)) (acc nil))
    (dolist (e (pea-places pea) (nreverse acc))
      (when (and root (%pea-prefix-p root (car e))
                 (not (%pea-prefix-p (%pea-bodies-name root "") (car e))))
        (push (subseq (car e) (length root)) acc)))))

(defun pea-source-layer (pea)
  (find :source (pea-layers pea) :key (lambda (l) (getf l :kind))))

;;; ------------------------------------------------------------------
;;; Writing a pea
;;; ------------------------------------------------------------------

(defun %pea-id (manifest body)
  "The :ID of a pea: its MANIFEST -- what it says its layers are, built against,
   need -- less the :ID itself, then its BODY entries (sorted, no manifest).
   A signature of the :ID covers all of it."
  (let ((m (copy-list manifest)))
    (remf m :id)
    (%pea-entries-id (cons (cons "manifest" (%pea-octets-of-string (%pea-manifest-text m))) body))))

(defun %pea-source-id (entries)
  "The :SOURCE-ID of a pea with ENTRIES: the hash of its source layer alone --
   what a layer compiled against this library depends on, whichever compiled
   layers ride along."
  (%pea-entries-id (remove-if-not (lambda (e) (%pea-prefix-p "source/" (car e))) entries)))

(defun pea-build (&key name systems default layers depends-on)
  "The octets of a pea.  SYSTEMS: (:name N :asd A) plists.  LAYERS: a list of
   (LAYER-PLIST . FILES), FILES being (library-relative-path . octets); every
   layer's plist gets :ROOT (\"source/\" for the source layer, else what it
   says).  The source layer must be among them.  DEPENDS-ON: the names of
   the peas this one needs installed first (the manifest's :DEPENDS-ON)."
  (let ((entries nil) (plists nil))
    (unless (find :source layers :key (lambda (l) (getf (car l) :kind)))
      (error "pea: no source layer"))
    (dolist (l layers)
      (let* ((plist (copy-list (car l)))
             (root (or (getf plist :root)
                       (if (eq (getf plist :kind) :source)
                           "source/"
                           (error "pea: layer ~s has no :root" plist)))))
        (unless (and (> (length root) 0) (char= (char root (1- (length root))) #\/))
          (error "pea: layer root ~s does not end in /" root))
        (setf (getf plist :root) root)
        (push plist plists)
        (dolist (f (cdr l))
          (push (cons (concatenate 'string root (car f)) (cdr f)) entries))))
    (setq plists (nreverse plists))
    (let* ((sorted (%pea-sort-entries entries))
           (manifest (list :pea (%pea-manifest-version)
                           :name name
                           :id nil
                           :source-id (%pea-source-id sorted)
                           :depends-on depends-on
                           :systems systems
                           :default (or default (mapcar (lambda (s) (getf s :name)) systems))
                           :layers plists)))
      (setf (getf manifest :id) (%pea-id manifest sorted))
      (pea-encode (cons (cons "manifest" (%pea-octets-of-string (%pea-manifest-text manifest)))
                        sorted)))))

(defun %pea-dirstring (d)
  (let ((s (if (stringp d) d (namestring d))))
    (if (and (> (length s) 0) (char= (char s (1- (length s))) #\/)) s
        (concatenate 'string s "/"))))

(defun %pea-relative (path root)
  "PATH's namestring below directory string ROOT, or NIL."
  (let ((s (namestring path)))
    (and (%pea-prefix-p root s) (subseq s (length root)))))

(defun %pea-tree-files (root sub)
  "Every file below ROOT/SUB, as paths relative to ROOT, sorted."
  (let ((acc nil))
    (dolist (p (directory (concatenate 'string root sub "**/*.*")))
      (let ((rel (%pea-relative p root)))
        (when (and rel (pathname-name p)) (push rel acc))))
    (sort acc #'string<)))

(defun pea-source-files (root &key (include '("src/")) exclude)
  "The files of the library at ROOT for its source layer: the top level's
   .asd files, LICENSE* and README*, and everything below each directory in
   INCLUDE (relative, ending in /) or each file named there, minus any path
   beginning with a string in EXCLUDE."
  (let ((root (%pea-dirstring (namestring (truename root)))) (acc nil))
    (dolist (p (directory (concatenate 'string root "*.*")))
      (let ((rel (%pea-relative p root)))
        (when (and rel (pathname-name p)
                   (or (equal (pathname-type p) "asd")
                       (%pea-prefix-p "LICENSE" rel) (%pea-prefix-p "README" rel)))
          (push rel acc))))
    (dolist (i include)
      (if (char= (char i (1- (length i))) #\/)
          (setq acc (append (%pea-tree-files root i) acc))
          (push i acc)))
    (setq acc (remove-duplicates acc :test #'string=))
    (setq acc (remove-if (lambda (f) (some (lambda (x) (%pea-prefix-p x f)) exclude)) acc))
    (sort acc #'string<)))

(defun %pea-paper-file-p (rel)
  "REL is what PEA-SOURCE-FILES takes from the top level unasked: no code of the library's."
  (or (%pea-prefix-p "LICENSE" rel) (%pea-prefix-p "README" rel)
      (let ((n (length rel))) (and (> n 4) (string= (subseq rel (- n 4)) ".asd")))))

(defun %pea-with-layer-sources (root files layers)
  "FILES and the source files the compiled LAYERS were made from, sorted.  A layer's entry that
   is no file at ROOT is the layer's own (the packed bodies)."
  (let ((acc files))
    (dolist (l layers)
      (dolist (f (cdr l))
        (when (and (not (member (car f) acc :test #'string=))
                   (probe-file (concatenate 'string root (car f))))
          (push (car f) acc))))
    (sort (copy-list acc) #'string<)))

(defun pea-pack (out root &key name systems default (include '("src/")) exclude layers depends-on)
  "Write the library at directory ROOT to the pea file OUT, and return OUT.
   SYSTEMS are system names (their .asd is the primary name's, at ROOT) or
   (:name N :asd A) plists; DEFAULT is what PEA-LOAD loads (all of SYSTEMS
   when NIL).  INCLUDE / EXCLUDE choose the source files (PEA-SOURCE-FILES).
   LAYERS are compiled layers to add, as PEA-BUILD takes them; the source of
   every file in one is in the pea whatever INCLUDE says (a form kept as source
   is read from it, and so is the file where the layer is declined).  A pea
   that would hold no source file is an error: cl-ppcre, its files beside its
   .asd, was written with none."
  (let* ((rootd (%pea-dirstring (namestring (truename root))))
         (files (%pea-with-layer-sources
                 rootd (pea-source-files rootd :include include :exclude exclude) layers))
         (sys (mapcar (lambda (s)
                        (if (stringp s)
                            (let ((primary (subseq s 0 (or (position #\/ s) (length s)))))
                              (list :name s :asd (concatenate 'string primary ".asd")))
                            s))
                      systems)))
    (dolist (s sys)
      (unless (member (getf s :asd) files :test #'string=)
        (error "pea-pack: ~a's ~a is not among the files" (getf s :name) (getf s :asd))))
    (when (every #'%pea-paper-file-p files)
      (error "pea-pack: no source files of ~a below ~a: say where they are with :INCLUDE"
             (or name (getf (first sys) :name)) include))
    (%pea-write-file
     out
     (pea-build :name (or name (getf (first sys) :name))
                :systems sys :default default :depends-on depends-on
                :layers (cons (cons (list :kind :source)
                                    (mapcar (lambda (f)
                                              (cons f (%pea-read-file (concatenate 'string rootd f))))
                                            files))
                              layers)))
    out))

;;; ------------------------------------------------------------------
;;; Formats
;;; ------------------------------------------------------------------

(defvar *pea-formats* (list (list "mvm" :accept '%pea-mvm-accept :load '%pea-mvm-load :rank 10))
  "FORMAT name -> (:accept FN :load FN :rank N), most recent first.")

(defun pea-define-format (format &key accept load (rank 0))
  "Teach this image FORMAT.  ACCEPT (layer-plist) -> true when this image can
   use such a layer; LOAD (octets source-path layer-plist) -> T when it loaded
   the file, NIL to decline before running anything.  RANK orders the layers
   an image can use (higher is tried first); a layer's own :RANK wins."
  (setq *pea-formats*
        (cons (cons format (list :accept accept :load load :rank rank))
              (remove format *pea-formats* :key #'car :test #'string=)))
  format)

(defun pea-forget-format (format)
  (setq *pea-formats* (remove format *pea-formats* :key #'car :test #'string=)))

(defun %pea-handler (layer)
  (let ((f (getf layer :format)))
    (and (stringp f) (cdr (assoc f *pea-formats* :test #'string=)))))

(defun pea-usable-layers (pea)
  "The pea's compiled layers this image can use, best first: none from a pea
   it does not trust (PEA-TRUSTED-P) -- that one reads its source."
  (let ((acc nil))
    (dolist (l (and (pea-trusted-p pea) (pea-layers pea)))
      (unless (eq (getf l :kind) :source)
        (let ((h (%pea-handler l)))
          (when (and h (getf h :load)
                     (or (null (getf h :accept)) (funcall (getf h :accept) l)))
            (push (cons (or (getf l :rank) (getf h :rank) 0) l) acc)))))
    ;; STABLE on the manifest's order among equal ranks
    (mapcar #'cdr (stable-sort (nreverse acc) #'> :key #'car))))

;;; ------------------------------------------------------------------
;;; TRUST, AND SIGNATURES NOSTR STYLE.  Source is source: anyone may read it
;;; before it runs.  A compiled layer is not -- nothing here can tell that its
;;; code is its source's -- so it is used only from a pea this image trusts:
;;;
;;;  - one SIGNED by a key in *PEA-TRUSTED-KEYS*: an entry sig/<PUBKEY> holding
;;;    a NIP-01 event, kind *PEA-SIGNATURE-KIND*, tagged ["pea" NAME] and
;;;    ["x" ID], BIP-340 Schnorr over secp256k1 (the library secp256k1-fast,
;;;    used where it is installed: without it no signature verifies);
;;;  - one VOUCHED for, its :ID in *PEA-VOUCHED*: its caller checked its bytes
;;;    against a hash from somewhere it trusts (POD-INSTALL-IN-MEMORY :SHA256);
;;;  - any, where *PEA-TRUST* is :ANY: a caller whose peas are all its own.
;;;
;;; The :ID covers the manifest and every entry but the signatures, so a
;;; signature of it covers what the layers say they are and were built against.
;;; ------------------------------------------------------------------

(defvar *pea-trust* :signed
  ":SIGNED -- compiled layers only from a pea signed by a trusted key or vouched
   for; :ANY -- from every pea (the peas are this caller's own).")
(defvar *pea-trusted-keys* nil "x-only public keys, 64 hex digits, whose signed peas are trusted.")
(defvar *pea-vouched* nil "Pea :IDs whose bytes the caller has checked itself.")
(defvar *pea-signature-kind* 7473 "The nostr event kind of a pea signature (ours, not a NIP's).")
(defvar *pea-trusted-cache* nil)

(defun pea-trust-key (pubkey-hex) (pushnew (string-downcase pubkey-hex) *pea-trusted-keys* :test #'string=))
(defun pea-vouch (id) (pushnew id *pea-vouched* :test #'string=))

;; NIP-01's serialization: JSON, no whitespace, its escapes only
(defun %pea-json (x out)
  (cond ((stringp x)
         (write-char #\" out)
         (loop for c across x
               do (case c
                    (#\" (write-string "\\\"" out)) (#\\ (write-string "\\\\" out))
                    (#\Newline (write-string "\\n" out)) (#\Return (write-string "\\r" out))
                    (#\Tab (write-string "\\t" out)) (#\Backspace (write-string "\\b" out))
                    (#\Page (write-string "\\f" out))
                    (t (write-char c out))))
         (write-char #\" out))
        ((integerp x) (format out "~d" x))
        ((and (consp x) (eq (car x) :object))
         (write-char #\{ out)
         (loop for (k v) on (cdr x) by #'cddr for first = t then nil
               do (unless first (write-char #\, out)) (%pea-json k out) (write-char #\: out) (%pea-json v out))
         (write-char #\} out))
        ((listp x)
         (write-char #\[ out)
         (loop for e in x for first = t then nil
               do (unless first (write-char #\, out)) (%pea-json e out))
         (write-char #\] out))
        (t (error "pea: ~s in an event" x))))

(defun %pea-json-text (x) (with-output-to-string (o) (%pea-json x o)))

;; Just enough JSON to read an event back: objects, arrays, strings, integers.
(defun %pea-json-read (text)
  (let ((i 0) (n (length text)))
    (labels ((ws () (loop while (and (< i n) (member (char text i) '(#\Space #\Newline #\Return #\Tab))) do (incf i)))
             (val ()
               (ws)
               (when (>= i n) (error "pea: a short event"))
               (let ((c (char text i)))
                 (cond ((char= c #\") (str))
                       ((char= c #\[) (incf i) (ws)
                        (if (char= (char text i) #\]) (progn (incf i) nil)
                            (loop collect (val) do (ws)
                                  until (char= (char text i) #\]) do (expect #\,)
                                  finally (incf i))))
                       ((char= c #\{) (incf i) (ws)
                        (cons :object
                              (if (char= (char text i) #\}) (progn (incf i) nil)
                                  (loop append (let ((k (progn (ws) (str)))) (ws) (expect #\:) (list k (val)))
                                        do (ws) until (char= (char text i) #\}) do (expect #\,)
                                        finally (incf i)))))
                       ((or (digit-char-p c) (char= c #\-))
                        (let ((j i)) (incf i)
                          (loop while (and (< i n) (digit-char-p (char text i))) do (incf i))
                          (parse-integer text :start j :end i)))
                       (t (error "pea: ~s in an event" c)))))
             (expect (c) (ws) (unless (and (< i n) (char= (char text i) c)) (error "pea: a malformed event")) (incf i))
             (str ()
               (expect #\")
               (with-output-to-string (o)
                 (loop (let ((c (char text i))) (incf i)
                         (cond ((char= c #\") (return))
                               ((char= c #\\)
                                (let ((e (char text i))) (incf i)
                                  (write-char (case e (#\n #\Newline) (#\r #\Return) (#\t #\Tab)
                                                (#\b #\Backspace) (#\f #\Page) (t e))
                                              o)))
                               (t (write-char c o))))))))
      (prog1 (val) (ws) (unless (= i n) (error "pea: text after an event"))))))

(defun %pea-octets-of-hex (h)
  (let ((v (make-array (floor (length h) 2) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v) (setf (aref v i) (parse-integer h :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))

(defun %pea-event-id (pubkey created-at kind tags content)
  "NIP-01: the SHA-256 of [0,PUBKEY,CREATED-AT,KIND,TAGS,CONTENT]."
  (pea-sha256 (%pea-octets-of-string (%pea-json-text (list 0 pubkey created-at kind tags content)))))

(defun %pea-schnorr (name)
  (let ((p (find-package "SECP256K1-FAST.SCHNORR")))
    (and p (let ((s (find-symbol name p))) (and s (fboundp s) s)))))

(defun %pea-unix-time () (- (get-universal-time) 2208988800))

(defun pea-sign (source seckey &key (created-at (%pea-unix-time)) (aux nil))
  "The octets of SOURCE (octets or a PEA) with its signature by SECKEY (32
   octets) added: entry sig/<PUBKEY>, a NIP-01 event signing its :ID.  Needs
   secp256k1-fast.  AUX: BIP-340's 32 octets of auxiliary randomness."
  (let* ((pea (if (pea-p source) source (pea-from-octets source)))
         (sign (or (%pea-schnorr "SCHNORR-SIGN") (error "pea-sign: secp256k1-fast is not installed")))
         (pub (%pea-hex (funcall (%pea-schnorr "PUBKEY-XONLY") seckey)))
         (tags (list (list "pea" (pea-name pea)) (list "x" (pea-id pea))))
         (id (%pea-event-id pub created-at *pea-signature-kind* tags ""))
         (sig (%pea-hex (if aux (funcall sign seckey id aux) (funcall sign seckey id))))
         (event (list :object "id" (%pea-hex id) "pubkey" pub "created_at" created-at
                      "kind" *pea-signature-kind* "tags" tags "content" "" "sig" sig))
         (name (concatenate 'string "sig/" pub)))
    (pea-encode (cons (cons name (%pea-octets-of-string (%pea-json-text event)))
                      (remove name (pea-entries pea) :key #'car :test #'string=)))))

(defun %pea-signature-holds-p (pea name octets)
  "The x-only key that signed PEA in entry NAME, if its event is a good one."
  (ignore-errors
   (let* ((ev (cdr (%pea-json-read (%pea-string-of-octets octets))))
          (pub (%pea-getf ev "pubkey")) (tags (%pea-getf ev "tags")) (sig (%pea-getf ev "sig"))
          (verify (%pea-schnorr "SCHNORR-VERIFY")))
     (and verify (stringp pub) (= (length pub) 64) (stringp sig) (= (length sig) 128)
          (string= name (concatenate 'string "sig/" pub))
          (eql (%pea-getf ev "kind") *pea-signature-kind*)
          (integerp (%pea-getf ev "created_at"))
          (equal (%pea-getf ev "content") "")
          (member (list "x" (pea-id pea)) tags :test #'equal)
          (member (list "pea" (pea-name pea)) tags :test #'equal)
          (let ((id (%pea-event-id pub (%pea-getf ev "created_at") *pea-signature-kind* tags "")))
            (and (equal (%pea-getf ev "id") (%pea-hex id))
                 (funcall verify (%pea-octets-of-hex pub) id (%pea-octets-of-hex sig))
                 pub))))))

(defun %pea-getf (plist key) (loop for (k v) on plist by #'cddr when (equal k key) return v))

(defun pea-signers (pea)
  "The x-only keys (hex) whose signatures of PEA verify here."
  (let ((acc nil))
    (dolist (e (pea-places pea) (nreverse acc))
      (when (%pea-signature-entry-p (car e))
        (let ((k (%pea-signature-holds-p pea (car e) (cdr e))))
          (when k (push k acc)))))))

(defun pea-trusted-p (pea)
  "May PEA's compiled layers be used here?  (*PEA-TRUST*, *PEA-VOUCHED*,
   *PEA-TRUSTED-KEYS*.)  A signature is checked once a pea."
  (or (eq *pea-trust* :any)
      (and (member (pea-id pea) *pea-vouched* :test #'string=) t)
      (and *pea-trusted-keys*
           (progn
             (unless *pea-trusted-cache* (setq *pea-trusted-cache* (make-hash-table :test 'equal)))
             (multiple-value-bind (signers seen) (gethash (pea-id pea) *pea-trusted-cache*)
               (unless seen
                 (setq signers (pea-signers pea))
                 (setf (gethash (pea-id pea) *pea-trusted-cache*) signers))
               (and (intersection signers *pea-trusted-keys* :test #'string=) t))))))

;;; ------------------------------------------------------------------
;;; Loading
;;; ------------------------------------------------------------------

(defvar *pea-files* nil
  "Unpacked source path -> (PEA LAYERS RELPATH): the files a loaded pea may
   serve from a compiled layer.  An EQUAL hash table, made on first use.  A
   file leaves it when it is loaded: an entry holds its whole PEA, and an i386
   image (256 MB of live data at most) that kept 15 of them ran out of heap.")

(defvar *pea-stats* nil "(:layer N :source N) files loaded by PEA-LOAD.")

(defun %pea-getenv (name)
  ;; MODUS-INT's, not this package's %CLI-GETENV (never fbound): the fall
  ;; through to FIND-PACKAGE "UIOP" installed the whole deferred ASDF surface
  ;; first, 0.6 s on native i386, in every PEA-CACHE-DIRECTORY
  (cond ((let ((s (%pea-int "%CLI-GETENV"))) (and s (fboundp s)))
         (ignore-errors (funcall (%pea-int "%CLI-GETENV") name)))
        ((find-package "UIOP")
         (ignore-errors (funcall (find-symbol "GETENV" "UIOP") name)))))

(defun pea-cache-directory ()
  "Where peas unpack: $MODUS_PEA_DIR, else ~/.cache/modus/pea/."
  (let ((e (%pea-getenv "MODUS_PEA_DIR")))
    (if (and e (> (length e) 0))
        (%pea-dirstring e)
        (concatenate 'string (%pea-dirstring (namestring (user-homedir-pathname)))
                     ".cache/modus/pea/"))))

(defun %pea-safe-relpath-p (rel)
  "No absolute path, no .. step, no empty step: an entry cannot write outside
   the unpack directory."
  (and (> (length rel) 0)
       (char/= (char rel 0) #\/)
       (let ((start 0))
         (loop
           (let* ((end (or (position #\/ rel :start start) (length rel)))
                  (step (subseq rel start end)))
             (when (or (string= step "") (string= step ".") (string= step "..")
                       (find #\\ step))
               (return nil))
             (when (>= end (length rel)) (return t))
             (setq start (+ end 1)))))))

(defun pea-unpack (pea &optional (cache (pea-cache-directory)))
  "Unpack PEA's source layer, once, and return its directory.  The directory
   is NAME-ID/; a file named .complete is written last, so an unpack cut short
   is redone."
  (let* ((src (pea-source-layer pea))
         (root (getf src :root))
         (dir (concatenate 'string (%pea-dirstring cache)
                           (or (pea-name pea) "pea") "-" (or (pea-id pea) "noid") "/"))
         (marker (concatenate 'string dir ".complete")))
    (unless src (error "pea: no source layer"))
    (unless (probe-file marker)
      (dolist (rel (pea-layer-files pea src))
        (unless (%pea-safe-relpath-p rel)
          (error "pea: refusing to unpack ~s" rel))
        (%pea-write-file (concatenate 'string dir rel)
                         (pea-entry pea (concatenate 'string root rel))))
      (%pea-write-file marker (%pea-octets-of-string (or (pea-id pea) ""))))
    dir))

(defvar *pea-bodies* nil
  "While a format's :LOAD runs: the data of the entry with its file's packed functions, or NIL.")

(defun %pea-file-loader (path)
  "ASDF::*%FILE-LOADER*: load PATH from a compiled layer of the pea it came
   from, when one carries it and its format's handler takes it."
  (let* ((key (namestring path))
         (hit (and *pea-files* (gethash key *pea-files*))))
    (when hit
      ;; asked for once; a second load of the file reads its source, unless
      ;; PEA-INSTALL (so PEA-LOAD) has routed it again
      (remhash key *pea-files*)
      (destructuring-bind (pea layers rel) hit
        (dolist (l layers nil)
          (let ((octets (pea-entry pea (concatenate 'string (getf l :root) rel))))
            (when (and octets
                       (let ((*pea-bodies* (gethash (%pea-bodies-name (getf l :root) rel)
                                                    (pea-table pea))))
                         (funcall (getf (%pea-handler l) :load) octets key l)))
              (setf (getf *pea-stats* :layer) (+ 1 (or (getf *pea-stats* :layer) 0)))
              (return t))))))))

(defun %pea-chain-loader (previous)
  (lambda (path)
    (or (%pea-file-loader path)
        (and previous (funcall previous path))
        (progn (setf (getf *pea-stats* :source) (+ 1 (or (getf *pea-stats* :source) 0)))
               nil))))

(defun %pea-asdf-symbol (name)
  (or (and (find-package "ASDF") (find-symbol name "ASDF"))
      (error "pea: this image has no ASDF interface (~a)" name)))

(defun pea-install (pea &key (cache (pea-cache-directory)))
  "Unpack PEA, put its systems on ASDF's *CENTRAL-REGISTRY*, and route its
   files through its usable compiled layers.  Returns the unpack directory.
   Loads nothing: ASDF:LOAD-SYSTEM (or PEA-LOAD) does."
  (let* ((dir (pea-unpack pea cache))
         (layers (pea-usable-layers pea))
         (reg (%pea-asdf-symbol "*CENTRAL-REGISTRY*"))
         (hook (%pea-asdf-symbol "*%FILE-LOADER*")))
    (dolist (s (getf (pea-manifest pea) :systems))
      (let* ((asd (getf s :asd))
             (slash (position #\/ asd :from-end t))
             (d (concatenate 'string dir (if slash (subseq asd 0 (+ slash 1)) ""))))
        (unless (member d (symbol-value reg) :test #'equal)
          (setf (symbol-value reg) (cons d (symbol-value reg))))))
    (when layers
      (unless *pea-files* (setq *pea-files* (make-hash-table :test 'equal)))
      (let ((files nil))
        (dolist (l layers) (setq files (union files (pea-layer-files pea l) :test #'string=)))
        (dolist (rel files)
          (setf (gethash (concatenate 'string dir rel) *pea-files*)
                (list pea layers rel))))
      ;; once per image: the hook stays and answers NIL for paths no pea owns
      (unless (and (symbol-value hook) (get hook :pea))
        (setf (symbol-value hook) (%pea-chain-loader (symbol-value hook)))
        (setf (get hook :pea) t)))
    dir))

(defun pea-load (source &key systems (cache (pea-cache-directory)))
  "Load SOURCE (a pea file path, octets, or a PEA) and return its unpack
   directory.  SYSTEMS: which of its systems to load, else its :DEFAULT.
   CACHE: where to unpack (PEA-CACHE-DIRECTORY)."
  (let* ((pea (cond ((pea-p source) source)
                    ((typep source '(vector (unsigned-byte 8))) (pea-from-octets source))
                    (t (pea-read source))))
         (dir (pea-install pea :cache cache)))
    (%pea-call-in-order (%pea-struct-order pea)
                        (lambda ()
                          (dolist (s (or systems (getf (pea-manifest pea) :default)))
                            (funcall (%pea-asdf-symbol "LOAD-SYSTEM") s))))
    (pea-register pea)
    dir))

;;; THE ORDER OF SLOTS.  A library released again may have given a structure a new slot in the middle, and
;;; code compiled against the last release -- a running desk's open windows -- has the slots after it
;;; where they were.  So whoever makes the new pea gives PEA-MVM-LAYER the structures of the last one
;;; (its layer's :STRUCTS); old slots keep their places, new ones come after (compiler.lisp,
;;; *STRUCT-SLOT-ORDER*).  Where that is not the order the source has, the pea says so in its SOURCE
;;; layer, in +PEA-STRUCT-ORDER+, so its :SOURCE-ID covers it and an image that compiles the source
;;; lays the structures out as the compiled layers of this pea, and of those built against it, do.

(defparameter +pea-struct-order+ ".struct-order")

(defun %pea-struct-order (pea)
  "((PACKAGE NAME SLOT ...) ...) from PEA's source layer, or NIL."
  (let* ((l (pea-source-layer pea))
         (text (and l (assoc (concatenate 'string (getf l :root) +pea-struct-order+) (pea-places pea) :test #'string=)
                    (%pea-string-of-octets (pea-entry pea (concatenate 'string (getf l :root) +pea-struct-order+))))))
    (when text
      (let ((x (let ((*package* (find-package "KEYWORD")) (*read-eval* nil) (*read-base* 10)) (read-from-string text))))
        (%pea-check-manifest-datum x)
        x))))

(defun %pea-call-in-order (order thunk)
  "THUNK's values, with structures' slots in ORDER while it loads.  An image from before
   *STRUCT-SLOT-ORDER* cannot: an error, where there is an order to keep."
  (let ((s (%pea-int "*STRUCT-SLOT-ORDER*")))
    (cond ((null order) (funcall thunk))
          ((not (and s (boundp s))) (error "pea: this image cannot keep the order of slots a pea asks for"))
          (t (let ((was (symbol-value s)))
               (setf (symbol-value s) order)
               (unwind-protect (funcall thunk) (setf (symbol-value s) was)))))))

(defun pea-describe (source &optional (out *standard-output*))
  "Print a pea's manifest and its entries."
  (let ((pea (if (pea-p source) source (pea-read source))))
    (write-string (%pea-manifest-text (pea-manifest pea)) out)
    (dolist (l (pea-layers pea))
      (format out "~&layer ~a ~a~@[ ~a~]: ~d files~@[ (usable here)~]~%"
              (getf l :kind) (getf l :root) (getf l :format)
              (length (pea-layer-files pea l))
              (and (not (eq (getf l :kind) :source))
                   (member l (pea-usable-layers pea) :test #'eq))))
    pea))

;;; ------------------------------------------------------------------
;;; The "mvm" format: MVM bytecode records (mvm/fasl.lisp, PORTABLE RECORDS).
;;;
;;; A layer is one bytecode CLASS (FASL-PORTABLE-CLASS: the compiler's target
;;; constants, the layout values bytecode inlines, the codegen switches), and
;;; is used only by an image whose class is EQUAL -- whatever its CPU: hosted
;;; arm32, i386, riscv32 and m68k, and bare arm32 boards, compile to the same
;;; bytes.  A file's entry is the record of loading it: per toplevel form a
;;; module or the form's source span, replayed by the image's own loader.
;;;
;;; READ-TIME DEPENDENCE.  The record is what the WRITER read.  A file that
;;; asks the reader about the image (#+ / #-) or runs code while reading (#.)
;;; carries the writer's *FEATURES*, and loads from its record only where
;;; *FEATURES* are the same; elsewhere from source.
;;; ------------------------------------------------------------------

(defun %pea-int-call (name &rest args)
  (let ((s (%pea-int name)))
    (unless (and s (fboundp s)) (error "pea: this image has no ~a" name))
    (apply s args)))

(defun pea-image-class (&optional (portable t))
  "This image's MVM bytecode class, or NIL off modus.  PORTABLE: the class of
   its portable-shape code (what PEA-MVM-LAYER makes), which does not name the
   FPU or the byte order; NIL: of its own code."
  (let ((s (%pea-int "FASL-PORTABLE-CLASS")))
    (and s (fboundp s) (funcall s portable))))

;;; WHAT A LAYER NEEDS OF THE IMAGE.  A record is a compiler's output, and any
;;; image whose runtime still offers what that output uses can run it: a newer
;;; compiler that emits better code does not make older code wrong.  So a layer
;;; lists its :NEEDS -- the runtime functions the compiler put calls to
;;; (%CHECKED-LT, %FUNCALL-IC-2 ...), the runtime's own variables, and the
;;; opcodes -- and is used where all of them exist.  The list is short: about 50
;;; functions, 20 symbols and 100 opcodes over every library in the org.
;;; Names a source file spells itself (CL's, UIOP's) are not in it: the source
;;; would want them too.
;;;
;;; What the list cannot see is a changed MEANING: an opcode, a helper's
;;; arguments, a structure's layout, or a name DEFSTRUCT or CLOS derives, which
;;; replayed callers and definitions read from source must agree on (modus
;;; 3cc16ae6 changed one).  Such a change raises %FASL-PORTABLE-ABI (mvm/fasl.lisp)
;;; BY HAND; the class carries it, so every older layer is then declined.
;;; test/pea-old.sh is the guard: layers written by older compilers, kept in
;;; test/pea-old/, run on this one.  When it fails, keep the old meaning or
;;; raise the number.
;;;
;;; THE FINGERPRINT.  A layer with no :NEEDS (written before 2026-12-23) is used
;;; only on an image whose compiler makes the same code of a fixed probe text, in
;;; the portable shape.  Layers still record it, as "modus" in :BUILT-AGAINST: it
;;; says which compiler wrote them, and images from before :NEEDS go by it.

(defun %pea-codegen-probe-text ()
  "The probe: a file of the forms whose expansions callers inline."
  "(in-package \"%PEA-CODEGEN-PROBE\")
(defvar *v* 0)
(defparameter *p* (list 1 2 3))
(defconstant +k+ 7)
(defstruct (pt (:constructor make-pt (x &optional (y (* x 2)))))
  (x 0 :type fixnum) (y 0) (tag (list :a *v*)) (vec (make-array 4 :initial-element 0)))
(defstruct (pt3 (:include pt) (:copier nil)) (z (cons 1 2) :read-only t))
(defstruct (bw (:constructor %make-bw))
  (out (make-array 4 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0)) (acc 0))
(defstruct kw (a (list 1)) (b 2))
(defun fresh () (list (%make-bw) (make-kw) (make-kw :b 3) (make-pt3)))
(defun use-pt (a) (let ((p (make-pt a)) (q (make-pt3 :x 1)))
  (incf (pt-x p)) (push a (pt-tag p)) (setf (aref (pt-vec p) 1) (pt3-z q))
  (values (pt-p q) (copy-pt p) (pt-y p))))
(declaim (inline twice))
(defun twice (x) (* 2 x))
(defun calls (x &optional (o 1) &rest r &key (k +k+) &allow-other-keys)
  (list (twice x) o r k (funcall #'twice o) (apply #'+ x r)))
(defun places (h l v)
  (setf (gethash :a h) 1) (incf (gethash :b h 0)) (push 1 (getf l :p)) (pop (cdr l))
  (rotatef (svref v 0) (svref v 1)) (shiftf (car l) 2) (decf *v* 3) l)
(defun loops (l)
  (loop for x in l for i from 0 when (oddp x) collect (* x i) into odd
        else sum x into even finally (return (values odd even)))
  (loop for (a . b) on l by #'cddr maximize a)
  (loop for k being the hash-keys of (make-hash-table) using (hash-value v) count v)
  (dotimes (i 3) (dolist (x l) (when (eql x i) (return)))) (do ((i 0 (1+ i))) ((> i 2) i)))
(defun control (f)
  (handler-case (funcall f) (type-error (e) (list :te e)) (error () :err) (:no-error (v) v))
  (handler-bind ((warning #'muffle-warning)) (warn \"w\"))
  (restart-case (funcall f) (use (v) v))
  (catch :t (unwind-protect (throw :t 1) (setq *v* 2)))
  (block b (tagbody top (when (> *v* 9) (return-from b *v*)) (incf *v*) (go top))))
(defun binds (l)
  (multiple-value-bind (q r) (floor 7 2) (destructuring-bind (a &optional (b 2) &key c) l
    (let ((*v* q)) (flet ((f (x) (+ x r))) (labels ((g (n) (if (< n 1) 0 (g (1- n)))))
      (list a b c (f *v*) (g 3) (lambda () (setq r a)))))))))
(defun dispatch (x)
  (list (case x (1 :one) ((2 3) :few) (t :many)) (typecase x (fixnum :f) (string :s) (t :o))
        (ecase x (1 1) (2 2)) (cond ((consp x) (car x)) (t x)) (and x (or x 1)) (when x (unless x 1))))
(defun data (s)
  (list (format nil \"~a-~d~%\" s 1) (with-output-to-string (o) (write-string s o))
        (concatenate 'string s \"x\") (char s 0) (coerce 1/3 'double-float) (* 1.5 2) (expt 2 70)
        (map 'vector #'1+ '(1 2)) (sort (list 3 1 2) #'<) (assoc :a '((:a . 1))) #(1 2) \"lit\" #\\a))
(defgeneric area (s) (:method ((s pt)) (pt-x s)))
(defclass shape () ((n :initarg :n :accessor shape-n :initform (list 1))))
(defclass sq (shape) ((side :initarg :side :reader side)))
(defmethod area ((s sq)) (* (side s) (call-next-method)))
(defmethod area :around ((s shape)) (or (call-next-method) 0))
(defun clos (s) (with-slots (n) s (setf (shape-n s) (list n)) (make-instance 'sq :side 2 :n 1)))
(define-condition probe-error (error) ((what :initarg :what :reader probe-what)))
(defmacro with-v ((var) &body b) `(let ((,var *v*)) ,@b))
(defun uses-macro () (with-v (q) (signal 'probe-error :what q)))
(defun allocs (n)
  (list (make-array n) (make-array n :initial-element n) (make-string n) (make-list n)
        (make-array n :element-type '(unsigned-byte 8))
        (make-array n :element-type 'single-float) (make-array (list n 2))))
(defun accesses (a i v s)
  (declare (type (simple-array (unsigned-byte 8) (*)) v) (type simple-string s))
  (setf (aref a i) (aref v i) (aref v i) 1 (svref a i) (schar s i) (char s i) #\\b (elt a i) 2)
  (list (length a) (length v) (subseq a i) (replace v v :start1 i) (fill v 0)))
(defun types (x)
  (list (typep x '(simple-array (unsigned-byte 8) (*))) (typep x 'simple-vector) (typep x '(integer 0 9))
        (stringp x) (vectorp x) (arrayp x) (the fixnum x)))
")

(defvar *pea-codegen-fingerprint* nil)

(defun %pea-codegen-cache-file ()
  "Where this build's fingerprint is kept between runs, or NIL: named by the
   FASL cache's build key, a hash of the compiler's source and the build's
   configuration -- and by the probe's text, this file's: what can change the
   fingerprint (the class carries the fingerprint itself, never this key).  The probe is 1.7 G instructions on
   hosted arm32: more than loading a small library's layer."
  (ignore-errors
   (let ((key (%pea-int-call "%FASL-BUILD-KEY")))
     (and (stringp key) (> (length key) 0)
          (concatenate 'string (pea-cache-directory) "codegen/" key "-"
                       (%pea-int-call "%FASL-HASH-STRING" (%pea-codegen-probe-text)))))))

(defun %pea-codegen-fingerprint ()
  "The hash of this image's portable-shape compile of the probe: computed once
   per build (kept in the pea cache directory where there is one, else once
   per process), in a fresh package, deleted after."
  (or *pea-codegen-fingerprint*
      (setq *pea-codegen-fingerprint*
            (let ((file (%pea-codegen-cache-file)))
              (or (and file
                       (ignore-errors
                        (with-open-file (s file :if-does-not-exist nil)
                          (and s (let ((l (read-line s nil nil)))
                                   (and l (> (length l) 0) l))))))
                  (let ((fp (%pea-codegen-fingerprint-1)))
                    (when (and file (not (equal fp "none")))
                      (ignore-errors
                       (ensure-directories-exist file)
                       (with-open-file (s file :direction :output :if-exists :supersede)
                         (write-line fp s))))
                    fp))))))

(defun %pea-codegen-fingerprint-1 ()
  (let ((capture (%pea-int "*FASL-CAPTURE*"))
        (shape (%pea-int "*MVM-PORTABLE-SHAPE*"))
        (text (%pea-codegen-probe-text))
        (cell (list nil)))
    (if (not (and capture shape))
        "none"
        (progn
          (when (find-package "%PEA-CODEGEN-PROBE")
            (delete-package "%PEA-CODEGEN-PROBE"))
          (make-package "%PEA-CODEGEN-PROBE" :use '("COMMON-LISP"))
          (unwind-protect
               (let ((*gensym-counter* 1))
                 (setf (symbol-value capture) cell)
                 (progv (list shape) (list t)
                   (handler-bind ((warning #'muffle-warning))
                     (%pea-eval-source text "pea-codegen-probe"))))
            (setf (symbol-value capture) nil)
            (delete-package "%PEA-CODEGEN-PROBE"))
          ;; not recorded (MODUS_FASL=0): "none" matches no layer, so they read source
          (let ((rec (car (car cell))))
            (if (null rec)
                "none"
                ;; the image's own hash (a runtime loop here is
                ;; interpreted: 70 KB of it cost most of a second)
                (%pea-int-call "%FASL-HASH-STRING"
                               (map 'string #'code-char
                                    (%pea-int-call "%FASL-ENCODE" (cdr rec))))))))))

(defun %pea-feature-names ()
  (sort (mapcar (lambda (f) (if (symbolp f) (symbol-name f) (princ-to-string f))) *features*)
        #'string<))

(defun %pea-read-time-dependent-p (text)
  (or (search "#+" text) (search "#-" text) (search "#." text)))

(defun %pea-class-tag (class)
  "A short, readable layer root for CLASS: word size, byte order, float,
   W32, and a hash of the whole class."
  (format nil "mvm/~d~a~a~a-~a/"
          (or (getf class :fixnum-bits) 0)
          (case (getf class :big-endian) (1 "be") (0 "le") (t ""))
          (if (eql (getf class :soft-float) 1) "-sf" "")
          (if (eql (getf class :w32) 1) "-w32" "")
          (subseq (let ((st (%pea-hash-state)))
                    (%pea-hash-hex (%pea-hash-update st (%pea-octets-of-string
                                                         (with-output-to-string (o) (%pea-print class o))))))
                  0 8)))

(defun %pea-mvm-accept (layer)
  (let ((here (pea-image-class (eq (getf (getf layer :class) :shape) :portable)))
        (against (getf layer :built-against)) (needs (getf layer :needs)))
    (and here (equal (getf layer :class) here)
         ;; an image whose threads swap logged bindings (the PowerPC Mac) runs only code that logs
         (or (getf layer :logs-bindings) (not (%pea-image-logs-bindings-p)))
         (if needs
             (and (%pea-built-against-holds-p against :compiler nil)
                  (null (pea-missing-needs needs)))
             (%pea-built-against-holds-p against)))))

(defun %pea-image-logs-bindings-p ()
  (eql (ignore-errors (%pea-int-call "HOSTED-LAYOUT" :co-log 0)) 1))

(defun %pea-runtime-fn-p (name)
  (or (%pea-int-call "%MVM-RESOLVE-RUNTIME-FN" name)
      (let ((s (find-symbol name "MODUS-INT"))) (and s (fboundp s)))))

(defun pea-missing-needs (needs)
  "What of a layer's :NEEDS this image lacks: a list of names and opcodes, NIL when it has all."
  (let ((ops (symbol-value (%pea-int "*OPCODE-TABLE*"))))
    (append (remove-if #'%pea-runtime-fn-p (getf needs :functions))
            (remove-if (lambda (n) (let ((s (find-symbol n "MODUS-INT"))) (and s (boundp s))))
                       (getf needs :variables))
            (remove-if (lambda (op) (gethash op ops)) (getf needs :opcodes)))))

(defun %pea-collect-needs (entries before fns vars ops defined)
  "Add what ENTRIES -- one file's records -- need of the image to the tables FNS, VARS and OPS.
   BEFORE holds the runtime's function names as they were before the library loaded.  DEFINED gains the
   functions ENTRIES make: a library that brings its own of a runtime function's name needs none."
  (let ((int (find-package "MODUS-INT")) (cl (find-package "COMMON-LISP")))
    (labels ((variables (x depth)
               (cond ((null x) nil)
                     ((> depth 60) nil)
                     ((symbolp x) (when (and (eq (symbol-package x) int) (boundp x))
                                    (setf (gethash (symbol-name x) vars) t)))
                     ((consp x) (loop while (consp x) do (variables (pop x) (+ depth 1)))
                                (variables x (+ depth 1)))
                     ((simple-vector-p x) (dotimes (i (length x)) (variables (svref x i) (+ depth 1)))))))
      (dolist (e entries)
        (let ((bytes (and (consp e) (find-if (lambda (x) (typep x '(vector (unsigned-byte 8)))) e))))
          (when bytes                   ; none: a form kept as source
            (let ((rec (%pea-int-call "%FASL-DECODE" bytes)))
              (variables (nth 9 rec) 0) ; constants
              (variables (nth 10 rec) 0) ; compile-time effects
              (dolist (n (let ((names (nth 7 rec))) (and (consp names) names)))
                (when (stringp n)
                  (setf (gethash (if (eql 0 (search "MODUS-INT::" n)) (subseq n 11) n) defined) t)))
              (dolist (c (nth 5 rec))   ; runtime calls, by name
                (let ((n (cdr c)))
                  ;; a runtime function's name can carry the runtime's package
                  (when (and (stringp n) (eql 0 (search "MODUS-INT::" n))) (setq n (subseq n 11)))
                  (when (and (stringp n) (gethash n before) (not (search "::" n))
                             (not (find-symbol n cl)))
                    (setf (gethash n fns) t))))
              (%pea-int-call "%FASL-WALK-BC" (nth 1 rec)
                             (lambda (op operands np)
                               (declare (ignore operands np))
                               (setf (gethash op ops) t))))))))))

(defun %pea-pack-entries (entries fns)
  "ENTRIES -- one file's records -- with each DEFUN's module packed by itself, for an image to
   leave packed until it is called (mvm/fasl.lisp, PACKED DEFUNS).  FNS gains the function an
   image must have to read them: one before it reads the pea's source."
  (let ((pack (%pea-int "%FASL-PACK-MODULE")))
    (if (not (and pack (fboundp pack)))
        entries
        (mapcar (lambda (e)
                  (let ((m (and (nth 2 e) (funcall pack (nth 2 e) #'%pea-lz-compress))))
                    (cond ((consp m)
                           (setf (gethash "%FASL-PACK-MODULE" fns) t)
                           (list* (first e) (second e) m (cdddr e)))
                          (t e))))
                entries))))

(defun %pea-keys (table predicate)
  (sort (loop for k being the hash-keys of table collect k) predicate))

(defun %pea-slurp-text (path)
  (%pea-int-call "%IT-SLURP-TEXT" path))

(defun %pea-eval-source (text tag)
  "Load TEXT the way the ASDF interface loads a component file, read errors
   included."
  (let ((before (%pea-int-call "%IT-READ-ERRORS"))
        (file (and (stringp tag) (probe-file tag))))
    ;; A #. form may read a file beside its source (cl-mustache's version
    ;; file), so the load pathnames name this file, as LOAD would.
    (if file
        (let ((*load-pathname* (pathname tag)) (*load-truename* file))
          (%pea-int-call "%IT-EVAL-SOURCE" text tag))
        (%pea-int-call "%IT-EVAL-SOURCE" text tag))
    (unless (= before (%pea-int-call "%IT-READ-ERRORS"))
      (error "pea: a form in ~a could not be read (the reader error is printed above)" tag))))

(defun %pea-evaluable-p (form)
  "Can this image evaluate FORM?  One whose compiler is a module, with nothing to load it, runs the
   plain forms only (mvm/toplevel-walk.lisp)."
  (let ((ready (%pea-int "%COMPILER-READY-P")) (loader (%pea-int "*COMPILER-LOADER*")))
    (or (null ready) (not (fboundp ready)) (and (funcall ready) t)
        (and loader (boundp loader) (symbol-value loader) t)
        (and (%pea-int-call "%EVAL-SIMPLE-P" form 0) t)
        (and (nth-value 1 (%pea-int-call "%TW-PREP-TOP" form)) t))))

(defun %pea-conditionals-hold-p (log)
  "Would reading the file here make the same #+ / #- choices and #. values
   LOG (a file's *READ-CONDITIONAL-LOG*, in reading order) records?  A #.
   that signals here -- a package or function an earlier form of the same
   file makes -- answers no, and the file is read from source.  One that only a
   compiler could evaluate, in an image that has none, is taken to hold: the layer
   is of this image's class, and built against what is installed here."
  (let ((featurep (%pea-int "%FEATURE-PRESENT-P")))
    (dolist (e log t)
      (unless (handler-case
                  (ecase (first e)
                    (:feature (eq (and (funcall featurep (second e)) t) (third e)))
                    (:eval (or (not (%pea-evaluable-p (second e)))
                               (equal (let ((*read-eval* t)) (eval (second e))) (third e)))))
                (error () nil))
        (return nil)))))

(defun %pea-read-time-holds-p (read-time layer)
  "May a record whose read-time dependence is READ-TIME be used here?  NIL
   (plain text), a log of its reader conditionals (record 2), or T --
   read-time dependent and not logged: only where *FEATURES* are the writer's."
  (cond ((null read-time) t)
        ((consp read-time) (%pea-conditionals-hold-p read-time))
        (t (equal (getf layer :features) (%pea-feature-names)))))

(defun %pea-names-new-package-p (tree packages)
  "Does TREE (a read-time log) hold a symbol whose package is not in PACKAGES?"
  (let ((n 0))
    (labels ((walk (x)
               (when (> (incf n) 100000) (return-from %pea-names-new-package-p t))
               (cond ((and (symbolp x) x (symbol-package x))
                      (unless (member (symbol-package x) packages)
                        (return-from %pea-names-new-package-p t)))
                     ((consp x) (walk (car x)) (walk (cdr x)))
                     ((and (vectorp x) (not (stringp x))) (map nil #'walk x)))))
      (walk tree)
      nil)))

(defun %pea-place-bodies (entries bodies)
  "ENTRIES with each packed module's octets, which its record gives as (START . LENGTH) in
   BODIES: a copy, or -- when BODIES is a place whose octets are stored as they are -- where they
   can be read, (READ POSITION . LENGTH), for the image to read at the function's first call."
  (let ((in-place (and (consp bodies) (eql (second bodies) 0)))
        (octets nil))
    (dolist (e entries entries)
      (let ((m (nth 2 e)))
        (when (and (consp m) (consp (nth 4 m)))
          (let ((start (car (nth 4 m))) (len (cdr (nth 4 m))))
            (unless bodies (error "pea: a layer without its packed functions"))
            (setf (nth 4 m)
                  (if in-place
                      (progn
                        (when (> (+ start len) (fourth bodies)) (error "pea: packed function out of range"))
                        (list* (first bodies) (+ (third bodies) start) len))
                      (subseq (or octets (setq octets (%pea-data bodies))) start (+ start len))))))))))

(defun %pea-split-bodies (entries)
  "ENTRIES with each packed module's octets replaced by (START . LENGTH), and those octets one
   after another; NIL when there are none."
  (let ((bodies nil) (n 0))
    (dolist (e entries)
      (let ((m (nth 2 e)))
        (when (consp m)
          (let ((o (nth 4 m)))
            (push o bodies)
            (setf (nth 4 m) (cons n (length o)))
            (setq n (+ n (length o)))))))
    (values entries
            (when bodies
              (let ((all (make-array n :element-type '(unsigned-byte 8))) (p n))
                (dolist (o bodies all)
                  (setq p (- p (length o)))
                  (replace all o :start1 p)))))))

(defun %pea-mvm-record (octets path &optional (bodies *pea-bodies*))
  ;; NIL when it cannot be decoded here yet (a symbol in a package not yet
  ;; made, from a writer before %PEA-NAMES-NEW-PACKAGE-P): the file is read
  ;; from source
  (let ((rec (catch (%pea-int "%FASL-REJECT") (%pea-int-call "%FASL-DECODE" octets))))
    (unless (consp rec) (return-from %pea-mvm-record nil))
    (unless (and (consp rec) (eq (first rec) :pea-mvm) (member (second rec) '(1 2)))
      (error "pea: ~a: not an mvm record" path))
    (%pea-place-bodies (fourth rec) bodies)
    rec))

(defun %pea-mvm-record-hash (octets path)
  "The text hash of the mvm record OCTETS, decoding only its head -- (:PEA-MVM
   VERSION HASH ...): the rest names symbols whose packages may not exist yet."
  (let ((cur (cons octets 0)) (unint (list nil)))
    (unless (eql (%pea-int-call "%FD-BYTE" cur) 7)
      (error "pea: ~a: not an mvm record" path))
    (%pea-int-call "%FD-UINT" cur)
    (let* ((tag (%pea-int-call "%FASL-DEC" cur unint))
           (version (%pea-int-call "%FASL-DEC" cur unint))
           (hash (%pea-int-call "%FASL-DEC" cur unint)))
      (unless (and (eq tag :pea-mvm) (member version '(1 2)) hash)
        (error "pea: ~a: not an mvm record" path))
      hash)))

(defun pea-preload (source)
  "Read the bytecode layers of SOURCE (a pea path, octets, or a PEA) this image
   can use into memory, keyed by each file's text: from then on whatever loads
   a file with that text -- LOAD, ASDF, INSTALL-TARBALL-FROM-BYTES -- replays
   its record (mvm/fasl.lisp *FASL-SUPPLY-TABLE*), and any other text reads
   its source.  For a machine with no files to unpack a pea to: a bare board
   installing a tarball.  Unpacks nothing and loads nothing.  A record is
   decoded when its file loads, not here: it names symbols of packages the
   system's own files make.  One whose reader conditionals do not hold here
   reads its source then.  Returns (:FILES N).  PEA-PRELOAD-CLEAR drops the
   table (before saving a core)."
  (list :files (%pea-preload (cond ((pea-p source) source)
                                   ((typep source '(vector (unsigned-byte 8))) (pea-from-octets source))
                                   (t (pea-read source)))
                             (lambda (hash) (declare (ignore hash))))))

(defun %pea-preload (pea added)
  "PEA-PRELOAD's work: the number of files.  ADDED is called with each text's hash that this
   put in the table."
  (let* ((tsym (or (%pea-int "*FASL-SUPPLY-TABLE*")
                   (error "pea: this image cannot replay a preloaded layer")))
         (n 0))
    (unless (symbol-value tsym)
      (setf (symbol-value tsym) (make-hash-table :test 'equal)))
    (dolist (l (pea-usable-layers pea))
      (when (equal (getf l :format) "mvm")
        (dolist (rel (pea-layer-files pea l))
          (let* ((path (concatenate 'string (getf l :root) rel))
                 ;; its octets, or where they are: of a pea left in place, read again when wanted
                 (data (gethash path (pea-table pea)))
                 (bodies (gethash (%pea-bodies-name (getf l :root) rel) (pea-table pea)))
                 (hash (%pea-mvm-record-hash (%pea-data data) path)))
            (unless (gethash hash (symbol-value tsym))
              (funcall added hash)
              (setf (gethash hash (symbol-value tsym))
                    (let ((layer l))
                      (lambda ()
                        (let ((rec (%pea-mvm-record (%pea-data data) path bodies)))
                          (and rec
                               (destructuring-bind (hash entries read-time) (cddr rec)
                                 (declare (ignore hash))
                                 (and (%pea-read-time-holds-p read-time layer) entries))))))))
            (setq n (+ n 1))))))
    n))

(defun pea-preload-clear ()
  (let ((tsym (%pea-int "*FASL-SUPPLY-TABLE*")))
    (when tsym (setf (symbol-value tsym) nil))))

(defun %pea-mvm-load (octets path layer)
  (let* ((rec (or (%pea-mvm-record octets path)
                  (return-from %pea-mvm-load nil)))
         (supplied (%pea-int "*FASL-SUPPLIED*")))
    ;; READ-TIME: NIL (plain text), a log of its reader conditionals (record
    ;; 2), or T -- read-time dependent and not logged: only where *FEATURES*
    ;; are the writer's
    (destructuring-bind (hash entries read-time) (cddr rec)
      (unless (%pea-read-time-holds-p read-time layer)
        (return-from %pea-mvm-load nil))
      (let ((text (%pea-slurp-text path)))
        ;; the record is of THIS text, or the loader ignores it and reads source
        (setf (symbol-value supplied) (cons hash entries))
        (unwind-protect (%pea-eval-source text path)
          (setf (symbol-value supplied) nil))
        t))))

(defun %pea-runtime-names ()
  "A table whose keys name the functions this image finds by a bare name."
  (let ((h (make-hash-table :test 'equal)))
   (maphash (lambda (k v) (declare (ignore v)) (setf (gethash k h) t))
            (symbol-value (%pea-int "*SYMBOL-FUNCTION-TABLE*")))
   h))

(defvar *pea-runtime-names* nil
  "Set by whoever writes several peas in one image, before it loads any (PEA-NOTE-RUNTIME): the runtime's own.  Without
   it a layer's :NEEDS also lists what COMMON-LISP-USER functions of the peas before it are called; :BUILT-AGAINST
   answers for those, and an image that does not find them by name, as while a core is built, declined the layer.")
(defun %pea-runtime-variables ()
  "The same for the variables of the runtime's own package that have a value here."
  (let ((h (make-hash-table :test 'equal)))
    (do-symbols (s (find-package "MODUS-INT") h)
      (when (boundp s) (setf (gethash (symbol-name s) h) t)))))
(defvar *pea-runtime-variables* nil "As *PEA-RUNTIME-NAMES*, for variables: a library may be written in the runtime's package.")
(defun pea-note-runtime ()
  (setq *pea-runtime-names* (%pea-runtime-names) *pea-runtime-variables* (%pea-runtime-variables))
  ;; this file is loaded by now, and is not the runtime: an image being made may have it later
  (dolist (n (%pea-keys *pea-runtime-names* #'string<))
    (when (or (eql 0 (search "PEA-" n)) (eql 0 (search "%PEA-" n))) (remhash n *pea-runtime-names*)))
  t)

(defun %pea-names-in-runtime-p (name text)
  "Does TEXT spell MODUS-INT::NAME (both in lower case), whole?"
  (let ((full (concatenate 'string "modus-int::" name)) (at 0))
    (loop
      (let ((k (search full text :start2 at)))
        (unless k (return nil))
        (let ((e (+ k (length full))))
          (when (or (= e (length text)) (find (char text e) " ()'`,\"; 	
")) (return t))
          (setq at e))))))

(defun %pea-recorder (portable &key own-text)
  "Two functions.  The first, of (LOAD NAME), calls LOAD, a function that loads one
   text or more, and records them: each becomes a layer file, called what (NAME HASH) returns.
   TEXT: only that one does.  The second, of (AGAINST), returns the bytecode layer of all
   that was recorded, as PEA-BUILD's :LAYERS takes it.  OWN-TEXT: what is recorded is the
   image's own, so it does not need what it says itself: variables it has in the runtime's own
   package, functions it calls by name.  An image has that text, and what it lacks for running it
   from source it lacks here too, until it is called: hosted riscv32 has no sockets."
  (let* ((class (or (pea-image-class portable) (error "pea: not a modus image")))
         (capture (%pea-int "*FASL-CAPTURE*"))
         (shape (or (%pea-int "*MVM-PORTABLE-SHAPE*")
                    (error "pea: this image has no portable shape")))
         (rlog (%pea-int "*READ-CONDITIONAL-LOG*"))
         (fns (make-hash-table :test 'equal)) (vars (make-hash-table :test 'equal))
         (ops (make-hash-table))
         (before (or *pea-runtime-names* (%pea-runtime-names)))
         ;; what a file makes in the runtime's package itself is not what it needs of the runtime
         (bound (or *pea-runtime-variables* (%pea-runtime-variables)))
         (defined (make-hash-table :test 'equal))
         (files nil) (sensitive nil))
    (values
     (lambda (load name &key text)
       (let ((cell (list nil)) (lcell (list nil)) (n 0)
             (hash-wanted (and text (%pea-int-call "%FASL-HASH-STRING" text)))
             (pkgs (%pea-packages)))
         (setf (symbol-value capture) cell)
         (unwind-protect (progv (if rlog (list shape rlog) (list shape))
                                (list (and portable t) lcell)
                           (funcall load))
           (setf (symbol-value capture) nil))
         (let* ((logged (and rlog (reverse (car lcell))))
                ;; the log, when it encodes; else T: features must match
                ;; A log naming a package this file makes (quri's #. yields
                ;; QURI.ENCODE::BYTE) could not be decoded before the file
                ;; runs: then T, features must match
                (rtd (cond ((and logged (%pea-names-new-package-p logged pkgs)) t)
                           (logged
                            (if (ignore-errors (%pea-int-call "%FASL-ENCODE" logged)) logged t))
                           ((and (not rlog) (or (null text) (%pea-read-time-dependent-p text))) t))))
           (dolist (rec (reverse (car cell)))
             (let ((hash (car rec)))
               (when (or (null hash-wanted) (equal hash hash-wanted))
                 (incf n)
                 (when (eq rtd t) (setq sensitive t))
                 (let ((mine (make-hash-table :test 'equal))
                       (low (and text (not own-text) (search "modus-int::" text :test #'char-equal) (string-downcase text))))
                   (%pea-collect-needs (cdr rec) before mine vars ops defined)
                   ;; A function of the runtime's that the file calls by its full name is the file's own
                   ;; affair, as in a text of the image's: its source calls it too, behind an FBOUNDP or
                   ;; not, and an image without it (a desk, of a hosted image's) runs the rest of either
                   (maphash (lambda (f v)
                              (unless (and low (%pea-names-in-runtime-p (string-downcase f) low))
                                (setf (gethash f fns) v)))
                            mine))
                 (let ((own (and own-text (cdr (assoc hash (cdr cell) :test #'equal)))))
                   (when own
                     (setq own (string-downcase own))
                     (dolist (f (%pea-keys fns #'string<))
                       (when (search (string-downcase f) own) (remhash f fns)))))
                 (multiple-value-bind (entries bodies)
                     (%pea-split-bodies (%pea-pack-entries (cdr rec) fns))
                   (let ((rel (funcall name hash)))
                     (push (cons rel (%pea-int-call "%FASL-ENCODE"
                                                    (list :pea-mvm 2 hash entries rtd)))
                           files)
                     (when bodies (push (cons (%pea-bodies-name "" rel) bodies) files)))))))
           n)))
     (lambda (against)
       (dolist (v (%pea-keys vars #'string<)) (unless (gethash v bound) (remhash v vars)))
       (dolist (f (%pea-keys fns #'string<)) (when (gethash f defined) (remhash f fns)))
       (cons (append (list :kind :bytecode :format "mvm" :root (%pea-class-tag class) :class class
                           :built-against against
                           ;; FP-SPILL / FP-RELOAD (#xFC, #xFD): every image lists them, but the x86-64
                           ;; translator has them only where this function exists
                           :needs (list :functions (progn
                                                     (when (or (gethash #xFC ops) (gethash #xFD ops))
                                                       (setf (gethash "%FP-SPILL-TRANSLATED-P" fns) t))
                                                     (%pea-keys fns #'string<))
                                        :variables (%pea-keys vars #'string<)
                                        :opcodes (%pea-keys ops #'<)))
                     ;; compiler.lisp %CO-LOG-P: every 32-bit portable layer does
                     (and portable (<= (getf class :fixnum-bits) 32) (list :logs-bindings 1))
                     (and sensitive (list :features (%pea-feature-names))))
             (nreverse files))))))

(defun %pea-packages ()
  "The packages there are.  Not LIST-ALL-PACKAGES: it makes the ones still to come (SB-*, ASDF)."
  (copy-list (symbol-value (%pea-int "*ALL-PACKAGES*"))))

(defun %pea-with-own-tags (name thunk)
  "Call THUNK, which compiles the library NAME, with its non-local exits numbered from its own place
   (%NLX-TAGS-OF): the same octets whatever this image compiled before."
  (let ((of (%pea-int "%NLX-TAGS-OF"))
        (counters (mapcar #'%pea-int '("*NONLOCAL-BLOCK-TAG-COUNTER*" "*NONLOCAL-TAGBODY-TAG-COUNTER*"))))
    (if (and of (fboundp of))
        (let ((saved (mapcar #'symbol-value counters)))
          (unwind-protect
               (progn (dolist (c counters) (setf (symbol-value c) (funcall of name)))
                      (funcall thunk))
            (mapc (lambda (c v) (setf (symbol-value c) v)) counters saved)))
        (funcall thunk))))

(defun pea-mvm-layer (root systems &key (portable t) depends-on structs (name (car systems)))
  "Load SYSTEMS (fresh: not yet loaded in this image) from the library at
   ROOT, capturing each component file's record, and return the bytecode
   layer for this image's class, as PEA-BUILD's :LAYERS takes it.  Run it in
   an image of the class the layer is for.  PORTABLE (the default): compile
   in the portable shape, whose class holds on any FPU and byte order -- one
   layer for every 32-bit image; NIL: this image's own shape.  Prints the functions that
   did not become bytecode: the layer has their source, compiled at each load.  DEPENDS-ON:
   the peas SYSTEMS need, installed here (PEA-INSTALLED): the layer is built
   against their sources, and against this image's compiler.  The layer's :STRUCTS says what
   structures it defines, and their slots (PEA-STRUCT-CHANGES).  NAME: the pea's, where its first
   system's is another.  STRUCTS: that of the last release's
   layer, whose slots keep their places.  Second value: the octets of the source layer's
   +PEA-STRUCT-ORDER+, or NIL where none is wanted."
  (let* ((types (%pea-struct-types))
         (rootd (%pea-dirstring (namestring (truename root))))
         (against (pea-built-against depends-on))
         (hook (%pea-asdf-symbol "*%FILE-LOADER*"))
         (reg (%pea-asdf-symbol "*CENTRAL-REGISTRY*"))
         (saved (symbol-value hook))
         (kept (%pea-int "*FASL-KEPT*")))      ; NIL in an image from before it
    (multiple-value-bind (record layer) (%pea-recorder portable)
      (when kept (setf (symbol-value kept) nil))
      (setf (symbol-value reg) (cons rootd (symbol-value reg)))
      (setf (symbol-value hook)
            (lambda (path)
              (let ((rel (%pea-relative path rootd)))
                (when rel
                  (let ((text (%pea-slurp-text path)))
                    (when (eql 0 (funcall record (lambda () (%pea-eval-source text path))
                                          (lambda (hash) (declare (ignore hash)) rel)
                                          :text text))
                      (error "pea-mvm-layer: ~a was not recorded (is the FASL cache off?)" rel))
                    t)))))
      (unwind-protect
           (progn
             (when structs (setf (symbol-value (%pea-int "*STRUCT-SLOTS-REORDERED*")) nil))
             (%pea-with-own-tags
              name
              (lambda ()
                (%pea-call-in-order structs
                                    (lambda () (dolist (s systems) (funcall (%pea-asdf-symbol "LOAD-SYSTEM") s)))))))
        (setf (symbol-value hook) saved))
      (when (and kept (symbol-value kept))
        (format t "~&pea: ~d function~:p kept as source, compiled at each load:~%" (length (symbol-value kept)))
        (dolist (k (reverse (symbol-value kept))) (format t "pea:   ~s: ~a~%" (car k) (cdr k)))
        (setf (symbol-value kept) nil))
      (let* ((l (funcall layer against))
             (defined (sort (set-difference (%pea-struct-types) types :test #'equal) #'string<
                            :key (lambda (x) (concatenate 'string (first x) "::" (second x)))))
             (moved (and structs (symbol-value (%pea-int "*STRUCT-SLOTS-REORDERED*"))))
             (order (remove-if-not (lambda (x) (member (list (first x) (second x)) moved :test #'equal)) defined)))
        (values (cons (append (car l) (list :structs defined)) (cdr l))
                (and order (%pea-octets-of-string (with-output-to-string (o) (%pea-print order o)))))))))

(defun %pea-struct-types ()
  "((PACKAGE NAME SLOT ...) ...), strings, of the structures there are."
  (loop for (nil . d) in (symbol-value (%pea-int "*STRUCT-TYPES*"))
        for name = (%pea-int-call "%STRUCT-TYPE-DESC-NAME" d)
        when (and (symbolp name) (symbol-package name))
          collect (list* (package-name (symbol-package name)) (symbol-name name)
                         (mapcar #'symbol-name (%pea-int-call "%STRUCT-TYPE-DESC-SLOTS" d)))))

(defun pea-struct-changes (pea)
  "What installing PEA would do to the structures there are here: ((PACKAGE NAME HOW) ...) of those whose
   slots differ.  HOW is :GROWS where the new slots come after the old ones, which code compiled against the
   old layout does not notice, or :MOVES.  Second value: NIL where no layer of PEA says what it defines."
  (let ((here (make-hash-table :test 'equal)) (out nil) (told nil))
    (dolist (x (%pea-struct-types)) (setf (gethash (list (first x) (second x)) here) (cddr x)))
    (dolist (l (pea-layers pea))
      (unless (or told (eq (getf l :kind) :source) (eq (getf l :structs :none) :none))
        (setq told t)
        (dolist (x (getf l :structs))
          (multiple-value-bind (old there) (gethash (list (first x) (second x)) here)
            (when (and there (not (equal old (cddr x))))
              (push (list (first x) (second x) (if (eql (or (mismatch old (cddr x) :test #'equal) -1) (length old)) :grows :moves))
                    out))))))
    (values (nreverse out) told)))

(defun pea-surfaces-pack (out)
  "Write to OUT the pea \"modus-surfaces\": what an image evaluates from its own text when one of
   the packages of its compatibility surfaces (SB-*, ASDF and UIOP, SCL) is first asked for, and
   its stream classes, compiled.  An image that has PEA-PRELOADed it replays that instead, function by
   function where it keeps them packed; one whose text differs evaluates its own.  Run it in a
   fresh image, which has asked for none of them yet.  Returns the number recorded."
  (multiple-value-bind (record layer) (%pea-recorder t :own-text t)
    (let ((n 0) (against (pea-built-against nil)))
      (flet ((surface (load) (incf n (funcall record load (lambda (hash) (concatenate 'string "surface/" hash))))))
        (dolist (p '("SCL" "SB-THREAD" "ASDF")) (surface (lambda () (find-package p))))
        ;; not spelled out: a file that says this name has them installed before it loads
        (let ((gray (find-symbol (concatenate 'string "%ENSURE-GRAY" "-STREAMS") "COMMON-LISP-USER")))
          (when (and gray (fboundp gray)) (surface gray))))
      (when (zerop n) (error "pea-surfaces-pack: every surface is installed here already"))
      (%pea-write-file out (pea-build :name "modus-surfaces" :default nil
                                      :layers (list (list (list :kind :source)
                                                          (cons "README" (%pea-octets-of-string "modus's own compatibility surfaces, compiled: PEA-PRELOAD them.
")))
                                                    (funcall layer against))))
      n)))

;;; ------------------------------------------------------------------
;;; DEPENDENCIES.  A pea names the peas it needs (:DEPENDS-ON) and has a
;;; :SOURCE-ID, the hash of its source layer.  A compiled layer is BUILT
;;; AGAINST the exact sources of everything it was compiled with -- its
;;; dependencies and theirs -- because its code holds their macros' and
;;; inline functions' expansions and their structs' layouts, not calls to
;;; them.  (Of modus itself it has :NEEDS, above.)  It is used only where every one of those is installed at that
;;; version; anywhere else the pea reads its own source, which is right
;;; against whatever its dependencies are now.  PEA-INSTALLED is what this
;;; image has installed through peas (PEA-LOAD, PEA-INSTALL-IN-MEMORY, a
;;; pod); a library installed any other way is unknown, and a layer built
;;; against it is declined.
;;; ------------------------------------------------------------------

(defvar *pea-installed* nil "Name -> (:source-id S :depends-on NAMES), what peas installed here.")

(defun pea-installed (name)
  "(:SOURCE-ID S :DEPENDS-ON NAMES :SYSTEMS NAMES) of the pea NAME installed here, or NIL.  :SYSTEMS,
   those loaded from it, is known where the image's installer says them."
  (and *pea-installed* (gethash name *pea-installed*)))

(defun pea-register (pea &optional systems)
  "Record that PEA's systems are installed here, at its source: SYSTEMS, where they are known."
  (unless *pea-installed* (setq *pea-installed* (make-hash-table :test 'equal)))
  (setf (gethash (pea-name pea) *pea-installed*)
        (list :source-id (pea-source-id pea) :depends-on (pea-depends-on pea) :systems systems)))

(defun %pea-systems-present (pea)
  "The systems that the peas PEA reaches through what it depends on have loaded here.  A pea of the
   same repository as one of them (cl-nostr+2, cl-nostr) has their source too, and not their compiled
   form: it must not load them again."
  (let ((seen nil) (out nil))
    (labels ((walk (n)
               (unless (member n seen :test #'string=)
                 (push n seen)
                 (let ((i (pea-installed n)))
                   (dolist (s (getf i :systems)) (pushnew s out :test #'string=))
                   (mapc #'walk (getf i :depends-on))))))
      (mapc #'walk (pea-depends-on pea)))
    out))

(defun pea-dependents (names)
  "The peas installed here that reach one of NAMES through what they depend on, NAMES themselves left
   out: their code holds NAMES' macros, inline functions and structure layouts, so a running image that
   replaces NAMES must replace these in the same step."
  (let ((reach (copy-list names)) (more t) (out nil))
    (loop while more do
      (setq more nil)
      (when *pea-installed*
        (maphash (lambda (n p)
                   (when (and (not (member n reach :test #'string=))
                              (intersection (getf p :depends-on) reach :test #'string=))
                     (push n reach) (push n out) (setq more t)))
                 *pea-installed*)))
    (sort out #'string<)))

(defun %pea-version-here (name)
  (if (string= name "modus")
      (%pea-codegen-fingerprint)
      (getf (pea-installed name) :source-id)))

(defun pea-built-against (depends-on)
  "((NAME VERSION) ...), sorted: \"modus\" and every pea DEPENDS-ON reaches,
   at the versions installed here.  Signals when one is not installed through
   a pea: a layer cannot name what it was built against."
  (let ((seen nil))
    (labels ((walk (n)
               (unless (member n seen :test #'string=)
                 (push n seen)
                 (let ((i (pea-installed n)))
                   (unless (and i (getf i :source-id))
                     (error "pea: ~a is not installed through a pea, so a layer cannot be built against it" n))
                   (mapc #'walk (getf i :depends-on))))))
      (mapc #'walk depends-on))
    (sort (cons (list "modus" (%pea-codegen-fingerprint))
                (mapcar (lambda (n) (list n (getf (pea-installed n) :source-id))) seen))
          #'string< :key #'car)))

(defun %pea-built-against-holds-p (against &key (compiler t))
  "Is everything AGAINST names installed here at that version?  COMPILER: and is \"modus\", this
   image's compiler, the one it names?  A layer that names nothing -- not even \"modus\" --
   predates dependencies: declined."
  (and (consp against)
       (assoc "modus" against :test #'equal)
       (every (lambda (e) (and (consp e) (stringp (car e))
                               (or (and (not compiler) (equal (car e) "modus"))
                                   (equal (%pea-version-here (car e)) (second e)))))
              against)))

;;; ------------------------------------------------------------------
;;; INSTALLING IN MEMORY: for a machine with no files to unpack a pea to (a
;;; bare board).  The usable layers are preloaded (PEA-PRELOAD) and the source
;;; layer goes through the image's own installer, which reads each
;;; file from memory -- and replays it when a layer carries it.
;;; ------------------------------------------------------------------

(defun %pea-tar (files)
  "A plain ustar archive of FILES ((path . octets) ...)."
  (let* ((size (+ 1024 (let ((n 0))
                         (dolist (f files n)
                           (setq n (+ n 512 (* 512 (ceiling (length (cdr f)) 512))))))))
         (out (make-array size :element-type '(unsigned-byte 8) :initial-element 0))
         (p 0))
    (flet ((field (off str)
             (let ((o (%pea-octets-of-string str)))
               (replace out o :start1 (+ p off))))
           (octal (off width n)
             (let ((s (format nil "~v,'0o" (- width 1) n)))
               (replace out (%pea-octets-of-string s) :start1 (+ p off)))))
      (dolist (f files)
        (let ((name (car f)) (data (cdr f)))
          (when (> (length (%pea-octets-of-string name)) 99)
            (error "pea: tar name too long: ~a" name))
          (field 0 name)
          (octal 100 8 #o644) (octal 108 8 0) (octal 116 8 0)
          (octal 124 12 (length data)) (octal 136 12 0)
          (dotimes (k 8) (setf (aref out (+ p 148 k)) 32))
          (setf (aref out (+ p 156)) (char-code #\0))
          (field 257 "ustar") (field 263 "00")
          (let ((sum 0))
            (dotimes (k 512) (setq sum (+ sum (aref out (+ p k)))))
            (octal 148 7 sum))
          (setq p (+ p 512))
          (replace out data :start1 p)
          (setq p (+ p (* 512 (ceiling (length data) 512)))))))
    out))

(defun pea-install-in-memory (source &key systems quiet)
  "Install SOURCE (octets or a PEA) with no files: preload its layers this
   image can use (each against the dependencies installed here now), then
   install its systems from its source layer through
   the image's INSTALL-FROM-ENTRIES, which replays every file a layer carries
   and holds one source file at a time.  The peas it depends on must be
   installed first (a pod orders them); its own systems that SYSTEMS depend on
   are installed with them.  SYSTEMS:
   which, else its :DEFAULT.  QUIET: nothing of it is said on the console, errors apart.
   Returns (:NAME N :LAYER-FILES K)."
  (let ((q (and quiet (%pea-int "*IT-QUIET*"))))
    (if (and q (not (symbol-value q)))
        (progn (setf (symbol-value q) t)
               (unwind-protect (%pea-install-in-memory source systems)
                 (setf (symbol-value q) nil)))
        (%pea-install-in-memory source systems))))

(defun %pea-install-in-memory (source systems)
  (let* ((pea (if (pea-p source) source (pea-from-octets source)))
         (name (pea-name pea))
         (hashes nil)
         (layer-files (%pea-preload pea (lambda (hash) (push hash hashes))))
         (loaded nil)
         (files nil))
    (dolist (e (pea-places pea))
      (when (%pea-prefix-p "source/" (car e))
        (let ((data (cdr e)))
          (push (cons (concatenate 'string name "/" (subseq (car e) 7))
                      (lambda () (%pea-data data)))
                files))))
    (setq files (nreverse files) systems (or systems (getf (pea-manifest pea) :default)))
    (%pea-call-in-order (%pea-struct-order pea) (lambda ()
     (let ((s (%pea-int "INSTALL-FROM-ENTRIES")) (present (%pea-int "*IT-PRESENT*")))
      (if (and s (fboundp s))
          (unwind-protect
               (progn (when present (setf (symbol-value present) (%pea-systems-present pea)))
                      (setq loaded (funcall s files systems)))
            (when present (setf (symbol-value present) nil)))
          ;; an image from before it: a tar of them all, and only the systems named
          (let ((tar (%pea-tar (mapcar (lambda (f) (cons (car f) (funcall (cdr f)))) files))))
            (dolist (s systems) (%pea-int-call "INSTALL-TARBALL-FROM-BYTES" tar s)))))))
    ;; its records have been used: what is left of them is its place to be read from again
    (let ((table (symbol-value (%pea-int "*FASL-SUPPLY-TABLE*"))))
      (dolist (h hashes) (remhash h table)))
    (pea-register pea loaded)
    (list :name name :layer-files layer-files)))

;;; ------------------------------------------------------------------
;;; A POD: peas that go together -- a desk and every library it is made of --
;;; in one container (the pea container, entries stored: the peas inside are
;;; compressed already).  Its manifest names each member, its :ID, :SOURCE-ID
;;; and :DEPENDS-ON, and the :ROOTS whose systems make the pod's thing:
;;;
;;;   (:pod 1 :name "t420-desk" :roots ("t420-desk")
;;;    :members ((:name "cram" :id "..." :source-id "..." :depends-on ()) ...))
;;;
;;; with member M at entry "peas/M.pea".  Members are installed dependencies
;;; first, in the manifest's order where it leaves a choice.  A member is a
;;; whole pea: it can be fetched, cached and replaced alone, and a host that
;;; has it at that :SOURCE-ID already need not install it again.
;;; ------------------------------------------------------------------

(defun pod-build (&key name members roots)
  "The octets of a pod.  MEMBERS: pea octets; ROOTS: member names (default:
   the last member)."
  (let ((ms nil) (entries nil))
    (dolist (o members)
      (let ((p (pea-from-octets o)))
        (push (list :name (pea-name p) :id (pea-id p) :source-id (pea-source-id p)
                    :depends-on (pea-depends-on p))
              ms)
        (push (cons (concatenate 'string "peas/" (pea-name p) ".pea") o) entries)))
    (setq ms (nreverse ms))
    (pea-encode (cons (cons "manifest"
                            (%pea-octets-of-string
                             (%pea-manifest-text
                              (list :pod 1 :name name
                                    :roots (or roots (list (getf (car (last ms)) :name)))
                                    :members ms))))
                      entries)
                :compress nil)))

(defstruct (pod (:constructor %make-pod)) manifest table)

(defun pod-from-octets (octets)
  (let ((table (make-hash-table :test 'equal)))
    (dolist (e (pea-decode octets)) (setf (gethash (car e) table) (cdr e)))
    (let* ((text (%pea-string-of-octets (or (gethash "manifest" table) (error "pod: no manifest"))))
           (m (let ((*package* (find-package "KEYWORD")) (*read-eval* nil) (*read-base* 10))
                (read-from-string text))))
      (unless (and (consp m) (eq (first m) :pod) (eql (getf m :pod) 1))
        (error "pod: not a pod manifest"))
      (%pea-check-manifest-datum m)
      (%make-pod :manifest m :table table))))

(defun pod-read (path) (pod-from-octets (%pea-read-file path)))

(defun pod-members (pod)
  "The member plists, each after every member it depends on."
  (let* ((ms (getf (pod-manifest pod) :members)) (done nil) (out nil))
    (labels ((visit (m stack)
               (let ((n (getf m :name)))
                 (unless (member n done :test #'string=)
                   (when (member n stack :test #'string=)
                     (error "pod: a dependency cycle through ~a" n))
                   (dolist (d (getf m :depends-on))
                     (let ((dm (find d ms :key (lambda (x) (getf x :name)) :test #'string=)))
                       (if dm
                           (visit dm (cons n stack))
                           (unless (pea-installed d)
                             (error "pod: ~a needs ~a, which is neither in the pod nor installed" n d)))))
                   (push n done)
                   (push m out)))))
      (dolist (m ms) (visit m nil)))
    (nreverse out)))

(defun pod-member-pea (pod name &key (verify t))
  (let ((pea (pea-from-octets (or (gethash (concatenate 'string "peas/" name ".pea") (pod-table pod))
                                  (error "pod: no member ~a" name))
                              :verify verify))
        (m (find name (getf (pod-manifest pod) :members) :key (lambda (x) (getf x :name)) :test #'equal)))
    (unless (and m (equal (getf m :id) (pea-id pea)))
      (error "pod: member ~a is not the pea the pod lists" name))
    pea))

(defun pod-vouched (octets sha256)
  "The pod in OCTETS, its every member vouched for (*PEA-VOUCHED*): OCTETS must hash to SHA256,
   a hex SHA-256 from somewhere this image trusts (its builder).  The pod holds its members on
   its own, so a caller can drop OCTETS before installing it -- on a small heap, the pod's size
   again."
  (unless (and (typep octets '(vector (unsigned-byte 8)))
               (string= (string-downcase sha256) (%pea-hex (pea-sha256 octets))))
    (error "pod: its octets are not the ones vouched for (SHA-256 ~a)" sha256))
  (let ((pod (pod-from-octets octets)))
    (dolist (m (getf (pod-manifest pod) :members) pod)
      (pea-vouch (getf m :id)))))

(defun pod-install-in-memory (source &key sha256)
  "Install every member of SOURCE (a pod's octets or a POD) with no files,
   dependencies first; a member already installed at its :SOURCE-ID is
   skipped.  SHA256: the hex SHA-256 SOURCE's octets must have -- from
   somewhere this image trusts (its builder): then every member is vouched
   for (*PEA-VOUCHED*), its compiled layers used unsigned (POD-VOUCHED).
   Each member's octets leave the pod once it is installed, and its preloaded
   records with them: the install holds one member at a time, not all of
   them.  Returns one (:NAME N :LAYER-FILES K) per member installed."
  (let ((pod (cond ((pod-p source) source)
                   (sha256 (pod-vouched source sha256))
                   (t (pod-from-octets source))))
        (acc nil))
    (setq source nil)
    (dolist (m (pod-members pod) (nreverse acc))
      (let ((key (concatenate 'string "peas/" (getf m :name) ".pea")))
        (unless (equal (getf (pea-installed (getf m :name)) :source-id) (getf m :source-id))
          ;; a vouched pod's bytes were checked whole: its members need not be hashed again
          (push (pea-install-in-memory
                 (pod-member-pea pod (getf m :name)
                                 :verify (not (member (getf m :id) *pea-vouched* :test #'equal))))
                acc)
          (pea-preload-clear))
        (remhash key (pod-table pod))))))

(defun pod-load (source &key (cache (pea-cache-directory)))
  "Load every member of SOURCE (a pod path, octets or a POD) through
   PEA-LOAD, dependencies first, skipping one installed at its :SOURCE-ID."
  (let ((pod (cond ((pod-p source) source)
                   ((typep source '(vector (unsigned-byte 8))) (pod-from-octets source))
                   (t (pod-read source))))
        (acc nil))
    (dolist (m (pod-members pod) (nreverse acc))
      (unless (equal (getf (pea-installed (getf m :name)) :source-id) (getf m :source-id))
        (pea-load (pod-member-pea pod (getf m :name)) :cache cache)
        (push (getf m :name) acc)))))
