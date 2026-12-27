;;;; release/zip.lisp -- the release zip's contents and order, for both programs that write it:
;;;; scripts/make-release-zip.lisp (from trees and CLIs on disk) and mvm/build-release-zip.lisp (from
;;;; the attested builder's archive).  Whoever loads this has loaded cram.
;;;;
;;;; Under modus-RELEASE/: README.txt, the launchers, the three CLIs, then src/ in the order given.

(defvar *release-files* (make-pathname :name nil :type nil :version nil
                                       :defaults (or *load-truename* *load-pathname*))
  "scripts/release/: README.txt and the launchers.")

(defparameter *launchers*
  ;; (NAME MODE)
  '(("desk.cmd" #o644) ("desk.command" #o755) ("desk.sh" #o755)
    ("repl.cmd" #o644) ("repl.command" #o755) ("repl.sh" #o755)))

(defun release-octets (path)
  (with-open-file (s path :element-type '(unsigned-byte 8))
    (let ((b (make-array (file-length s) :element-type '(unsigned-byte 8))))
      (read-sequence b s)
      b)))

(defun release-readme (release)
  "README.txt with @RELEASE@ replaced: ASCII in, octets out."
  (let* ((text (map 'string #'code-char (release-octets (merge-pathnames "README.txt" *release-files*))))
         (at (search "@RELEASE@" text))
         (s (if at (concatenate 'string (subseq text 0 at) release (subseq text (+ at 9))) text)))
    (map '(simple-array (unsigned-byte 8) (*)) #'char-code s)))

(defun write-release-zip (stream release clis walk-sources)
  "Write the zip to STREAM.  CLIS: (NAME SOURCE), in order; WALK-SOURCES is called with a function of
   (NAME SOURCE MODE), to call for each source file in order.  A SOURCE is a path or octets.
   -> the zip's size, files, directories."
  (flet ((cram (name &rest args) (apply (find-symbol name "CRAM") args)))
    (let ((zw (cram "MAKE-ZIP-WRITER" stream))
          (top (concatenate 'string "modus-" release "/"))
          (dirs (make-hash-table :test 'equal))
          (files 0))
      (labels ((dir (name)                     ; NAME ends in /; its parents first
                 (unless (gethash name dirs)
                   (let ((up (position #\/ name :end (1- (length name)) :from-end t)))
                     (when up (dir (subseq name 0 (1+ up)))))
                   (setf (gethash name dirs) t)
                   (cram "ZIP-ADD-DIRECTORY" zw name)))
               (add (name source mode)
                 (let ((name (concatenate 'string top name)))
                   (dir (subseq name 0 (1+ (position #\/ name :from-end t))))
                   (cram "ZIP-ADD-FILE" zw name source :mode mode)
                   (incf files))))
        (dir top)
        (add "README.txt" (release-readme release) #o644)
        (dolist (l *launchers*)
          (add (first l) (release-octets (merge-pathnames (first l) *release-files*)) (second l)))
        (dolist (c clis) (add (first c) (second c) #o755))
        (funcall walk-sources
                 (lambda (name source mode) (add (concatenate 'string "src/" name) source mode)))
        (values (cram "ZIP-FINISH" zw) files (hash-table-count dirs))))))
