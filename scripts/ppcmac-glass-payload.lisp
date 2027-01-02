;;;; ppcmac-glass-payload.lisp -- the boot payload list that runs glass.wm on a PowerPC Mac.
;;;;
;;;;   sbcl --script scripts/ppcmac-glass-payload.lisp OUT.list [--gateway [--peas DIR] [--release NAME BUILD CORE]]
;;;;   sbcl --script scripts/ppcmac-disk.lisp IMAGE.elf DISK --payload OUT.list
;;;;
;;;; OUT.list is scripts/ppcmac-disk.lisp's --payload list (NAME<tab>PATH a line):
;;;; glass/wm-core's sources and their dependencies' in the order ASDF loads them
;;;; (measured: the hosted ppc32 image's (asdf:load-system :glass/wm-core) log),
;;;; glass/desk's applications, Liberation Sans regular and bold from scribe,
;;;; then scripts/ppcmac/ppcmac-input.lisp (CUDA/ADB keyboard and mouse) and
;;;; ppcmac-start.lisp (the desk on the screen), which the image evaluates in turn
;;;; before its REPL -- natively, with MODUS_PPC_JIT=1.  Each repository is found
;;;; as scripts/mac68k-tools.lisp finds fs-apple: $NAME (GLASS, SCRIBE, CRAM,
;;;; BROTLI_PURE, CL_TRANSPORT, VESSEL), else a sibling checkout.
;;;;
;;;; --gateway adds the nostr/WebRTC gateway (scripts/ppcmac/ppcmac-gateway.lisp) and what it stands
;;;; on: natrium, seal, cl-nostr, webrtc-data, glass-webrtc, fs-fat for the MODUS partition, lib/pea.lisp for its /PEAS; a CA bundle ($CA_BUNDLE, else
;;;; this machine's) and the browser client ($KILN_PAYLOAD, else ~/.kiln/payload.js, and its .gz).
;;;;
;;;; --peas DIR (with --gateway) takes the libraries from DIR instead, as `kiln peas' wrote them there:
;;;;   kiln peas --kinds=i386 --out=DIR glass/wm-core glass/desk-apps glass/term glass/repl \
;;;;     glass-webrtc/nostr-lean fs-fat warren cl-smb cl-nostr/blossom-fs quill conch
;;;; DIR/peas.set has their order; scripts/ppcmac/ppcmac-peas.lisp installs them.  They replay bytecode
;;;; instead of compiling, and an app's pea on the data volume finds its libraries installed.

;;;; --release NAME BUILD CORE (with --gateway): the image is build number BUILD of the releases called NAME, and
;;;; CORE, any string, is what it is made of; it takes the later ones its settings allow (vessel src/pc-live.lisp,
;;;; scripts/ppcmac/ppcmac-slots.lisp).  Written beside OUT.list.

(load (merge-pathnames "mac68k-tools.lisp" *load-truename*))
(defpackage #:ppcmac-glass-payload (:use #:cl #:mac68k-tools))
(in-package #:ppcmac-glass-payload)

(defparameter *files*
  '(
    "glass/src/packages.lisp"
    "glass/src/wordlist.lisp"
    "glass/src/record.lisp"
    "glass/src/framebuffer.lisp"
    "glass/src/clipboard.lisp"
    "cl-transport/src/listeners.lisp"
    "cram/src/packages.lisp"
    "cram/src/deflate.lisp"
    "cram/src/inflate.lisp"
    "cram/src/inflate-stream.lisp"
    "cram/src/prefix.lisp"
    "cram/src/lzw.lisp"
    "cram/src/tar.lisp"
    "cram/src/lzma.lisp"
    "cram/src/crc16.lisp"
    "cram/src/adc.lisp"
    "glass/src/perf.lisp"
    "glass/src/transports.lisp"
    "glass/src/rfb.lisp"
    "glass/src/zrle.lisp"
    "brotli-pure/src/packages.lisp"
    "brotli-pure/src/bitio.lisp"
    "brotli-pure/src/tables.lisp"
    "brotli-pure/src/huffman.lisp"
    "brotli-pure/src/dict.lisp"
    "brotli-pure/src/decompress.lisp"
    "brotli-pure/src/brotli.lisp"
    "brotli-pure/src/encode.lisp"
    "scribe/src/packages.lisp"
    "scribe/src/blend.lisp"
    "scribe/src/font.lisp"
    "scribe/src/woff.lisp"
    "scribe/src/tables/hmtx.lisp"
    "scribe/src/tables/os_2.lisp"
    "scribe/src/tables/post.lisp"
    "scribe/src/tables/name.lisp"
    "scribe/src/cmap.lisp"
    "scribe/src/tables/cmap-0.lisp"
    "scribe/src/tables/cmap-4.lisp"
    "scribe/src/tables/cmap-12.lisp"
    "scribe/src/cff.lisp"
    "scribe/src/var.lisp"
    "scribe/src/glyf.lisp"
    "scribe/src/raster.lisp"
    "scribe/src/shape.lisp"
    "scribe/src/otl.lisp"
    "scribe/src/hint.lisp"
    "scribe/src/match.lisp"
    "scribe/src/color.lisp"
    "scribe/src/threads.lisp"
    "glass/src/text.lisp"
    "glass/src/openlook.lisp"
    "glass/src/look.lisp"
    "glass/src/desk.lisp"
    "glass/src/station-clock.lisp"
    "glass/src/desk-apps.lisp"
    "glass/src/media-radio.lisp"
    "glass/src/wm/package.lisp"
    "glass/src/wm/chrome.lisp"
    "glass/src/wm/workspace.lisp"
    "glass/src/wm/wm.lisp"
    "glass/src/wm/rack.lisp"
    ;; the listener: a REPL in a window, for a Mac whose console is its screen
    "glass/src/term.lisp"
    "glass/src/repl.lisp"
    ;; the network: the T420's TCP (many connections, retransmission, a send window)
    "vessel/kernel/net/tcp-conns.lisp"
    ;; the desk over VNC (ppcmac-net's MAC-VNC-SERVE)
    "vessel/src/zero-rfbs.lisp")
  "REPO/PATH, in load order.")

(defparameter *gateway-files*
  '(("glass/src/repl.lisp"
     "ql/alexandria/alexandria-1/package.lisp"
     "ql/alexandria/alexandria-1/definitions.lisp"
     "ql/alexandria/alexandria-1/binding.lisp"
     "ql/alexandria/alexandria-1/strings.lisp"
     "ql/alexandria/alexandria-1/conditions.lisp"
     "ql/alexandria/alexandria-1/symbols.lisp"
     "ql/alexandria/alexandria-1/macros.lisp"
     "ql/alexandria/alexandria-1/functions.lisp"
     "ql/alexandria/alexandria-1/lists.lisp"
     "ql/alexandria/alexandria-1/types.lisp"
     "ql/alexandria/alexandria-1/io.lisp"
     "ql/alexandria/alexandria-1/hash-tables.lisp"
     "ql/alexandria/alexandria-1/control-flow.lisp"
     "ql/alexandria/alexandria-1/arrays.lisp"
     "ql/alexandria/alexandria-1/sequences.lisp"
     "ql/alexandria/alexandria-1/numbers.lisp"
     "ql/alexandria/alexandria-1/features.lisp"
     "ql/alexandria/alexandria-2/package.lisp"
     "ql/alexandria/alexandria-2/arrays.lisp"
     "ql/alexandria/alexandria-2/control-flow.lisp"
     "ql/alexandria/alexandria-2/sequences.lisp"
     "ql/alexandria/alexandria-2/lists.lisp"
     "ql/global-vars/global-vars.lisp"
     "ql/trivial-features/src/tf-genera.lisp"
     "ql/trivial-garbage/trivial-garbage.lisp"
     "vessel/src/zero-bt.lisp"
     "natrium/src/gossamer.lisp"
     "natrium/src/packages.lisp"
     "natrium/src/util.lisp"
     "natrium/src/limb16.lisp"
     "natrium/src/sha256.lisp"
     "natrium/src/sha512.lisp"
     "natrium/src/hmac.lisp"
     "natrium/src/hkdf.lisp"
     "natrium/src/entropy.lisp"
     "natrium/src/drbg.lisp"
     "natrium/src/chacha20.lisp"
     "natrium/src/x25519.lisp"
     "natrium/src/fe25519-26.lisp"
     "natrium/src/x25519-ct.lisp"
     "natrium/src/digests.lisp"
     "natrium/src/blake3.lisp"
     "natrium/src/blake2b.lisp"
     "natrium/src/argon2.lisp"
     "natrium/src/pbkdf2.lisp"
     "natrium/src/poly1305.lisp"
     "natrium/src/aead.lisp"
     "natrium/src/aes.lisp"
     "natrium/src/ed25519.lisp"
     "natrium/src/ed25519-ct.lisp"
     "natrium/src/noise.lisp"
     "cl-transport/src/sockets.lisp"
     "seal/src/packages.lisp"
     "seal/src/port.lisp"
     "seal/src/conditions.lisp"
     "seal/src/crypto/natrium-bridge.lisp"
     "seal/src/crypto/des.lisp"
     "seal/src/crypto/hkdf.lisp"
     "seal/src/crypto/aes.lisp"
     "seal/src/crypto/gcm.lisp"
     "seal/src/crypto/hpke.lisp"
     "seal/src/crypto/ehbp.lisp"
     "seal/src/crypto/bigint.lisp"
     "seal/src/crypto/rsa.lisp"
     "seal/src/crypto/ecdsa.lisp"
     "seal/src/crypto/ecmont.lisp"
     "seal/src/x509.lisp"
     "seal/src/verify.lisp"
     "seal/src/transport.lisp"
     "seal/src/tls13.lisp"
     "seal/src/tls12.lisp"
     "seal/src/dtls.lisp"
     "seal/src/dtls-server.lisp"
     "seal/src/stream.lisp"
     "cl-transport/src/loop.lisp"
     "cl-transport/src/ice-packages.lisp"
     "cl-transport/src/stun.lisp"
     "cl-transport/src/turn.lisp"
     "cl-transport/src/ice.lisp"
     "cl-transport/src/ice-loop.lisp"
     "bobbin/src/package.lisp"
     "bobbin/src/plain.lisp"
     "bobbin/src/channel.lisp"
     "bobbin/src/actor.lisp"
     "bobbin/src/owner.lisp"
     "webrtc-data/src/packages.lisp"
     "webrtc-data/src/util.lisp"
     "webrtc-data/src/sdp.lisp"
     "webrtc-data/src/dtls.lisp"
     "webrtc-data/src/sctp.lisp"
     "webrtc-data/src/loop.lisp"
     "webrtc-data/src/client.lisp"
     "natrium/secp256k1/src/packages.lisp"
     "natrium/secp256k1/src/sha256.lisp"
     "natrium/secp256k1/src/hmac.lisp"
     "natrium/secp256k1/src/field.lisp"
     "natrium/secp256k1/src/scalar.lisp"
     "natrium/secp256k1/src/point.lisp"
     "natrium/secp256k1/src/ecdsa.lisp"
     "natrium/secp256k1/src/schnorr.lisp"
     "natrium/secp256k1/src/fe-modus26.lisp"
     "natrium/secp256k1/src/field-limb.lisp"
     "natrium/secp256k1/src/ct.lisp"
     "natrium/secp256k1/src/threadsafe.lisp"
     "natrium/secp256k1/src/ecdh.lisp"
     "natrium/secp256k1/src/secret.lisp"
     "json-simple/src/package.lisp"
     "json-simple/src/float.lisp"
     "json-simple/src/parse.lisp"
     "json-simple/src/write.lisp"
     "cl-nostr/src/packages-core.lisp"
     "cl-nostr/src/util.lisp"
     "cl-nostr/src/keys.lisp"
     "cl-nostr/src/bech32.lisp"
     "cl-nostr/src/event.lisp"
     "cl-nostr/src/filter.lisp"
     "seal/src/http.lisp"
     "ql/cl-base64/package.lisp"
     "ql/cl-base64/encode.lisp"
     "ql/cl-base64/decode.lisp"
     "seal/src/websocket.lisp"
     "cl-nostr/src/packages-nip44.lisp"
     "cl-nostr/src/nip44.lisp"
     "cl-nostr/src/packages-nip46.lisp"
     "cl-nostr/src/nip46.lisp"
     "cl-nostr/src/packages.lisp"
     "cl-nostr/src/util-threads.lisp"
     "cl-nostr/src/relay.lisp"
     "cl-nostr/src/udp.lisp"
     "cl-nostr/src/pool.lisp"
     "cl-nostr/src/nip59.lisp"
     "cl-nostr/src/double-ratchet.lisp"
     "cl-nostr/src/blossom.lisp"
     "cl-nostr/src/nsite.lisp"
     "cl-nostr/src/nip05.lisp"
     "cl-nostr/src/cli.lisp"
     "glass/src/nostr.lisp"
     "glass-webrtc/lean-feature.lisp"
     "glass-webrtc/media-hooks.lisp"
     "glass-webrtc/video-profiles.lisp"
     "glass-webrtc/payload-channel.lisp"
     "glass-webrtc/pointer-channel.lisp"
     "glass-webrtc/gateway-nostr.lisp")
    ("vessel/kernel/net/tcp-conns.lisp"
     "vessel/kernel/net/bare-sockets.lisp")
    ("vessel/src/zero-rfbs.lisp"
     "vessel/src/zero-gateway.lisp"
     "fs-fat/lib/fat32.lisp"))
  "--gateway: the nostr/WebRTC gateway's files, (AFTER FILE...): FILEs follow *FILES*'s AFTER.
   \"ql/NAME/...\" is a Quicklisp release, NAME-<date>-git.")

(defparameter *repos*
  '(("glass" . "GLASS") ("scribe" . "SCRIBE") ("cram" . "CRAM")
    ("brotli-pure" . "BROTLI_PURE") ("cl-transport" . "CL_TRANSPORT") ("vessel" . "VESSEL")
    ("natrium" . "NATRIUM") ("seal" . "SEAL") ("bobbin" . "BOBBIN") ("webrtc-data" . "WEBRTC_DATA")
    ("json-simple" . "JSON_SIMPLE") ("cl-nostr" . "CL_NOSTR") ("glass-webrtc" . "GLASS_WEBRTC")
    ("fs-fat" . "FS_FAT")))

(defun ql-path (rel)
  "REL is \"ql/NAME/PATH\": PATH in the Quicklisp release of NAME ($QUICKLISP, else ~/quicklisp/)."
  (let* ((s1 (position #\/ rel)) (s2 (position #\/ rel :start (1+ s1)))
         (name (subseq rel (1+ s1) s2))
         (ql (or (sb-ext:posix-getenv "QUICKLISP") (namestring (merge-pathnames "quicklisp/" (user-homedir-pathname)))))
         (dirs (directory (format nil "~A/dists/quicklisp/software/~A-*-git/" (string-right-trim "/" ql) name))))
    (unless dirs (error "no Quicklisp release of ~A under ~A (set QUICKLISP)" name ql))
    (namestring (merge-pathnames (subseq rel (1+ s2)) (car (last (sort dirs #'string< :key #'namestring)))))))

(defun repo-path (rel)
  (let* ((slash (position #\/ rel))
         (repo (subseq rel 0 slash)))
    (cond ((string= repo "ql") (return-from repo-path (ql-path rel)))
          ((string= repo "modus")
           (return-from repo-path (namestring (merge-pathnames (concatenate 'string "../" (subseq rel (1+ slash))) *scripts*)))))
    (namestring (merge-pathnames (subseq rel (1+ slash))
                                 (mac68k-tools::sibling-dir repo (cdr (assoc repo *repos* :test #'string=)))))))

(defun env-file (var default)
  (let ((p (or (sb-ext:posix-getenv var) default)))
    (unless (and p (probe-file p)) (error "--gateway: no ~A (~A names one)" p var))
    (namestring (truename p))))

(defun peas-in-order (dir)
  "DIR's peas, (NAME.pea . PATH), in DIR/peas.set's order: each after all it depends on."
  (let ((set (with-open-file (s (concatenate 'string (string-right-trim "/" dir) "/peas.set"))
               (let ((*package* (find-package "KEYWORD")) (*read-eval* nil)) (read s)))))
    (mapcar (lambda (m)
              (let ((file (concatenate 'string (getf m :name) ".pea")))
                (cons file (namestring (truename (concatenate 'string (string-right-trim "/" dir) "/" file))))))
            (getf set :peas))))

(defun desk-files (group)
  "The names on GROUP's line of vessel's src/desk.files."
  (with-open-file (s (repo-path "vessel/src/desk.files"))
    (loop for line = (or (read-line s nil) (error "no ~A in vessel's desk.files" group))
          for at = (mismatch group line)
          when (and (eql at (length group)) (char= (char line at) #\:))
            return (loop with b = (+ at 1)
                         for e = (position #\Space line :start b)
                         for w = (subseq line b e)
                         when (plusp (length w)) collect w
                         while e do (setq b (+ e 1))))))

(let* ((args (argv)) (out (first args)) (gateway (member "--gateway" args :test #'string=)) (n 0)
       (peas (second (member "--peas" args :test #'string=)))
       (sockets '("vessel/kernel/net/tcp-conns.lisp" "vessel/kernel/net/bare-sockets.lisp"))
       (release (rest (member "--release" args :test #'string=))))
  (when (and peas (not gateway)) (error "--peas goes with --gateway"))
  (with-open-file (o out :direction :output :if-exists :supersede)
    (labels ((entry (name path) (incf n) (format o "~A~C~A~%" name #\Tab path))
             (mine (f) (entry f (namestring (merge-pathnames (concatenate 'string "ppcmac/" f) *scripts*))))
             (shared (group)
               ;; three of them call a library that only the peas have (quill, conch)
               (dolist (f (desk-files group))
                 (unless (and (not peas) (member f '("zero-term" "desk-ssh" "desk-sshd") :test #'string=))
                   (let ((rel (concatenate 'string "vessel/src/" f ".lisp"))) (entry rel (repo-path rel)))))))
      (when gateway (mine "ppcmac-features.lisp"))
      (when peas
        (entry "modus/lib/pea.lisp" (repo-path "modus/lib/pea.lisp"))
        ;; the sockets first, as on the other desks: cl-transport's layer calls them, and is declined without
        (dolist (f sockets) (entry f (repo-path f)))
        (loop for (name . path) in (peas-in-order peas) do (entry name path))
        (mine "ppcmac-peas.lisp"))
      (flet ((library (f)
               ;; vessel's files are the board's, in no pea (but its BORDEAUX-THREADS)
               (unless (and peas (or (not (eql 0 (search "vessel/" f))) (string= f "vessel/src/zero-bt.lisp")
                                     (member f sockets :test #'string=)))
                 (entry f (repo-path f)))))
        (dolist (f *files*)
          (library f)
          (when gateway
            (dolist (g (rest (assoc f *gateway-files* :test #'string=))) (library g)))))
      (when gateway
        ;; the roots TLS trusts, and the page's client (kiln's built one: glass-webrtc tools/mksplit.lisp)
        (entry "ca-bundle.pem" (env-file "CA_BUNDLE" "/etc/ssl/certs/ca-certificates.crt"))
        (let ((pay (env-file "KILN_PAYLOAD" (namestring (merge-pathnames ".kiln/payload.js" (user-homedir-pathname))))))
          (entry "payload.js" pay)
          (entry "payload.js.gz" (env-file "KILN_PAYLOAD_GZ" (concatenate 'string pay ".gz")))))
      ;; (DESK-FONTS falls back to the regular face for bold when this has none)
      (dolist (font '("Go-Regular.ttf" "Go-Bold.ttf" "Go-Mono.ttf"))
        (entry font (repo-path (concatenate 'string "scribe/fonts/" font))))
      (entry "IosevkaTerm-Regular.ttf" (repo-path "glass/fonts/IosevkaTerm-Regular.ttf"))
      (dolist (f '("ppcmac-input.lisp" "ppcmac-usb.lisp" "ppcmac-sound.lisp" "ppcmac-nv.lisp" "ppcmac-net.lisp"))
        (mine f))
      ;; the desk: kiln's (vessel src/app.lisp) and the files every desk has (vessel src/desk.files), with what they
      ;; ask of their machine, and the Mac's own layer
      (shared "base")
      (mine "ppcmac-t4.lisp")
      (entry "vessel/src/app.lisp" (repo-path "vessel/src/app.lisp"))
      (cond
        ((not gateway) (entry "vessel/src/desk-jobs.lisp" (repo-path "vessel/src/desk-jobs.lisp")) (mine "ppcmac-desk.lisp"))
        (t
         ;; the MODUS partition, and the T420's settings over it
         (mine "ppcmac-ata.lisp") (mine "ppcmac-ata-write.lisp")
         (entry "vessel/src/t420-data.lisp" (repo-path "vessel/src/t420-data.lisp"))
         (entry "vessel/src/pc-files.lisp" (repo-path "vessel/src/pc-files.lisp"))
         (shared "desk")
         (mine "ppcmac-desk.lisp")
         (unless peas (entry "modus/lib/pea.lisp" (repo-path "modus/lib/pea.lisp")))
         (mine "ppcmac-volume.lisp")
         ;; the two versions on the Mac's own disk, before the releases that go into them
         (mine "ppcmac-slots.lisp")
         (shared "net")
         (mine "ppcmac-power.lisp") (mine "ppcmac-settings.lisp") (mine "ppcmac-shot.lisp")
         (shared "more")))
      (when gateway
        (when release
          (let ((file (concatenate 'string out ".release.lisp")))
            (with-open-file (r file :direction :output :if-exists :supersede)
              (format r "(in-package :cl-user)~%(setq *lv-channel* ~S *lv-build* ~D *lv-core* ~S)~%"
                      (first release) (parse-integer (second release)) (third release)))
            (entry "release.lisp" (namestring (truename file)))))
        (mine "ppcmac-gateway.lisp"))
      (mine "ppcmac-start.lisp")))
  (format t "ppcmac-glass-payload: ~A: ~D entries~%" out n))
