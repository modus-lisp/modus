;;;; test/crypto-wpa-vectors.lisp -- the WPA2-PSK primitives against published vectors:
;;;;   SHA-1 (FIPS 180 / RFC 3174) and HMAC-SHA1 (RFC 2202), crypto/sha1.lisp
;;;;   PBKDF2-HMAC-SHA1 (RFC 6070; IEEE 802.11-2016 Annex J.4 PSK mapping)
;;;;   802.11 PRF (Annex J.3) and the pairwise key expansion, crypto/wpa.lisp
;;;;   AES key wrap (RFC 3394 section 4), crypto/aes-keywrap.lisp
;;;;   AES-CCM (RFC 3610 packet vectors 1-12; generic M/L), crypto/ccm.lisp
;;;;   CCMP (Annex J.6.4 MPDU), crypto/wpa.lisp
;;;; Values not from a standard (pattern inputs, the PTK, generic M/L CCM, the QoS CCMP
;;;; frame) are Python's: hashlib / hmac / cryptography's AESCCM and aes_key_wrap.
;;;; Run (test/run-wpa-crypto.sh does both):
;;;;   sbcl --non-interactive --load crypto/aes.lisp --load crypto/sha1.lisp \
;;;;     --load crypto/aes-keywrap.lisp --load crypto/ccm.lisp --load crypto/wpa.lisp \
;;;;     --load test/crypto-wpa-vectors.lisp --eval '(wpa-crypto-vectors-run)'
;;;;   ./modus  (same --load list) --eval '(wpa-crypto-vectors-run)' --quit

(defvar *wv-pass* 0)
(defvar *wv-fail* 0)

(defun %wv-hex (v)
  (with-output-to-string (s) (dotimes (i (length v)) (format s "~(~2,'0x~)" (aref v i)))))
(defun %wv-unhex (s)
  (let ((v (make-array (floor (length s) 2) :element-type '(unsigned-byte 8))))
    (dotimes (i (length v) v) (setf (aref v i) (parse-integer s :start (* 2 i) :end (+ 2 (* 2 i)) :radix 16)))))
(defun %wv-pattern (n a b)
  (let ((v (make-array n :element-type '(unsigned-byte 8))))
    (dotimes (i n v) (setf (aref v i) (mod (+ (* i a) b) 256)))))
(defun %wv-fill (n x) (make-array n :element-type '(unsigned-byte 8) :initial-element x))
(defun %wv-range (from to)          ; octets FROM .. TO-1
  (%wv-pattern (- to from) 1 from))
(defun %wv-cat (&rest vs) (apply #'concatenate '(simple-array (unsigned-byte 8) (*)) vs))

(defun %wv-check (name got expect-hex)
  (let ((g (if got (%wv-hex got) "NIL")))
    (if (string-equal g expect-hex)
        (progn (incf *wv-pass*) (format t "PASS ~A~%" name))
        (progn (incf *wv-fail*) (format t "FAIL ~A~%  got    ~A~%  expect ~A~%" name g expect-hex)))))
(defun %wv-true (name ok)
  (if ok
      (progn (incf *wv-pass*) (format t "PASS ~A~%" name))
      (progn (incf *wv-fail*) (format t "FAIL ~A~%" name))))

(defun %wv-sha1 ()
  (%wv-check "sha1 abc" (sha1 "abc") "a9993e364706816aba3e25717850c26c9cd0d89d")
  (%wv-check "sha1 abcdbcde..." (sha1 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
             "84983e441c3bd26ebaae4aa1f95129e5e54670f1")
  (dolist (c '((0 "da39a3ee5e6b4b0d3255bfef95601890afd80709")
               (1 "9842926af7ca0a8cca12604f945414f07b01e13d")
               (55 "ddf57317ef34bfee3b6df83d359098930eb278bc")
               (56 "a0d492bb0fc889d0eca3bc137066ab6f4f74f369")
               (63 "c55856749bef509bdfe6bfebfc7bf4e793e82132")
               (64 "bede92be29c3874e1b54ddc77988d606fc857a8e")
               (65 "b05a80522b053d6dc7e0a517d0e70212c7dad11f")
               (119 "504e27376a6e0f0dba8295b85cb25dc4dfa17d23")
               (120 "82134b02fb3f702491be9bed581eeab59334acb2")
               (1000 "4231a8a50a10fa9758db8ec71fdef855b751048a")))
    (%wv-check (format nil "sha1 pattern ~D" (first c)) (sha1 (%wv-pattern (first c) 7 3)) (second c)))
  (%wv-check "sha1 million a" (sha1 (%wv-fill 1000000 97)) "34aa973cd4c4daa4f61eeb2bdbad27316534016f"))

(defun %wv-hmac ()
  ;; RFC 2202 section 3, test cases 1-7
  (%wv-check "hmac-sha1 rfc2202 1" (hmac-sha1 (%wv-fill 20 #x0b) "Hi There")
             "b617318655057264e28bc0b6fb378c8ef146be00")
  (%wv-check "hmac-sha1 rfc2202 2" (hmac-sha1 "Jefe" "what do ya want for nothing?")
             "effcdf6ae5eb2fa2d27416d5f184df9c259a7c79")
  (%wv-check "hmac-sha1 rfc2202 3" (hmac-sha1 (%wv-fill 20 #xaa) (%wv-fill 50 #xdd))
             "125d7342b9ac11cd91a39af48aa17b4f63f175d3")
  (%wv-check "hmac-sha1 rfc2202 4" (hmac-sha1 (%wv-range 1 26) (%wv-fill 50 #xcd))
             "4c9007f4026250c6bc8414f9bf50c86c2d7235da")
  (%wv-check "hmac-sha1 rfc2202 5" (hmac-sha1 (%wv-fill 20 #x0c) "Test With Truncation")
             "4c1a03424b55e07fe7f27be1d58bb9324a9a5a04")
  (%wv-check "hmac-sha1 rfc2202 6"
             (hmac-sha1 (%wv-fill 80 #xaa) "Test Using Larger Than Block-Size Key - Hash Key First")
             "aa4ae5e15272d00e95705637ce8a3b55ed402112")
  (%wv-check "hmac-sha1 rfc2202 7"
             (hmac-sha1 (%wv-fill 80 #xaa)
                        "Test Using Larger Than Block-Size Key and Larger Than One Block-Size Data")
             "e8e99d0f45237d786d6bbaa7965c7808bbff1a91"))

(defun %wv-pbkdf2 ()
  ;; RFC 6070
  (%wv-check "pbkdf2 rfc6070 c=1" (pbkdf2-hmac-sha1 "password" "salt" 1 20)
             "0c60c80f961f0e71f3a9b524af6012062fe037a6")
  (%wv-check "pbkdf2 rfc6070 c=2" (pbkdf2-hmac-sha1 "password" "salt" 2 20)
             "ea6c014dc72d6f8ccd1ed92ace1d41f0d8de8957")
  (%wv-check "pbkdf2 rfc6070 c=4096" (pbkdf2-hmac-sha1 "password" "salt" 4096 20)
             "4b007901b765489abead49d926f721d065a429c1")
  (let ((n 0))
    (%wv-check "pbkdf2 rfc6070 c=4096, in slices"
               (pbkdf2-hmac-sha1 "password" "salt" 4096 20 (lambda () (incf n)))
               "4b007901b765489abead49d926f721d065a429c1")
    (%wv-true "pbkdf2: a pause every 64 iterations" (= n 64)))
  (%wv-check "pbkdf2 rfc6070 c=4096 dk=25"
             (pbkdf2-hmac-sha1 "passwordPASSWORDpassword" "saltSALTsaltSALTsaltSALTsaltSALTsalt" 4096 25)
             "3d2eec4fe41c849b80c8d83662c0e44a8b291a964cf2f07038")
  (%wv-check "pbkdf2 rfc6070 NUL" (pbkdf2-hmac-sha1 (%wv-cat (%sha1-octets "pass") (%wv-fill 1 0) (%sha1-octets "word"))
                                                    (%wv-cat (%sha1-octets "sa") (%wv-fill 1 0) (%sha1-octets "lt"))
                                                    4096 16)
             "56fa6aa75548099dcc37d7f03425e0c3")
  ;; IEEE 802.11-2016 Annex J.4.2 (PSK mapping)
  (%wv-check "wpa2-psk password/IEEE" (wpa2-psk "password" "IEEE")
             "f42c6fc52df0ebef9ebb4b90b38a5f902e83fe1b135a70e23aed762e9710a12e")
  (%wv-check "wpa2-psk ThisIsAPassword/ThisIsASSID" (wpa2-psk "ThisIsAPassword" "ThisIsASSID")
             "0dc0d6eb90555ed6419756b9a15ec3e3209b63df707dd508d14581f8982721af")
  (%wv-check "wpa2-psk aaaa.../ZZZZ..." (wpa2-psk (make-string 32 :initial-element #\a)
                                                  (make-string 32 :initial-element #\Z))
             "becb93866bb8c3832cb777c2f559807c8c59afcb6eae734885001300a981cc62"))

(defun %wv-prf ()
  ;; IEEE 802.11-2016 Annex J.3 (PRF test vectors), PRF-512
  (%wv-check "prf-512 J.3 #1" (ieee80211-prf (%wv-fill 20 #x0b) "prefix" "Hi There" 512)
             "bcd4c650b30b9684951829e0d75f9d54b862175ed9f00606e17d8da35402ffee75df78c3d31e0f889f012120c0862beb67753e7439ae242edb8373698356cf5a")
  (%wv-check "prf-512 J.3 #2" (ieee80211-prf "Jefe" "prefix-2" "what do ya want for nothing?" 512)
             "47c4908e30c947521ad20be9053450ecbea23d3aa604b77326d8b3825ff7475c06f51fb9c5313d1e9f90d897d134b72e090fc23150bc8414382043418678e700")
  ;; pairwise key expansion (Python-computed); the order of AA/SPA and the nonces must not matter
  (let* ((pmk (wpa2-psk "password" "IEEE"))
         (aa (%wv-unhex "a0a1a2a3a4a5")) (spa (%wv-unhex "b0b1b2b3b4b5"))
         (an (%wv-range #x10 #x30)) (sn (%wv-range #x40 #x60))
         (expect "565d591cef52deb0e41a1f10d7dc2e193ffdeb14f232b77b29e703316c9ec73a67eb1c66a914bb4fc09ed838232e4eac"))
    (%wv-check "ptk (aa spa anonce snonce)" (wpa-pairwise-key-expansion pmk aa spa an sn) expect)
    (%wv-check "ptk (spa aa snonce anonce)" (wpa-pairwise-key-expansion pmk spa aa sn an) expect)
    (multiple-value-bind (kck kek tk) (wpa-ptk-split (wpa-pairwise-key-expansion pmk aa spa an sn))
      (%wv-true "ptk split" (string= (%wv-hex (%wv-cat kck kek tk)) expect)))))

(defun %wv-keywrap ()
  ;; RFC 3394 section 4 (4.2 and 4.4 need AES-192, which crypto/aes.lisp does not have)
  (let ((k128 (%wv-unhex "000102030405060708090a0b0c0d0e0f"))
        (k256 (%wv-range 0 32)))
    (dolist (c (list (list "4.1 KEK128 data128" k128 "00112233445566778899aabbccddeeff"
                           "1fa68b0a8112b447aef34bd8fb5a7b829d3e862371d2cfe5")
                     (list "4.3 KEK256 data128" k256 "00112233445566778899aabbccddeeff"
                           "64e8c3f9ce0f5ba263e9777905818a2a93c8191e7d6e8ae7")
                     (list "4.5 KEK256 data192" k256 "00112233445566778899aabbccddeeff0001020304050607"
                           "a8f9bc1612c68b3ff6e6f4fbe30e71e4769c8b80a32cb8958cd5d17d6b254da1")
                     (list "4.6 KEK256 data256" k256 "00112233445566778899aabbccddeeff000102030405060708090a0b0c0d0e0f"
                           "28c9f404c4b810f4cbccb35cfb87f8263f5786e2d80ed326cbc7f0e71a99f43bfb988b9b7a02dd21")))
      (destructuring-bind (name kek data wrapped) c
        (%wv-check (format nil "aes-key-wrap ~A" name) (aes-key-wrap kek (%wv-unhex data)) wrapped)
        (%wv-check (format nil "aes-key-unwrap ~A" name) (aes-key-unwrap kek (%wv-unhex wrapped)) data)
        (let ((bad (%wv-unhex wrapped)))
          (setf (aref bad 5) (logxor (aref bad 5) 1))
          (%wv-true (format nil "aes-key-unwrap ~A tampered -> NIL" name) (null (aes-key-unwrap kek bad))))))))

(defparameter *wv-rfc3610*
  ;; packet, M, header octets, total octets, expected output (header || ciphertext || tag)
  '((1 8 8 31 "0001020304050607588c979a61c663d2f066d0c2c0f989806d5f6b61dac38417e8d12cfdf926e0")
    (2 8 8 32 "000102030405060772c91a36e135f8cf291ca894085c87e3cc15c439c9e43a3ba091d56e10400916")
    (3 8 8 33 "000102030405060751b1e5f44a197d1da46b0f8e2d282ae871e838bb64da8596574adaa76fbd9fb0c5")
    (4 8 12 31 "000102030405060708090a0ba28c6865939a9a79faaa5c4c2a9d4a91cdac8c96c861b9c9e61ef1")
    (5 8 12 32 "000102030405060708090a0bdcf1fb7b5d9e23fb9d4e131253658ad86ebdca3e51e83f077d9c2d93")
    (6 8 12 33 "000102030405060708090a0b6fc1b011f006568b5171a42d953d469b2570a4bd87405a0443ac91cb94")
    (7 10 8 31 "00010203040506070135d1b2c95f41d5d1d4fec185d166b8094e999dfed96c048c56602c97acbb7490")
    (8 10 8 32 "00010203040506077b75399ac0831dd2f0bbd75879a2fd8f6cae6b6cd9b7db24c17b4433f434963f34b4")
    (9 10 8 33 "000102030405060782531a60cc24945a4b8279181ab5c84df21ce7f9b73f42e197ea9c07e56b5eb17e5f4e")
    (10 10 12 31 "000102030405060708090a0b07342594157785152b074098330abb141b947b566aa9406b4d999988dd")
    (11 10 12 32 "000102030405060708090a0b676bb20380b0e301e8ab79590a396da78b834934f53aa2e9107a8b6c022c")
    (12 10 12 33 "000102030405060708090a0bc0ffa0d6f05bdb67f24d43a4338d2aa4bed7b20e43cd1aa31662e7ad65d6db")))

(defparameter *wv-ccm-generic*
  ;; M L |aad| |msg| ciphertext||tag; key = pattern(16, M, L), nonce = pattern(15-L, L, M),
  ;; aad = pattern(|aad|, 7, 3), msg = pattern(|msg|, 13, 5); a 40-hex-digit value is the SHA-1 of it
  '((4 8 0 0 "04631713")
    (6 7 1 1 "974fc885d2a9fb")
    (16 6 0 17 "3a19fda97b25e237124d8d24dc042b5a85f132ec868ea734354f391b810b916a1f")
    (14 5 15 16 "9e301b69c664a9a65a369822965e9ac0822e0b14181e0e9b99d75ceced4f")
    (12 4 16 15 "81b3bdef33844d7d9f4dd27c58208129726b8c356bbd9b7c46eaec")
    (4 3 300 100 "74affd104051eab65a2f316c582696b07213000909387cbcf7df004258868c07c46fcfa501710eed158cc6b84db9bd8a55b5e8716567a9b790b58a0b7810a4ba56679101dbbc031cabd1ca7c9047dc19b1cd3a994d331c1b3e0d3947eed38e226cc1faecb8acbaa9")
    (16 2 65280 33 "c350e61c0637f20cfbc906e457c599554fb23bf861b63bf75c4d27e43bbef11e74121fa34e8f5a3158fbd27d9a98175be1")
    (8 2 65279 0 "b9faf99913e9f641")
    (16 2 0 1024 "9cab17b284bf9dfe64a0d1067c0f83d3776ce5b6")))

(defun %wv-ccm ()
  (let ((key (%wv-range #xC0 #xD0)))
    (dolist (c *wv-rfc3610*)
      (destructuring-bind (p m hl total expect) c
        (let* ((q (1- p))
               (nonce (%wv-cat (%wv-unhex "000000") (%wv-pattern 4 -1 (+ 3 q))
                               (%wv-range #xA0 #xA6)))
               (pkt (%wv-range 0 total))
               (hdr (subseq pkt 0 hl))
               (r (aes-ccm-encrypt key nonce (subseq pkt hl) hdr m)))
          (%wv-check (format nil "aes-ccm rfc3610 packet ~D" p) (%wv-cat hdr (car r) (cdr r)) expect)
          (%wv-check (format nil "aes-ccm rfc3610 packet ~D open" p)
                     (aes-ccm-decrypt key nonce (car r) hdr (cdr r)) (%wv-hex (subseq pkt hl)))
          (let ((bad (copy-seq (cdr r))))
            (setf (aref bad 0) (logxor (aref bad 0) #x80))
            (%wv-true (format nil "aes-ccm rfc3610 packet ~D bad tag -> NIL" p)
                      (null (aes-ccm-decrypt key nonce (car r) hdr bad))))))))
  (dolist (c *wv-ccm-generic*)
    (destructuring-bind (m l alen mlen expect) c
      (let* ((key (%wv-pattern 16 m l)) (nonce (%wv-pattern (- 15 l) l m))
             (aad (%wv-pattern alen 7 3)) (msg (%wv-pattern mlen 13 5))
             (r (aes-ccm-encrypt key nonce msg aad m))
             (out (%wv-cat (car r) (cdr r))))
        (%wv-check (format nil "aes-ccm M=~D L=~D aad ~D msg ~D" m l alen mlen)
                   (if (= (length expect) 40) (sha1 out) out) expect)
        (%wv-true (format nil "aes-ccm M=~D L=~D aad ~D msg ~D open" m l alen mlen)
                  (equalp (aes-ccm-decrypt key nonce (car r) aad (cdr r)) msg)))))
  (let ((r (aes-ccm-encrypt (%wv-pattern 32 1 9) (%wv-pattern 13 3 1) (%wv-pattern 40 13 5)
                            (%wv-pattern 20 7 3) 16)))
    (%wv-check "aes-ccm AES-256 M=16 L=2" (%wv-cat (car r) (cdr r))
               "a5cb3c62034f8b60457af8c281a62e1daece37f0e4f40c46f55a5c84b2faf8908893821984ada443daee2ff892a9b0c5fc3222b8551f76e6")))

(defun %wv-ccmp ()
  ;; IEEE 802.11-2016 Annex J.6.4 (CCMP test vector)
  (let* ((tk (%wv-unhex "c97c1f67ce371185514a8a19f2bdd52f"))
         (pn #xB5039776E70C)
         (frame (%wv-unhex "0848c32c0fd2e128a57c5030f1844408abaea5b8fcba8033f8ba1a55d02f85ae967bb62fb6cda8eb7e78a050"))
         (expect "0848c32c0fd2e128a57c5030f1844408abaea5b8fcba80330ce70020769703b5f3d0a2fe9a3dbf2342a643e43246e80c3c04d0197845ce0b16f97623")
         (mpdu (ccmp-encrypt-mpdu tk frame pn)))
    (%wv-check "ccmp J.6.4 encrypt" mpdu expect)
    (multiple-value-bind (plain got-pn key-id) (ccmp-decrypt-mpdu tk mpdu)
      (%wv-check "ccmp J.6.4 decrypt" plain
                 "0808c32c0fd2e128a57c5030f1844408abaea5b8fcba8033f8ba1a55d02f85ae967bb62fb6cda8eb7e78a050")
      (%wv-true "ccmp J.6.4 pn, key id" (and (eql got-pn pn) (eql key-id 0))))
    (let ((bad (copy-seq mpdu)))
      (setf (aref bad 40) (logxor (aref bad 40) 1))
      (%wv-true "ccmp J.6.4 tampered -> NIL" (null (ccmp-decrypt-mpdu tk bad)))))
  ;; QoS data, ToDS, Retry, +HTC (order bit), key id 1 (Python cross-check of 12.5.3.3.3)
  (let* ((tk (%wv-range #x30 #x40))
         (pn #x0123456789AB)
         (frame (%wv-cat (%wv-unhex "888930000200000000010200000000020200000000035ac3b312deadbeef")
                         (%wv-pattern 37 13 5)))
         (mpdu (ccmp-encrypt-mpdu tk frame pn 1)))
    (%wv-check "ccmp QoS +HTC encrypt" mpdu
               "88c930000200000000010200000000020200000000035ac3b312deadbeefab890060674523013021061ac6956f8fc6d0c5d16fbe9180ac5b2b91e0f674c829d17f12760add0c4b17f1f1c037cc6113985b6536")
    (%wv-true "ccmp QoS +HTC decrypt" (equalp (ccmp-decrypt-mpdu tk mpdu) frame))))

(defun %wv-ms (start)
  (round (* 1000 (- (get-internal-real-time) start)) internal-time-units-per-second))

(defun wpa-crypto-vectors-run ()
  "Prints PASS/FAIL per case, a PBKDF2 timing and a total.  Returns T if every case passed."
  (setf *wv-pass* 0 *wv-fail* 0)
  (%wv-sha1) (%wv-hmac) (%wv-pbkdf2) (%wv-prf) (%wv-keywrap) (%wv-ccm) (%wv-ccmp)
  (let ((t0 (get-internal-real-time)))
    (wpa2-psk "password" "IEEE")
    (format t "TIME wpa2-psk (PBKDF2-HMAC-SHA1, 4096 iterations, 32 octets): ~D ms~%" (%wv-ms t0)))
  (format t "wpa crypto vectors: ~D passed, ~D failed~%" *wv-pass* *wv-fail*)
  (= *wv-fail* 0))
