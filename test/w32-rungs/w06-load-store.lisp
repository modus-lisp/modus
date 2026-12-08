;;;; w06-load-store.lisp -- expect 15
;;;;
;;; W32 rung: w32-store + w32-load, in the CPU's byte order on both orders
;;; (68k and ppc32 are big-endian).  The words go to multiple-values extra
;;; slots, +MV-VALUES-ADDR+ + 80: #x100000E8 on every W32-capable port but
;;; bare ppc32, whose MV slots are at #x00900028 (its TLBs map 64 MB, so
;;; #x100000E8 is not memory there; target.lisp MV-SLOT-ADDRS-FOR).  Ordinary
;;; RAM, idle inside a probe.  The address is CHOSEN between two literals by
;;; comparing the folded constant, not computed: (+ #x10000098 80) is past
;;; 2^28, where a clean image has no inline arithmetic.
;;;
;;; A CLEAN image's arithmetic is inline only below ~2^28, and its :u32 MEM-REF
;;; promotes through runtime helpers it does not have (both measured on the
;;; base tree too), so every address is a literal and the stored bytes are read
;;; back one at a time with :u8, checked against +TARGET-BIG-ENDIAN+.
(defun probe ()
  (let* ((bp (= +mv-values-addr+ #x00900028))           ; bare ppc32
         (a (if bp #x00900078 #x100000E8)) (b (if bp #x0090007C #x100000EC))
         (a1 (if bp #x00900079 #x100000E9)) (a2 (if bp #x0090007A #x100000EA))
         (a3 (if bp #x0090007B #x100000EB)) (b3 (if bp #x0090007F #x100000EF))
         (h #x1122) (l #x3344) (h8 32768) (one 1))
    (%w32 (w32-store a 0 (w32-join h l)))
    (%w32 (w32-store b 0 (w32-join h8 one)))
    (let* ((be (= +target-big-endian+ 1))
           (b0 (mem-ref a :u8)) (b1 (mem-ref a1 :u8))
           (b2 (mem-ref a2 :u8)) (b3v (mem-ref a3 :u8))
           (c0 (if be
                   (and (= b0 #x11) (= b1 #x22) (= b2 #x33) (= b3v #x44))
                   (and (= b0 #x44) (= b1 #x33) (= b2 #x22) (= b3v #x11))))
           (c1 (%w32 (w32-eq (w32-load a 0) (w32-join h l))))
           (c2 (%w32 (w32-hi16 (w32-load b 0))))
           (c3 (= (mem-ref (if be b b3) :u8) #x80)))
      (+ (if c0 1 0) (if (= c1 1) 2 0) (if (= c2 #x8000) 4 0) (if c3 8 0)))))
