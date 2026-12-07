;;;; net/win32-xaml.lisp -- a window of Windows' own controls (XAML), on the WinRT bridge.
;;;;
;;;; Windows draws its current controls -- buttons, text boxes, toggles, lists, menus, in the
;;;; system's light or dark theme and accent colour -- with XAML.  A desktop program hosts them
;;;; in a window of its own through a XAML island (DesktopWindowXamlSource); this makes one in a
;;;; W32-WINDOW-OPEN window and keeps it the size of the window.  The controls themselves are
;;;; made and wired through the bridge (net/win32-winrt-bridge.lisp): WRT-NEW, WRT-SET, WRT-ON.
;;;;
;;;;   (xaml-window W H TITLE)          the window, its island in place; NIL if this Windows has
;;;;                                    no XAML hosting
;;;;   (xaml-window-show XW ELEMENT)    ELEMENT (a UIElement) as everything in the window
;;;;   (xaml-window-events XW TIMEOUT)  the window's events since the last call, waiting up to
;;;;                                    TIMEOUT ms: W32-WINDOW-EVENTS' (:close) (:resize W H) ...,
;;;;                                    and (:winrt ID SENDER ARGS) for each WRT-ON handler that ran
;;;;   (xaml-window-close XW)
;;;;   (xaml-load TEXT)                 the element XAML markup TEXT describes (XamlReader.Load);
;;;;                                    TEXT's root names the presentation namespace
;;;;   (xaml-find ROOT NAME)            the element x:Name NAME under ROOT, or 0
;;;;   (xaml-box VALUE)                 VALUE (a string, number or boolean) as an object, for a
;;;;                                    property of type Object: a Button's Content, a Header
;;;;
;;;; THE MANIFEST.  Windows hosts XAML only for a program whose manifest says which Windows it
;;;; was tested on (maxversiontested, 10.0.18362.0 or later, and no later than the Windows it
;;;; runs on).  modus-windows-x64.exe has no manifest; an app made by
;;;; scripts/build-win-app.lisp has one (--console keeps the console, for development).
;;;;
;;;; The thread that makes the window must be the one that runs its events: XAML is
;;;; single-threaded (WRT-UI-OPEN puts the thread in a single-threaded apartment).

(in-package "MODUS-INT")

(defvar *xaml-manager* nil "WindowsXamlManager, once per thread")

(defun xaml-window (width height title)
  "A window WIDTH x HEIGHT titled TITLE, holding a XAML island: #(WIN SOURCE NATIVE ISLAND NATIVE2)."
  (wrt-ui-open)
  (unless *xaml-manager*
    (setq *xaml-manager*
          (handler-case (wrt-static "Windows.UI.Xaml.Hosting.WindowsXamlManager" "InitializeForCurrentThread")
            (error (e)
              (format *error-output* "~&xaml-window: ~a~%" e)
              (return-from xaml-window nil)))))
  (let* ((win (or (w32-window-open width height title) (return-from xaml-window nil)))
         (source (wrt-new "Windows.UI.Xaml.Hosting.DesktopWindowXamlSource"))
         ;; IDesktopWindowXamlSourceNative, classic COM: AttachToWindow (3), get_WindowHandle (4)
         (native (w32-com-query source "3cbcf1bf-2f76-4e9c-96ab-e84b37972554")))
    (w32-com-call native 3 (aref win 0))
    (let ((xw (vector win source native (nth-value 2 (w32-com-call native 4 '(:out :ptr))) 0)))
      ;; Tab, the arrow keys and accelerators reach the controls only if the island sees each
      ;; message first (IDesktopWindowXamlSourceNative2::PreTranslateMessage); an image older
      ;; than W32-WINDOW-PRETRANSLATE runs without that
      (when (fboundp 'w32-window-pretranslate)
        (let ((native2 (w32-com-query source "e3dcd8c7-3057-4692-99c3-7b7720afda31")))
          (unless (eql native2 0)
            (setf (aref xw 4) native2)
            (funcall 'w32-window-pretranslate win native2))))
      (%xaml-fit xw)
      xw)))

(defun %xaml-fit (xw)
  (multiple-value-bind (ok err rect)
      (w32-call* :bool "user32.dll!GetClientRect" (aref (aref xw 0) 0) '(:buf 16))
    (declare (ignore ok err))
    (flet ((u32 (i) (+ (aref rect i) (* 256 (aref rect (+ i 1))))))
      ;; SWP_SHOWWINDOW
      (w32-call* :bool "user32.dll!SetWindowPos" (aref xw 3) 0 0 0 (u32 8) (u32 12) #x40))))

(defun xaml-window-show (xw element)
  (wrt-set (aref xw 1) "Content" element)
  element)

(defun xaml-window-events (xw timeout-ms)
  (let ((out nil))
    (dolist (e (w32-window-events (aref xw 0) timeout-ms))
      (when (eq (first e) :resize) (%xaml-fit xw))
      (push e out))
    (dolist (e (wrt-ui-events))
      (push (cons :winrt e) out))
    (nreverse out)))

(defun xaml-window-close (xw)
  (when (fboundp 'w32-window-pretranslate) (funcall 'w32-window-pretranslate (aref xw 0) 0))
  (ignore-errors (wrt-send (aref xw 1) "Close"))
  (w32-com-release (aref xw 4))
  (w32-com-release (aref xw 2))
  (wrt-unref (aref xw 1))
  (w32-window-close (aref xw 0))
  nil)

(defun xaml-load (text)
  (wrt-static "Windows.UI.Xaml.Markup.XamlReader" "Load" text))

(defun xaml-find (root name)
  (or (wrt-send root "FindName" name) 0))

(defun xaml-box (value)
  (let ((pv "Windows.Foundation.PropertyValue"))
    (cond ((stringp value) (wrt-static pv "CreateString" value))
          ((or (eq value t) (null value)) (wrt-static pv "CreateBoolean" value))
          ((integerp value) (wrt-static pv "CreateInt32" value))
          ((realp value) (wrt-static pv "CreateDouble" (coerce value 'double-float)))
          (t (error "modus: xaml-box: ~s" value)))))
