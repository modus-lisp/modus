;;;; modus-winrt.asd -- the Windows Runtime by name, and windows of Windows' own controls, for
;;;; programs on modus-windows-x64.exe:
;;;;
;;;;   (asdf:load-system "modus-winrt")
;;;;
;;;; net/win32-winmd.lisp reads Windows' WinRT metadata, net/win32-winrt-bridge.lisp calls any
;;;; runtime class's methods by name through it (WRT-NEW, WRT-SEND, WRT-ON ...), and
;;;; net/win32-xaml.lisp hosts XAML's controls in a window.  docs/windows-app.md has a walk-through.
;;;; Their symbols are MODUS-INT's, beside the WinRT layer built into the image
;;;; (net/win32-winrt.lisp) that they stand on.

(asdf:defsystem "modus-winrt"
  :description "Any Windows Runtime class by name, and XAML's controls in a window, on modus.exe"
  :license "MIT"
  :serial t
  :components ((:file "net/win32-winmd")
               (:file "net/win32-winrt-bridge")
               (:file "net/win32-xaml")))
