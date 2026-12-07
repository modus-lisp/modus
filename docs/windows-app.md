# Your first Windows app

A native window drawn in Lisp, from the release zip alone: no git, compiler, Visual Studio or
administrator rights.  modus.exe opens the window and glass draws into it.  The result is an
`.exe` of your own that opens in a few seconds.

You need a release folder: download `modus-RELEASE.zip` from
[modus-lisp/dist](https://github.com/modus-lisp/dist/tree/main/bin) and unpack it.  Every
command below runs in that folder, the one that holds `modus-windows-x64.exe` and `src\`.

## 1. A window

Save this as `hello.lisp` in the release folder:

```lisp
;; glass and its dependencies are in the release's src\ folder
(setf asdf:*central-registry* (directory (merge-pathnames "src/*/" (uiop:getcwd))))
(asdf:load-system "glass/text")
(glass:default-font)        ; read the font now, so that a saved core carries it

(defvar *bg* (glass:rgb 250 250 247))

(defun draw (fb clicks)
  (glass:fb-fill fb *bg*)
  (glass:fb-text fb 20 20 "Hello from Common Lisp" :size 24 :color (glass:rgb 30 60 140))
  (glass:fb-text fb 20 64 (format nil "Clicks: ~D    (Esc quits)" clicks)
                 :size 16 :color (glass:rgb 20 20 20)))

(defun main ()
  (let* ((w 480) (h 160)
         (fb (glass:make-framebuffer w h *bg*))
         (win (modus-int::w32-window-open w h "Hello"))
         (clicks 0) (buttons 0))
    (flet ((show ()
             (draw fb clicks)
             (modus-int::w32-window-present win (glass:fb-pixels fb) w 0 0 w h)))
      (show)
      (loop
        (dolist (e (modus-int::w32-window-events win 250))   ; waits up to 250 ms
          (case (first e)
            ((:close) (modus-int::w32-window-close win) (exit))
            ((:key) (destructuring-bind (down keysym) (rest e)
                      (when (and down (= keysym #xff1b))       ; Escape
                        (modus-int::w32-window-close win) (exit))))
            ((:pointer) (let ((mask (second e)))
                          (when (and (logtest mask 1) (not (logtest buttons 1)))
                            (incf clicks) (show))               ; left button went down
                          (setf buttons mask)))
            ((:resize) (setf w (second e) h (third e))
                       (glass:fb-resize fb w h *bg*) (show))
            ((:paint) (show))))))))
```

Run it:

```bat
modus-windows-x64.exe --eval "(load \"hello.lisp\")" --eval "(main)"
```

The window shows a greeting and counts your clicks; Esc or its close box quits.  The first run
compiles glass and scribe (its font rasterizer) and takes about 30 seconds; the compiled files
are kept in `%LOCALAPPDATA%\modus\fasl`, so later runs take about 12.  Edit `hello.lisp` and run
it again: that is the whole loop.

## 2. An app

Loading from source every time is slow, and a console window comes along.  Save the loaded
program as a core, then build an `.exe` of its own around it:

```bat
modus-windows-x64.exe --eval "(load \"hello.lisp\")" --eval "(save-and-die \"hello.core\")"
modus-windows-x64.exe --script src\modus\scripts\build-win-app.lisp ^
    --core hello.core --run "(main)" --name Hello --icon hello.png --out Hello.exe
```

`Hello.exe` is one file (about 90 MB): modus, your core, and the command line it starts with,
with your name, icon and version, and no console window.  It needs neither `src\` nor the
core next to it; copy it anywhere and double-click it.  It starts in a few seconds.

`build-win-app.lisp` needs a release newer than 20261207; with 20261207, run it from a newer
`src\modus\scripts\` with `--exe modus-windows-x64.exe` and the app gets its icon, name and
manifest but cannot start a core.

`build-win-app.lisp`'s flags:

| Flag | Gives |
|---|---|
| `--out FILE` | the app (required) |
| `--core FILE` | the core it starts |
| `--run FORM` | a form to evaluate at start-up, after the core is restored; repeat for more |
| `--name NAME` | the product name Explorer shows (default: `--out`'s name) |
| `--description TEXT` | what Task Manager and the taskbar call it |
| `--version A.B.C.D` | default `1.0.0.0` |
| `--company TEXT` | |
| `--icon FILE` | a `.ico`, or a square `.png` of at most 256 x 256; without one, Windows shows its generic icon |
| `--console` | keep the console, for a program that prints |
| `--args TEXT` | more start-up arguments, as a command line |

The app also carries a manifest that turns on the current style of Windows' own controls
(Common Controls 6, so a `MessageBox` looks like Windows 11's, not Windows 95's) and
per-monitor DPI.  A core belongs to the exact executable that saved it, so build the app with
the `modus-windows-x64.exe` that saved the core (the default), and rebuild both after updating
modus.  `docs/save-and-die.md` has the rest about cores.

A Start-menu entry or Desktop shortcut is an ordinary shortcut to `Hello.exe`.

## 3. Windows' own controls

The window above is glass drawing pixels.  Windows' current controls -- buttons, toggles, text
boxes, lists, in the system's theme -- are XAML, and `modus-winrt` (in `src\modus\`) puts them in
a window and calls them by name.  Save this as `controls.lisp`:

```lisp
(setf asdf:*central-registry* (directory (merge-pathnames "src/*/" (uiop:getcwd))))
(asdf:load-system "modus-winrt")

(in-package "MODUS-INT")

(defun controls ()
  (let* ((xw (or (xaml-window 520 320 "Controls") (error "no XAML here")))
         (root (xaml-load "
<StackPanel xmlns='http://schemas.microsoft.com/winfx/2006/xaml/presentation'
            xmlns:x='http://schemas.microsoft.com/winfx/2006/xaml'
            Margin='24' Spacing='12'>
  <TextBlock Text='Windows controls, from Lisp' FontSize='22'/>
  <TextBlock x:Name='status' Text='Nothing yet'/>
  <Button x:Name='button' Content='Click me'/>
  <ToggleSwitch x:Name='toggle' Header='A toggle'/>
  <TextBox x:Name='name' PlaceholderText='Your name' Width='260' HorizontalAlignment='Left'/>
</StackPanel>"))
         (status (xaml-find root "status"))
         (box (xaml-find root "name"))
         (clicks 0))
    (wrt-on (xaml-find root "button") "Click" :click)
    (wrt-on (xaml-find root "toggle") "Toggled" :toggle)
    (wrt-on box "TextChanged" :typed)
    (xaml-window-show xw root)
    (loop
      (dolist (e (xaml-window-events xw 50))
        (case (first e)
          (:close (xaml-window-close xw) (return-from controls))
          (:winrt
           (destructuring-bind (id sender args) (rest e)
             (declare (ignore args))
             (wrt-set status "Text"
                      (ecase id
                        (:click (format nil "Clicked ~d time~:p" (incf clicks)))
                        (:toggle (format nil "The toggle is ~:[off~;on~]" (wrt-get sender "IsOn")))
                        (:typed (format nil "Hello, ~a" (wrt-get box "Text"))))))))))))
```

Windows shows XAML only in a program whose manifest says it was tested on Windows 10 1903 or
later, and `modus-windows-x64.exe` has no manifest.  Make a copy that has one -- an app built
with no core, keeping its console -- and run the example with it:

```bat
modus-windows-x64.exe --script src\modus\scripts\build-win-app.lisp --console --out modus-dev.exe
modus-dev.exe --eval "(load \"controls.lisp\")" --eval "(modus-int::controls)"
```

As an app, the same as part 2:

```bat
modus-windows-x64.exe --eval "(load \"controls.lisp\")" --eval "(save-and-die \"controls.core\")"
modus-windows-x64.exe --script src\modus\scripts\build-win-app.lisp ^
    --core controls.core --run "(modus-int::controls)" --run "(exit)" --name Controls --out Controls.exe
```

**Every control and property by name.**  The bridge reads Windows' own description of its
runtime (`C:\Windows\System32\WinMetadata`), so everything in `Windows.UI.Xaml` -- and the rest
of the Windows Runtime -- is reachable without a declaration:

| Call | Does |
|---|---|
| `(wrt-new CLASS ARG...)` | a new object: `(wrt-new "Windows.UI.Xaml.Controls.Slider")` |
| `(wrt-get OBJ PROP)` / `(wrt-set OBJ PROP VALUE)` | a property: `(wrt-set slider "Maximum" 10d0)` |
| `(wrt-send OBJ METHOD ARG...)` | a method: `(wrt-send (wrt-get panel "Children") "Append" slider)` |
| `(wrt-static CLASS METHOD ARG...)` | a static method |
| `(wrt-on OBJ EVENT ID)` | a handler: `(:winrt ID SENDER ARGS)` arrives from `xaml-window-events` each time EVENT fires |
| `(wrt-unref OBJ)` | let go of an object the bridge returned |
| `(xaml-window W H TITLE)`, `(xaml-window-show XW ELEMENT)`, `(xaml-window-events XW MS)`, `(xaml-window-close XW)` | the window |
| `(xaml-load TEXT)`, `(xaml-find ROOT NAME)` | elements from XAML markup, and one by `x:Name` |
| `(xaml-box VALUE)` | a string, number or boolean as an object, for a property of type Object (a Button's `Content`) |

Arguments are Lisp values: strings, numbers (a double property wants a double: `22d0`), `t` and
`nil`, an enum member as a keyword (`:left`), a struct as a list of its fields (a `Thickness`
is `'(8 8 8 8)`).  Microsoft's documentation of `Windows.UI.Xaml.Controls` lists the classes,
their properties and their events.

## Two things that will bite

- **Read what you need before saving.** A core carries what was loaded, not files read later:
  `(glass:default-font)` in `hello.lisp` reads the font while `src\` is there.  Do the same for
  any `.ttf` or data file the app opens.
- **Output goes nowhere without a console.** That covers `*standard-output*`,
  `*error-output*` and `*trace-output*`, where `time` and warnings print.  Run `(main)` from
  `modus-windows-x64.exe` while you develop and the console keeps them; build with `--console`
  to keep it in the app.

## What you have to work with

**The window** (`net/win32-window.lisp`, built into `modus-windows-x64.exe`; symbols in
`MODUS-INT`).  Make every call on the thread that opened the window.

| Call | Does |
|---|---|
| `(w32-window-open W H TITLE)` | opens a window with a W x H client area, returns it (NIL on failure).  `(aref win 0)` is its `HWND` |
| `(w32-window-present WIN PIXELS PW X0 Y0 X1 Y1)` | shows the rectangle `[X0,X1) x [Y0,Y1)` of PIXELS, a row PW pixels wide; pass glass's `(fb-pixels fb)` |
| `(w32-window-events WIN TIMEOUT-MS)` | the events since the last call, waiting up to TIMEOUT-MS for one |
| `(w32-window-close WIN)` | closes it |

The events:

| Event | Means |
|---|---|
| `(:key DOWN KEYSYM)` | a key went down (DOWN true) or up; KEYSYM is an X keysym: a character's code for printable keys, `#xff0d` Enter, `#xff1b` Escape, `#xff08` Backspace, `#xff51`-`#xff54` the arrows |
| `(:pointer MASK X Y)` | the mouse moved or a button changed.  MASK: 1 left, 2 middle, 4 right, 8 wheel up, 16 wheel down |
| `(:resize W H)` | the user resized the window; resize the framebuffer to W x H and redraw |
| `(:paint)` | Windows wants the window redrawn |
| `(:close)` | the close box was clicked |

Sizes and positions are logical pixels: on a 150% display the window is 1.5 times larger and
the pointer's X and Y come back in your units.

**Drawing** is [glass](https://github.com/modus-lisp/glass) (`src\glass\`): `make-framebuffer`,
`fb-resize`, `fb-fill`, `fb-rect`, `fb-frame`, `fb-blit` and `rgb`, and from `glass/text`,
`fb-text` (which returns the x where the text ended), `text-width`, `default-font` (a
sans-serif face; `(default-font t)` is its bold) and `load-font` for a `.ttf`.  Glass ships one
monospaced font:
`(glass:load-font (asdf:system-relative-pathname :glass "fonts/IosevkaTerm-Regular.ttf"))`.

**The rest of Windows** is `w32-call*`, any exported function of any DLL by name:

```lisp
(modus-int::w32-call* :s32 "user32.dll!MessageBoxW" 0 "Hello from modus" "modus" 0)
```

`docs/win64.md` describes its argument and result types.

**Every other library** in `src\` loads the same way glass did, with ASDF, once
`asdf:*central-registry*` points at `src\*\`.

## Not yet

- **Arrays in the bridge.** A WinRT method that takes or returns an array (`byte[]`, say)
  cannot be called through `wrt-send` yet.
- **The glass desk runs in a browser, not a native window.** glass's `SERVE-NATIVE`, which puts
  the desk in a window like this one, is on glass's `native-window` branch and not in a
  release.  `desk.cmd` serves the desk to your browser instead.
