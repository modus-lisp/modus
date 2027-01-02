# Spaces — an actor with a wall the hardware keeps

*Status: designed 2026-12-28.  Spaces for Lisp and for Linux programs (below)
work on bare x64, one core, as files loaded into an image; nothing in the image uses it yet.  Companion to
`docs/actors-on-coroutines.md`: that note says what an actor is, this one adds
a stronger wall to put round one.*

## The idea

An actor is already a process in every way but one: it has a mailbox, links, a
timeout, and values cross to it by copy.  What it lacks is a wall that holds
when the code inside is wrong.  A bad store, an endless loop with no safepoint
or a full heap in one actor is everybody's.

So there is one `spawn`, one `send` / `receive` / `link` / `monitor`, and a
choice of wall:

| wall | what the child is | what it costs |
|---|---|---|
| thread | what an actor is now | nothing new |
| space | a view of a frozen template of this image, on page tables of its own, in ring 3 | 16 KB and 0.05 ms, then the pages it writes |
| clean space | a fresh core, or a Linux program | its own size |

Messages are plain data in all three, so moving an actor behind a stronger
wall does not change its code.  A child reaches only what it was handed.

**The Linux ABI is a personality of the third row**, not the boundary itself:
a table from syscall numbers to what the parent answers.  File descriptors name
handles the parent gave; a number not in the table is ENOSYS and is recorded.

## The primitive

`(sp-enter context)` runs a context until it makes a syscall, faults or is
interrupted, and returns which.  To its caller it is a function call that takes
a while.  So whatever answers a child is ordinary Lisp in an ordinary thread;
none of it runs in an interrupt.  A round trip is 1.4 µs under KVM.

## Templates, not copy on write of the live image

`fork` as Unix has it does not suit a Lisp image.  Copy on write must copy when
*either* side writes, and our collector moves the parent's live heap and leaves
forwarding words all over the old one: the parent's first collection would
copy everything a living child still shares.

So a child starts from a **template**: one copy of the image, taken by
`(space-template)`, stopped where it asks for its first message, and never run
again.  Nobody writes it, so only the child's writes need trapping.  All its
children share it, and it goes when it has been replaced and its last child has
ended.

What crosses is what crosses to an actor: a message.  Here that is a function's
name or a lambda expression, and arguments.  A child therefore sees the image
as of the template and what it was sent; a function defined since needs a new
template, and a closure is refused.

Measured (KVM, a template of 22 MB, 2026-12-28):

| | |
|---|---|
| spawn and end | 0.05 ms, 16 KB |
| spawn, call a small function, send the answer, end | 2.6 ms, 0.7 MB |
| the same with a lambda expression to evaluate | 1.4 MB |
| a child that collects once | 2.9 ms, 1 MB |
| each further collection | 0.06 ms |

The first step forked the live image each time, for 24 MB and about 8 ms.

**The template is old space** (`docs/generational-gc.md`).  Before it stops it
calls `gc-tenure`, so all it holds becomes the old space of every child, which
a child's collector leaves where it is; and it collects twice more, which
leaves the cards clean.  Then a child's collection reads only the 512-byte
cards of the template that child has stored into.  Without this the child's
first collection copied the template's live data: 10 MB, and 4 ms a collection.
A child's major collection (`gc-major`, or a full old area) still copies it.

What the freeze finds dead in the heap (all but the old space and the live
young) is unmapped, so a child is given zeroes there.

## What works (step 1)

`net/x64-spaces.lisp`, checked by `test/x64-spaces/space.py IMAGE`, which needs
no rebuild: it loads the file over the serial line.  The image is
`build-x64-cl-repl.lisp` with `MODUS_X64_JIT=1`, and for `live.py` `MODUS_NET_BUILD=1
MODUS_NET_NOAUTO=1 MODUS_NET_BUFSZ=400000` too.

    (space-value (space-spawn '((lambda (x) (* 6 x)) 7)))   ; => (:VALUE 42)

- A function runs in a space on the arguments it was sent; globals it sets are
  its own, and neither the parent nor the next child sees them; it collects its own garbage; its errors come back as data.
- A hardware fault in a child is a condition in the child.
- No port, privileged instruction or write to the kernel's memory.
- `:limit` bounds a child's memory, in MB; at the limit, or when the pool is empty, it
  ends with `(:exit :out-of-memory)`.  `:ticks` bounds how long it runs before
  the parent has control again.  Ending a child gives everything back.

## A Linux program

`net/x64-linux.lisp`, checked by `test/x64-spaces/linux.py IMAGE [MODUS]`.

    (linux-run "/bin/busybox" '("sh" "-c" "echo $((6*7))") :files (linux-archive #x80000000))

A clean space: nothing of this image is in it but the entry page.  There is no
Linux under it either.  This is not a container (LXC gives a program the host's
kernel and hides parts of it); each syscall lands in a table of Lisp functions,
as in gVisor.  What the table lacks is ENOSYS and is reported (`:missed`).

- ELF, static or with the program's own `ld.so`.  Pages come when touched; a
  file's pages are the archive's own frames until they are written.
- The program reaches what it is handed and no more:
  - `:files`, a file system in memory.  What the program writes there is gone
    after it, unless it was given a `linux-tree`, which keeps it.
  - `:input`, a string, and an output that is collected; or `:tty`, a terminal
    whose keys and screen are Lisp functions.
  - `:net`, a Lisp function that is asked for each connection and answers it, or
    does not.  Without one, nobody can be reached.
- Threads and processes: clone, futex, fork, vfork, exec, wait, signals between
  them, pipes, epoll, inotify.  Fork copies the pages a process owns.  They take
  turns, by the timer; one runs at a time.
- A fault of its own goes to its own signal handler, with the frame Linux makes.

**Claude Code runs so** (`test/x64-spaces/claude.py IMAGE`): its real Linux
program, 326 MB, with a pretend model written in Lisp (`model.lisp`) at the end of
its socket.  It answers `-p`, writes a file and runs it with its Bash tool, and its
terminal interface takes a question and quits at ^C.

**With the real service** (`test/x64-spaces/live.py IMAGE DIR`, at a terminal):
`net/x64-linux-net.lisp` has a TCP client on the machine's own frames, the CMOS
clock, and the serial line as a terminal.  `(linux-outside hosts)` is a `:net` that
reaches the hosts named, by HTTPS, and nobody else: Lisp answers the program's
name server, so it is told of no other name, and any other address is refused.
Random bytes are RDRAND's, and without it `linux-outside` refuses, since TLS keys
would be guessable.  `live.py` keeps `/home` and `/work` on `DIR/disk.img`: the
login, the settings, the conversations.  Whoever can read that file has the login.
A machine that dies is started again and goes on with the last conversation
(`live-test.py` kills it to see); a new size of the terminal reaches the program.

**Files that stay** (`net/x64-linux-disk.lisp`, `test/x64-spaces/disk.py IMAGE`):
`(linux-keep tree '("/home" "/work"))` keeps directories on the first IDE disk, by DMA.
The disk is a log of what happened to the files, in one of two halves: frames with
a number and a sum, written a second after the first change in them, at fsync and
at the end.  A frame that is not whole ends the log, so what is read back is the
files as they were at one moment, about a second before the end at most.  A full
half, and each start, writes the files as they are to the other one.  A disk with something else on
it is refused.  All of it is in memory too, so it is for megabytes, not gigabytes.

**Files several trees show.**  `(linux-lend tree path files)` puts files that lie in memory
for good in a directory of a tree: the desk's fonts, in `/usr/share/fonts/modus` of every
environment.  All trees show the same frames, read only; a program that writes to such a file
gets a copy, in its own tree.  They are not kept on the disk.  Within one tree all programs
share the pages of a file; two trees share nothing else, but the directories of `linux-share`.

**A whole file system that stays** (`test/x64-spaces/store.py IMAGE`).  With a second
disk, the *store* (`*lxs-disk*`), the log only says where the pages of a file above 2 KB
are.  A page is read when it is first used, with up to 63 that follow it, into frames
that can be taken back at any time between two syscalls, the longest there first
(`lxk-make-room`); so a tree is there at once and may be larger than memory.  A page is
never written where the log has it: new contents go to free pages, then the disk is
flushed, then the log, and only then are the old pages free.  `(linux-base N)` gives the
files of an archive that is read the same way and never written, and `(linux-root kept
"/spaces/x/system" files)` is a file system that begins as those and keeps what becomes
of it; `/tmp`, `/run` and `/dev` are new each time, and a rename between them and the
rest is EXDEV, as between two file systems.  The store and the log know each other by a
number: one without the other is refused.

| program | time | its own memory | syscalls |
|---|---|---|---|
| busybox `echo`, `ls`, `sort`, `sh` | 15-26 ms | 0.3 MB | 48-79 |
| C, dynamic: printf, malloc, SIGSEGV caught | 56 ms | 3.2 MB | 55 |
| `modus-linux-x64`, an expression | 300 ms | 36 MB | 107 |
| Claude Code, `--version` | 280 ms | 11 MB | 871 |
| Claude Code, `-p`, one answer | 370 ms | 42 MB | 6,800 |
| Claude Code, its terminal interface, one question | 800 ms | 52 MB | 23,000 |
| Chromium 148 headless, one process: a page with a canvas, to a PNG | 1.1 s | | 23,000 |
| the same, its usual processes (zygote, GPU, network, renderer) | 2.6 s | | 40,000 |
| Wine 8, `cmd /c echo`: the wineserver and two Windows programs | | | 66,000 |

(Chromium's own sandbox is off, `--no-sandbox`: trusted pages only.  Wine had a
prefix made elsewhere, and no display.)

**Shared memory.**  A file that a program maps shared keeps its bytes in frames
from then on, and every mapping, read and write shows those; `memfd` with its
seals and anonymous shared memory are the same thing without a name.  Locks work
between processes, a page past the end of the file is SIGBUS, and the disk hears
of what is written through a mapping when it is unmapped, synced or left.
Unlike Linux nothing is written back while a mapping just stays.  Frames of files
nobody can reach any more are taken back every 32 MB.

**Sockets.**  Unix sockets with a name or an abstract one, pairs, and TCP and UDP
on the loopback: listen, accept, connect, half closes, messages kept apart,
and open files and credentials in messages.  They stay inside: nobody outside
reaches a program that listens.  `test/x64-spaces/linux.py` runs `c/shared.c` and
`c/sockets.c` here and on the machine's own Linux, and wants the same answers.

**Jobs, locks, terminals.**  Process groups and sessions, stop and continue (^Z, `fg`), locks by `flock` and
`fcntl` (of ranges, of open files too), and PTYs (`/dev/ptmx`, `/dev/pts/N`), as `c/jobs.c` and `c/pty.c` find
them on Linux.

**Several side by side.**  Each program that Lisp starts is the first of its own processes: it has its own process
numbers, names, terminal, files and network, and sees nothing of the others.  `(linux-go-on (list a b))` lets
them take turns and answers which one ended, and how.  `linux-share` lets two trees have a directory in common.

**Several in one.**  `(linux-session files)` is what a first process is to its children, without a process: the programs that
`(linux-add session path args)` puts in it have the files, each other's names and their sockets in common, and each its own terminal (`:tty`)
or a function that gets what it writes (`:out`), network (`:net`) and environment.  `linux-go-on` answers which of them ended, and
the others go on; `linux-end` ends one, `linux-stop` all.  To programs the session is nobody: whoever Lisp started has process 1
for a parent, which is not there (`test/x64-spaces/programs.py`).

Missing: UDP to outside but for names, users other than root.

**Programs nobody trusts.**  `net/x64-linux.lisp` has no raw access to memory: it reaches
programs' bytes, page tables and registers through the functions under "the gate" in
`net/x64-spaces.lisp`, and `space.py` checks that it stays so.  They know what each frame
is (free, the kernel's, a program's) and refuse anything that would show a program
something else, an address outside ring 3's, or a register value the way back to
ring 3 would fault on.  A mistake above the gate is then a wrong answer or a Lisp
error, and an error ends the process that caused it, `(:EXIT (:BUG syscall text))`, not
Modus; `*LX-MISTAKES*` lists them.  Sizes and counts have limits (1024 open files,
1000 threads and processes, 16384 mappings, 16 GB a file, 1 MB in a socket), and
the process at work when the Lisp heap stays over three quarters full is ended.
Programs run as user 1000 (`:uid`).  Two tests try to break it, with the page
tables checked meanwhile (`SP-CHECK`) and every frame counted afterwards:
`attack.py IMAGE`, 36 things a program should not get away with, and `fuzz.py IMAGE
[RUNS [FIRST]]`, random system calls and random machine code.

## Inside a larger program (the desk)

Spaces run beside a live Modus with threads, a screen and a network of its own; vessel's `src/pc-linux.lisp`
(the windows titled "space/linux: ", with Claude Code or a shell, and "space/windows: ", Windows programs by Wine,
from kiln's `bin/desk-linux` and `bin/desk-windows`) is the example.  Each environment is a session with an entry in the desk's menu:
Claude Code, shells, and every program whose package has a `.desktop` file, as soon as `apk` has installed it; each has its own window.
What such a host gives:

**Windows.**  `net/x64-linux-wayland.lisp` is a Wayland server without a screen: a program that connects to
`/run/modus/wayland-0` talks to Lisp, through the same door any host can open (`*LX-DOORS*`).  What it draws in memory it shares is
copied into Lisp vectors, and each of its windows is handed to the host, `*WL-HOST*`, as a `WLWIN`: the host shows it (`WL-DRAW`) and
says what happened to it (`WL-TELL`).  On the desk it is a window like any other, with the desk's frame, and a title that begins with
`space/linux: ` or `space/windows: `, whatever the program says.  Popups stay inside their window; there is no drag and no GPU yet.
The host sizes a window (`:SIZE w h full`), and the program has the last word: when it draws another size, the window takes that.  A program with a
frame of its own, as all of Windows' have, asks for the button held in it to move the window or pull at an edge (`:MOVE`, `(:PULL edge)`), or to be
as big as the screen (`:FULL`, `:UNFULL`); the desk does so only while that button is down in that window, and its own frame stays around it.
The clipboard is the host's (`WL-CLIP`, `*WL-CLIP-HOST*`): a text a program copies goes there at once, and stays when the program ends; between programs of one environment
other kinds go directly.  Text from elsewhere is given only to the window that has the keys, within three seconds of a key or a button that went to it.  Nothing a
program says is believed: one that breaks a rule, or wants too much, loses its connection and nothing else
(`test/x64-spaces/wayland.py`).

The pointer can be locked to a window, or kept inside it (`zwp_pointer_constraints_v1`, `zwp_relative_pointer_manager_v1`): games turn the
view with it.  The host is told (`:HOLD`, `WLWIN-HELD`), holds its pointer, and says where it would be if the screen had no edges
(`:POINTER mask x y t`); the program hears how far the mouse went.  A program gets this only for the window with the keys, just after
a key or a button went there; the host can take the pointer back at any time (`:LET-GO`), and then only a press in the window gives
it away again, whatever the program asks.

**D-Bus.**  `net/x64-linux-bus.lisp` is both buses, at `/run/modus/bus` (`DBUS_SESSION_BUS_ADDRESS=unix:path=/run/modus/bus`) and
`/run/dbus/system_bus_socket`, through the same doors, without a daemon.  Each environment has its own: names, calls, signals by rules and
files in messages go between its programs, and to nobody else.  With a host, `*DB-HOST*`, two names on the session's bus are Lisp's:
`org.freedesktop.Notifications`, and `org.freedesktop.portal.Desktop` with `OpenURI`, `FileChooser` and `Settings` (whether the desk is dark).
The host gets a `DBNOTE` or a `DBASK` and answers with `DB-TELL`.  On the desk (vessel's `src/pc-linux-ask.lisp`) a note is a plate at the upper
right; a link is shown with a QR code and can be copied, but nothing opens by itself; files are chosen from the environment's own.  All of it
says whose it is in the desk's words.  Nobody is on the system's bus, and services are not started by name (`test/x64-spaces/bus.py`,
which also tries this machine's gdbus, dbus-send and busctl).

**Sound.**  `net/x64-linux-sound.lisp` is a sound server at `/run/modus/pulse` (`PULSE_SERVER`): PulseAudio's protocol, version 20,
which SDL, Chromium and Wine speak.  It is there when there is a host, `*SND-HOST*`, which hears of each stream (`:OPEN`, `:CLOSE`)
and takes from it, on its own thread and at its own pace, one channel at 48 kHz (`SND-TAKE`); streams of other rates and kinds are
made into that.  What the host takes is what the program is asked for next, so the speaker is the clock.  `*SND-DELAY*` tells
programs how late they are heard, which players of films go by.  There is no microphone, no shared memory, nothing of other
programs, and the desk's own volume cannot be changed.  The library locks with futexes that lend a priority (`FUTEX_LOCK_PI`);
they are there, as locks that are handed on.

**Android.**  `net/x64-linux-android.lisp` has what Android's own programs expect besides Linux.  An environment made of
`(append (android-files) files)`, where `files` are those of an x86-64 Android (`/system`, `/apex`; Modus has none of them), gets its
properties by `(android-begin top)` from `*AN-PROPERTIES*` (`(android-properties text)` reads a `build.prop`); then its programs run as others do:

- **Binder**, at `/dev/binder`, `/dev/hwbinder` and `/dev/vndbinder`: objects, references and their counts, calls within calls, one-way
  calls in order, files, notices of deaths.  Each environment has its own; the memory a call arrives in can only be read.  The
  scattered buffers of `hwbinder` (`BC_TRANSACTION_SG`) are not there yet.
- **Properties:** the shared page all read, the socket that sets them; `ro.` ones are set once.  `ctl.` ones go to `*AN-ORDER*`.
- **The log:** what is written to `/dev/socket/logdw` and `/dev/kmsg` is in `*AN-LOG*`.
- **SELinux** says yes to everything: the wall is the space, not this.
- **userfaultfd**, which the garbage collector of Android's Java runtime moves objects with.

- **Users:** each program has its own user and groups, as Android gives its applications; files know whose they are, and carry
  extended attributes, on the disk too.  All of it is the environment's own: outside it nobody is anybody.

The whole system starts as well, applications and all (Android 15, tried with the image Google publishes for emulators, without
Google's services):

- **`net/x64-linux-android-init.lisp`** is `init` without the process: `(android-start top)` reads the `*.rc` files and does what they say.
  Services in `*IN-SKIPPED*` are not started, because Modus does their work or there is no hardware for it.  `persist.` properties
  are kept in `/data/property/modus`.
- **`net/x64-linux-android-net.lisp`** answers what is asked about networks and BPF.  Android sees an
  Ethernet port with an address that somebody typed in (10.0.2.15), and Modus is the service that has it (`netd`).  Whom applications
  reach is the environment's `LX-NET` as for any program; names are asked for at a socket that Lisp answers, and only those are found
  whose hosts may be reached.  Only IPv4, and nothing listens for calls from outside.
- **`net/x64-linux-android-screen.lisp`** is the graphics allocator, the hardware composer and the input devices: `(android-screen top wide high)`.
  Pictures are drawn by a renderer in software (SwiftShader); `net/android/mapper.c`, a small library for Android's side, gives it the
  buffers.  `(android-view d)` is what a window shows and tells (`ANDROID-DRAW`, `ANDROID-TELL`).
- Lisp takes part in binder as a process without a program: `(an-offer top name interface serve)` is a service whose calls the function
  `SERVE` answers.

- **Applications, not a telephone.**  `(android-applications top then)` finds those that can be started, with their names.  `(android-plug d wide
  high :dpi 160 :fine 1)` is one more screen (`fine` 2: drawn twice as large and shown at half that), `(android-open screen component then)` starts an application on it, `(android-size screen wide high)` gives it
  another size, `(android-left screen then)` asks whether anything is on it still, `(android-close screen then)` ends that and unplugs it.
  `(android-compile top packages then)` has Android compile their programs, `(android-install top bytes then)` installs a package.
  `(android-ask top service words then)` is what these are made of: a service is given the words that Android's `cmd` would give it,
  with no program started for that.

On the x64 desk (vessel `src/pc-android.lisp`) each application is a window of its own, and "space/android" is a menu of them.  It is there once
`ANDROID.IMG` is on the desk's partition, which kiln's `bin/desk-android` makes, with what applications need and none of the rest; it wants 8 GB of
memory.  `/data` is kept.  The mouse is a finger, its wheel pulls, the right button and Escape are Back.  Programs for ARM only do not run, nothing is
heard, and web pages (WebView) are left out.  The first start takes two to three
minutes; Android is frozen then, woken once, an application is tried, and it is frozen again; later starts go on from there.  More applications
come from the menu ("Install an application...", an https address) or by opening an `.apk` in Files; once no window is open Android is frozen
again, so that they stay.  Whom applications reach is in the environment's settings, as for Linux programs: nobody at first.
What an application keeps of its own is a file on the disk like any other; the rest of `/data` is as it was frozen.  The space's
settings say which hosts can be reached, whether applications may install others (F-Droid does; Android asks each time), and
whether they are drawn finer than shown.

**Frozen environments.**  `net/x64-linux-freeze.lisp`: `(linux-freeze top pages state :by session :id id)` writes an environment, while it runs, into
two files of another one (of `session`'s): every program's memory, and what Modus knows of its processes, threads, files, pipes, sockets and binder.
`(linux-thaw pages state :id id)` is that environment again, as often as wanted and on another start of the machine.

- It can be thawed, tried and frozen again: what is used from the thaw on is then known as well.
- Only the same Modus can thaw it: `id` has to say so, and the layout of each structure is compared.
- Pages are read when they are used.  From `(linux-watch top)` on until it is frozen the CPU's own notes of what was used are taken; those pages
  come first in the file, and the thaw reads them all at once.
- `:kept` and `:live` name files that are not to be as they were, but as they are now.
- The clocks go on from where they were, and the time of day is right; nobody sees either go back.
- `LX-NOT-NOW` is signalled when some program is in the middle of what Modus cannot write down, as a connection outside: a moment later it works.
- Pages a program does not want in a copy of itself (`MADV_WIPEONFORK`) are empty after a thaw, as they are in a child: libraries know by that not
  to go on with the same random numbers.

`test/x64-spaces/freeze.py` freezes programs in the middle of their work, thaws them once and twice, and compares what they compute.

`test/x64-spaces/android.py` checks binder, the start, the display and the keys with programs of its own, and with a directory of Android's
files, Android's tools.

**Waiting.**  A desk may have many hundreds of threads, nearly all of them waiting.  Who waits for a file is noted there, and `LX-NEWS` of
the file wakes them; whoever makes a file ready for something calls it.  Files that cannot say when they are ready (terminals, most
drivers: `LX-TOLD-P` knows) are asked every 2 ms.  All waits are looked at ten times a second in any case, and one that was over without
news is noted in `*LX-MISTAKES*` as `:MISSED`, which the tests look at.

- **Memory:** `(sp-map-ram lo hi)` maps free RAM, also above 4 GB, and answers the first address that can be
  used; its page tables are in its own first 2 MB.  `*sp-pool-lo*` to `*sp-pool-hi*` are the frames for spaces.
- **Randomness:** `*sp-entropy*`, a function of the number of bytes, for a processor without RDRAND.
- **Idle time:** `*lx-rest*`, a function of how long (ns) nothing could go on: the host sleeps there.
- **A disk:** `*lxd-other*`, a function called with `:read` or `:write` (sector, count, address), `:flush`,
  `:wait`, `:size`.  It decides what can be reached; the desk's cannot leave its one file.
- **A network:** `(linux-outside hosts :resolve f :connect g)`: only the hosts named, by the host's own TCP.
  Its second value, an `LXNET`, has the hosts of this one, which can change while it runs, and whom was asked for.
  The host may connect in any way it likes: the desk's proxy setting is a `:connect` that asks a proxy for a tunnel,
  and the program is told it is connected when the tunnel is there.
- **An end:** `*lx-stop*`, set by another thread, ends the programs; `linux-go` then answers `(:exit :stopped)`.
  `(linux-forget tree paths)` removes kept files and writes zeros over the log they were in.

The tests run with the pool above 4 GB when `BARE_HIGH=1`.

### What a call costs

A program's questions for the time do not reach the kernel: as on Linux, a page every process has (`lx-clock-page`,
`test/x64-spaces/clock.c`; `AT_SYSINFO_EHDR`) computes it from the CPU's counter, as `get-internal-real-time` does, in
some 30 ns.  Before, they were 98 of 100 syscalls on a desk with a game on it.  `SYS_clock_gettime` itself
still answers, with the same time.  The page is made again after a thaw.

Every other syscall is a Lisp function's work.  What made it dear was not the way in and out (`sp-enter`) but the Lisp around
it on a desk: variables read on a thread that is not the main one, calls that went by a bridge because threads were running
when they were first made (`%jit-settle-bridges`), and registers looked up in a list.

## Limits, today

- **Not for hostile code.**  A space of the second kind can *read* the image it
  template was taken from, low memory included.  Hostile code needs a clean space,
  as a Linux program has.  Its wall is tested, not proved, and nothing is done about
  what CPUs leak by themselves (Meltdown, Spectre): the entry pages are mapped in
  every space, though not the kernel's data.  Nor does one program's work have a fair
  share of the processor or of the Lisp heap.
- One core.  NMI, double fault and machine check have no stack of their own.
- Memory is a fixed pool, 128 MB unless the host gives another (`sp-map-ram`).  Taking a template needs whole free 2 MB pieces
  of it, about as many as the template is large; a desk's would not fit.
- A child has no AVX: those instructions fault in it.
- Messages cross as printed text, so only what prints readably.
- **A nearly full heap can collect for ever.**  When live data ends within the
  few KB that making the heap-exhausted error needs, each collection frees
  nothing and the next allocation asks for another.  This is the bare x64
  collector's, not a space's: the kernel's own heap did it once in 57 tries.
  In a space the parent can end it by `:ticks`; in the kernel nothing can.
  For about one size of data in five there is no room to report the error
  either: the last words go to the serial port, and a space ends there with
  `(:FAULT 13 ...)`, not with the error its parent could read.
  Hosted x64 stops with a message there (HEAP EXHAUSTED in translate-x64.lisp).

## Next, in order

1. `spawn` with a wall as an argument, so the actor API reaches spaces.
2. The same on bare AArch64 (EL0).  A board without an MMU refuses.
