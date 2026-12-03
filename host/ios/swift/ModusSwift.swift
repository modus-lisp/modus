// ModusSwift.swift -- what is left of the native components' Swift: the bridge.  The components themselves are made
// in Lisp now (vessel's darwin-ui.lisp, UIKit by C-CALL); what stays here, until the other Swift files go too:
//
//   - the event queue (send, ui_events_next) that Camera.swift, Speech.swift and the rest still send through, as
//     terms (Term.swift);
//   - adopt and the handle table, for the views those files make (a camera's preview): Lisp reaches one by
//     ui_view_pointer, and ui_forget lets it go once Lisp has taken it off the screen;
//   - registration (modus-swift.m's 1060 calls a function here by name) and modus_swift_install, which installs the
//     other files' calls.

import UIKit

typealias Call = @convention(c) (UInt, UInt, UInt, UInt, UInt, UInt) -> UInt

private var views: [UInt: UIView] = [:]
var nextHandle: UInt = 1
private var events: [Term] = []

func send(_ name: String, _ args: [Term]) {
    events.append(.list([.symbol(name: name, package: "KEYWORD")] + args))
}

func text(_ p: UInt, _ n: UInt) -> String {
    guard n > 0, let base = UnsafeRawPointer(bitPattern: p) else { return "" }
    return String(decoding: UnsafeRawBufferPointer(start: base, count: Int(n)), as: UTF8.self)
}

func rect(_ x: UInt, _ y: UInt, _ w: UInt, _ h: UInt) -> CGRect {
    CGRect(x: CGFloat(x), y: CGFloat(y), width: CGFloat(w), height: CGFloat(h))
}

// The views go into the key window's root view, over the app's own screen.
private func keyRoot() -> UIView? {
    let windows = UIApplication.shared.connectedScenes
        .compactMap { $0 as? UIWindowScene }
        .flatMap { $0.windows }
    return (windows.first { $0.isKeyWindow } ?? windows.first)?.rootViewController?.view
}

func adopt(_ v: UIView) -> UInt {
    let handle = nextHandle
    nextHandle += 1
    views[handle] = v
    keyRoot()?.addSubview(v)
    return handle
}

// events_next(buffer, capacity): the oldest event, encoded as a term into the buffer; its length in bytes, or 0
// if there is none (or it does not fit, which an event never does at 1 KB).
let eventsNext: Call = { buf, cap, _, _, _, _ in
    guard let e = events.first, let out = UnsafeMutableRawPointer(bitPattern: buf) else { return 0 }
    let bytes = e.encoded()
    guard bytes.count <= Int(cap) else { return 0 }
    events.removeFirst()
    bytes.withUnsafeBytes { out.copyMemory(from: $0.baseAddress!, byteCount: bytes.count) }
    return UInt(bytes.count)
}

// view_pointer(handle): the UIView itself, for Lisp's own components (vessel's darwin-ui.lisp) when one of theirs and
// one of these go into each other while the two kinds are both about.  Goes when this file does.
let viewPointer: Call = { h, _, _, _, _, _ in
    guard let v = views[h] else { return 0 }
    return UInt(bitPattern: Unmanaged.passUnretained(v).toOpaque())
}

// forget(handle): a view made here (a camera's preview) that Lisp took off the screen, let go of here too.
let forget: Call = { h, _, _, _, _, _ in
    views[h] = nil
    return 0
}

func register(_ name: String, _ fn: Call) {
    let p = unsafeBitCast(fn, to: UnsafeMutableRawPointer.self)
    name.withCString { modus_swift_register($0, p) }
}

// modus-swift.m calls this, once, before the first Lisp call.
@_cdecl("modus_swift_install")
public func modusSwiftInstall() {
    installSpeech()                                // Speech.swift: the platform's voice and ear
    #if !os(tvOS)
    installBluetooth()                             // Bluetooth.swift: LE links, for a mesh
    #endif
    installFiles()                                 // Files.swift: Documents, and the document picker (iCloud Drive)
    installCamera()                                // Camera.swift: a preview, frames, photos and video
    installMicrophone()                            // Microphone.swift: its samples, for Lisp
    installSpatial()                               // Spatial.swift: sound placed in three dimensions
    #if !os(tvOS)
    installNative()                                // Native.swift: app-grade components (an app, not the desk)
    #endif
    register("ui_events_next", eventsNext)
    register("ui_view_pointer", viewPointer)
    register("ui_forget", forget)
}

