// modus-ui-mac.m — a native macOS window, framebuffer, keyboard and mouse for a modus image.
// The AppKit counterpart of host/ios/modus-ui.m: the SAME pseudo-syscalls (1001-1008, documented
// there), so an image that draws on the phone draws in a Mac window with no change.  Differences:
//
//   - AppKit owns the main thread (modus_mac_main runs the run loop); the image runs on a thread of
//     its own, as on iOS, and every UI call from it waits until the window is up.
//   - The mouse, not touches: button 1 is a press (type 1), a drag (2) and a release (3).  Hover is
//     not sent -- the image has no hover, and a move stream would flood the event queue.
//   - The keyboard is the hardware one.  Command-modified keys go to the menu (Quit, Hide, ...) and
//     are NOT sent to the image; everything else is, as a keysym (see keysym_for).
//   - There is no on-screen keyboard, so KEYBOARD (1006) only moves focus, and no type-7 events come.
//   - The frame clock is a CVDisplayLink, not a CADisplayLink (macOS has no UIKit).
//
// Only built with MODUS_MAC_GUI (build-macos.sh --gui).  The CLI runner does not link AppKit.

#import <AppKit/AppKit.h>
#import <IOSurface/IOSurfaceRef.h>
#import <QuartzCore/QuartzCore.h>
#include <os/lock.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

#define NEV 512
#define WANT_W 1280          // the window's starting size, in points (kiln's default screen)
#define WANT_H 800

static long ui_scale = 2;            // pixels per point: the backing scale of the window's screen
static uint32_t *fb;                 // the surface's base address (BGRA, one word a pixel)
static long fb_w, fb_h;              // the window's content, in pixels, as it is now
static long fb_cap;                  // the surface's side: square, large enough for every screen
static long fb_stride;               // the surface's row length in pixels (rows are padded)
static IOSurfaceRef fb_surface;
// TWO SURFACES: the window shows show_surface, and a blit goes straight into it -- the image's own framebuffer is
// already the frame being drawn, and what it blits is finished.  A frame that FILLS (a resize's clear, before the
// repaint over it) is STAGED instead: fill and blit then draw into fb_surface, and PRESENT copies what that frame
// changed into show_surface, so the window never shows the clear (seen in flashes when it did).  Only what the
// staged frame drew is copied, so fb_surface being stale everywhere else does not matter.
static IOSurfaceRef show_surface;
static int staging;                  // this frame filled: it draws into fb_surface, and PRESENT copies it over
static uint32_t *show_fb;
static long show_stride;
// What fill and blit have changed since the last present, in pixels: [x0, x1) x [y0, y1); empty when x1 <= x0.
static long dirty_x0, dirty_y0, dirty_x1, dirty_y1;
static dispatch_semaphore_t frame_tick;   // signalled by the display link once a refresh
static dispatch_semaphore_t ui_ready;
static dispatch_once_t ui_once;
static NSWindow *window;
static NSView *fb_view;
static os_unfair_lock ev_lock = OS_UNFAIR_LOCK_INIT;
static uint64_t events[NEV];
static unsigned ev_head, ev_tail;
static volatile int present_pending;
static volatile int frame_banked;
static CADisplayLink *display_link;

// --- the event queue -------------------------------------------------------------------------
// Same encoding as the iOS host: type<<40 | y<<20 | x for a pointer, type<<40 | keysym for a key,
// type<<40 | h<<20 | w for a resize (type 6).  Coordinates are pixels, origin top-left.

static void queue_event(uint64_t e) {
    os_unfair_lock_lock(&ev_lock);
    // A RESIZE REPLACES ONE STILL WAITING: dragging a window's edge sends dozens, and the image would lay itself out
    // for every size it passed through, behind the drag; the latest is the only one that matters.
    // A hover (5) likewise: only where the pointer is now matters, not every place it passed.
    uint64_t type = (e >> 40) & 0xFF;
    if ((type == 6 || type == 5) && ev_tail != ev_head && ((events[(ev_tail - 1) % NEV] >> 40) & 0xFF) == type)
        events[(ev_tail - 1) % NEV] = e;
    else if (ev_tail - ev_head < NEV)
        events[ev_tail++ % NEV] = e;
    os_unfair_lock_unlock(&ev_lock);
}

// MODUS_UI_DEBUG set: every input event is logged as it is queued
static int ui_debug(void) {
    static int debug = -1;
    if (debug < 0) debug = getenv("MODUS_UI_DEBUG") != NULL;
    return debug;
}

static void push_pointer(long type, long x, long y) {
    if (ui_debug()) fprintf(stderr, "modus-ui-mac: pointer type %ld at %ld,%ld\n", type, x, y);
    if (x < 0) x = 0;
    if (y < 0) y = 0;
    if (x >= fb_w) x = fb_w - 1;
    if (y >= fb_h) y = fb_h - 1;
    queue_event(((uint64_t)type << 40) | ((uint64_t)y << 20) | (uint64_t)x);
}

// THE POINTER LOCKED (a game's mouse-look): the cursor hidden and held where it is, and each move sent as how far
// it went (type 13), not where it is -- it never reaches the screen's edge.  DX in the low 20 bits and DY in the
// next 20, each two's complement, in points.
static int pointer_locked;

static void push_motion(double dx, double dy) {
    long x = lround(dx), y = lround(dy);
    if (!x && !y) return;
    queue_event(((uint64_t)13 << 40) | (((uint64_t)y & 0xFFFFF) << 20) | ((uint64_t)x & 0xFFFFF));
}

// A TRACKPAD GESTURE (type 15): which, in bits 32-35 -- 0 pinch (magnification), 1 rotation, 2 smart zoom (two
// fingers double-tapped), 3 swipe -- its phase in bits 36-37 (0 began, 1 changed, 2 ended), and its amount, a signed
// 32-bit number in the low bits: a pinch's change in thousandths (positive spreading), a rotation's in thousandths of
// a degree (positive counter-clockwise), a swipe's direction (1 left, 2 right, 3 up, 4 down).  The pointer's place is
// where it was last sent.
static void push_gesture(int kind, int phase, double amount) {
    long a = lround(amount);
    queue_event(((uint64_t)15 << 40) | ((uint64_t)(phase & 3) << 36) | ((uint64_t)(kind & 15) << 32)
                | (uint32_t)(int32_t)a);
}

static int gesture_phase(NSEventPhase p) {
    if (p & NSEventPhaseBegan) return 0;
    if (p & (NSEventPhaseEnded | NSEventPhaseCancelled)) return 2;
    return 1;
}

static void push_resize(long w, long h) {
    queue_event(((uint64_t)6 << 40) | ((uint64_t)h << 20) | (uint64_t)w);
}

static void push_key(uint32_t keysym) {
    queue_event(((uint64_t)4 << 40) | (uint64_t)keysym);
}

// A key PRESSED (8) or RELEASED (9) on its own.  A Mac sends each, the modifiers too, as X11 keysyms (Shift_L,
// Control_L, Alt_L, Super_L for Command), so Control-C reaches a terminal as the two keys it is, as over VNC.  Type 4
// is a press and its release at once: typing text in (a paste), and the phone's keyboard.
static void push_key_edge(uint32_t keysym, BOOL down) {
    if (ui_debug()) fprintf(stderr, "modus-ui-mac: key %s %#x\n", down ? "down" : "up", keysym);
    queue_event(((uint64_t)(down ? 8 : 9) << 40) | (uint64_t)keysym);
}

// THE BUTTONS HELD, X11's mask: 1 left, 2 middle, 4 right; 8 and 16 the wheel up and down, 32 and 64 left and right
// (each a press and a release, one notch).  A pointer event with its mask is type 12, the mask in bits 48 up; the
// left button alone keeps its own types (1 down, 2 drag, 3 up), as on the phone.
static unsigned buttons;

static void push_mask(unsigned mask, long x, long y) {
    if (ui_debug()) fprintf(stderr, "modus-ui-mac: buttons %u at %ld,%ld\n", mask, x, y);
    if (x < 0) x = 0;
    if (y < 0) y = 0;
    if (x >= fb_w) x = fb_w - 1;
    if (y >= fb_h) y = fb_h - 1;
    queue_event(((uint64_t)(mask & 0xFF) << 48) | ((uint64_t)12 << 40) | ((uint64_t)y << 20) | (uint64_t)x);
}

// THE MODIFIERS HELD, as last sent; all released when the window stops taking keys, or one would stay down for ever
// in the image (its release goes to whichever window took the keyboard).
static NSEventModifierFlags held_modifiers;
static const struct { NSEventModifierFlags flag; uint32_t keysym; } modifier_keys[] = {
    { NSEventModifierFlagShift,   0xffe1 },   // Shift_L
    { NSEventModifierFlagControl, 0xffe3 },   // Control_L
    { NSEventModifierFlagOption,  0xffe9 },   // Alt_L
    { NSEventModifierFlagCommand, 0xffeb },   // Super_L
};

static void set_modifiers(NSEventModifierFlags now) {
    for (size_t i = 0; i < sizeof modifier_keys / sizeof modifier_keys[0]; i++) {
        NSEventModifierFlags f = modifier_keys[i].flag;
        if ((now & f) != (held_modifiers & f)) push_key_edge(modifier_keys[i].keysym, (now & f) != 0);
    }
    held_modifiers = now;
}

// A Unicode code point as the X11 keysym the image expects: Latin-1 as itself, the rest in
// the 0x01000000 range.  Control characters are not text, so they are not sent.
static uint32_t keysym_for(uint32_t cp) {
    if (cp >= 0x20 && cp <= 0xff) return cp;
    if (cp > 0xff && cp < 0x110000) return 0x01000000 | cp;
    return 0;
}

// The keys that have no character, by their hardware key code (the same on every Mac keyboard
// layout).  Returns 0 for the rest, which are then typed as text.
static uint32_t special_keysym(unsigned short code) {
    switch (code) {
    case 36: case 76: return 0xff0d;   // Return, keypad Enter
    case 48:          return 0xff09;   // Tab
    case 51:          return 0xff08;   // Delete (backspace)
    case 117:         return 0xffff;   // Forward delete
    case 53:          return 0xff1b;   // Escape
    case 123:         return 0xff51;   // Left
    case 124:         return 0xff53;   // Right
    case 125:         return 0xff54;   // Down
    case 126:         return 0xff52;   // Up
    }
    return 0;
}

// --- the window -----------------------------------------------------------------------------

// The window: one that can be key and main with no title bar too, so a FULL-BLEED (borderless) window still takes
// the keyboard -- AppKit refuses a borderless window both, by default.  Close and Minimize are its own, so the Window
// menu's work when the buttons are hidden or gone.
@interface ModusWindow : NSWindow
@end
@implementation ModusWindow
- (BOOL)canBecomeKeyWindow { return YES; }
- (BOOL)canBecomeMainWindow { return YES; }
- (void)modusClose:(id)sender { (void)sender; [self close]; }
- (void)modusMinimize:(id)sender { [self miniaturize:sender]; }
@end

// A Command-drag moves the window (a full-bleed window has no title bar to take hold of); its events are the
// window's, not the image's, until the button comes up.
static BOOL moving_window;

@interface ModusView : NSView
@end
static void opened(int kind, NSString *url);       // below: a file or link for the image

// THE POINTER'S SHAPE over the window, as the image last said (modus_mac_pointer_shape); the arrow until it does.
static NSCursor *pointer_shape;
static NSView *fb_view_for_cursor;

@implementation ModusView
- (BOOL)isFlipped { return YES; }                  // y grows down, as the framebuffer does
- (BOOL)acceptsFirstResponder { return YES; }
// A click on a window that is not key would otherwise only activate it: NSView drops the first
// mouse-down unless it accepts first mouse.  The desk should react to that first click too.
- (BOOL)acceptsFirstMouse:(NSEvent *)event { (void)event; return YES; }
- (BOOL)wantsUpdateLayer { return NO; }
- (void)resetCursorRects {
    [self addCursorRect:self.bounds cursor:pointer_shape ? pointer_shape : NSCursor.arrowCursor];
}
// FILES DROPPED on the window go to the image (a DROPPED event each), as files opened with the app do.
- (NSDragOperation)draggingEntered:(id<NSDraggingInfo>)info { (void)info; return NSDragOperationCopy; }
- (BOOL)performDragOperation:(id<NSDraggingInfo>)info {
    NSArray<NSURL *> *urls = [info.draggingPasteboard readObjectsForClasses:@[ NSURL.class ]
                                                                    options:@{ NSPasteboardURLReadingFileURLsOnlyKey: @YES }];
    for (NSURL *u in urls) opened(1, u.path);
    return urls.count > 0;
}

// THE POINTER'S MOVES over the view, while the window is key (for hover): a tracking area that follows the view's size
- (void)viewDidMoveToWindow {
    if (self.window) [self registerForDraggedTypes:@[ NSPasteboardTypeFileURL ]];
    if (self.window && self.trackingAreas.count == 0)
        [self addTrackingArea:[[NSTrackingArea alloc]
                                  initWithRect:NSZeroRect
                                       options:NSTrackingMouseMoved | NSTrackingActiveInKeyWindow |
                                               NSTrackingInVisibleRect
                                         owner:self userInfo:nil]];
}

- (NSPoint)pixelPointOf:(NSEvent *)e {
    NSPoint p = [self convertPoint:e.locationInWindow fromView:nil];
    return NSMakePoint(p.x * ui_scale, p.y * ui_scale);
}
- (void)mouseDown:(NSEvent *)e {
    if (e.modifierFlags & NSEventModifierFlagCommand) {
        moving_window = YES;
        [self.window performWindowDragWithEvent:e];
        return;
    }
    buttons |= 1;
    NSPoint p = [self pixelPointOf:e];
    push_pointer(1, (long)p.x, (long)p.y);
}
- (void)mouseDragged:(NSEvent *)e {
    if (pointer_locked) { push_motion(e.deltaX, e.deltaY); return; }
    if (moving_window) return;
    NSPoint p = [self pixelPointOf:e];
    push_pointer(2, (long)p.x, (long)p.y);
}
- (void)mouseUp:(NSEvent *)e {
    if (moving_window) { moving_window = NO; return; }
    buttons &= ~1u;
    NSPoint p = [self pixelPointOf:e];
    push_pointer(3, (long)p.x, (long)p.y);
}

// THE OTHER BUTTONS: right (4) and middle (2), in the mask with whatever else is held.
- (void)button:(unsigned)bit down:(BOOL)down at:(NSEvent *)e {
    if (down) buttons |= bit; else buttons &= ~bit;
    NSPoint p = [self pixelPointOf:e];
    push_mask(buttons, (long)p.x, (long)p.y);
}
- (void)rightMouseDown:(NSEvent *)e { [self button:4 down:YES at:e]; }
- (void)rightMouseDragged:(NSEvent *)e {
    if (pointer_locked) { push_motion(e.deltaX, e.deltaY); return; }
    [self button:4 down:YES at:e];
}
- (void)rightMouseUp:(NSEvent *)e { [self button:4 down:NO at:e]; }
- (void)otherMouseDown:(NSEvent *)e { if (e.buttonNumber == 2) [self button:2 down:YES at:e]; }
- (void)otherMouseDragged:(NSEvent *)e { if (e.buttonNumber == 2) [self button:2 down:YES at:e]; }
- (void)otherMouseUp:(NSEvent *)e { if (e.buttonNumber == 2) [self button:2 down:NO at:e]; }

// HOVER: the pointer moving with no button down (type 5), as a mouse does and a finger cannot.
- (void)mouseMoved:(NSEvent *)e {
    if (pointer_locked) { push_motion(e.deltaX, e.deltaY); return; }
    if (buttons) return;
    NSPoint p = [self pixelPointOf:e];
    push_pointer(5, (long)p.x, (long)p.y);
}

// SCROLLING, as the wheel's notches: a press and a release of its button each.  A mouse wheel counts in lines, a
// trackpad in points (about 16 to a notch); the sign is the person's own (natural scrolling or not): content that
// should move down is the wheel turned up.
- (void)magnifyWithEvent:(NSEvent *)e { push_gesture(0, gesture_phase(e.phase), e.magnification * 1000); }
- (void)rotateWithEvent:(NSEvent *)e { push_gesture(1, gesture_phase(e.phase), e.rotation * 1000); }
- (void)smartMagnifyWithEvent:(NSEvent *)e { (void)e; push_gesture(2, 2, 0); }
- (void)swipeWithEvent:(NSEvent *)e {
    int dir = e.deltaX > 0 ? 1 : e.deltaX < 0 ? 2 : e.deltaY > 0 ? 3 : e.deltaY < 0 ? 4 : 0;
    if (dir) push_gesture(3, 2, dir);
}
- (void)scrollWheel:(NSEvent *)e {
    static double acc_y, acc_x;
    double per = e.hasPreciseScrollingDeltas ? 16 : 1;
    acc_y += e.scrollingDeltaY / per;
    acc_x += e.scrollingDeltaX / per;
    NSPoint p = [self pixelPointOf:e];
    for (; acc_y >= 1; acc_y -= 1)  { push_mask(buttons | 8, (long)p.x, (long)p.y);  push_mask(buttons, (long)p.x, (long)p.y); }
    for (; acc_y <= -1; acc_y += 1) { push_mask(buttons | 16, (long)p.x, (long)p.y); push_mask(buttons, (long)p.x, (long)p.y); }
    for (; acc_x >= 1; acc_x -= 1)  { push_mask(buttons | 32, (long)p.x, (long)p.y); push_mask(buttons, (long)p.x, (long)p.y); }
    for (; acc_x <= -1; acc_x += 1) { push_mask(buttons | 64, (long)p.x, (long)p.y); push_mask(buttons, (long)p.x, (long)p.y); }
}

// THE MODIFIERS, pressed and released, each as its own key.  A key's own event says which are held, too, and is
// believed over what was last sent: one pressed while another window had the keyboard, or a key sent by a program
// with its modifiers as flags only, brings no flagsChanged.
static void sync_modifiers(NSEvent *e) {
    set_modifiers(e.modifierFlags & (NSEventModifierFlagShift | NSEventModifierFlagControl |
                                     NSEventModifierFlagOption | NSEventModifierFlagCommand));
}
- (void)flagsChanged:(NSEvent *)e { sync_modifiers(e); }

// A key's keysym: one with no character by its code; otherwise its character -- with Control or Command held, the
// key's own (c for Control-C, not the control code AppKit makes of it).  0: none, or more than one character.
static uint32_t keysym_of(NSEvent *e) {
    uint32_t ks = special_keysym(e.keyCode);
    if (ks) return ks;
    BOOL chord = (e.modifierFlags & (NSEventModifierFlagControl | NSEventModifierFlagCommand)) != 0;
    NSString *s = chord ? e.charactersIgnoringModifiers : e.characters;
    if (s.length == 0) return 0;
    NSRange first = [s rangeOfComposedCharacterSequenceAtIndex:0];
    if (first.length != s.length) return 0;
    uint32_t cp = 0;
    [s getBytes:&cp maxLength:4 usedLength:NULL encoding:NSUTF32LittleEndianStringEncoding
        options:0 range:first remainingRange:NULL];
    return keysym_for(cp);
}

// A string typed in: each character a press and its release (type 4).
static void type_text(NSString *s) {
    [s enumerateSubstringsInRange:NSMakeRange(0, s.length)
                          options:NSStringEnumerationByComposedCharacterSequences
                       usingBlock:^(NSString *ch, NSRange r, NSRange er, BOOL *stop) {
        (void)r; (void)er; (void)stop;
        uint32_t cp = 0;
        [ch getBytes:&cp maxLength:4 usedLength:NULL encoding:NSUTF32LittleEndianStringEncoding
             options:0 range:NSMakeRange(0, ch.length) remainingRange:NULL];
        uint32_t k = (cp == '\n' || cp == '\r') ? 0xff0d : (cp == '\t' ? 0xff09 : keysym_for(cp));
        if (k) push_key(k);
    }];
}

// KEYS, pressed and released.  The menu has first claim on Command keys (Quit, Close, Minimize, the Edit menu); a
// Command key it does not claim comes here and goes to the image, with Super_L held, for its apps.
// AppKit does not send the release of a key pressed with Command held, so that one is sent pressed and released at
// once, and its keyUp (if one comes) is not.
- (void)keyDown:(NSEvent *)e {
    sync_modifiers(e);
    uint32_t ks = keysym_of(e);
    BOOL command = (e.modifierFlags & NSEventModifierFlagCommand) != 0;
    if (ks) {
        if (!e.isARepeat || !command) push_key_edge(ks, YES);
        if (command) push_key_edge(ks, NO);
    } else if (e.characters.length) type_text(e.characters);    // several characters at once
}
- (void)keyUp:(NSEvent *)e {
    if (e.modifierFlags & NSEventModifierFlagCommand) return;
    uint32_t ks = keysym_of(e);
    if (ks) push_key_edge(ks, NO);
    sync_modifiers(e);
}

// THE EDIT MENU, the standard selectors (so a native text field over the desk has its own).  Paste types the
// clipboard's text in; Cut, Copy and Select All are sent as the keys they are -- Command with X, C or A -- for the
// image's app to take as it means them.
static void command_chord(uint32_t letter) {
    BOOL held = (held_modifiers & NSEventModifierFlagCommand) != 0;
    if (!held) push_key_edge(0xffeb, YES);
    push_key_edge(letter, YES);
    push_key_edge(letter, NO);
    if (!held) push_key_edge(0xffeb, NO);
}
- (void)paste:(id)sender {
    (void)sender;
    NSString *s = [[NSPasteboard generalPasteboard] stringForType:NSPasteboardTypeString];
    if (!s.length) return;
    // typed with Command up, or each character would be a Command key to the image
    BOOL held = (held_modifiers & NSEventModifierFlagCommand) != 0;
    if (held) push_key_edge(0xffeb, NO);
    type_text(s);
    if (held) push_key_edge(0xffeb, YES);
}
- (void)copy:(id)sender { (void)sender; command_chord('c'); }
- (void)cut:(id)sender { (void)sender; command_chord('x'); }
- (void)selectAll:(id)sender { (void)sender; command_chord('a'); }
@end

// THE APP'S OWN EVENTS, for the image: files and links opened with the app (Finder's Open With, `open`, a link in the
// app's URL scheme) and files dropped on its window, and a quit the image may hold up to finish what it is doing.
// The Swift side sets the hooks (host/macos/swift/MacChrome.swift); what comes before it does -- a file opened at
// launch -- is kept and handed over then (modus_mac_opened_flush).
void (*modus_mac_opened_hook)(int kind, const char *url);   // KIND 0 opened, 1 dropped
int (*modus_mac_quit_hook)(void);   // 1: the image is told and answers (Swift's mac_quit_reply); 0: quit now
static NSMutableArray *pending_opened;

static void opened(int kind, NSString *url) {
    if (!url) return;
    if (modus_mac_opened_hook) { modus_mac_opened_hook(kind, url.UTF8String); return; }
    if (!pending_opened) pending_opened = [NSMutableArray array];
    [pending_opened addObject:@[ @(kind), url ]];
}

void modus_mac_opened_flush(void) {
    if (!modus_mac_opened_hook) return;
    for (NSArray *a in pending_opened) modus_mac_opened_hook([a[0] intValue], [a[1] UTF8String]);
    [pending_opened removeAllObjects];
}

// Modifiers held when the window stops taking keys are released in the image (their releases go elsewhere).
static void release_modifiers(void) { set_modifiers(0); }

// The pointer's shape over the window: 0 arrow, 1 I-beam (text), 2 pointing hand (a link, a button), 3 open hand
// (something that can be dragged), 4 closed hand (being dragged), 5 crosshair, 6 resize left-right, 7 resize
// up-down, 8 not allowed.  Main thread.
void modus_mac_pointer_shape(int kind) {
    NSArray<NSCursor *> *all = @[ NSCursor.arrowCursor, NSCursor.IBeamCursor, NSCursor.pointingHandCursor,
                                  NSCursor.openHandCursor, NSCursor.closedHandCursor, NSCursor.crosshairCursor,
                                  NSCursor.resizeLeftRightCursor, NSCursor.resizeUpDownCursor,
                                  NSCursor.operationNotAllowedCursor ];
    NSCursor *c = all[(kind >= 0 && kind < (int)all.count) ? kind : 0];
    if (c == pointer_shape) return;
    pointer_shape = c;
    if (fb_view_for_cursor) [fb_view_for_cursor.window invalidateCursorRectsForView:fb_view_for_cursor];
    // and now, if the pointer is already over the window (cursor rects take effect as it moves)
    if (fb_view_for_cursor && !pointer_locked) {
        NSPoint p = [fb_view_for_cursor convertPoint:fb_view_for_cursor.window.mouseLocationOutsideOfEventStream fromView:nil];
        if (NSPointInRect(p, fb_view_for_cursor.bounds)) [c set];
    }
}

// Lock the pointer (ON) or let it go.  Main thread.  The window losing the keyboard lets it go too: a locked,
// hidden pointer must never be left behind in another app.
void modus_mac_pointer_lock(int on) {
    if (on == pointer_locked) return;
    pointer_locked = on;
    CGAssociateMouseAndMouseCursorPosition(on ? false : true);
    if (on) [NSCursor hide]; else [NSCursor unhide];
}

// The menu bar: an application menu with Quit, which is what Cmd-Q and the user expect.
@interface ModusAppDelegate : NSObject <NSApplicationDelegate, NSWindowDelegate>
@end

// The surface is bigger than the window (it has to hold the largest screen).  The layer shows it ONE TO ONE from its
// top left corner (contentsGravity top-left, at the screen's scale) and the window cuts off the rest: so resizing the
// window shows more or less of the last frame, and never stretches it while the image draws the next one.
static void set_pixel_size(long w, long h) {
    if (w < 1) w = 1;
    if (h < 1) h = 1;
    if (w > fb_cap) w = fb_cap;
    if (h > fb_cap) h = fb_cap;
    fb_w = w;
    fb_h = h;
}

// How much of the content's top the title bar covers, in pixels: none, unless the content runs under a transparent
// title bar (host/macos/swift/MacWindow.swift's window_chrome).  The image reads it as the top of the safe area
// (1001 3), as the phone's status bar is, and lays itself out below it.
static long safe_top_px;

// The window's content in pixels, and its covered top, as they are now; a change to either is a resize event, which
// the image lays itself out again for.  The window resizing calls it, and so does a change of its chrome.
static void refit(void) {
    if (!fb_view) return;
    NSSize pts = fb_view.bounds.size;
    long w = (long)(pts.width * ui_scale), h = (long)(pts.height * ui_scale);
    long top = 0;
    if (window && (window.styleMask & NSWindowStyleMaskFullSizeContentView))
        top = (long)((pts.height - window.contentLayoutRect.size.height) * ui_scale);
    if (top < 0) top = 0;
    if (w == fb_w && h == fb_h && top == safe_top_px) return;
    safe_top_px = top;
    set_pixel_size(w, h);
    push_resize(fb_w, fb_h);
}

// For the Swift side, after it changes the window's chrome (the content's size and covered top change with it, and
// AppKit sends no resize for that).  Main thread.
void modus_mac_relayout(void) { refit(); }

// The app's name, as its bundle gives it (build-macos.sh writes it from MODUS_MAC_NAME): the window's first title,
// and the menu's.
static NSString *app_name(void) {
    NSString *name = [[NSBundle mainBundle] objectForInfoDictionaryKey:@"CFBundleDisplayName"];
    return name.length ? name : @"modus";
}

@implementation ModusAppDelegate
// The display link calls this on the main thread once per refresh; it only signals the image.
- (void)tick:(CADisplayLink *)link {
    (void)link;
    if (!__atomic_exchange_n(&frame_banked, 1, __ATOMIC_ACQ_REL)) dispatch_semaphore_signal(frame_tick);
}
- (BOOL)applicationShouldTerminateAfterLastWindowClosed:(NSApplication *)app {
    (void)app;
    return YES;
}
// A FILE OR LINK OPENED WITH THE APP: a file's path, or a link as it is.
- (void)application:(NSApplication *)app openURLs:(NSArray<NSURL *> *)urls {
    (void)app;
    for (NSURL *u in urls) opened(0, u.isFileURL ? u.path : u.absoluteString);
}
// A QUIT the image asked to hear of: it finishes what it is doing and says so (mac_quit_reply) -- or, five seconds on,
// the app quits anyway.
- (NSApplicationTerminateReply)applicationShouldTerminate:(NSApplication *)app {
    (void)app;
    if (modus_mac_quit_hook && modus_mac_quit_hook()) {
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 5 * NSEC_PER_SEC), dispatch_get_main_queue(), ^{
            [NSApp replyToApplicationShouldTerminate:YES];
        });
        return NSTerminateLater;
    }
    return NSTerminateNow;
}
- (void)applicationWillTerminate:(NSNotification *)n {
    (void)n;
    _exit(0);                      // the image thread is still running; do not run atexit under it
}
- (void)windowDidResize:(NSNotification *)n {
    (void)n;
    refit();
}
- (void)windowDidResignKey:(NSNotification *)n {
    (void)n;
    modus_mac_pointer_lock(0);
    release_modifiers();
}
- (void)applicationDidFinishLaunching:(NSNotification *)n {
    (void)n;
    NSRect want = NSMakeRect(0, 0, WANT_W, WANT_H);
    window = [[ModusWindow alloc] initWithContentRect:want
                                         styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable |
                                                   NSWindowStyleMaskMiniaturizable | NSWindowStyleMaskResizable
                                           backing:NSBackingStoreBuffered
                                             defer:NO];
    window.title = app_name();
    window.delegate = self;
    window.releasedWhenClosed = NO;
    window.acceptsMouseMovedEvents = YES;          // hover
    // full screen in any chrome: a borderless (full-bleed) window is not offered it unless it asks
    window.collectionBehavior |= NSWindowCollectionBehaviorFullScreenPrimary;

    ModusView *v = [[ModusView alloc] initWithFrame:want];
    v.wantsLayer = YES;
    v.layer.magnificationFilter = kCAFilterNearest;
    v.layer.contentsScale = ui_scale;
    v.layer.opaque = YES;
    v.layer.geometryFlipped = YES;     // row 0 of the surface is the top of the view
    // one to one from the top left, never stretched (set_pixel_size).  BOTTOM-left, as Core Animation names it: the
    // geometry is flipped, and in a flipped layer its "top" is the bottom of the screen
    v.layer.contentsGravity = kCAGravityBottomLeft;
    v.layer.masksToBounds = YES;                   // the window cuts off the rest of the (larger) surface
    if (show_surface) v.layer.contents = (__bridge id)show_surface;
    fb_view = v;
    fb_view_for_cursor = v;
    window.contentView = v;
    if (show_surface) v.layer.contents = (__bridge id)show_surface;   // again: the view joined a window
    [window makeFirstResponder:v];
    [window center];
    [window makeKeyAndOrderFront:nil];
    [window orderFrontRegardless];
    set_pixel_size((long)(want.size.width * ui_scale), (long)(want.size.height * ui_scale));
    fprintf(stderr, "modus-ui-mac: window visible=%d frame=%.0fx%.0f at %.0f,%.0f windows=%lu policy=%ld\n",
            (int)window.isVisible, window.frame.size.width, window.frame.size.height,
            window.frame.origin.x, window.frame.origin.y, (unsigned long)NSApp.windows.count,
            (long)NSApp.activationPolicy);

    // THE FRAME CLOCK: the view's display link (macOS 14+) signals FRAME_TICK once a refresh, and
    // WAIT-FRAME waits on it.  At most one tick is banked, so a slow frame does not let the next
    // ones run back to back.  The link is per view, so it follows the window to another screen.
    display_link = [v displayLinkWithTarget:self selector:@selector(tick:)];
    [display_link addToRunLoop:[NSRunLoop mainRunLoop] forMode:NSRunLoopCommonModes];

    dispatch_semaphore_signal(ui_ready);
}
@end

static void build_menu(void) {
    NSMenu *bar = [[NSMenu alloc] init];
    NSMenuItem *appItem = [[NSMenuItem alloc] init];
    [bar addItem:appItem];
    NSMenu *appMenu = [[NSMenu alloc] initWithTitle:app_name()];
    [appMenu addItemWithTitle:[NSString stringWithFormat:@"Quit %@", app_name()]
                       action:@selector(terminate:) keyEquivalent:@"q"];
    appItem.submenu = appMenu;
    // THE EDIT MENU: the standard selectors, so a native text field has Cut, Copy, Paste and Select All, and the
    // desk has them as ModusView's (paste types the clipboard in)
    NSMenuItem *editItem = [[NSMenuItem alloc] init];
    [bar addItem:editItem];
    NSMenu *editMenu = [[NSMenu alloc] initWithTitle:@"Edit"];
    [editMenu addItemWithTitle:@"Cut" action:@selector(cut:) keyEquivalent:@"x"];
    [editMenu addItemWithTitle:@"Copy" action:@selector(copy:) keyEquivalent:@"c"];
    [editMenu addItemWithTitle:@"Paste" action:@selector(paste:) keyEquivalent:@"v"];
    [editMenu addItemWithTitle:@"Select All" action:@selector(selectAll:) keyEquivalent:@"a"];
    editItem.submenu = editMenu;
    // THE WINDOW MENU: Minimize, Close and Full Screen by their usual keys, whichever chrome the window has (they
    // reach ModusWindow through the responder chain, so a full-bleed window, with no buttons, has them too)
    NSMenuItem *windowItem = [[NSMenuItem alloc] init];
    [bar addItem:windowItem];
    NSMenu *windowMenu = [[NSMenu alloc] initWithTitle:@"Window"];
    [windowMenu addItemWithTitle:@"Minimize" action:@selector(modusMinimize:) keyEquivalent:@"m"];
    [windowMenu addItemWithTitle:@"Close" action:@selector(modusClose:) keyEquivalent:@"w"];
    NSMenuItem *full = [windowMenu addItemWithTitle:@"Enter Full Screen" action:@selector(toggleFullScreen:)
                                      keyEquivalent:@"f"];
    full.keyEquivalentModifierMask = NSEventModifierFlagCommand | NSEventModifierFlagControl;
    windowItem.submenu = windowMenu;
    NSApp.windowsMenu = windowMenu;
    NSApp.mainMenu = bar;
}

// The image's calls through the bridges (Objective-C 1040, Swift 1060) wait here, on its own thread, until the window
// is up, as its window calls do: an app's first call (its window's chrome, say) can come before AppKit has finished
// launching, and found no window.
static void wait_ui(void);
void modus_mac_wait_ready(void) { if (ui_ready) wait_ui(); }

// The window's picture as the image last shown, fb_w x fb_h pixels (the framebuffer, not the native views over it): to
// print it.  The caller releases it.  Main thread.
CGImageRef modus_mac_snapshot(void) {
    if (!show_fb || fb_w <= 0 || fb_h <= 0) return NULL;
    size_t row = (size_t)fb_w * 4;
    NSMutableData *pixels = [NSMutableData dataWithLength:row * (size_t)fb_h];
    IOSurfaceLock(show_surface, kIOSurfaceLockReadOnly, NULL);
    for (long y = 0; y < fb_h; y++)
        memcpy((uint8_t *)pixels.mutableBytes + (size_t)y * row, show_fb + y * show_stride, row);
    IOSurfaceUnlock(show_surface, kIOSurfaceLockReadOnly, NULL);
    CGDataProviderRef provider = CGDataProviderCreateWithCFData((__bridge CFDataRef)pixels);
    CGColorSpaceRef rgb = CGColorSpaceCreateDeviceRGB();
    CGImageRef image = CGImageCreate((size_t)fb_w, (size_t)fb_h, 8, 32, row, rgb,
                                     kCGImageAlphaNoneSkipFirst | kCGBitmapByteOrder32Little, provider, NULL, true,
                                     kCGRenderingIntentDefault);
    CGColorSpaceRelease(rgb);
    CGDataProviderRelease(provider);
    return image;
}

// The window's content view, for the native components (host/macos/swift/): they are its subviews, over the
// framebuffer.  Main thread only, as AppKit is; NULL before the window is up.
void *modus_mac_root_view(void) { return (__bridge void *)fb_view; }

// Before the image thread starts: from then on a UI call waits for the window.
void modus_mac_init(void) { ui_ready = dispatch_semaphore_create(0); frame_tick = dispatch_semaphore_create(0); }

// The window's surface and the app's run loop.  Called on the main thread by the shim; it does
// not return -- the app ends with the window (or the image's exit()).
void modus_mac_main(void) __attribute__((noreturn));
void modus_mac_main(void) {
    @autoreleasepool {
        NSApplication *app = [NSApplication sharedApplication];
        [app setActivationPolicy:NSApplicationActivationPolicyRegular];
        ui_scale = (long)[NSScreen mainScreen].backingScaleFactor;
        if (ui_scale < 1) ui_scale = 1;
        CGFloat m = 0;
        for (NSScreen *s in NSScreen.screens)
            m = fmax(m, fmax(s.frame.size.width, s.frame.size.height));
        fb_cap = (long)(m * ui_scale);
        if (fb_cap < WANT_W * ui_scale) fb_cap = WANT_W * ui_scale;
        if (fb_cap < WANT_H * ui_scale) fb_cap = WANT_H * ui_scale;
        NSDictionary *props = @{ (id)kIOSurfaceWidth: @(fb_cap), (id)kIOSurfaceHeight: @(fb_cap),
                                 (id)kIOSurfaceBytesPerElement: @4,
                                 (id)kIOSurfacePixelFormat: @((uint32_t)'BGRA') };
        fb_surface = IOSurfaceCreate((__bridge CFDictionaryRef)props);
        if (fb_surface) {
            fb = (uint32_t *)IOSurfaceGetBaseAddress(fb_surface);
            fb_stride = (long)IOSurfaceGetBytesPerRow(fb_surface) / 4;
            memset(fb, 0, IOSurfaceGetAllocSize(fb_surface));
        } else {
            fb = calloc((size_t)(fb_cap * fb_cap), 4);
            fb_stride = fb_cap;
        }
        show_surface = IOSurfaceCreate((__bridge CFDictionaryRef)props);
        if (show_surface) {
            show_fb = (uint32_t *)IOSurfaceGetBaseAddress(show_surface);
            show_stride = (long)IOSurfaceGetBytesPerRow(show_surface) / 4;
            // opaque black where nothing is drawn yet (a window grown past the last frame): zero is see-through
            size_t words = IOSurfaceGetAllocSize(show_surface) / 4;
            for (size_t i = 0; i < words; i++) show_fb[i] = 0xFF000000;
        }
        dirty_x0 = dirty_y0 = fb_cap;      // nothing changed yet
        dirty_x1 = dirty_y1 = 0;
        ModusAppDelegate *delegate = [[ModusAppDelegate alloc] init];
        app.delegate = delegate;
        build_menu();
        [app activateIgnoringOtherApps:YES];
        [app run];
    }
    _exit(0);
}

// --- the pseudo-syscalls: the same contract as host/ios/modus-ui.m --------------------------

static void wait_ui(void) {
    dispatch_once(&ui_once, ^{
        dispatch_semaphore_wait(ui_ready, DISPATCH_TIME_FOREVER);
        dispatch_semaphore_signal(ui_ready);
    });
}

// What fill and blit changed, added to the region the next present copies.
static void mark_dirty(long x, long y, long w, long h) {
    if (w <= 0 || h <= 0) return;
    if (x < dirty_x0) dirty_x0 = x;
    if (y < dirty_y0) dirty_y0 = y;
    if (x + w > dirty_x1) dirty_x1 = x + w;
    if (y + h > dirty_y1) dirty_y1 = y + h;
}

static void present(void) {
    // THE FRAME IS DONE.  A staged frame's changes go into the surface the window shows -- here, on the image's
    // thread, which is the one that draws, so the copy is of a finished frame, never of the next being drawn.  An
    // ordinary frame is there already.
    if (staging && show_fb && dirty_x1 > dirty_x0 && dirty_y1 > dirty_y0) {
        IOSurfaceLock(show_surface, 0, NULL);
        size_t bytes = (size_t)(dirty_x1 - dirty_x0) * 4;
        for (long y = dirty_y0; y < dirty_y1; y++)
            memcpy(show_fb + y * show_stride + dirty_x0, fb + y * fb_stride + dirty_x0, bytes);
        IOSurfaceUnlock(show_surface, 0, NULL);
    }
    staging = 0;
    dirty_x0 = dirty_y0 = fb_cap;
    dirty_x1 = dirty_y1 = 0;
    if (__atomic_exchange_n(&present_pending, 1, __ATOMIC_ACQ_REL)) return;
    dispatch_async(dispatch_get_main_queue(), ^{
        __atomic_store_n(&present_pending, 0, __ATOMIC_RELEASE);
        if (!fb_view || !show_surface) return;
        // The layer re-reads the surface it shows (-setContentsChanged, as iOS's host), when it already shows it.  Otherwise --
        // the window can replace the layer when the view joins it -- it is given the surface afresh: assigning the
        // same object again is not a change to Core Animation.
        CALayer *l = fb_view.layer;
        SEL changed = NSSelectorFromString(@"setContentsChanged");   // not in the SDK's headers: asked for by name
        if (l.contents == (__bridge id)show_surface && [l respondsToSelector:changed]) {
            ((void (*)(id, SEL))[l methodForSelector:changed])(l, changed);
            return;
        }
        [CATransaction begin]; [CATransaction setDisableActions:YES];
        l.contents = nil;
        l.contents = (__bridge id)show_surface;
        [CATransaction commit];
    });
}

static long wait_frame(long ms) {
    if (!frame_tick) return -38;
    long r = dispatch_semaphore_wait(frame_tick, dispatch_time(DISPATCH_TIME_NOW, (int64_t)(ms > 0 ? ms : 1) * 1000000));
    __atomic_store_n(&frame_banked, 0, __ATOMIC_RELEASE);
    return r ? 1 : 0;
}

static long fill(long xy, long wh, long rgb) {
    long x = xy & 0xFFFF, y = (xy >> 16) & 0xFFFF, w = wh & 0xFFFF, h = (wh >> 16) & 0xFFFF;
    if (x >= fb_w || y >= fb_h) return 0;
    if (x + w > fb_w) w = fb_w - x;
    if (y + h > fb_h) h = fb_h - y;
    uint32_t c = ((uint32_t)rgb & 0xFFFFFF) | 0xFF000000;   // alpha 255: a 0 alpha is see-through
    staging = 1;                                            // this frame is drawn aside (see TWO SURFACES)
    for (long j = 0; j < h; j++) {
        uint32_t *row = fb + (y + j) * fb_stride + x;
        for (long i = 0; i < w; i++) row[i] = c;
    }
    mark_dirty(x, y, w, h);
    return 0;
}

static long blit(long src, long wh, long xy, long stride) {
    long w = wh & 0xFFFF, h = (wh >> 16) & 0xFFFF, x = xy & 0xFFFF, y = (xy >> 16) & 0xFFFF;
    if (x >= fb_w || y >= fb_h) return 0;
    long cw = x + w > fb_w ? fb_w - x : w, ch = y + h > fb_h ? fb_h - y : h;
    // THE SOURCE: a glass framebuffer's pixel vector, its row length STRIDE pixels (0: W).  Bit 32 of STRIDE says
    // it is packed -- a raw 0x00RRGGBB word a pixel (an image whose (unsigned-byte 32) vectors pack); otherwise a
    // pixel is a tagged fixnum word, the colour shifted up one.
    int packed = (stride >> 32) & 1;
    long row_px = stride & 0xFFFFFFFF;
    if (row_px <= 0) row_px = w;
    // straight into the surface the window shows, unless this frame is staged (see TWO SURFACES)
    int direct = !staging && show_fb;
    uint32_t *to = direct ? show_fb : fb;
    long to_stride = direct ? show_stride : fb_stride;
    for (long j = 0; j < ch; j++) {
        uint32_t *row = to + (y + j) * to_stride + x;
        if (packed) {
            // BGRA's words are glass's 0x00RRGGBB with alpha in the top byte, set opaque (a vectorised copy)
            const uint32_t *in = (const uint32_t *)(uintptr_t)src + j * row_px;
            for (long i = 0; i < cw; i++) row[i] = in[i] | 0xFF000000;
        } else {
            const uint64_t *in = (const uint64_t *)(uintptr_t)src + j * row_px;
            for (long i = 0; i < cw; i++) row[i] = ((uint32_t)(in[i] >> 1) & 0xFFFFFF) | 0xFF000000;
        }
    }
    if (!direct) mark_dirty(x, y, cw, ch);
    return 0;
}

int64_t modus_mac_call(int64_t nr, int64_t a0, int64_t a1, int64_t a2, int64_t a3) {
    if (!ui_ready) return -38;
    wait_ui();
    switch (nr) {
    case 1001: switch (a0) { case 0: return fb_w; case 1: return fb_h; case 2: return ui_scale;
                             case 3: return safe_top_px;   // the title bar, when the content runs under it
                             case 4: case 5: case 6: return 0;
                             default: return -22; }
    case 1002: { if (fb_surface) IOSurfaceLock(fb_surface, 0, NULL);
                 long r = fill(a0, a1, a2);
                 if (fb_surface) IOSurfaceUnlock(fb_surface, 0, NULL);
                 return r; }
    case 1003: present(); return 0;
    case 1005: { IOSurfaceRef sf = !staging && show_fb ? show_surface : fb_surface;
                 if (sf) IOSurfaceLock(sf, 0, NULL);
                 long r = blit(a0, a1, a2, a3);
                 if (sf) IOSurfaceUnlock(sf, 0, NULL);
                 return r; }
    case 1008: return wait_frame(a0);
    case 1007: {   // copy: the UTF-8 bytes at a0, a1 long, onto the general pasteboard
        NSString *s = [[NSString alloc] initWithBytes:(const void *)(uintptr_t)a0 length:(NSUInteger)a1
                                             encoding:NSUTF8StringEncoding];
        if (!s) return -22;
        dispatch_async(dispatch_get_main_queue(), ^{
            NSPasteboard *pb = [NSPasteboard generalPasteboard];
            [pb clearContents];
            [pb setString:s forType:NSPasteboardTypeString];
        });
        return 0;
    }
    case 1006:     // keyboard: a Mac has no on-screen one, so this only gives or takes focus
        dispatch_async(dispatch_get_main_queue(), ^{
            if (a0) [window makeFirstResponder:fb_view]; else [window makeFirstResponder:nil];
        });
        return 0;
    case 1004: {
        uint64_t e = 0;
        os_unfair_lock_lock(&ev_lock);
        if (ev_head != ev_tail) e = events[ev_head++ % NEV];
        os_unfair_lock_unlock(&ev_lock);
        return (long)e;
    }
    }
    return -38;
}
