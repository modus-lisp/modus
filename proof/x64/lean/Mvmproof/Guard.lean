import Mvmproof.Emit

/-!
# The shared-store guard

Once a second thread or a coroutine was started (`livesA` is not 0), every store of a word into
an object asks the guard first.  It is one routine per image (`emit-shared-store-guard-sub`),
called with the target and the value pushed.  It refuses a store that would put a pointer to an
object of this thread's own two semispaces into an object that is not in them; everything else
goes on, no register changed.  `guardLets` is what it lets through.
-/
namespace Mvmproof
variable [Gca]

/-- `%ssg-load-rax` -/
def ssgLoad (v : Nat) (d : UInt8) : List UInt8 :=
  if phys v = some 0 then [0x48, 0x8B, 0x44, 0x24, d] else loadV v 0

/-- What the guard does with threads live: target and value pushed, the routine `off` after
the call. -/
def guardPreT (t v : Nat) : List UInt8 := ePush 0 ++ ssgLoad t 0 ++ ePush 0 ++ ssgLoad v 8 ++ ePush 0
def guardCallT (t v : Nat) (off : Int) : List UInt8 := guardPreT t v ++ (eCallTo off ++ ([0x48, 0x83, 0xC4, 0x10] ++ ePop 0))

/-- `#x10000DB8`: not 0 once a second thread was started -/
def livesA : UInt64 := 0x10000DB8
def livesT : List UInt8 := [0x83, 0x3C, 0x25] ++ le32 0x10000DB8 ++ [0]

/-- `emit-shared-store-guard` -/
def guardT (t v : Nat) (off : Int) : List UInt8 :=
  livesT ++ (eJccTo 4 (guardCallT t v off).length ++ guardCallT t v off)
/-- Where its call ends. -/
def guardEnd (t v : Nat) : Nat := 14 + (guardPreT t v).length + 5

/-- The window's words the guard reads: its own segment base (0: the main thread's), the two
semispaces, and their size (0: none, as in a coroutine's window). -/
def selfA : UInt64 := 0x10000C30
def ssA : UInt64 := 0x10005040
def ssB : UInt64 := 0x10005048
def ssSize : UInt64 := 0x10005050
def guardWords : List UInt64 := [selfA, ssA, ssB, ssSize]

/-- `x` is in this thread's semispaces. -/
def inOwn (M : Nat → UInt8) (fs x : UInt64) : Bool :=
  decide (x - read64 M (fs + ssA) < read64 M (fs + ssSize)) || decide (x - read64 M (fs + ssB) < read64 M (fs + ssSize))

/-- The guard lets `v` into the object `t`: `v` is no pointer to a cons, function or object, or
this is the main thread, or `v` is not in the thread's own semispaces, or `t` is in them too. -/
def guardLets (M : Nat → UInt8) (fs t v : UInt64) : Bool :=
  v.toUInt32 &&& 5 != 1 || read64 M (fs + selfA) == 0 || !inOwn M fs (v &&& 0xFFFFFFFFFFFFFFF0) || inOwn M fs (t &&& 0xFFFFFFFFFFFFFFF0)

/-- mov rcx,rax ; sub rcx,fs:[lo] ; cmp rcx,fs:[size] ; jb: is RAX in one semispace? -/
def ownT (lo : List UInt8) (off : UInt8) : List UInt8 :=
  [0x48, 0x89, 0xC1, 0x64, 0x48, 0x2B, 0x0C, 0x25] ++ lo ++ [0x64, 0x48, 0x3B, 0x0C, 0x25, 0x50, 0x50, 0x00, 0x10, 0x0F, 0x82, off, 0, 0, 0]

/-- The routine: push rax ; push rcx ; mov rax,[rsp+24] ; mov ecx,eax ; and ecx,5 ; cmp ecx,1 ; jne ok ;
mov rcx,fs:[self] ; test rcx,rcx ; je ok ; and rax,-16 ; the value in A or B: mine ; jmp ok ;
mine: mov rax,[rsp+32] ; and rax,-16 ; the target in A or B: ok ;
mov rcx,[rsp+16] ; mov fs:[site],rcx ; mov qword fs:[marker],1 ; ud2 ;
ok: pop rcx ; pop rax ; ret -/
def guardRtT : List UInt8 :=
  [0x50, 0x51, 0x48, 0x8B, 0x44, 0x24, 0x18, 0x89, 0xC1, 0x83, 0xE1, 0x05, 0x83, 0xF9, 0x01, 0x0F, 0x85, 0xAD, 0, 0, 0,
   0x64, 0x48, 0x8B, 0x0C, 0x25, 0x30, 0x0C, 0x00, 0x10, 0x48, 0x85, 0xC9, 0x0F, 0x84, 0x9B, 0, 0, 0,
   0x48, 0x83, 0xE0, 0xF0] ++
  ownT [0x40, 0x50, 0x00, 0x10] 0x20 ++ ownT [0x48, 0x50, 0x00, 0x10] 0x05 ++ [0xE9, 0x5C, 0, 0, 0] ++
  [0x48, 0x8B, 0x44, 0x24, 0x20, 0x48, 0x83, 0xE0, 0xF0] ++
  ownT [0x40, 0x50, 0x00, 0x10] 0x38 ++ ownT [0x48, 0x50, 0x00, 0x10] 0x1D ++
  [0x48, 0x8B, 0x4C, 0x24, 0x10, 0x64, 0x48, 0x89, 0x0C, 0x25, 0x60, 0x50, 0x00, 0x10,
   0x64, 0x48, 0xC7, 0x04, 0x25, 0x58, 0x50, 0x00, 0x10, 0x01, 0, 0, 0, 0x0F, 0x0B,
   0x59, 0x58, 0xC3]

/-- The guard's routine is at `T`. -/
def GuardAt (code : List UInt8) (base T : Nat) : Prop := T ≠ gcA ∧ base ≤ T ∧ ∃ rest, code.drop (T - base) = guardRtT ++ rest

end Mvmproof
