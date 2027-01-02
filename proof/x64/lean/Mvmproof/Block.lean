import Mvmproof.Tls
import Mvmproof.Proofs.Coll

/-!
# The block operations

`:bulk-move` and `:bulk-fill` (the string instructions), and the `:kernel`s that are plain loops:
the run of equal lanes, Adler-32, and the rebase of a word vector.  The AES-CTR, GHASH and CPUID
kernels are not here (their instructions are not in the model).

Registers hold tagged words: an index or a count `i` is the word `2i`.  An object's data starts
7 past its pointer.
-/
namespace Mvmproof
variable [Gca]

inductive BOp where
  /-- `(bulk-move Vdst Vdi Vsrc Vsi Vn kind)`.  0: words, object to object, as `memmove`; 1: bytes,
  the same; 2: u32 lanes to raw memory at `Vdst + Vdi` (both fixnums), the top byte of each 0;
  3: bytes to raw memory; 4: u32 lanes to 3-byte pixels in a byte vector -/
  | move (d di s si n kind : Nat)
  /-- `(bulk-fill Varr Vi Vn Vval kind)`.  0: words; 1: bytes -/
  | fill (a i n v kind : Nat)
  /-- `(kernel Vd Vsrc Vi Vval Vn kind)`.  0: how many of the `n` lanes from `i` on, up to the
  first other one, are the lane `val`; 1: Adler-32 of `n` bytes, from the state `val`; 2: each of
  `n` word slots `x` becomes `x - val`, or -1 when `x < val` -/
  | kern (d s i v n kind : Nat)
  deriving Inhabited, DecidableEq

def BOp.ok : BOp → Prop
  | .move d di s si n k => okReg d ∧ okReg di ∧ okReg s ∧ okReg si ∧ okReg n ∧ k < 5
  | .fill a i n v k => okReg a ∧ okReg i ∧ okReg n ∧ okReg v ∧ k < 2
  | .kern d s i v n k => okReg d ∧ okReg s ∧ okReg i ∧ okReg v ∧ okReg n ∧ k < 3

/-- The vregs it reads, in the order its code stages them. -/
def BOp.uses : BOp → List Nat
  | .move d di s si n _ => [d, di, s, si, n]
  | .fill a i n v _ => [a, i, n, v]
  | .kern _ s i v n _ => [s, i, v, n]

/-! ## The loops -/

/-- `memmove`: the `n` bytes at `s`, as they were, to `d`. -/
def moveB (m : Nat → UInt8) (d s : UInt64) (n : Nat) : Nat → UInt8 := fun x =>
  if (UInt64.ofNat x - d).toNat < n ∧ x < 2 ^ 64 then m (s + (UInt64.ofNat x - d)).toNat else m x

/-- `n` u32 lanes from `s` on to the ones from `d` on, one after the other, the top byte 0. -/
def lanesUp (m : Nat → UInt8) (d s : UInt64) : Nat → (Nat → UInt8)
  | 0 => m
  | n + 1 => lanesUp (writeN m d (readZ m s 4 &&& 0xFFFFFF) 4) (d + 4) (s + 4) n

/-- The low three bytes of each of `n` u32 lanes from `s` on, packed from `d` on. -/
def pixUp (m : Nat → UInt8) (d s : UInt64) : Nat → (Nat → UInt8)
  | 0 => m
  | n + 1 => pixUp (writeN m d (readZ m s 4) 3) (d + 3) (s + 4) n

/-- How many of the `n` lanes from `a` on are `v`, up to the first that is not. -/
def runLen (m : Nat → UInt8) (v : UInt32) (a : UInt64) : Nat → Nat
  | 0 => 0
  | n + 1 => if (readZ m a 4).toUInt32 = v then runLen m v (a + 4) n + 1 else 0

/-- Adler-32's two sums over `n` bytes. -/
def adler (m : Nat → UInt8) (p : UInt64) (a b : Nat) : Nat → Nat × Nat
  | 0 => (a, b)
  | n + 1 =>
    let a' := (a + (m p.toNat).toNat) % 65521
    adler m (p + 1) a' ((b + a') % 65521) n

/-- Each of `n` words from `p` on less `v`, or the fixnum -1 when it was less than `v`. -/
def rebase (m : Nat → UInt8) (v p : UInt64) : Nat → (Nat → UInt8)
  | 0 => m
  | n + 1 =>
    let x := readZ m p 8
    rebase (writeN m p (if slt x v then 0xFFFFFFFFFFFFFFFE else x - v) 8) v (p + 8) n

/-! ## The spec -/

/-- The first byte of element `i` (a tagged word) of object `o`: words, bytes, u32 lanes. -/
def elW (o i : UInt64) : UInt64 := o + (i <<< 2) + 7
def elB (o i : UInt64) : UInt64 := o + sarW i 1 + 7
def elL (o i : UInt64) : UInt64 := o + (i <<< 1) + 7

/-- What it writes: address, bytes. -/
def BOp.wr (r : Nat → UInt64) : BOp → UInt64 × Nat
  | .move d di _ _ n k =>
    let c := (sarW (r n) 1).toNat
    match k with
    | 0 => (elW (r d) (r di), 8 * c)
    | 1 => (elB (r d) (r di), c)
    | 2 => (sarW (r d) 1 + sarW (r di) 1, 4 * c)
    | 3 => (sarW (r d) 1 + sarW (r di) 1, c)
    | _ => (elB (r d) (r di), 3 * c)
  | .fill a i n _ k =>
    let c := (sarW (r n) 1).toNat
    if k = 0 then (elW (r a) (r i), 8 * c) else (elB (r a) (r i), c)
  | .kern _ s i _ n k => if k = 2 then (elW (r s) (r i), 8 * (sarW (r n) 1).toNat) else (0, 0)

/-- What it reads. -/
def BOp.rd (r : Nat → UInt64) : BOp → UInt64 × Nat
  | .move _ _ s si n k =>
    let c := (sarW (r n) 1).toNat
    match k with
    | 0 => (elW (r s) (r si), 8 * c)
    | 1 | 3 => (elB (r s) (r si), c)
    | _ => (elL (r s) (r si), 4 * c)
  | .fill .. => (0, 0)
  | .kern _ s i _ n k =>
    let c := (sarW (r n) 1).toNat
    match k with
    | 0 => (elL (r s) (r i), 4 * c)
    | 1 => (elB (r s) (r i), c)
    | _ => (elW (r s) (r i), 8 * c)

/-- It stores tagged words into an object: with the collector on it marks their cards, and asks
whether other threads run. -/
def BOp.barrier : BOp → Bool
  | .move _ _ _ _ _ k | .fill _ _ _ _ k => k == 0
  | .kern .. => false

/-- When the spec says what it does: no span runs over the end of memory; a word move is of a
whole number of words (a fixnum count); and the raw copy, which only goes up, does not go to the
middle of its source. -/
def BOp.fine (r : Nat → UInt64) (o : BOp) : Prop :=
  (o.wr r).1.toNat + (o.wr r).2 < 2 ^ 64 ∧ (o.rd r).1.toNat + (o.rd r).2 < 2 ^ 64 ∧
  match o with
  | .move _ _ _ _ n k => (k = 0 → r n &&& 1 = 0) ∧
      (k = 3 → (o.wr r).1.toNat ≤ (o.rd r).1.toNat ∨ (o.rd r).1.toNat + (o.rd r).2 ≤ (o.wr r).1.toNat)
  | _ => True

/-- The memory after it. -/
def BOp.mem (r : Nat → UInt64) (m : Nat → UInt8) (o : BOp) : Nat → UInt8 :=
  match o with
  | .move _ _ _ _ n k =>
    match k with
    | 2 => lanesUp m (o.wr r).1 (o.rd r).1 (sarW (r n) 1).toNat
    | 4 => pixUp m (o.wr r).1 (o.rd r).1 (sarW (r n) 1).toNat
    | _ => moveB m (o.wr r).1 (o.rd r).1 (o.wr r).2
  | .fill _ _ n v k =>
    if k = 0 then stosUp m (o.wr r).1 (r v) 8 (sarW (r n) 1).toNat
    else stosUp m (o.wr r).1 (sarW (r v) 1) 1 (sarW (r n) 1).toNat
  | .kern _ _ _ v n k => if k = 2 then rebase m (r v) (o.wr r).1 (sarW (r n) 1).toNat else m

/-- A kernel's result, a fixnum. -/
def kernVal (r : Nat → UInt64) (m : Nat → UInt8) (o : BOp) : UInt64 :=
  match o with
  | .kern _ _ _ v n 0 => UInt64.ofNat (runLen m (sarW (r v) 1).toUInt32 (o.rd r).1 (sarW (r n) 1).toNat) <<< 1
  | .kern _ _ _ v n 1 =>
    let w := sarW (r v) 1
    let s := adler m (o.rd r).1 (w &&& 0xFFFF).toNat (w >>> 16).toNat (sarW (r n) 1).toNat
    ((UInt64.ofNat s.2 <<< 16) ||| UInt64.ofNat s.1) <<< 1
  | _ => 0

/-- What it does. -/
def stepB (s : S) (o : BOp) : S :=
  match o with
  | .kern d .. => ({ s with mem := o.mem s.reg s.mem }.set d (kernVal s.reg s.mem o)).clobber
  | _ => { s with mem := o.mem s.reg s.mem }.clobber

/-- The vregs unknown after it: a kernel goes through RAX, so VR is lost. -/
def kB (o : BOp) (K : Nat → Bool) : Nat → Bool :=
  match o with
  | .kern d .. => fun v => (K v || v == 16) && v != d
  | _ => K

/-! ## The translator's code -/

def pushT (rs : List Nat) : List UInt8 := rs.flatMap ePush
def popT (rs : List Nat) : List UInt8 := rs.flatMap ePop

/-- A VR operand after one that is not VR (`x64-vr-after-rax-load-p`). -/
def vrLate : List Nat → Bool
  | [] => false
  | v :: vs => if v = 16 then vrLate vs else vs.any (· == 16)

/-- The operands that are not VR into their slots, the last at `[rsp]`. -/
def slotsT : List Nat → List UInt8
  | [] => []
  | v :: vs => (if v = 16 then [] else loadV v 0 ++
      (if vs = [] then [0x48, 0x89, 0x04, 0x24] else [0x48, 0x89, 0x44, 0x24, UInt8.ofNat (8 * vs.length)])) ++ slotsT vs

/-- `emit-x64-stage-vregs`: the vregs pushed through RAX, the last one at `[rsp]`. -/
def stageB (vs : List Nat) : List UInt8 :=
  if vrLate vs then vs.flatMap (fun _ => ePush 0) ++ slotsT vs else vs.flatMap fun v => loadV v 0 ++ ePush 0

/-- cmp rdi,rsi ; jbe up ; lea rax,[rsi+rcx] ; cmp rdi,rax ; jae up ; lea rsi,[rsi+rcx-1] ;
lea rdi,[rdi+rcx-1] ; std ; rep movsb ; cld ; jmp done ; up: rep movsb ; done: -/
def memmoveT : List UInt8 :=
  [0x48, 0x39, 0xF7, 0x76, 0x19, 0x48, 0x8D, 0x04, 0x0E, 0x48, 0x39, 0xC7, 0x73, 0x10,
   0x48, 0x8D, 0x74, 0x0E, 0xFF, 0x48, 0x8D, 0x7C, 0x0F, 0xFF, 0xFD, 0xF3, 0xA4, 0xFC, 0xEB, 0x02, 0xF3, 0xA4]

/-- The card-range routine (`emit-x64-card-range-sub`) but for its `ret`: RAX the first byte, RDX the count. -/
def cardBodyT : List UInt8 :=
  [0x48, 0x85, 0xD2, 0x0F, 0x84, 0x85, 0, 0, 0, 0x51, 0x50, 0x52, 0x57,
   0x48, 0x8B, 0x0C, 0x25, 0xE0, 0x0C, 0x00, 0x10, 0x48, 0x85, 0xC9, 0x0F, 0x84, 0x6C, 0, 0, 0,
   0x48, 0x89, 0xC7, 0x48, 0x01, 0xD7, 0x48, 0x8B, 0x14, 0x25, 0xE8, 0x0C, 0x00, 0x10,
   0x48, 0x39, 0xD7, 0x0F, 0x86, 0x55, 0, 0, 0, 0x48, 0x39, 0xD0, 0x0F, 0x83, 0x03, 0, 0, 0, 0x48, 0x89, 0xD0,
   0x48, 0x83, 0xEF, 0x01, 0x48, 0x29, 0xD7, 0x48, 0xC1, 0xEF, 0x09, 0x48, 0x29, 0xD0, 0x48, 0xC1, 0xE8, 0x09,
   0x48, 0x8B, 0x14, 0x25, 0xF0, 0x0C, 0x00, 0x10, 0x48, 0x85, 0xD2, 0x0F, 0x84, 0x26, 0, 0, 0,
   0x48, 0x83, 0xEA, 0x01, 0x48, 0x39, 0xD7, 0x0F, 0x86, 0x03, 0, 0, 0, 0x48, 0x89, 0xD7,
   0x48, 0x39, 0xF8, 0x0F, 0x87, 0x0D, 0, 0, 0, 0xC6, 0x04, 0x01, 0x00, 0x48, 0x83, 0xC0, 0x01, 0xE9, 0xEA, 0xFF, 0xFF, 0xFF,
   0x5F, 0x5A, 0x58, 0x59]
def cardRangeT : List UInt8 := cardBodyT ++ [0xC3]
/-- The card-range routine is at `T`. -/
def RangeAt (code : List UInt8) (base T : Nat) : Prop := T ≠ gcA ∧ base ≤ T ∧ ∃ rest, code.drop (T - base) = cardRangeT ++ rest

/-- `cmp dword [livesA], 0`: other threads? -/
def soloT : List UInt8 := [0x83, 0x3C, 0x25] ++ le32 0x10000DB8 ++ [0]

/-- The words of a `:bulk-move` past the shared-store guard, one by one (`g` the guard's rel32):
push rcx ; push rsi ; sar rcx,1 ; top: test rcx,rcx ; jz done ; push rdi ; push [rsi] ; call ;
add rsp,16 ; add rsi,8 ; dec rcx ; jmp top ; done: pop rsi ; pop rcx -/
def guardsT (g : Int) : List UInt8 :=
  [0x51, 0x56, 0x48, 0xD1, 0xF9, 0x48, 0x85, 0xC9, 0x0F, 0x84, 0x18, 0, 0, 0, 0x57, 0xFF, 0x36, 0xE8] ++ le32 g ++
  [0x48, 0x83, 0xC4, 0x10, 0x48, 0x83, 0xC6, 0x08, 0x48, 0xFF, 0xC9, 0xE9, 0xDF, 0xFF, 0xFF, 0xFF, 0x5E, 0x59]
/-- push rdi ; push rax ; call ; add rsp,16 -/
def guard1T (g : Int) : List UInt8 := [0x57, 0x50, 0xE8] ++ le32 g ++ [0x48, 0x83, 0xC4, 0x10]

/-- push rax ; push rdx ; mov rax,rdi ; the length to RDX -/
def cardPreT (len : List UInt8) : List UInt8 := [0x50, 0x52, 0x48, 0x89, 0xF8] ++ len

/-- A block operation's code in two halves about its call of the card-range routine, which is
there for a word move or fill with the collector on: `g` the shared-store guard's rel32 (the bare
build, of one thread, has no guard). -/
def BOp.pre (gc : Bool) (g : Int) : BOp → List UInt8
  | .move d di s si n k =>
    pushT [0, 1, 2, 6, 7] ++ stageB [d, di, s, si, n] ++ popT [1, 0, 6, 2, 7] ++
    match k with
    | 0 => [0x48, 0x8D, 0x74, 0x86, 0x07] ++ (if gc && !bareM then soloT ++ (eJccTo 4 40 ++ guardsT g) else []) ++
        [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xC1, 0xE1, 0x02] ++ (if gc then cardPreT [0x48, 0x89, 0xCA] else [])
    | 1 => [0x48, 0xD1, 0xF8, 0x48, 0x8D, 0x74, 0x06, 0x07, 0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x7C, 0x17, 0x07, 0x48, 0xD1, 0xF9]
    | 2 => [0x48, 0xD1, 0xFF, 0x48, 0xD1, 0xFA, 0x48, 0x01, 0xD7, 0x48, 0x8D, 0x74, 0x46, 0x07, 0x48, 0xD1, 0xF9]
    | 3 => [0x48, 0xD1, 0xFF, 0x48, 0xD1, 0xFA, 0x48, 0x01, 0xD7, 0x48, 0xD1, 0xF8, 0x48, 0x8D, 0x74, 0x06, 0x07, 0x48, 0xD1, 0xF9]
    | _ => [0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x7C, 0x17, 0x07, 0x48, 0x8D, 0x74, 0x46, 0x07, 0x48, 0xD1, 0xF9]
  | .fill a i n v k =>
    pushT [0, 1, 2, 7] ++ stageB [a, i, n, v] ++ popT [0, 1, 2, 7] ++
    if k = 0 then
      (if gc && !bareM then soloT ++ (eJccTo 4 11 ++ guard1T g) else []) ++ [0x48, 0x8D, 0x7C, 0x97, 0x07, 0x48, 0xD1, 0xF9] ++
        (if gc then cardPreT [0x48, 0x8D, 0x14, 0xCD, 0, 0, 0, 0] else [])
    else [0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x7C, 0x17, 0x07, 0x48, 0xD1, 0xF9, 0x48, 0xD1, 0xF8]
  | .kern _ s i v n k =>
    pushT [1, 2, 6, 7, 8, 9, 10, 11] ++ stageB [s, i, v, n] ++ popT [1, 2, 0, 6] ++
    match k with
    | 0 => [0x48, 0xD1, 0xF9, 0x48, 0xD1, 0xFA, 0x48, 0x8D, 0x74, 0x46, 0x07, 0x31, 0xC0]
    | 1 => [0x48, 0xD1, 0xFA, 0x49, 0x89, 0xD0, 0x41, 0x81, 0xE0, 0xFF, 0xFF, 0x00, 0x00, 0x48, 0xC1, 0xEA, 0x10,
        0x49, 0x89, 0xD1, 0x48, 0xD1, 0xF9, 0x48, 0xD1, 0xF8, 0x48, 0x8D, 0x74, 0x06, 0x07,
        0x41, 0xBA, 0xF1, 0xFF, 0x00, 0x00]
    | _ => [0x48, 0x8D, 0x74, 0x86, 0x07, 0x48, 0xD1, 0xF9, 0x49, 0xC7, 0xC0, 0xFE, 0xFF, 0xFF, 0xFF]

/-- The loops.  Lanes to raw memory: test rcx,rcx ; jz done ; top: mov eax,[rsi] ; and eax,0xFFFFFF ;
mov [rdi],eax ; add rsi,4 ; add rdi,4 ; dec rcx ; jnz top -/
def lanesT : List UInt8 :=
  [0x48, 0x85, 0xC9, 0x0F, 0x84, 0x1A, 0, 0, 0, 0x8B, 0x06, 0x25, 0xFF, 0xFF, 0xFF, 0x00, 0x89, 0x07,
   0x48, 0x83, 0xC6, 0x04, 0x48, 0x83, 0xC7, 0x04, 0x48, 0xFF, 0xC9, 0x0F, 0x85, 0xE6, 0xFF, 0xFF, 0xFF]
/-- To pixels: … mov eax,[rsi] ; mov [rdi],ax ; shr eax,16 ; mov [rdi+2],al ; add rsi,4 ; add rdi,3 … -/
def pixT : List UInt8 :=
  [0x48, 0x85, 0xC9, 0x0F, 0x84, 0x1C, 0, 0, 0, 0x8B, 0x06, 0x66, 0x89, 0x07, 0xC1, 0xE8, 0x10, 0x88, 0x47, 0x02,
   0x48, 0x83, 0xC6, 0x04, 0x48, 0x83, 0xC7, 0x03, 0x48, 0xFF, 0xC9, 0x0F, 0x85, 0xE4, 0xFF, 0xFF, 0xFF]
/-- test rcx,rcx ; jz done ; top: cmp [rsi+rax*4],edx ; jne done ; inc rax ; cmp rax,rcx ; jb top -/
def runT : List UInt8 :=
  [0x48, 0x85, 0xC9, 0x0F, 0x84, 0x15, 0, 0, 0, 0x39, 0x14, 0x86, 0x0F, 0x85, 0x0C, 0, 0, 0,
   0x48, 0xFF, 0xC0, 0x48, 0x39, 0xC8, 0x0F, 0x82, 0xEB, 0xFF, 0xFF, 0xFF]
/-- outer: test rcx,rcx ; jz done ; mov r11,rcx ; cmp r11,5552 ; jbe chunk ; mov r11d,5552 ; chunk: sub rcx,r11 ;
top: movzx eax,[rsi] ; add r8,rax ; add r9,r8 ; inc rsi ; dec r11 ; jnz top ; r8, r9 mod r10 ; jmp outer ;
done: mov rax,r9 ; shl rax,16 ; or rax,r8 -/
def adlerT : List UInt8 :=
  [0x48, 0x85, 0xC9, 0x0F, 0x84, 0x49, 0, 0, 0, 0x49, 0x89, 0xCB, 0x49, 0x81, 0xFB, 0xB0, 0x15, 0x00, 0x00,
   0x0F, 0x86, 0x06, 0, 0, 0, 0x41, 0xBB, 0xB0, 0x15, 0x00, 0x00, 0x4C, 0x29, 0xD9,
   0x0F, 0xB6, 0x06, 0x49, 0x01, 0xC0, 0x4D, 0x01, 0xC1, 0x48, 0xFF, 0xC6, 0x49, 0xFF, 0xCB, 0x0F, 0x85, 0xEB, 0xFF, 0xFF, 0xFF,
   0x4C, 0x89, 0xC0, 0x31, 0xD2, 0x49, 0xF7, 0xF2, 0x49, 0x89, 0xD0, 0x4C, 0x89, 0xC8, 0x31, 0xD2, 0x49, 0xF7, 0xF2, 0x49, 0x89, 0xD1,
   0xE9, 0xAE, 0xFF, 0xFF, 0xFF, 0x4C, 0x89, 0xC8, 0x48, 0xC1, 0xE0, 0x10, 0x4C, 0x09, 0xC0]
/-- test rcx,rcx ; jz done ; top: mov rax,[rsi] ; mov r9,rax ; sub r9,rdx ; cmp rax,rdx ; cmovl r9,r8 ;
mov [rsi],r9 ; add rsi,8 ; dec rcx ; jnz top ; done: xor eax,eax -/
def rebaseT : List UInt8 :=
  [0x48, 0x85, 0xC9, 0x0F, 0x84, 0x20, 0, 0, 0, 0x48, 0x8B, 0x06, 0x49, 0x89, 0xC1, 0x49, 0x29, 0xD1, 0x48, 0x39, 0xD0,
   0x4D, 0x0F, 0x4C, 0xC8, 0x4C, 0x89, 0x0E, 0x48, 0x83, 0xC6, 0x08, 0x48, 0xFF, 0xC9, 0x0F, 0x85, 0xE0, 0xFF, 0xFF, 0xFF,
   0x31, 0xC0]

def BOp.post (gc : Bool) : BOp → List UInt8
  | .move _ _ _ _ _ k =>
    (match k with
     | 0 => (if gc then [0x5A, 0x58] else []) ++ memmoveT
     | 1 => memmoveT
     | 2 => lanesT
     | 3 => [0xF3, 0xA4]
     | _ => pixT) ++ popT [7, 6, 2, 1, 0]
  | .fill _ _ _ _ k =>
    (if k = 0 then (if gc then [0x5A, 0x58] else []) ++ [0xF3, 0x48, 0xAB] else [0xF3, 0xAA]) ++ popT [7, 2, 1, 0]
  | .kern d _ _ _ _ k =>
    (match k with | 0 => runT | 1 => adlerT | _ => rebaseT) ++ [0x48, 0xD1, 0xE0] ++
      popT [11, 10, 9, 8, 7, 6, 2, 1] ++ storeV d 0

/-- The translator's code; `r` the card-range routine's rel32. -/
def emitB (gc : Bool) (g r : Int) (o : BOp) : List UInt8 :=
  o.pre gc g ++ ((if gc && o.barrier then eCallTo r else []) ++ o.post gc)

/-- The guard lets each word of a word move or fill through.  It is asked about all of them before the first is moved. -/
def BOp.lets (M : Nat → UInt8) (fs : UInt64) (r : Nat → UInt64) : BOp → Prop
  | .move d _ s si n 0 => ∀ i : Nat, i < (sarW (r n) 1).toNat → guardLets M fs (r d) (read64 M (elW (r s) (r si) + UInt64.ofNat (8 * i))) = true
  | .fill a _ _ v _ => guardLets M fs (r a) (r v) = true
  | _ => True

/-- Where the rel32 of a word move or fill's call of the shared-store guard is. -/
def guardAt (o : BOp) : Nat :=
  match o with
  | .move .. => (o.pre false 0).length + 23
  | _ => (o.pre false 0).length + 9

end Mvmproof
