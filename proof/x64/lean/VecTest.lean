import Mvmproof.Crypt

/-!
# `vectest [FILE]`

The specs of the crypto kernels (`Crypt.lean`) on the standards' own examples: FIPS 197, appendix C, and the
Galois/counter mode's test case 4 (McGrew and Viega; NIST's GCM validation vectors have it too).

With `FILE` (`tools/vecvec.c` makes it, on the CPU), each line of it: an instruction, its operands and the CPU's
result; `Xmm.lean` must give the same.
-/
open Mvmproof

/-- No call here is of the collector. -/
local instance : Gca := ⟨2 ^ 64, false⟩

def hexB (s : String) : List UInt8 :=
  let d := s.toList.map fun c => if c ≤ '9' then c.toNat - 48 else c.toNat - 87
  let rec go : List Nat → List UInt8
    | a :: b :: r => UInt8.ofNat (16 * a + b) :: go r
    | _ => []
  go d

/-- The digits are the highest first. -/
def hexV (s : String) : XV := let l := (hexB s).toArray; XV.of fun i => l[15 - i]!

def vecOp (o : String) (n : UInt8) (a b : XV) : Option XV :=
  match o with
  | "aesenc" => some (aesenc a b) | "aesenclast" => some (aesenclast a b)
  | "pshufb" => some (pshufb a b) | "pxor" => some (a ^^^ b) | "por" => some (a ||| b)
  | "clmul" => some (pclmul a b n)
  | "slld" => some (pslld a n) | "srld" => some (psrld a n) | "slldq" => some (pslldq a n) | "srldq" => some (psrldq a n)
  | "pinsrd" => some (pinsrd3 a b.lo)
  | "bswap" => some ⟨(bswap32 a.lo.toUInt32).toUInt64, 0⟩
  | _ => none

/-! ## The standards' examples -/

/-- The key expansion (FIPS 197, 5.2), for a key of `nk` words: `4 * (nk + 7)` of them, as bytes. -/
def expand (key : List UInt8) : List UInt8 := Id.run do
  let nk := key.length / 4
  let mut w := key.toArray
  let mut rc : UInt8 := 1
  for i in [nk : 4 * (nk + 7)] do
    let mut t := (List.range 4).map fun j => w[4 * (i - 1) + j]!
    if i % nk = 0 then
      t := [sbox t[1]! ^^^ rc, sbox t[2]!, sbox t[3]!, sbox t[0]!]
      rc := xtime rc
    else if nk > 6 ∧ i % nk = 4 then t := t.map sbox
    for j in [0:4] do w := w.push (w[4 * (i - nk) + j]! ^^^ t[j]!)
  return w.toList

def memOf (l : List (Nat × List UInt8)) : Nat → UInt8 :=
  let l := l.map fun (a, b) => (a, b.toArray)
  fun x => (l.findSome? fun (a, b) => if a ≤ x then b[x - a]? else none).getD 0

/-- The spec's bytes: the state, the input and the output at 0x1000, 0x2000 and 0x3000, the count's word `n`. -/
def runC (gh : Bool) (st inp : List UInt8) (n len : Nat) : List UInt8 :=
  let o : COp := ⟨gh, 0, 1, 2, 3, 4⟩
  let r : Nat → UInt64 := fun v => if v = 1 then 0x1000 - 7 else if v = 2 then 0x2000 - 7 else if v = 3 then 0x3000 - 7 else UInt64.ofNat (2 * n)
  let s := stepCr ⟨r, none, none, memOf [(0x1000, st), (0x2000, inp)]⟩ o
  (List.range len).map fun i => s.mem ((if gh then 0x1010 else 0x3000) + i)

def ctr (key iv inp : List UInt8) : List UInt8 := runC false (iv ++ expand key) inp (16 * inp.length + key.length / 4 + 6) inp.length
def pad (l : List UInt8) : List UInt8 := l ++ List.replicate ((16 - l.length % 16) % 16) 0
def be8 (n : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (n >>> (8 * (7 - i)))
def ghash (h inp : List UInt8) : List UInt8 := runC true (h ++ List.replicate 16 0 ++ (List.range 16).map fun i => UInt8.ofNat (15 - i)) inp inp.length 16

/-- One block enciphered: `aesBlock` on the expanded key. -/
def block (key pt : List UInt8) : List UInt8 :=
  let p := pt.toArray
  let x := aesBlock (memOf [(0, expand key)]) 0 (key.length / 4 + 6) (XV.of fun i => p[i]!)
  (List.range 16).map x.b

def seqB (n k : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (k * i)

def known : List (String × List UInt8 × List UInt8) :=
  let key := hexB "feffe9928665731c6d6a8f9467308308"
  let iv := hexB "cafebabefacedbaddecaf888" ++ [0, 0, 0, 1]
  let p := hexB "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"
  let a := hexB "feedfacedeadbeeffeedfacedeadbeefabaddad2"
  let c := ctr key iv p
  let g := ghash (block key (List.replicate 16 0)) (pad a ++ pad c ++ be8 (8 * a.length) ++ be8 (8 * c.length))
  [("AES-128, C.1", block (seqB 16 1) (seqB 16 17), hexB "69c4e0d86a7b0430d8cdb78070b4c55a"),
   ("AES-192, C.2", block (seqB 24 1) (seqB 16 17), hexB "dda97ca4864cdfe06eaf70a0ec0d7191"),
   ("AES-256, C.3", block (seqB 32 1) (seqB 16 17), hexB "8ea2b7ca516745bfeafc49904b496089"),
   ("GCM 4, ciphertext", c, hexB "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091"),
   ("GCM 4, hash", g, hexB "698e57f70e6ecc7fd9463b7260a9ae5f"),
   ("GCM 4, tag", (g.zip (block key iv)).map fun (x, y) => x ^^^ y, hexB "5bc94fbc3221a5db94fae95ae7121a47")]

def main (args : List String) : IO UInt32 := do
  let mut n := 0
  let mut bad := 0
  for (nm, x, w) in known do
    n := n + 1
    if x != w then bad := bad + 1; IO.println s!"{nm}: {x}"
  for f in args do
    for l in (← IO.FS.lines f) do
      n := n + 1
      let ok := match l.splitOn " " with
        | [o, k, a, b, r] => vecOp o (UInt8.ofNat k.toNat!) (hexV a) (hexV b) == some (hexV r)
        | _ => false
      if !ok then bad := bad + 1; if bad ≤ 20 then IO.println s!"{l}"
  IO.println s!"{n} cases, {bad} wrong"
  return if bad = 0 then 0 else 1
