import Keyproof.Sse

/-!
# H, and what it is in the three forms the scan looks for

The key scan (`count`, in the crypto block) looks for five 128-bit values of each VMPCK: its two halves, and GCM's hash key `H`
as AES gives it, with its bytes reversed, and times x.  This says what those are, from the key, with any `Ops` (`Sse.lean`).  With
`Ops.intel` it is AES-256 by AES-NI's rounds (Intel's white paper on AES-NI, 5.3: the key schedule from AESKEYGENASSIST), and
`hx` is H times x in GHASH's field, in RFC 8452's byte-reversed terms.  That those are FIPS 197's AES and SP 800-38D's H is NOT
claimed here (it is part of claim 4 in proof/keyproof/README.md); it is tested (`test.sh`: `simulate`, against Python's
`cryptography`).
-/

namespace Keyproof.Spec

open Keyproof

set_option autoImplicit false

/-- The next round key from `x`, the one two before it, and `t`: each dword is the XOR of `x`'s up to it and `t`. -/
def mix (x : V) (t : UInt32) : V :=
  let w := fun i => x.dword i
  V.ofDwords fun i => if i = 0 then w 0 ^^^ t else if i = 1 then w 0 ^^^ w 1 ^^^ t
    else if i = 2 then w 0 ^^^ w 1 ^^^ w 2 ^^^ t else w 0 ^^^ w 1 ^^^ w 2 ^^^ w 3 ^^^ t

/-- AES-256's fifteen round keys from the key's halves: odd ones from dword 3 of AESKEYGENASSIST of the one before, with the round
constant; even ones from its dword 2, with none. -/
def roundKeys (o : Ops) (lo hi : V) : List V :=
  let rcon : List UInt8 := [1, 2, 4, 8, 0x10, 0x20, 0x40]
  let step := fun (acc : V × V × List V) (rc : UInt8) =>
    let (a, b, ks) := acc
    let a' := mix a ((o.keygen b rc).dword 3)
    let b' := mix b ((o.keygen a' 0).dword 2)
    (a', b', ks ++ [a', b'])
  let (_, _, ks) := rcon.foldl step (lo, hi, [lo, hi])
  ks.take 15

/-- A block encrypted: the first round key XORed in, thirteen rounds and the last. -/
def aes (o : Ops) (lo hi : V) (b : V) : V :=
  let ks := roundKeys o lo hi
  o.aesenclast (((ks.drop 1).take 13).foldl (fun s k => o.aesenc s k) (b ^^^ ks.getD 0 0)) (ks.getD 14 0)

/-- Bytes reversed (PSHUFB with the block's mask). -/
def rev (v : V) : V := V.ofBytes fun i => v.byte (15 - i)

/-- GHASH's polynomial and x^129, in the reversed terms (the block's constants GCM-POLY and GCM-X129). -/
def poly : V := V.ofQwords 1 0xC200000000000000
def x129 : V := V.ofQwords 3 0x4600000000000000

/-- `a * b * x^-128` in GHASH's field, reversed (RFC 8452, A), as the block's GCM-DOT computes it from carry-less products. -/
def dot (o : Ops) (a b : V) : V :=
  let t1 := o.pclmul a b 0x00; let t2 := o.pclmul a b 0x01; let t3 := o.pclmul a b 0x10; let t0 := o.pclmul a b 0x11
  let t3 := t3 ^^^ t2
  let f1 := (pshufd t1 0x4E ^^^ o.pclmul t1 poly 0x10) ^^^ t3
  let f2 := pshufd f1 0x4E ^^^ o.pclmul f1 poly 0x10
  t0 ^^^ f2

/-- The five values of a key the scan counts: its halves; H as AES gives it; H reversed; H times x. -/
structure Forms where
  lo : V
  hi : V
  h : V
  hrev : V
  hx : V

def forms (o : Ops) (lo hi : V) : Forms :=
  let h := aes o lo hi 0
  ⟨lo, hi, h, rev h, dot o (rev h) x129⟩

end Keyproof.Spec
