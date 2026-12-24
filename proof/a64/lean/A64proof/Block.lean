import A64proof.Ext
import A64proof.Guard
import Mvmproof.Block

/-!
# The block operations

`bulk-move` and `bulk-fill` of words and of bytes, object to object (kinds 0 and 1; the translator has no others for
this machine).  What they do is mvmproof's `Block.lean`: its `BOp`, `stepB`, and `BOp.fine` for when the spec says so.
The words are the translator's: `*a64-bulk-move-words*` and its two others, `a64-bulk-guard-pass`, `a64-emit-bulk-card-mark`.
-/

namespace A64proof
open Mvmproof

def okBlk : Mvmproof.BOp → Prop
  | .move d di s si n k => (okReg d ∧ okReg di ∧ okReg s ∧ okReg si ∧ okReg n) ∧ k < 2
  | .fill a i n v k => (okReg a ∧ okReg i ∧ okReg n ∧ okReg v) ∧ k < 2
  | .kern .. => False
instance (o : Mvmproof.BOp) : Decidable (okBlk o) := by cases o <;> (simp only [okBlk]; infer_instance)

/-- What the guard is asked: how many times, and of which value and object.  A move asks it of each word there is at the source before the first is stored,
a fill of the one value, whatever the count. -/
def blkPairs (r : Nat → UInt64) (M : Nat → UInt8) (o : Mvmproof.BOp) : Nat × (Nat → UInt64 × UInt64) :=
  match o with
  | .move d _ _ _ n k => if k = 0 then ((sarW (r n) 1).toNat, fun j => (read64 M ((o.rd r).1 + UInt64.ofNat (8 * j)), r d)) else (0, fun _ => (0, 0))
  | .fill a _ _ v k => if k = 0 then (1, fun _ => (r v, r a)) else (0, fun _ => (0, 0))
  | .kern .. => (0, fun _ => (0, 0))

/-- Its words up to the one behind the guard's call. -/
def gBlk : Mvmproof.BOp → Nat
  | .move d di s si n _ => 2 * enL d + enL di + enL s + enL si + enL n + 23
  | .fill a _ _ v _ => enL v + enL a + 6
  | .kern .. => 0

/-! ## The fixed words -/

/-- `memmove`: x9 to, x10 from, x11 bytes; x12 and x13 in passing. -/
def moveT : List UInt32 :=
  [0xB400046B, 0xEB0A013F, 0x54000229, 0x8B0B014C, 0xEB0C013F, 0x540001C2, 0x8B0B0129, 0x8B0B014A,
   0xF100217F, 0x540000A3, 0xF85F8D4C, 0xF81F8D2C, 0xD100216B, 0x17FFFFFB,
   0xB40002AB, 0x385FFD4C, 0x381FFD2C, 0xD100056B, 0x17FFFFFC,
   0xF100417F, 0x540000A3, 0xA8C1354C, 0xA881352C, 0xD100416B, 0x17FFFFFB,
   0xF100217F, 0x54000083, 0xF840854C, 0xF800852C, 0xD100216B,
   0xB40000AB, 0x3840154C, 0x3800152C, 0xD100056B, 0x17FFFFFC, 0xD503201F]

/-- x10 words x11 from x9 on. -/
def fillWT : List UInt32 := [0xF100095F, 0x54000083, 0xA8812D2B, 0xD100094A, 0x17FFFFFC, 0xB400004A, 0xF900012B, 0xD503201F]

/-- x10 bytes from x9 on, each the byte in x11. -/
def fillBT : List UInt32 :=
  [0xB200C3EC, 0x9B0C7D6B, 0xF100215F, 0x54000083, 0xF800852B, 0xD100214A, 0x17FFFFFC,
   0xB400008A, 0x3800152B, 0xD100054A, 0x17FFFFFD, 0xD503201F]

variable [Loc]

/-- `a64-bulk-elt-addr` with its operands: x`rd` := where element Vi of the object Va is. -/
def eltT (rd a sa i si : Nat) (bytes : Bool) : List UInt32 :=
  ((ensureSrc a sa).1 ++ (ensureSrc i si).1) ++
    [eAddImm rd (ensureSrc a sa).2 7, if bytes then eAddAsr rd rd (ensureSrc i si).2 1 else eAddLsl rd rd (ensureSrc i si).2 2]

omit [Loc] in
/-- With other threads, each word goes to the shared-store guard first.  With one, `cbz` jumps over it. -/
def passT (g : Int) : List UInt32 :=
  [eAddImm 12 18 0xDB8, eLdrw0 12 12] ++ (eCbzTo 12 19 ::
    ([0xA9BE2BE9, 0xA90147EB, 0xAA0A03F0, 0x8B0B0151, 0xEB11021F, 0x54000162, 0xF940020D, 0xF9400FEE, 0xAA0D03EA, 0xAA0E03EB,
      0x9136E24C, 0xB940018C, 0xB400004C] ++ (eBl g :: [0x91002210, 0x17FFFFF5, 0xA94147EB, 0xA8C22BE9])))

omit [Loc] in
/-- From the first word's first byte to the last one's last. -/
def rangeT (a i n : Nat) : List UInt32 := [eAddImm 10 a 7, eAddLsl 10 10 i 2, eAddLsl 11 10 n 2, eSubImm 11 11 1]

/-- The cards of Vn words from Vi of the object Va on, when there are any. -/
def cardsT (a i n : Nat) (c : Int) : List UInt32 :=
  ((ensureSrc a 12).1 ++ ((ensureSrc i 13).1 ++ ((ensureSrc n 14).1 ++ [eSubsImm 31 (ensureSrc n 14).2 0]))) ++
    (eBcondTo 13 9 :: (rangeT (ensureSrc a 12).2 (ensureSrc i 13).2 (ensureSrc n 14).2 ++ markT c))

/-- Up to the guard: x9, x10, x11 for `memmove` (and x17, the object, for the guard). -/
def movePre (d di s si n : Nat) (bytes : Bool) : List UInt32 :=
  (eltT 9 d 12 di 13 bytes ++ (if bytes then [] else (ensureSrc d 12).1 ++ [eMovReg 17 (ensureSrc d 12).2])) ++
    (eltT 10 s 14 si 15 bytes ++ ((ensureSrc n 16).1 ++ [if bytes then eAsr 11 (ensureSrc n 16).2 1 else eLsl 11 (ensureSrc n 16).2 2]))

/-- A fill's guard: the one value. -/
def fillG (a v : Nat) (g : Int) : List UInt32 :=
  ((ensureSrc v 16).1 ++ (ensureSrc a 17).1) ++ guardT (ensureSrc v 16).2 (ensureSrc a 17).2 g

/-- x9, x10, x11 for a fill. -/
def fillPre (a i n v : Nat) (bytes : Bool) : List UInt32 :=
  eltT 9 a 12 i 13 bytes ++ (((ensureSrc n 14).1 ++ [eAsr 10 (ensureSrc n 14).2 1]) ++ ((ensureSrc v 15).1 ++
    (if bytes then [eLsl 11 (ensureSrc v 15).2 55, eLsr 11 11 56] else [eMovReg 11 (ensureSrc v 15).2])))

/-- Up to the cards. -/
def blkCore (g : Int) : Mvmproof.BOp → List UInt32
  | .move d di s si n k => if k = 0 then movePre d di s si n false ++ (passT g ++ moveT) else movePre d di s si n true ++ moveT
  | .fill a i n v k => if k = 0 then fillG a v g ++ (fillPre a i n v false ++ fillWT) else fillPre a i n v true ++ fillBT
  | .kern .. => []

/-- The object, index and count whose cards it marks. -/
def blkMark : Mvmproof.BOp → Nat × Nat × Nat
  | .move d di _ _ n _ => (d, di, n)
  | .fill a i n _ _ => (a, i, n)
  | .kern .. => (0, 0, 0)

/-- The words.  `g`, `c`: the offsets of the calls of the guard and of the card marking. -/
def emitBlk (g c : Int) (o : Mvmproof.BOp) : List UInt32 :=
  blkCore g o ++ (if o.barrier then cardsT (blkMark o).1 (blkMark o).2.1 (blkMark o).2.2 c else [])

/-- Where the call of the guard is. -/
def guardAt : Mvmproof.BOp → Nat
  | .move d di s si n _ => (movePre d di s si n false).length + 16
  | .fill a _ _ v _ => (fillG a v 0).length - 1
  | .kern .. => 0

theorem guardAt_eq {o : Mvmproof.BOp} (h : okBlk o) : guardAt o + 1 = gBlk o := by
  cases o with
  | move d di s si n k =>
    simp only [guardAt, gBlk, movePre, eltT, List.length_append, List.length_cons, List.length_nil, enL_eq, Bool.false_eq_true, if_false]; omega
  | fill a i n v k => simp only [guardAt, gBlk, fillG, guardT, gateT, List.length_append, List.length_cons, List.length_nil, enL_eq]; omega
  | kern => cases h

end A64proof
