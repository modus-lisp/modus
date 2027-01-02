import A64proof.Proofs.Touch
import A64proof.CollRuns

/-!
# Where the collector's things are, and a piece of it run

`Geo`: the space being left (`lo` to `hi`), the one being filled (`ts` to `te`), the lock arena (`la` to `lb`), the marks: each 16 bytes of the heap from the page
base `pb` up have a bit in each of two bitmaps, `b` (an object starts here) and `c` (and it is a cons).
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-! ## Memory at numbers -/

theorem on {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
theorem u64 (x : UInt64) : x.toNat < 2 ^ 64 := x.toNat_lt
theorem of_n {x : UInt64} {a : Nat} (h : x.toNat = a) : x = UInt64.ofNat a := by rw [← h, UInt64.ofNat_toNat]
theorem an {a i : Nat} (h : a + i < 2 ^ 64) : (UInt64.ofNat a + i.toUInt64).toNat = a + i := by
  show (UInt64.ofNat a + UInt64.ofNat i).toNat = _
  rw [← UInt64.ofNat_add, on h]
theorem addN {x y : UInt64} {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b) (h : a + b < 2 ^ 64) : (x + y).toNat = a + b := by
  rw [UInt64.toNat_add, hx, hy]; omega
theorem subN {x y : UInt64} {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b) (h : b ≤ a) : (x - y).toNat = a - b := by
  have := u64 x; have := u64 y; rw [UInt64.toNat_sub, hx, hy]; omega

/-- How far apart two addresses are. -/
theorem dist {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (UInt64.ofNat a - UInt64.ofNat b).toNat = if b ≤ a then a - b else 2 ^ 64 + a - b := by
  rw [UInt64.toNat_sub, on ha, on hb]; split <;> omega

theorem wrN_other {M : Nat → UInt8} {a b n : Nat} {v : UInt64} (ha : a + n ≤ 2 ^ 64) (h : b < a ∨ a + n ≤ b) : writeN M (UInt64.ofNat a) v n b = M b := by
  unfold writeN
  by_cases hb : b < 2 ^ 64
  · by_cases ha' : a < 2 ^ 64
    · rw [if_neg]; rintro ⟨q, _⟩; rw [dist hb ha'] at q; split at q <;> omega
    · have : n = 0 := by omega
      subst this; rw [if_neg (by omega)]
  · rw [if_neg (by omega)]
theorem wr_other {M : Nat → UInt8} {a b : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (h : b < a ∨ a + 8 ≤ b) : write64 M (UInt64.ofNat a) v b = M b := wrN_other ha h

theorem rd_agree {M M' : Nat → UInt8} {a : Nat} (ha : a + 8 ≤ 2 ^ 64) (h : ∀ b, a ≤ b → b < a + 8 → M b = M' b) : read64 M (UInt64.ofNat a) = read64 M' (UInt64.ofNat a) :=
  read64_agree fun i hi => by rw [an (by omega)]; exact h _ (by omega) (by omega)

theorem rd_wr {M : Nat → UInt8} {a b : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : b + 8 ≤ 2 ^ 64) (h : b + 8 ≤ a ∨ a + 8 ≤ b) :
    read64 (write64 M (UInt64.ofNat a) v) (UInt64.ofNat b) = read64 M (UInt64.ofNat b) := rd_agree hb fun _ _ _ => wr_other ha (by omega)

theorem rd1 {M : Nat → UInt8} {a : Nat} (h : a < 2 ^ 64) : (readZ M (UInt64.ofNat a) 1).toNat = (M a).toNat := by
  show (UInt64.ofNat ((M (UInt64.ofNat a + 0).toNat).toNat + 256 * 0)).toNat = _
  have := (M a).toNat_lt
  rw [UInt64.add_zero, on h, on (by omega)]; omega
theorem wr1 {M : Nat → UInt8} {a y : Nat} {v : UInt64} (h : a < 2 ^ 64) : writeN M (UInt64.ofNat a) v 1 y = if y = a then v.toUInt8 else M y := by
  split
  · rename_i e; subst e
    unfold writeN; rw [if_pos ⟨by rw [UInt64.sub_self]; decide, h⟩, UInt64.sub_self]; simp
  · exact wrN_other (by omega) (by omega)

/-! ## The low four bits -/

theorem hi4 (w : UInt64) : ((w >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = w.toNat / 16 * 16 := by
  have := u64 w
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
theorem lo4 (w : UInt64) : (w - (w >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = w.toNat % 16 := by
  rw [subN rfl (hi4 w) (by omega)]; omega

/-! ## Marks -/

/-- The number of the 16 bytes at `y`. -/
def gr (pb y : Nat) : Nat := (y - pb) / 16
/-- The bit of the bitmap at `b`. -/
def bitAt (M : Nat → UInt8) (b pb y : Nat) : Bool := (M (b + gr pb y / 8)).toNat.testBit (gr pb y % 8)

/-- Where the marks are.  `pb` to `pe` is what they cover, `b` the starts, `c` the conses. -/
structure Bm where
  (pb pe b c : Nat)

/-- The bitmap's bytes. -/
def Bm.len (B : Bm) : Nat := (B.pe - B.pb) / 128 + 8
def Bm.base (B : Bm) (k : Bool) : Nat := if k then B.c else B.b
/-- Bytes of the bitmaps. -/
def Bm.In (G : Bm) (y : Nat) : Prop := (G.b ≤ y ∧ y < G.b + G.len) ∨ (G.c ≤ y ∧ y < G.c + G.len)

structure Bm.Ok (B : Bm) : Prop where
  pe : B.pe < 2 ^ 64
  b : B.b + B.len < 2 ^ 64
  c : B.c + B.len < 2 ^ 64
  dj : B.b + B.len ≤ B.c ∨ B.c + B.len ≤ B.b

/-- With the mark of `p`. -/
def setB (M : Nat → UInt8) (b pb p : Nat) : Nat → UInt8 := fun y => if y = b + gr pb p / 8 then M y ||| 1 <<< UInt8.ofNat (gr pb p % 8) else M y

section
variable {B : Bm} {M : Nat → UInt8}

theorem Bm.Ok.bk (h : B.Ok) (k : Bool) : B.base k + B.len < 2 ^ 64 := by cases k; exact h.b; exact h.c

theorem gr_lt (h1 : B.pb ≤ y) (h2 : y < B.pe) : gr B.pb y / 8 < B.len := by unfold gr Bm.len; omega

theorem in_byte {B : Bm} (k : Bool) {y : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) : B.In (B.base k + gr B.pb y / 8) := by
  have := gr_lt (B := B) h1 h2
  cases k
  · exact .inl ⟨Nat.le_add_right _ _, by show B.b + _ < _; omega⟩
  · exact .inr ⟨Nat.le_add_right _ _, by show B.c + _ < _; omega⟩

theorem or_bit (x : UInt8) {i j : Nat} (hi : i < 8) (hj : j < 8) : (x ||| 1 <<< UInt8.ofNat i).toNat.testBit j = (x.toNat.testBit j || decide (i = j)) := by
  rw [UInt8.toNat_or, Nat.testBit_or, UInt8.toNat_shiftLeft, UInt8.toNat_ofNat', show (1 : UInt8).toNat = 1 from rfl, Nat.testBit_mod_two_pow, Nat.one_shiftLeft, Nat.testBit_two_pow,
    decide_eq_true hj, Bool.true_and]
  congr 1; exact decide_eq_decide.mpr (by omega)

/-- **Setting a mark sets that one.** -/
theorem setB_bit (ho : B.Ok) (k k' : Bool) {y z : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) (h3 : B.pb ≤ z) (h4 : z < B.pe) :
    bitAt (setB M (B.base k) B.pb y) (B.base k') B.pb z = (bitAt M (B.base k') B.pb z || (decide (k = k') && decide (gr B.pb y = gr B.pb z))) := by
  have hy := gr_lt (B := B) h1 h2
  have hz := gr_lt (B := B) h3 h4
  have hd := ho.dj
  unfold bitAt setB
  split
  · rename_i e
    have ek : k = k' := by
      cases k <;> cases k' <;> first | rfl | (exfalso; simp only [Bm.base] at e; revert e; simp; omega)
    subst ek
    rw [or_bit _ (by omega) (by omega)]
    congr 1
    rw [decide_eq_true rfl, Bool.true_and]
    exact decide_eq_decide.mpr (by omega)
  · rename_i e
    have : (decide (k = k') && decide (gr B.pb y = gr B.pb z)) = false := by
      by_cases ek : k = k'
      · subst ek; simp; intro q; rw [q] at e; exact e rfl
      · simp [ek]
    rw [this, Bool.or_false]

theorem setB_off (k : Bool) {y a : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) (hn : ¬ B.In a) : setB M (B.base k) B.pb y a = M a := by
  unfold setB; rw [if_neg fun e => hn (by rw [e]; exact in_byte k h1 h2)]

theorem bitAt_agree {M' : Nat → UInt8} (k : Bool) {z : Nat} (h1 : B.pb ≤ z) (h2 : z < B.pe) (h : ∀ a, B.In a → M' a = M a) : bitAt M' (B.base k) B.pb z = bitAt M (B.base k) B.pb z := by
  unfold bitAt; rw [h _ (in_byte k h1 h2)]
end

/-! ### As the collector does it

x27 is the page base, `r` the bitmap: the byte is `(y - x27) >> 7` from its start, the bit `(y - x27) >> 4 & 7`. -/

section
variable {M : Nat → UInt8} {y pb b : Nat} {ry rp rb : UInt64}

theorem gb_addr (hy : ry.toNat = y) (hp : rp.toNat = pb) (hb : rb.toNat = b) (h1 : pb ≤ y) (h2 : b + gr pb y / 8 < 2 ^ 64) :
    rb + (ry - rp) >>> (7 : UInt64) = UInt64.ofNat (b + gr pb y / 8) := by
  refine of_n (addN hb ?_ h2)
  rw [UInt64.toNat_shiftRight, subN hy hp h1, show (7 : UInt64).toNat % 64 = 7 from rfl, Nat.shiftRight_eq_div_pow]
  unfold gr; omega

theorem gb_bit (hy : ry.toNat = y) (hp : rp.toNat = pb) (h1 : pb ≤ y) :
    ((1 : UInt64) <<< ((ry - rp) >>> (4 : UInt64) &&& 7 &&& 63)).toNat = 2 ^ (gr pb y % 8) := by
  have e : ((ry - rp) >>> (4 : UInt64) &&& 7 &&& 63).toNat = gr pb y % 8 := by
    rw [UInt64.toNat_and, UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight, subN hy hp h1, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow]
    unfold gr; omega
  have : 2 ^ (gr pb y % 8) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [UInt64.toNat_shiftLeft, e, show (1 : UInt64).toNat = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt (a := gr pb y % 8) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem and_pow (n i : Nat) : n &&& 2 ^ i = (n.testBit i).toNat * 2 ^ i := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases e : i = j
  · subst e
    cases h : n.testBit i <;> simp
  · rw [decide_eq_false e, Bool.and_false]
    cases h : n.testBit i
    · simp
    · rw [show (true).toNat * 2 ^ i = 2 ^ i from Nat.one_mul _, Nat.testBit_two_pow, decide_eq_false e]

/-- **Reading a mark.** -/
theorem gb_read (hy : ry.toNat = y) (hp : rp.toNat = pb) (hb : rb.toNat = b) (h1 : pb ≤ y) (h2 : b + gr pb y / 8 < 2 ^ 64) :
    (readZ M (rb + (ry - rp) >>> (7 : UInt64)) 1 &&& (1 : UInt64) <<< ((ry - rp) >>> (4 : UInt64) &&& 7 &&& 63) == 0) = !bitAt M b pb y := by
  rw [gb_addr hy hp hb h1 h2]
  have e : (readZ M (UInt64.ofNat (b + gr pb y / 8)) 1 &&& (1 : UInt64) <<< ((ry - rp) >>> (4 : UInt64) &&& 7 &&& 63)).toNat = (bitAt M b pb y).toNat * 2 ^ (gr pb y % 8) := by
    rw [UInt64.toNat_and, rd1 h2, gb_bit hy hp h1, and_pow]; rfl
  have pos : 0 < 2 ^ (gr pb y % 8) := Nat.two_pow_pos _
  generalize readZ M (UInt64.ofNat (b + gr pb y / 8)) 1 &&& (1 : UInt64) <<< ((ry - rp) >>> (4 : UInt64) &&& 7 &&& 63) = w at e
  cases h : bitAt M b pb y
  · rw [h, show (false).toNat = 0 from rfl, Nat.zero_mul] at e
    rw [show w = 0 from UInt64.toNat_inj.mp e]; rfl
  · rw [h, show (true).toNat = 1 from rfl, Nat.one_mul] at e
    exact beq_eq_false_iff_ne.mpr fun q => by rw [q] at e; exact Nat.ne_of_lt pos e

/-- **Setting a mark.** -/
theorem gb_set (hy : ry.toNat = y) (hp : rp.toNat = pb) (hb : rb.toNat = b) (h1 : pb ≤ y) (h2 : b + gr pb y / 8 < 2 ^ 64) :
    writeN M (rb + (ry - rp) >>> (7 : UInt64)) (readZ M (rb + (ry - rp) >>> (7 : UInt64)) 1 ||| (1 : UInt64) <<< ((ry - rp) >>> (4 : UInt64) &&& 7 &&& 63)) 1 = setB M b pb y := by
  rw [gb_addr hy hp hb h1 h2]
  funext a
  rw [wr1 h2]; unfold setB
  split
  · rename_i e
    apply UInt8.toNat_inj.mp
    have pw : 2 ^ (gr pb y % 8) < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [UInt64.toNat_toUInt8, UInt64.toNat_or, rd1 h2, gb_bit hy hp h1, UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_ofNat', show (1 : UInt8).toNat = 1 from rfl, Nat.one_shiftLeft, ← e,
      Nat.mod_eq_of_lt (a := gr pb y % 8) (by omega), Nat.mod_eq_of_lt (a := gr pb y % 8) (by omega), Nat.mod_eq_of_lt (a := 2 ^ _) pw]
    exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow (M a).toNat_lt pw)
  · rfl
end

/-! ## The spaces -/

/-- The types of the objects of plain bytes. -/
def leafs : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 49, 96, 100, 101, 102]

structure Geo extends Bm where
  (lo hi ts te la lb : Nat)
  /-- the objects that count for the room a collection needs: all, or only those that can be got at (`Wf.room`) -/
  live : Nat → Prop := fun _ => True

/-- Bytes objects live in. -/
def Geo.H (G : Geo) (y : Nat) : Prop := (G.lo ≤ y ∧ y < G.hi) ∨ (G.ts ≤ y ∧ y < G.te) ∨ (G.la ≤ y ∧ y < G.lb)
/-- Where objects are taken from. -/
def Geo.F (G : Geo) (x : Nat) : Prop := (G.lo ≤ x ∧ x < G.hi) ∨ (G.la ≤ x ∧ x < G.lb)
/-- The collector's own words in low memory. -/
def Low (y : Nat) : Prop := 0x10000000 ≤ y ∧ y < 0x10001000

/-- The words with the lock arena's bounds: in the thread table, whose address is at 0x10000DA8. -/
def arW (M : Nat → UInt8) : UInt64 := read64 M 0x10000DA8 + 77952

structure Geo.Ok (G : Geo) : Prop where
  bm : G.toBm.Ok
  cov : ∀ y, G.H y → G.pb ≤ y ∧ y < G.pe
  heap : ∀ y, G.H y → ¬ Low y ∧ ¬ G.In y
  low : ∀ y, G.In y → ¬ Low y
  ft : G.hi ≤ G.ts ∨ G.te ≤ G.lo
  fl : G.hi ≤ G.la ∨ G.lb ≤ G.lo
  tl : G.te ≤ G.la ∨ G.lb ≤ G.ts
  al : 16 ∣ G.lo ∧ 16 ∣ G.hi ∧ 16 ∣ G.ts ∧ 16 ∣ G.te ∧ 16 ∣ G.la ∧ 16 ∣ G.lb ∧ 16 ∣ G.pb
  ne : G.lo ≤ G.hi ∧ G.ts ≤ G.te ∧ G.la ≤ G.lb
  lim : G.lo < 2 ^ 64 ∧ G.hi < 2 ^ 64 ∧ G.la < 2 ^ 64 ∧ G.lb < 2 ^ 64

/-- What memory says of the lock arena: it is being emptied (the word at 0x10000FC8 is not 0), or it is as good as empty: no one collects for all, or its end is said to be 0. -/
structure Geo.At (G : Geo) (M : Nat → UInt8) : Prop where
  ar : if read64 M 0x10000FC8 = 0 then G.la = G.lb else (read64 M (arW M) = UInt64.ofNat G.la ∧ read64 M (arW M + 8) = UInt64.ofNat G.lb) ∨ (read64 M (arW M + 8) = 0 ∧ G.la = G.lb)
  arw : ∀ i : Nat, i < 16 → ¬ G.H (arW M + i.toUInt64).toNat ∧ ¬ G.In (arW M + i.toUInt64).toNat

/-- The bytes `scan_word` keeps two words in. -/
def SB (sp : Nat) (y : Nat) : Prop := sp - 16 ≤ y ∧ y < sp
/-- They are none of anything else's. -/
structure Geo.Stk (G : Geo) (M : Nat → UInt8) (sp : Nat) : Prop where
  fit : 16 ≤ sp
  lt : sp < 2 ^ 64
  heap : ∀ y, SB sp y → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Low y
  arw : ∀ i : Nat, i < 16 → ¬ SB sp (Gcr.arW M + i.toUInt64).toNat

/-! ## A piece, run -/

/-- The bytes that others may write while this machine runs, `Oth.D`, and those that they read, `Oth.R`.  `Oth.F`: this one may load what others write, if it does not matter what it finds.  A statement that is not made for any such has none (`Oth.none`). -/
class Oth where
  D : Nat → Prop
  R : Nat → Prop := fun _ => False
  F : Prop := False
instance (priority := low) Oth.none : Oth := { D := fun _ => False }
/-- The others read nothing. -/
class Oth.Nr [Oth] : Prop where
  r : ∀ y, ¬ Oth.R y
/-- The bytes that are the others' in one way or the other: what this machine writes is none of these. -/
def Oth.W [Oth] (y : Nat) : Prop := Oth.D y ∨ Oth.R y
instance : @Oth.Nr Oth.none := @Oth.Nr.mk Oth.none fun _ => id

/-- **The machine gets to where `Q` holds**, touches none of the others' bytes on the way, and changes none that they read.  (If `Oth.F`, it may load one, and gets there whatever it finds.) -/
def Rch [Oth] (code : List UInt32) (base : Nat) (Q : A → Prop) (m : A) : Prop := ∃ k, Rt Oth.D Oth.R Oth.F code base Q k m
section
variable [Oth] {code : List UInt32} {base : Nat} {Q Q' : A → Prop} {m : A}
theorem Rch.done (h : Q m) : Rch code base Q m := ⟨0, .done h⟩
theorem Rch.mono (h : Rch code base Q m) (f : ∀ m', Q m' → Q' m') : Rch code base Q' m := h.imp fun _ h => h.mono f
theorem Rch.trans (h : Rch code base Q m) (f : ∀ m', Q m' → Rch code base Q' m') : Rch code base Q' m := by
  obtain ⟨k, h⟩ := h
  induction h with
  | done h => exact f _ h
  | step o e w n _ ih => obtain ⟨j, r⟩ := ih; exact ⟨_, .step o e w n r⟩
  | any g i _ ih =>
    obtain ⟨K, le⟩ := all_le fun u => (ih u).choose
    exact ⟨K + 1, .any g i fun u => (ih u).choose_spec.le (le u)⟩
theorem Rch.go (h : Rch code base Q m) : ∃ m', Go code base m m' ∧ Q m' := by
  obtain ⟨k, h⟩ := h
  obtain ⟨l, m', a, b⟩ := h.run
  exact ⟨m', ⟨l, a⟩, b⟩
theorem Rch.of_qt {k : Nat} {m' : A} (h : Qt Oth.D Oth.R code base k m m') (q : Q m') : Rch code base Q m := ⟨k, .of_qt h q⟩
/-- **A load of what others write**: it gets there whatever is found. -/
theorem Rch.any (hF : Oth.F) {t n off : Nat} (i : insAt code base m = some (.ldr t n off)) (w : ∀ u, Rch code base Q (m.wn t u)) : Rch code base Q m := by
  obtain ⟨K, le⟩ := all_le fun u => (w u).choose
  exact ⟨K + 1, .any hF i fun u => (w u).choose_spec.le (le u)⟩
/-- One step. -/
theorem Rch.one {m1 : A} (e : mstep code base m = some m1) (h : Off Oth.D (mtouch code base m)) (q : Q m1) (n : NoX Oth.R code base m) (w : Keep Oth.R m.mem m1.mem := by exact .rfl) : Rch code base Q m := ⟨1, .step h e w n (.done q)⟩
end
theorem _root_.A64proof.Off.none {l : List (UInt64 × Nat)} : Off Oth.none.D l := fun _ _ _ _ => id
theorem OffE.none {ρ : Vl} {l : List (Ex × Nat)} : OffE Oth.none.D ρ l := fun _ _ _ _ => id
theorem OffE.nr [Oth] [Oth.Nr] {ρ : Vl} {l : List (Ex × Nat)} : OffE Oth.R ρ l := fun _ _ _ _ => Oth.Nr.r _
theorem OffE.d [Oth] {ρ : Vl} {l : List (Ex × Nat)} (h : OffE Oth.W ρ l) : OffE Oth.D ρ l := fun p hp i hi q => h p hp i hi (.inl q)
theorem OffE.r [Oth] {ρ : Vl} {l l' : List (Ex × Nat)} (h : OffE Oth.W ρ l) (hs : (l'.all fun p => l.contains p) = true) : OffE Oth.R ρ l' :=
  fun p hp i hi q => h p (List.contains_iff_mem.mp (List.all_eq_true.mp hs p hp)) i hi (.inr q)
theorem Oth.nw [Oth] {y : Nat} (h : ¬ Oth.D y) (h' : ¬ Oth.R y) : ¬ Oth.W y := fun q => q.elim h h'
theorem Oth.nwn [Oth] [Oth.Nr] {y : Nat} (h : ¬ Oth.D y) : ¬ Oth.W y := Oth.nw h (Oth.Nr.r y)
theorem Oth.nd [Oth] {y : Nat} (h : ¬ Oth.W y) : ¬ Oth.D y := fun q => h (.inl q)
theorem Oth.nr [Oth] {y : Nat} (h : ¬ Oth.W y) : ¬ Oth.R y := fun q => h (.inr q)
theorem off_nil {D : Nat → Prop} {ρ : Vl} : OffE D ρ [] := fun _ h => by cases h
theorem off_app {D : Nat → Prop} {ρ : Vl} {l l' : List (Ex × Nat)} (h : OffE D ρ l) (h' : OffE D ρ l') : OffE D ρ (l ++ l') := fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)
/-- One place, by its value: its bytes are not in `D`. -/
theorem off_in {D : Nat → Prop} {ρ : Vl} {e : Ex} {a n : Nat} {l : List (Ex × Nat)} (he : (e.w ρ).toNat = a) (h : a + n ≤ 2 ^ 64) (hd : ∀ y, a ≤ y → y < a + n → ¬ D y) (h' : OffE D ρ l) : OffE D ρ ((e, n) :: l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · intro i hi
    dsimp only at hi ⊢
    rw [of_n he, an (by omega)]; exact hd _ (by omega) (by omega)
  · exact h' p hp
/-- The same, by the address. -/
theorem off_w {D : Nat → Prop} {ρ : Vl} {e : Ex} {a : UInt64} {n : Nat} {l : List (Ex × Nat)} (he : e.w ρ = a) (hd : ∀ i : Nat, i < n → ¬ D (a + i.toUInt64).toNat) (h' : OffE D ρ l) : OffE D ρ ((e, n) :: l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · dsimp only; rw [he]; exact hd
  · exact h' p hp

/-- What no piece changes: TPIDR_EL0 and the vector registers. -/
abbrev Fx := UInt64 × (Nat → XV)

/-- The words of a piece: the routine's address and its registers. -/
def Vl.at (A : Nat) (z : Fx) (M : Nat → UInt8) (R : Nat → UInt64) : Vl where
  x i := if i < 32 then R i else if i = 40 then UInt64.ofNat A else z.1
  m _ := M
  q := z.2

/-- The machine is at word `pc` of the routine at `A`. -/
structure Pt (A : Nat) (z : Fx) (pc : Nat) (M : Nat → UInt8) (R : Nat → UInt64) (m : A64proof.A) : Prop where
  pc : m.pc = UInt64.ofNat (A + 4 * pc)
  reg : ∀ i, i < 32 → m.rs i = R i
  mem : m.mem = M
  fx : (m.tp, m.q) = z

section
variable {code : List UInt32} {base A : Nat} {W : List UInt32} {T : List I} {z : Fx} {pc : Nat} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A}

/-- The word it is at. -/
theorem RtAx.insAt (hT : RtAx code base A W T) {i : I} (hi : T[pc]? = some i) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) : insAt code base m = some i := by
  obtain ⟨w, hw, hd⟩ := decAll_get hT.dec hi
  have hl : pc < W.length := (List.getElem?_eq_some_iff.mp hw).1
  have hge := hT.ge; have hal := hT.al; have htop := hT.top
  have e : m.pc.toNat = A + 4 * pc := by rw [hp, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have f : fetch code base m.pc.toNat = some w := by
    unfold fetch; rw [e, if_pos ⟨by omega, by omega⟩, show (A + 4 * pc - base) / 4 = (A - base) / 4 + pc by omega, hT.at_ pc hl, hw]
  unfold A64proof.insAt; rw [f]; exact hd
/-- A word is written to a register. -/
theorem Pt.wn (H : Pt A z pc M R m) {q : Nat} (hq : q < 31) (u : UInt64) : Pt A z (pc + 1) M (upd R q u) (m.wn q u) := by
  have e : m.wn q u = { m with pc := m.pc + 4, reg := upd m.reg q u } := by unfold _root_.A64proof.A.wn _root_.A64proof.A.wz; rw [ite_eq_right (by omega)]
  rw [e]
  refine ⟨?_, fun i hi => ?_, H.mem, H.fx⟩
  · show m.pc + 4 = _; rw [H.pc]; exact pc_next (A := A) pc
  · have h := H.reg i hi
    unfold _root_.A64proof.A.rs at h ⊢; unfold Mvmproof.upd
    by_cases c : i = 31
    · subst c; rw [ite_eq_left rfl] at h ⊢; rw [ite_eq_right (by omega)]; exact h
    · rw [ite_eq_right c] at h ⊢; dsimp only
      by_cases c' : i = q
      · rw [ite_eq_left c', ite_eq_left c']
      · rw [ite_eq_right c', ite_eq_right c']; exact h

/-- **A piece of a routine, run.**  `l`: what it touches.  `s'.m` has what it stores. -/
theorem segA [Oth] {stop : List Nat} {pc' : Nat} {s0 s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (hg : Cs.goes T stop pc s0 or = (pc', s', cs)) (hl' : Cs.goesT T stop pc s0 or = l)
    (hT : RtAx code base A W T) (hx : (∀ y, ¬ Oth.R y) ∨ T.any isEx = false) (hl : s0.r.length = 32) (hf : s0.fl = none) (hm : s0.m = .mem 0) (h0 : ∀ i, i < 32 → (s0.gs i).w (Vl.at A z M R) = R i) (H : Pt A z pc M R m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE Oth.D (Vl.at A z M R) l) (hw : OffE Oth.R (Vl.at A z M R) s'.m.adr) :
    Rch code base (Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R))) m := by
  have a : At (Vl.at A z M R) s0 m := by
    refine ⟨fun i hi => ?_, ?_, hl, by rw [hm]; exact H.mem, ?_, ?_, fun g h => by rw [hf] at h; cases h⟩
    · rw [h0 i (by omega), ← H.reg i (by omega)]; unfold A64proof.A.rs; rw [if_neg (by omega)]
    · rw [h0 31 (by decide), ← H.reg 31 (by decide)]; rfl
    · rw [← H.fx]; rfl
    · rw [← H.fx]; rfl
  subst hl'
  have r := run_qt (D := Oth.D) (R := Oth.R) (stop := stop) hT hx (by rfl) 2000 pc s0 or m H.pc a
  rw [show Cs.run T stop 2000 pc s0 or = _ from hg] at r
  obtain ⟨k, m', h1, h2, h3⟩ := r hcs ho hw
  exact .of_qt h1 ⟨h2, fun i hi => h3.rs hi, h3.mem, Prod.ext h3.tp h3.q⟩
@[inherit_doc segA] theorem segQ [Oth] {stop : List Nat} {pc' : Nat} {s0 s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (hg : Cs.goes T stop pc s0 or = (pc', s', cs)) (hl' : Cs.goesT T stop pc s0 or = l)
    (hT : RtAt code base A W T) (hl : s0.r.length = 32) (hf : s0.fl = none) (hm : s0.m = .mem 0) (h0 : ∀ i, i < 32 → (s0.gs i).w (Vl.at A z M R) = R i) (H : Pt A z pc M R m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE Oth.D (Vl.at A z M R) l) (hw : OffE Oth.R (Vl.at A z M R) s'.m.adr := by first | exact off_nil | exact .nr) :
    Rch code base (Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R))) m :=
  segA hg hl' hT.toRtAx (.inr hT.nx) hl hf hm h0 H hcs ho hw
/-- And with a LDAXR or STLXR in it, if the others read nothing. -/
theorem segX [Oth] [Oth.Nr] {stop : List Nat} {pc' : Nat} {s0 s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (hg : Cs.goes T stop pc s0 or = (pc', s', cs)) (hl' : Cs.goesT T stop pc s0 or = l)
    (hT : RtAx code base A W T) (hl : s0.r.length = 32) (hf : s0.fl = none) (hm : s0.m = .mem 0) (h0 : ∀ i, i < 32 → (s0.gs i).w (Vl.at A z M R) = R i) (H : Pt A z pc M R m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE Oth.D (Vl.at A z M R) l) :
    Rch code base (Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R))) m :=
  segA hg hl' hT (.inl Oth.Nr.r) hl hf hm h0 H hcs ho .nr
/-- The same with no others. -/
theorem seg {stop : List Nat} {pc' : Nat} {s0 s' : Cs} {or : List Bool} {cs : List Cn} (hg : Cs.goes T stop pc s0 or = (pc', s', cs)) (hT : RtAt code base A W T)
    (hl : s0.r.length = 32) (hf : s0.fl = none) (hm : s0.m = .mem 0) (h0 : ∀ i, i < 32 → (s0.gs i).w (Vl.at A z M R) = R i) (H : Pt A z pc M R m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) :
    Rch code base (Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R))) m := segQ hg rfl hT hl hf hm h0 H hcs .none
end
end A64proof.Gcr
