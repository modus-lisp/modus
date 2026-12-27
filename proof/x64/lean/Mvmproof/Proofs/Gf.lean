import Mvmproof.Crypt
import Mvmproof.Proofs.XvBytes

/-!
# The GHASH kernel's arithmetic is the standard's product

Everything the kernel does to a block is linear over GF(2), so two such functions are equal when they are on the
words of one bit (`lin_ext`), and that many cases are computed.  What the reduction is, is said by one step of the
standard's loop: the reduction of `n` is the standard's `v -> v x` of the reduction of `2 n` (`red_step`).
-/
namespace Mvmproof
variable [Gca]

/-! ## Linear functions -/

def Lin {α : Type} [XorOp α] (f : Nat → α) : Prop := ∀ a b, f (a ^^^ b) = f a ^^^ f b

theorem lin_ext {α : Type} [XorOp α] {f g : Nat → α} (hf : Lin f) (hg : Lin g) : ∀ {k : Nat}, f 0 = g 0 → (∀ j, j < k → f (2 ^ j) = g (2 ^ j)) →
    ∀ n, n < 2 ^ k → f n = g n
  | 0, h0, _, n, hn => by have : n = 0 := by omega
                          rw [this]; exact h0
  | k + 1, h0, h, n, hn => by
    have ih := lin_ext hf hg (k := k) h0 fun j hj => h j (by omega)
    by_cases hb : n < 2 ^ k
    · exact ih n hb
    · have h2 : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have e : n = 2 ^ k ^^^ n % 2 ^ k := by
        have hq : n / 2 ^ k = 1 := by
          rw [Nat.pow_succ] at hn
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        have := Nat.div_add_mod n (2 ^ k)
        rw [hq, Nat.mul_one] at this
        conv => lhs; rw [← this]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        rcases Nat.lt_trichotomy i k with hi | hi | hi
        · rw [Nat.testBit_two_pow_add_gt hi]; simp [show ¬ k = i by omega]
        · subst hi; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h2]; simp
        · rw [Nat.testBit_lt_two_pow (i := i) (x := n % 2 ^ k) (Nat.lt_trans h2 (Nat.pow_lt_pow_right (by decide) hi)),
            Nat.testBit_lt_two_pow (i := i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) (by rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hi))]
          simp [show ¬ k = i by omega]
      rw [e, hf, hg, ih _ h2, h k (by omega)]

theorem u64_xor4 (a b c d : UInt64) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [UInt64.xor_assoc, UInt64.xor_assoc, ← UInt64.xor_assoc b c d, UInt64.xor_comm b c, UInt64.xor_assoc c b d]
theorem xv_xor4 (a b c d : XV) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  show XV.mk _ _ = XV.mk _ _
  exact congr (congrArg XV.mk (u64_xor4 ..)) (u64_xor4 ..)

theorem or_shl8 (x : UInt8) (y : UInt64) : x.toUInt64 ||| y <<< 8 = x.toUInt64 ^^^ y <<< 8 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_xor]
  apply Nat.eq_of_testBit_eq
  intro i
  have hx := x.toNat_lt
  rw [Nat.testBit_or, Nat.testBit_xor, UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, UInt8.toNat_toUInt64, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : i < 8
  · simp [show ¬ 8 ≤ i by omega]
  · rw [Nat.testBit_lt_two_pow (i := i) (x := x.toNat) (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]; simp

theorem or_shl32 (x : UInt32) (y : UInt64) : x.toUInt64 ||| y <<< 32 = x.toUInt64 ^^^ y <<< 32 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_xor]
  apply Nat.eq_of_testBit_eq
  intro i
  have hx := x.toNat_lt
  rw [Nat.testBit_or, Nat.testBit_xor, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, UInt32.toNat_toUInt64, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : i < 32
  · simp [show ¬ 32 ≤ i by omega]
  · rw [Nat.testBit_lt_two_pow (i := i) (x := x.toNat) (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]; simp

theorem le8_xor (f g : Nat → UInt8) : le8 (fun i => f i ^^^ g i) = le8 f ^^^ le8 g := by
  unfold le8
  induction List.range 8 with
  | nil => exact (UInt64.xor_self).symm
  | cons i l ih =>
    show (f i ^^^ g i).toUInt64 ||| (List.foldr (fun i (acc : UInt64) => (f i ^^^ g i).toUInt64 ||| acc <<< 8) (0 : UInt64) l) <<< 8 =
      ((f i).toUInt64 ||| (List.foldr (fun i (acc : UInt64) => (f i).toUInt64 ||| acc <<< 8) (0 : UInt64) l) <<< 8) ^^^
      ((g i).toUInt64 ||| (List.foldr (fun i (acc : UInt64) => (g i).toUInt64 ||| acc <<< 8) (0 : UInt64) l) <<< 8)
    rw [ih, or_shl8, or_shl8, or_shl8, UInt8.toUInt64_xor, UInt64.shiftLeft_xor, u64_xor4]

theorem XV.of_xor (f g : Nat → UInt8) : XV.of (fun i => f i ^^^ g i) = XV.of f ^^^ XV.of g := by
  show XV.mk _ _ = XV.mk _ _
  exact congr (congrArg XV.mk (le8_xor f g)) (le8_xor (fun i => f (i + 8)) fun i => g (i + 8))

theorem lanes2_xor {f : UInt32 → UInt32} (h : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (x y : UInt64) : lanes2 f (x ^^^ y) = lanes2 f x ^^^ lanes2 f y := by
  unfold lanes2
  rw [or_shl32, or_shl32, or_shl32, UInt64.toUInt32_xor, UInt64.shiftRight_xor, UInt64.toUInt32_xor, h, h, UInt32.toUInt64_xor, UInt32.toUInt64_xor, UInt64.shiftLeft_xor, u64_xor4]

theorem pslld_xor (a b : XV) (n : UInt8) : pslld (a ^^^ b) n = pslld a n ^^^ pslld b n := by
  have h : ∀ x y : UInt32, (if n < 32 then (x ^^^ y) <<< n.toUInt32 else 0) = (if n < 32 then x <<< n.toUInt32 else 0) ^^^ if n < 32 then y <<< n.toUInt32 else 0 :=
    fun x y => by split <;> simp [UInt32.shiftLeft_xor]
  show XV.mk _ _ = XV.mk _ _
  exact congr (congrArg XV.mk (lanes2_xor h _ _)) (lanes2_xor h _ _)

theorem psrld_xor (a b : XV) (n : UInt8) : psrld (a ^^^ b) n = psrld a n ^^^ psrld b n := by
  have h : ∀ x y : UInt32, (if n < 32 then (x ^^^ y) >>> n.toUInt32 else 0) = (if n < 32 then x >>> n.toUInt32 else 0) ^^^ if n < 32 then y >>> n.toUInt32 else 0 :=
    fun x y => by split <;> simp [UInt32.shiftRight_xor]
  show XV.mk _ _ = XV.mk _ _
  exact congr (congrArg XV.mk (lanes2_xor h _ _)) (lanes2_xor h _ _)

theorem pslldq_xor (a b : XV) (n : UInt8) : pslldq (a ^^^ b) n = pslldq a n ^^^ pslldq b n := by
  unfold pslldq; rw [← XV.of_xor]; congr 1; funext i; rw [XV.b_xor]; split <;> simp
theorem psrldq_xor (a b : XV) (n : UInt8) : psrldq (a ^^^ b) n = psrldq a n ^^^ psrldq b n := by
  unfold psrldq; rw [← XV.of_xor]; congr 1; funext i; rw [XV.b_xor]; split <;> simp
theorem pshufb_xor (a b s : XV) : pshufb (a ^^^ b) s = pshufb a s ^^^ pshufb b s := by
  unfold pshufb; rw [← XV.of_xor]; congr 1; funext i; rw [XV.b_xor]; split <;> simp

/-- The low 128 bits of a number. -/
def xvN (n : Nat) : XV := ⟨UInt64.ofNat n, UInt64.ofNat (n >>> 64)⟩
def XV.nat (x : XV) : Nat := x.hi.toNat <<< 64 ^^^ x.lo.toNat

theorem ofNat_xor (a b : Nat) : UInt64.ofNat (a ^^^ b) = UInt64.ofNat a ^^^ UInt64.ofNat b := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.xor_mod_two_pow]

theorem xvN_lin : Lin xvN := fun a b => by
  show XV.mk _ _ = XV.mk _ _
  rw [Nat.shiftRight_xor_distrib]; exact congr (congrArg XV.mk (ofNat_xor ..)) (ofNat_xor ..)

theorem nat_xor4 (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc, Nat.xor_assoc, ← Nat.xor_assoc b c d, Nat.xor_comm b c, Nat.xor_assoc c b d]
theorem XV.nat_xor (a b : XV) : (a ^^^ b).nat = a.nat ^^^ b.nat := by
  unfold XV.nat; rw [XV.xor_lo, XV.xor_hi, UInt64.toNat_xor, UInt64.toNat_xor, Nat.shiftLeft_xor_distrib, nat_xor4]

theorem xvN_nat (x : XV) : xvN x.nat = x := by
  have h1 := toNat_lt64 x.lo; have h2 := toNat_lt64 x.hi
  unfold xvN XV.nat
  cases x with
  | mk lo hi =>
    dsimp only at h1 h2 ⊢
    congr 1
    · apply u64_eq
      rw [UInt64.toNat_ofNat', Nat.xor_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.zero_xor, Nat.mod_eq_of_lt h1]
    · rw [Nat.shiftRight_xor_distrib, Nat.shiftLeft_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1, Nat.xor_zero, UInt64.ofNat_toNat]
theorem XV.nat_lt (x : XV) : x.nat < 2 ^ 128 := by
  have h1 := toNat_lt64 x.lo; have h2 := toNat_lt64 x.hi
  exact Nat.xor_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)

/-- Two linear functions of a block that agree on the blocks of one bit. -/
theorem xv_ext {α : Type} [XorOp α] {f g : XV → α} (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (h0 : f (xvN 0) = g (xvN 0)) (h : ∀ j, j < 128 → f (xvN (2 ^ j)) = g (xvN (2 ^ j))) (x : XV) : f x = g x := by
  have := lin_ext (f := fun n => f (xvN n)) (g := fun n => g (xvN n)) (fun a b => by show f (xvN (a ^^^ b)) = _; rw [xvN_lin, hf]) (fun a b => by show g (xvN (a ^^^ b)) = _; rw [xvN_lin, hg]) (k := 128) h0 h x.nat x.nat_lt
  rwa [xvN_nat] at this

/-! ## The reduction -/

theorem or_xor64 {p q m : UInt64} (hp : p &&& m = 0) (hq : q &&& ~~~m = 0) : p ||| q = p ^^^ q := by
  apply UInt64.toBitVec_inj.mp
  have hp := congrArg UInt64.toBitVec hp
  have hq := congrArg UInt64.toBitVec hq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) hp
  have h2 := congrArg (fun v => v.getLsbD i) hq
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at h1 h2
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_xor, BitVec.getLsbD_or, BitVec.getLsbD_xor]
  revert h1 h2
  cases p.toBitVec.getLsbD i <;> cases q.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> simp

theorem or_xor {p q : XV} {m m' : UInt64} (h1 : p.lo &&& m = 0) (h2 : q.lo &&& ~~~m = 0) (h3 : p.hi &&& m' = 0) (h4 : q.hi &&& ~~~m' = 0) : p ||| q = p ^^^ q := by
  show XV.mk _ _ = XV.mk _ _
  exact congr (congrArg XV.mk (or_xor64 h1 h2)) (or_xor64 h3 h4)



/-- The kernel's reduction, step by step: the product's low half `a` and high half `b`. -/
def red (a b : XV) : XV :=
  let x7 := psrld a 31
  let x8 := psrld b 31
  let x9 := psrldq x7 12
  let a := pslld a 1 ||| pslldq x7 4
  let b := (pslld b 1 ||| pslldq x8 4) ||| x9
  let x7 := pslld a 31 ^^^ pslld a 30 ^^^ pslld a 25
  let x8 := psrldq x7 4
  let a := a ^^^ pslldq x7 12
  b ^^^ (a ^^^ (psrld a 1 ^^^ psrld a 2 ^^^ psrld a 7 ^^^ x8))

/-- The same with no `or`. -/
def redX (a b : XV) : XV :=
  let x7 := psrld a 31
  let x8 := psrld b 31
  let x9 := psrldq x7 12
  let a := pslld a 1 ^^^ pslldq x7 4
  let b := (pslld b 1 ^^^ pslldq x8 4) ^^^ x9
  let x7 := pslld a 31 ^^^ pslld a 30 ^^^ pslld a 25
  let x8 := psrldq x7 4
  let a := a ^^^ pslldq x7 12
  b ^^^ (a ^^^ (psrld a 1 ^^^ psrld a 2 ^^^ psrld a 7 ^^^ x8))

theorem and_xor (a b m : UInt64) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_and, UInt64.toNat_xor, UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_and, Nat.and_xor_distrib_right]

theorem xv_zero {f : XV → UInt64} (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (h0 : f (xvN 0) = 0) (h : ∀ j, j < 128 → f (xvN (2 ^ j)) = 0) (x : XV) : f x = 0 :=
  xv_ext (g := fun _ => 0) hf (fun _ _ => (UInt64.xor_self).symm) h0 h x

theorem low1 (a : XV) : (pslld a 1).lo &&& 0x100000001 = 0 :=
  xv_zero (f := fun a => (pslld a 1).lo &&& 0x100000001) (fun a b => by rw [pslld_xor, XV.xor_lo, and_xor]) (by decide +kernel) (by decide +kernel) a
theorem low2 (a : XV) : (pslld a 1).hi &&& 0x100000001 = 0 :=
  xv_zero (f := fun a => (pslld a 1).hi &&& 0x100000001) (fun a b => by rw [pslld_xor, XV.xor_hi, and_xor]) (by decide +kernel) (by decide +kernel) a
theorem low3 (a : XV) : (pslldq (psrld a 31) 4).lo &&& ~~~0x100000001 = 0 :=
  xv_zero (f := fun a => (pslldq (psrld a 31) 4).lo &&& ~~~0x100000001) (fun a b => by rw [psrld_xor, pslldq_xor, XV.xor_lo, and_xor]) (by decide +kernel) (by decide +kernel) a
theorem low4 (a : XV) : (pslldq (psrld a 31) 4).hi &&& ~~~0x100000001 = 0 :=
  xv_zero (f := fun a => (pslldq (psrld a 31) 4).hi &&& ~~~0x100000001) (fun a b => by rw [psrld_xor, pslldq_xor, XV.xor_hi, and_xor]) (by decide +kernel) (by decide +kernel) a

theorem sh_or (a : XV) : pslld a 1 ||| pslldq (psrld a 31) 4 = pslld a 1 ^^^ pslldq (psrld a 31) 4 := or_xor (low1 a) (low3 a) (low2 a) (low4 a)

theorem low5 (a : XV) : (pslld a 1 ^^^ pslldq (psrld a 31) 4).lo &&& 1 = 0 :=
  xv_zero (f := fun a => (pslld a 1 ^^^ pslldq (psrld a 31) 4).lo &&& 1) (fun a b => by rw [pslld_xor, psrld_xor, pslldq_xor, xv_xor4, XV.xor_lo, and_xor]) (by decide +kernel) (by decide +kernel) a
theorem low6 (a : XV) : (psrldq (psrld a 31) 12).lo &&& ~~~1 = 0 :=
  xv_zero (f := fun a => (psrldq (psrld a 31) 12).lo &&& ~~~1) (fun a b => by rw [psrld_xor, psrldq_xor, XV.xor_lo, and_xor]) (by decide +kernel) (by decide +kernel) a
theorem low7 (a : XV) : (psrldq (psrld a 31) 12).hi &&& ~~~0 = 0 :=
  xv_zero (f := fun a => (psrldq (psrld a 31) 12).hi &&& ~~~0) (fun a b => by rw [psrld_xor, psrldq_xor, XV.xor_hi, and_xor]) (by decide +kernel) (by decide +kernel) a

theorem red_eq (a b : XV) : red a b = redX a b := by
  unfold red redX
  dsimp only
  rw [sh_or a, sh_or b, or_xor (low5 b) (low6 a) (UInt64.and_zero) (low7 a)]

/-- The reduction of a number of 256 bits. -/
def redN (n : Nat) : Nat := (redX (xvN n) (xvN (n >>> 128))).nat

theorem redX_xor (a b a' b' : XV) : redX (a ^^^ a') (b ^^^ b') = redX a b ^^^ redX a' b' := by
  have sr := fun a b : XV => psrld_xor a b; have sl := fun a b : XV => pslld_xor a b
  have dr := fun a b : XV => psrldq_xor a b; have dl := fun a b : XV => pslldq_xor a b
  let A := fun a : XV => pslld a 1 ^^^ pslldq (psrld a 31) 4
  let B := fun a b : XV => (pslld b 1 ^^^ pslldq (psrld b 31) 4) ^^^ psrldq (psrld a 31) 12
  let C := fun a : XV => pslld a 31 ^^^ pslld a 30 ^^^ pslld a 25
  let D := fun a : XV => a ^^^ pslldq (C a) 12
  let G := fun a c : XV => a ^^^ (psrld a 1 ^^^ psrld a 2 ^^^ psrld a 7 ^^^ psrldq c 4)
  have hA : ∀ a b, A (a ^^^ b) = A a ^^^ A b := fun a b => by show _ ^^^ _ = _; rw [sl, sr, dl, xv_xor4]
  have hB : ∀ a a' b b', B (a ^^^ a') (b ^^^ b') = B a b ^^^ B a' b' := fun a a' b b' => by
    show A (b ^^^ b') ^^^ _ = _; rw [hA, sr, dr, xv_xor4]
  have hC : ∀ a b, C (a ^^^ b) = C a ^^^ C b := fun a b => by show _ ^^^ _ ^^^ _ = _; rw [sl, sl, sl, xv_xor4 (pslld a 31), xv_xor4 (pslld a 31 ^^^ pslld a 30)]
  have hD : ∀ a b, D (a ^^^ b) = D a ^^^ D b := fun a b => by show _ ^^^ pslldq (C (a ^^^ b)) 12 = _; rw [hC, dl, xv_xor4]
  have hG : ∀ a b c d, G (a ^^^ b) (c ^^^ d) = G a c ^^^ G b d := fun a b c d => by
    show _ ^^^ (_ ^^^ _ ^^^ _ ^^^ _) = _; rw [sr, sr, sr, dr, xv_xor4 (psrld a 1), xv_xor4 (psrld a 1 ^^^ psrld a 2), xv_xor4 (psrld a 1 ^^^ psrld a 2 ^^^ psrld a 7), xv_xor4 a]
  show B (a ^^^ a') (b ^^^ b') ^^^ G (D (A (a ^^^ a'))) (C (A (a ^^^ a'))) = (B a b ^^^ G (D (A a)) (C (A a))) ^^^ (B a' b' ^^^ G (D (A a')) (C (A a')))
  rw [hA, hB, hD, hC, hG, xv_xor4]

theorem redN_lin : Lin redN := fun a b => by
  unfold redN; rw [Nat.shiftRight_xor_distrib, xvN_lin, xvN_lin, redX_xor, XV.nat_xor]

/-- The standard's step from `V` to the next. -/
def mulx (v : Nat) : Nat := if v % 2 = 1 then v / 2 ^^^ 0xE1000000000000000000000000000000 else v / 2

theorem mulx_lin : Lin mulx := fun a b => by
  have h1 : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by have := Nat.shiftRight_xor_distrib (a := a) (b := b) (i := 1); simpa [Nat.shiftRight_eq_div_pow] using this
  have h2 : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
    have := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
    rw [Nat.pow_one] at this
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> rw [h, h'] <;> rfl
  unfold mulx
  rw [h1, h2]
  generalize 0xE1000000000000000000000000000000 = c
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> rw [h, h'] <;>
    simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_mod, Nat.reduceEqDiff, ↓reduceIte, Nat.zero_ne_one, Nat.add_zero, Nat.zero_add]
  · rw [Nat.xor_assoc]
  · rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm c]
  · rw [nat_xor4, Nat.xor_self, Nat.xor_zero]

theorem red_top {h : Nat} (hh : h < 2 ^ 128) : redN (h <<< 127) = h :=
  lin_ext (f := fun h => redN (h <<< 127)) (g := fun h => h) (fun a b => by dsimp only; rw [Nat.shiftLeft_xor_distrib, redN_lin]) (fun _ _ => rfl) (k := 128)
    (by decide +kernel) (by decide +kernel) h hh

theorem red_step {n : Nat} (hn : n < 2 ^ 254) : redN n = mulx (redN (n <<< 1)) :=
  lin_ext (f := redN) (g := fun n => mulx (redN (n <<< 1))) redN_lin (fun a b => by dsimp only; rw [Nat.shiftLeft_xor_distrib, redN_lin, mulx_lin]) (k := 254)
    (by decide +kernel) (by decide +kernel) n hn

/-! ## The product -/

theorem gf_go (x : Nat) {h : Nat} (hh : h < 2 ^ 128) : ∀ (i z : Nat), i < 128 → gfGo x (i + 1) z (redN (h <<< i)) = z ^^^ redN (clN x h (i + 1))
  | 0, z, _ => by
    show (if x.testBit 0 then z ^^^ redN (h <<< 0) else z) = z ^^^ redN (if x.testBit 0 then 0 ^^^ h <<< 0 else 0)
    split
    · rw [Nat.zero_xor]
    · rw [show redN 0 = 0 by decide +kernel, Nat.xor_zero]
  | i + 1, z, hi => by
    have e : mulx (redN (h <<< (i + 1))) = redN (h <<< i) := by
      rw [Nat.shiftLeft_add]
      refine (red_step ?_).symm
      rw [Nat.shiftLeft_eq]
      calc h * 2 ^ i < 2 ^ 128 * 2 ^ i := Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos i)
        _ = 2 ^ (128 + i) := (Nat.pow_add ..).symm
        _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
    show gfGo x (i + 1) (if x.testBit (i + 1) then z ^^^ redN (h <<< (i + 1)) else z) (mulx (redN (h <<< (i + 1)))) =
      z ^^^ redN (if x.testBit (i + 1) then clN x h (i + 1) ^^^ h <<< (i + 1) else clN x h (i + 1))
    rw [e, gf_go x hh i _ (by omega)]
    split
    · rw [redN_lin, Nat.xor_assoc, Nat.xor_comm (redN (h <<< _))]
    · rfl

theorem gfMul_eq (x : Nat) {h : Nat} (hh : h < 2 ^ 128) : gfMul x h = redN (clN x h 128) := by
  have := gf_go x hh 127 0 (by decide)
  rwa [red_top hh, Nat.zero_xor] at this

theorem clN_lin (x : Nat) : ∀ n, Lin fun h => clN x h n
  | 0 => fun _ _ => (Nat.xor_self 0).symm
  | n + 1 => fun a b => by
    have ih := clN_lin x n a b
    dsimp only at ih
    simp only [clN]
    split
    · rw [ih, Nat.shiftLeft_xor_distrib, nat_xor4]
    · exact ih

theorem clN_shl (x h k : Nat) : ∀ n, clN x (h <<< k) n = clN x h n <<< k
  | 0 => (Nat.zero_shiftLeft k).symm
  | n + 1 => by
    simp only [clN]
    split
    · rw [clN_shl x h k n, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, ← Nat.shiftLeft_add, Nat.add_comm]
    · exact clN_shl x h k n

theorem clN_congr {x y h : Nat} : ∀ {n}, (∀ i, i < n → x.testBit i = y.testBit i) → clN x h n = clN y h n
  | 0, _ => rfl
  | n + 1, e => by simp only [clN]; rw [e n (by omega), clN_congr fun i hi => e i (by omega)]

theorem clN_split {x0 : Nat} (x1 h : Nat) (h0 : x0 < 2 ^ 64) : ∀ k, clN (x1 <<< 64 ^^^ x0) h (64 + k) = clN x0 h 64 ^^^ clN x1 h k <<< 64
  | 0 => by
    rw [show clN x1 h 0 = 0 from rfl, Nat.zero_shiftLeft, Nat.xor_zero]
    refine clN_congr fun i hi => ?_
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    simp [show ¬ 64 ≤ i by omega]
  | k + 1 => by
    have e : (x1 <<< 64 ^^^ x0).testBit (64 + k) = x1.testBit k := by
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow (x := x0) (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
    show (if (x1 <<< 64 ^^^ x0).testBit (64 + k) then clN (x1 <<< 64 ^^^ x0) h (64 + k) ^^^ h <<< (64 + k) else clN (x1 <<< 64 ^^^ x0) h (64 + k)) =
      _ ^^^ (if x1.testBit k then clN x1 h k ^^^ h <<< k else clN x1 h k) <<< 64
    rw [e, clN_split x1 h h0 k]
    split
    · rw [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.add_comm k 64, Nat.xor_assoc]
    · rfl

theorem clN_lt {x h : Nat} (hh : h < 2 ^ 64) : ∀ {n}, n ≤ 64 → clN x h n < 2 ^ 128
  | 0, _ => Nat.two_pow_pos 128
  | n + 1, hn => by
    have ih := clN_lt (x := x) hh (n := n) (by omega)
    simp only [clN]
    split
    · refine Nat.xor_lt_two_pow ih ?_
      rw [Nat.shiftLeft_eq]
      calc h * 2 ^ n < 2 ^ 64 * 2 ^ n := Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos n)
        _ = 2 ^ (64 + n) := (Nat.pow_add ..).symm
        _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
    · exact ih

/-- What the kernel makes of a block and the hash key. -/
def mulK (x h : XV) : XV :=
  let m := pclmul x h 0x10 ^^^ pclmul x h 0x01
  red (pclmul x h 0 ^^^ pslldq m 8) (pclmul x h 0x11 ^^^ psrldq m 8)

theorem shl8 {n : Nat} (hn : n < 2 ^ 128) : pslldq (xvN n) 8 = xvN (n <<< 64) :=
  lin_ext (f := fun n => pslldq (xvN n) 8) (g := fun n => xvN (n <<< 64)) (fun a b => by dsimp only; rw [xvN_lin, pslldq_xor]) (fun a b => by dsimp only; rw [Nat.shiftLeft_xor_distrib, xvN_lin])
    (k := 128) (by decide +kernel) (by decide +kernel) n hn
theorem shr8 {n : Nat} (hn : n < 2 ^ 128) : psrldq (xvN n) 8 = xvN (n >>> 64) :=
  lin_ext (f := fun n => psrldq (xvN n) 8) (g := fun n => xvN (n >>> 64)) (fun a b => by dsimp only; rw [xvN_lin, psrldq_xor]) (fun a b => by dsimp only; rw [Nat.shiftRight_xor_distrib, xvN_lin])
    (k := 128) (by decide +kernel) (by decide +kernel) n hn

theorem xvN_high (n : Nat) : xvN (n <<< 128) = xvN 0 := by
  unfold xvN
  refine congr (congrArg XV.mk ?_) ?_
  · apply u64_eq; rw [UInt64.toNat_ofNat', Nat.shiftLeft_eq, Nat.pow_add 2 64 64, ← Nat.mul_assoc, Nat.mul_mod_left]; decide
  · apply u64_eq; rw [show 128 = 64 + 64 from rfl, Nat.shiftLeft_add, Nat.shiftLeft_shiftRight, UInt64.toNat_ofNat', Nat.shiftLeft_eq, Nat.mul_mod_left]; decide

theorem xv_zero' (x : XV) : x ^^^ xvN 0 = x := by
  show XV.mk _ _ = _; cases x; exact congr (congrArg XV.mk (UInt64.xor_zero)) (UInt64.xor_zero)

theorem mulK_eq (x h : XV) : (mulK x h).nat = gfMul x.nat h.nat := by
  have hx := toNat_lt64 x.lo; have hl := toNat_lt64 h.lo; have hh := toNat_lt64 h.hi
  rw [gfMul_eq _ h.nat_lt]
  let c00 := clN x.lo.toNat h.lo.toNat 64
  let c01 := clN x.lo.toNat h.hi.toNat 64
  let c10 := clN x.hi.toNat h.lo.toNat 64
  let c11 := clN x.hi.toNat h.hi.toNat 64
  have b00 : c00 < 2 ^ 128 := clN_lt hl (Nat.le_refl _)
  have bm : c01 ^^^ c10 < 2 ^ 128 := Nat.xor_lt_two_pow (clN_lt hh (Nat.le_refl _)) (clN_lt hl (Nat.le_refl _))
  have e : clN x.nat h.nat 128 = c00 ^^^ (c01 ^^^ c10) <<< 64 ^^^ c11 <<< 128 := by
    have l1 := clN_split x.hi.toNat h.nat hx 64
    have l2 := fun y => clN_lin y 64 (h.hi.toNat <<< 64) h.lo.toNat
    dsimp only at l2
    show clN (x.hi.toNat <<< 64 ^^^ x.lo.toNat) h.nat (64 + 64) = _
    rw [l1]
    show clN _ (h.hi.toNat <<< 64 ^^^ h.lo.toNat) 64 ^^^ clN _ (h.hi.toNat <<< 64 ^^^ h.lo.toNat) 64 <<< 64 = _
    rw [l2, l2, clN_shl, clN_shl, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.shiftLeft_xor_distrib]
    show (c01 <<< 64 ^^^ c00) ^^^ (c11 <<< 128 ^^^ c10 <<< 64) = (c00 ^^^ (c01 <<< 64 ^^^ c10 <<< 64)) ^^^ c11 <<< 128
    rw [Nat.xor_comm (c01 <<< 64), Nat.xor_comm (c11 <<< 128), Nat.xor_assoc, Nat.xor_assoc, Nat.xor_assoc]
  rw [e]
  show (red (xvN c00 ^^^ pslldq (xvN c01 ^^^ xvN c10) 8) (xvN c11 ^^^ psrldq (xvN c01 ^^^ xvN c10) 8)).nat = _
  rw [red_eq, ← xvN_lin, shl8 bm, shr8 bm]
  refine congrArg XV.nat (congr (congrArg redX ?_) ?_)
  · rw [xvN_lin, xvN_high, xv_zero', xvN_lin]
  · have g : ∀ m, (c00 ^^^ m <<< 64 ^^^ c11 <<< 128) >>> 128 = m >>> 64 ^^^ c11 := fun m => by
      rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_xor_distrib, Nat.shiftLeft_shiftRight c11, Nat.shiftRight_eq_div_pow c00, Nat.div_eq_of_lt b00, Nat.zero_xor,
        show 128 = 64 + 64 from rfl, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]
    rw [← xvN_lin, g, Nat.xor_comm c11]

/-! ## The bytes turned around -/

def maskV : XV := ⟨0x08090A0B0C0D0E0F, 0x0001020304050607⟩

theorem or_shl8N {a b : Nat} (h : b < 256) : a <<< 8 ||| b = a <<< 8 ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · simp [show ¬ 8 ≤ i by omega]
  · rw [Nat.testBit_lt_two_pow (i := i) (x := b) (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ i by omega)))]; simp

theorem be_xor (x y : XV) : (x ^^^ y).be = x.be ^^^ y.be := by
  have : ∀ (l : List Nat) (a b : Nat), l.foldl (fun a i => a <<< 8 ||| ((x ^^^ y).b i).toNat) (a ^^^ b) =
      l.foldl (fun a i => a <<< 8 ||| (x.b i).toNat) a ^^^ l.foldl (fun a i => a <<< 8 ||| (y.b i).toNat) b := by
    intro l
    induction l with
    | nil => intro a b; rfl
    | cons i l ih =>
      intro a b
      simp only [List.foldl]
      rw [← ih]
      congr 1
      rw [or_shl8N (UInt8.toNat_lt _), or_shl8N (UInt8.toNat_lt _), or_shl8N (UInt8.toNat_lt _), XV.b_xor, UInt8.toNat_xor, Nat.shiftLeft_xor_distrib, nat_xor4]
  exact this (List.range 16) 0 0

theorem rev_nat (x : XV) : (pshufb x maskV).nat = x.be :=
  xv_ext (f := fun x => (pshufb x maskV).nat) (g := XV.be) (fun a b => by rw [pshufb_xor, XV.nat_xor]) be_xor (by decide +kernel) (by decide +kernel) x

theorem rev_byte (x : XV) {i : Nat} (hi : i < 16) : (pshufb x maskV).b i = UInt8.ofNat (x.nat >>> (8 * (15 - i))) := by
  have h : ∀ i, i < 16 → ∀ j, j < 128 → (pshufb (xvN (2 ^ j)) maskV).b i = UInt8.ofNat ((xvN (2 ^ j)).nat >>> (8 * (15 - i))) := by decide +kernel
  have h0 : ∀ i, i < 16 → (pshufb (xvN 0) maskV).b i = UInt8.ofNat ((xvN 0).nat >>> (8 * (15 - i))) := by decide +kernel
  refine xv_ext (f := fun x => (pshufb x maskV).b i) (g := fun x => UInt8.ofNat (x.nat >>> (8 * (15 - i)))) (fun a b => by rw [pshufb_xor, XV.b_xor]) (fun a b => ?_) (h0 i hi) (h i hi) x
  show UInt8.ofNat ((a ^^^ b).nat >>> _) = UInt8.ofNat (a.nat >>> _) ^^^ UInt8.ofNat (b.nat >>> _)
  rw [XV.nat_xor, Nat.shiftRight_xor_distrib]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_xor, UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.xor_mod_two_pow]

end Mvmproof
