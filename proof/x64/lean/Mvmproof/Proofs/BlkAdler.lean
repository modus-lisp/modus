import Mvmproof.Proofs.BlkLoop

/-! # Adler-32

The machine adds up to 5552 bytes before it reduces; the spec reduces at every byte. -/
namespace Mvmproof
variable [Gca]

/-- The two sums without the reductions. -/
def rawAd (m : Nat → UInt8) (p : UInt64) (a b : Nat) : Nat → Nat × Nat
  | 0 => (a, b)
  | n + 1 => rawAd m (p + 1) (a + (m p.toNat).toNat) (b + (a + (m p.toNat).toNat)) n

theorem rawAd_le (m : Nat → UInt8) : ∀ (n : Nat) (p : UInt64) (a b B : Nat), a + 255 * n ≤ B → a ≤ (rawAd m p a b n).1 ∧ (rawAd m p a b n).1 ≤ B ∧ (rawAd m p a b n).2 ≤ b + n * B
  | 0, p, a, b, B, h => ⟨Nat.le_refl _, by show a ≤ B; omega, by show b ≤ _; omega⟩
  | n + 1, p, a, b, B, h => by
    have hb := (m p.toNat).toNat_lt
    have := rawAd_le m n (p + 1) (a + (m p.toNat).toNat) (b + (a + (m p.toNat).toNat)) B (by omega)
    refine ⟨by show a ≤ (rawAd m (p + 1) _ _ n).1; omega, this.2.1, ?_⟩
    show (rawAd m (p + 1) _ _ n).2 ≤ _
    rw [Nat.succ_mul]; omega

/-- Reducing at the end is reducing at every byte. -/
theorem adler_raw (m : Nat → UInt8) : ∀ (n : Nat) (p : UInt64) (a b a' b' : Nat), a % 65521 = a' % 65521 → b % 65521 = b' % 65521 →
    adler m p a b (n + 1) = ((rawAd m p a' b' (n + 1)).1 % 65521, (rawAd m p a' b' (n + 1)).2 % 65521)
  | 0, p, a, b, a', b', ha, hb => by
    show ((a + _) % 65521, (b + (a + _) % 65521) % 65521) = ((a' + _) % 65521, (b' + (a' + _)) % 65521)
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  | n + 1, p, a, b, a', b', ha, hb =>
    adler_raw m n (p + 1) _ _ (a' + (m p.toNat).toNat) (b' + (a' + (m p.toNat).toNat)) (by omega) (by omega)

theorem adler_app (m : Nat → UInt8) : ∀ (c j : Nat) (p : UInt64) (a b : Nat),
    adler m p a b (c + j) = adler m (p + UInt64.ofNat c) (adler m p a b c).1 (adler m p a b c).2 j
  | 0, j, p, a, b => by rw [Nat.zero_add, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; rfl
  | c + 1, j, p, a, b => by
    rw [show c + 1 + j = (c + j) + 1 by omega]
    show adler m (p + 1) _ _ (c + j) = _
    rw [adler_app m c j (p + 1)]
    have : p + 1 + UInt64.ofNat c = p + UInt64.ofNat (c + 1) := by
      rw [UInt64.add_assoc, UInt64.ofNat_add, UInt64.add_comm 1]; rfl
    rw [this]; rfl

theorem readZ1_nat (m : Nat → UInt8) (a : UInt64) : (readZ m a 1).toNat = (m a.toNat).toNat := by
  have := (m a.toNat).toNat_lt
  simp only [readZ, List.range, List.range.loop, List.foldr, UInt64.toNat_ofNat', Nat.reducePow]
  rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero]; omega

section
variable {sp : UInt64} {M : Nat → UInt8} {cap : Nat} {st : List UInt64} {m m' : X}

/-- Registers the loop leaves. -/
def KeptA (m m' : X) : Prop := ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 11 → m'.reg p = m.reg p
theorem KeptA.trans {m m1 m2 : X} (h : KeptA m m1) (h' : KeptA m1 m2) : KeptA m m2 := fun p a b c d e f g => (h' p a b c d e f g).trans (h p a b c d e f g)

theorem ad_turn {code rest : List UInt8} {base a n : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = adlerT ++ rest)
    (hm : m.rip = a + 34) (h1 : (m.reg 11).toNat = n + 1) (hS : Stk sp M cap st m) (hs : Off sp cap (m.reg 6).toNat)
    (ha : (m.reg 8).toNat + 255 < 2 ^ 63) (hb' : (m.reg 9).toNat + ((m.reg 8).toNat + 255) < 2 ^ 64) :
    Reaches code base (fun m' => m'.rip = (if n = 0 then a + 55 else a + 34) ∧ (m'.reg 11).toNat = n ∧ m'.reg 6 = m.reg 6 + 1 ∧ m'.reg 1 = m.reg 1 ∧
      (m'.reg 8).toNat = (m.reg 8).toNat + (M (m.reg 6).toNat).toNat ∧ (m'.reg 9).toNat = (m.reg 9).toNat + ((m.reg 8).toNat + (M (m.reg 6).toNat).toNat) ∧
      Stk sp M cap st m' ∧ KeptA m m') m := by
  have rd : (readZ m.mem (m.reg 6) 1).toNat = (M (m.reg 6).toNat).toNat := by rw [readZ1_nat, hS.oth _ hs]
  have hB := (M (m.reg 6).toNat).toNat_lt
  have e8 : (m.reg 8 + readZ m.mem (m.reg 6) 1).toNat = (m.reg 8).toNat + (M (m.reg 6).toNat).toNat := by
    rw [UInt64.toNat_add, rd, Nat.mod_eq_of_lt (by omega)]
  have e9 : (m.reg 9 + (m.reg 8 + readZ m.mem (m.reg 6) 1)).toNat = (m.reg 9).toNat + ((m.reg 8).toNat + (M (m.reg 6).toNat).toNat) := by
    rw [UInt64.toNat_add, e8, Nat.mod_eq_of_lt (by omega)]
  stp hdr hb 34 (.loadZ 1 0 6 0) .loadZ
  stp hdr hb 37 (.alu .add 8 0) (.alu (by decide))
  stp hdr hb 40 (.alu .add 9 8) (.alu (by decide))
  stp hdr hb 43 (.inc 6) .inc
  stp hdr hb 46 (.dec 11) .dec
  refine jccAt hdr hb (o := 49) (cc := .ne) (t := (a + 49 : Nat) + 6 - 21) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
  all_goals
    have h' : (!(m.reg 11 - 1 == 0)) = _ := h
    rw [dec_z h1] at h'
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at h'
    refine .done ⟨?_, ?_, rfl, rfl, ?_, ?_, hS.reg rfl rfl, fun p h0 h1 h2 h6 h8 h9 h11 => ?_⟩
    · first
        | (rw [ite_eq_right h']; show ((a + 49 : Nat) + 6 - 21 : Int).toNat = _; omega)
        | (rw [ite_eq_left h'])
    · exact dec_nat h1
    · simp only [X.setFlags, upd, UInt64.add_zero, Nat.reduceEqDiff, ↓reduceIte, Alu.val]; exact e8
    · simp only [X.setFlags, upd, UInt64.add_zero, Nat.reduceEqDiff, ↓reduceIte, Alu.val]; exact e9
    · simp [X.setFlags, upd, h0, h6, h8, h9, h11]

theorem ad_a {a a1 x n B : Nat} (h : a + 255 * (n + 1 + 1) ≤ B) (hx : x < 256) (e : a1 = a + x) : a1 + 255 * (n + 1) ≤ B := by
  subst e; rw [Nat.mul_succ] at h; generalize 255 * (n + 1) = y at *; omega
theorem ad_b {a b b1 x n B : Nat} (h : a + 255 * (n + 1 + 1) ≤ B) (hb : b + ((n + 1) * B + B) < 2 ^ 64) (hx : x < 256) (e : b1 = b + (a + x)) :
    b1 + (n + 1) * B < 2 ^ 64 := by
  subst e; generalize (n + 1) * B = y at *; omega

/-- The bytes of one chunk. -/
theorem ad_loop {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = adlerT ++ rest) {B : Nat} (hB : B < 2 ^ 30) :
    ∀ (n : Nat) (m : X), m.rip = a + 34 → (m.reg 11).toNat = n + 1 → Stk sp M cap st m → Span sp cap (m.reg 6) (n + 1) →
      (m.reg 8).toNat + 255 * (n + 1) ≤ B → (m.reg 9).toNat + (n + 1) * B < 2 ^ 64 →
      Reaches code base (fun m' => m'.rip = a + 55 ∧ m'.reg 6 = m.reg 6 + UInt64.ofNat (n + 1) ∧ m'.reg 1 = m.reg 1 ∧
        ((m'.reg 8).toNat, (m'.reg 9).toNat) = rawAd M (m.reg 6) (m.reg 8).toNat (m.reg 9).toNat (n + 1) ∧ Stk sp M cap st m' ∧ KeptA m m') m := by
  intro n
  induction n with
  | zero =>
    intro m hm h1 hS hs ha hb'
    refine (ad_turn hb hdr hm h1 hS (hs.off _ (Nat.le_refl _) (by omega)) (by omega) (by omega)).mono fun m' ⟨r, _, s6, k1, v8, v9, s, k⟩ => ?_
    exact ⟨r, s6, k1, by rw [v8, v9]; rfl, s, k⟩
  | succ n ih =>
    intro m hm h1 hS hs ha hb'
    rw [Nat.succ_mul] at hb'
    have hB' := (M (m.reg 6).toNat).toNat_lt
    refine (ad_turn hb hdr hm h1 hS (hs.off _ (Nat.le_refl _) (by omega)) (by omega) (by omega)).trans fun m1 ⟨r, c, s6, k1, v8, v9, s, k⟩ => ?_
    have hs' : Span sp cap (m.reg 6) (1 + (n + 1)) := by rw [Nat.add_comm]; exact hs
    refine (ih m1 r c s (by rw [s6]; exact hs'.tail.2) (ad_a ha hB' v8) (ad_b ha hb' hB' v9)).mono fun m2 ⟨r2, s62, k12, v2, s2, k2⟩ =>
      ⟨r2, ?_, k12.trans k1, by rw [v2, s6, v8, v9]; rfl, s2, k.trans k2⟩
    rw [s62, s6, UInt64.add_assoc]; congr 1
    rw [UInt64.ofNat_add (n + 1) 1, UInt64.add_comm]; rfl

theorem xor32_self (x : UInt64) : (x ^^^ x) &&& 0xFFFFFFFF = 0 := by rw [UInt64.xor_self, UInt64.zero_and]
theorem divOk0 {h x d : UInt64} (hh : h = 0) (hd : d = 65521) : divOk h x d := by
  subst hh; subst hd
  refine ⟨by decide, ?_⟩
  show (0 * 2 ^ 64 + x.toNat) / 65521 < 2 ^ 64
  have := toNat_lt64 x; omega
theorem mod0 {h x d : UInt64} (hh : h = 0) (hd : d = 65521) : (UInt64.ofNat (udividend h x % d.toNat)).toNat = x.toNat % 65521 := by
  subst hh; subst hd
  show (0 * 2 ^ 64 + x.toNat) % 65521 % 2 ^ 64 = _
  omega

theorem udiv0 (x : UInt64) : udividend 0 x = x.toNat := by show 0 * 2 ^ 64 + x.toNat = _; omega

/-- What the outer loop does to a count left and the sums. -/
theorem ad_outer {code rest : List UInt8} {base a : Nat} (hb : base ≤ a) (hdr : code.drop (a - base) = adlerT ++ rest) :
    ∀ (N n : Nat), n ≤ N → ∀ m : X, m.rip = a → (m.reg 1).toNat = n → Stk sp M cap st m → Span sp cap (m.reg 6) n → m.reg 10 = 65521 →
      (m.reg 8).toNat ≤ 65535 → (m.reg 9).toNat < 2 ^ 48 →
      Reaches code base (fun m' => m'.rip = a + 82 ∧
        ((m'.reg 8).toNat, (m'.reg 9).toNat) = adler M (m.reg 6) (m.reg 8).toNat (m.reg 9).toNat n ∧ Stk sp M cap st m' ∧ KeptA m m') m := by
  intro N
  induction N with
  | zero =>
    intro n hn m hm h1 hS hs h10 h8 h9
    obtain rfl : n = 0 := by omega
    refine entry hb hdr (k := 73) (by decide) rfl rfl hm fun m1 r1 g1 e1 => ?_
    rw [ite_eq_left h1] at r1
    exact .done ⟨r1, by rw [g1]; rfl, hS.reg (by rw [g1]) e1, fun p _ _ _ _ _ _ _ => by rw [g1]⟩
  | succ N ih =>
    intro n hn m hm h1 hS hs h10 h8 h9
    refine entry hb hdr (k := 73) (by decide) rfl rfl hm fun m1 r1 g1 e1 => ?_
    have hS1 : Stk sp M cap st m1 := hS.reg (by rw [g1]) e1
    by_cases h0 : n = 0
    · subst h0
      rw [ite_eq_left h1] at r1
      exact .done ⟨r1, by rw [g1]; rfl, hS1, fun p _ _ _ _ _ _ _ => by rw [g1]⟩
    rw [ite_eq_right (by omega)] at r1
    -- a chunk of c bytes, c = min n 5552
    have chunk : ∀ (c : Nat) (m2 : X), c + 1 ≤ n → c + 1 ≤ 5552 → m2.rip = a + 31 → (m2.reg 11).toNat = c + 1 → (∀ p, p ≠ 11 → m2.reg p = m.reg p) → m2.mem = m1.mem →
        Reaches code base (fun m' => m'.rip = a + 82 ∧
          ((m'.reg 8).toNat, (m'.reg 9).toNat) = adler M (m.reg 6) (m.reg 8).toNat (m.reg 9).toNat n ∧ Stk sp M cap st m' ∧ KeptA m m') m2 := by
      intro c m2 hc1 hc2 r2 c2 k2 e2
      have g := fun p h => k2 p h
      have ecx : (m2.reg 1 - m2.reg 11).toNat = n - (c + 1) := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [c2, g 1 (by decide), h1]; exact hc1)), c2, g 1 (by decide), h1]
      have hS2 : Stk sp M cap st m2 := hS1.reg (by rw [g 4 (by decide), g1]) e2
      stp hdr hb 31 (.alu .sub 1 11) (.alu (by decide))
      refine Reaches.trans (ad_loop hb hdr (B := 65535 + 255 * 5552) (by decide) c _ rfl c2 (hS2.reg rfl rfl) ?_ ?_ ?_) ?_
      · show Span sp cap (m2.reg 6) (c + 1)
        rw [g 6 (by decide)]; exact ⟨by have := hs.top; omega, fun x h1 h2 => hs.off x h1 (by omega)⟩
      · show (m2.reg 8).toNat + _ ≤ _
        rw [g 8 (by decide)]; omega
      · show (m2.reg 9).toNat + _ < _
        rw [g 9 (by decide)]; omega
      intro m3 ⟨r3, s6, k1, v3, hS3, k3⟩
      have s6' : m3.reg 6 = m.reg 6 + UInt64.ofNat (c + 1) := s6.trans (by show m2.reg 6 + _ = _; rw [g 6 (by decide)])
      have k1' : (m3.reg 1).toNat = n - (c + 1) := by rw [k1]; exact ecx
      have v3' : ((m3.reg 8).toNat, (m3.reg 9).toNat) = rawAd M (m.reg 6) (m.reg 8).toNat (m.reg 9).toNat (c + 1) := v3.trans (by
        show rawAd M (m2.reg 6) (m2.reg 8).toNat (m2.reg 9).toNat _ = _
        rw [g 6 (by decide), g 8 (by decide), g 9 (by decide)])
      have k3' : KeptA m m3 := KeptA.trans (m1 := m2) (fun p _ _ _ _ _ _ h => g p h) (fun p p0 p1 p2 p6 p8 p9 p11 => (k3 p p0 p1 p2 p6 p8 p9 p11).trans (upd_ne p1 _))
      have q10 : m3.reg 10 = 65521 := (k3' 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10
      stp hdr hb 55 (.movRR 0 8) .movRR
      stp hdr hb 58 (.xor32 2 2) .xor32
      stp hdr hb 60 (.div 10) (.div (zf := false) (sf := false) (cf := false) (of := false) (divOk0 (xor32_self _) q10))
      stp hdr hb 63 (.movRR 8 2) .movRR
      stp hdr hb 66 (.movRR 0 9) .movRR
      stp hdr hb 69 (.xor32 2 2) .xor32
      stp hdr hb 71 (.div 10) (.div (zf := false) (sf := false) (cf := false) (of := false) (divOk0 (xor32_self _) q10))
      stp hdr hb 74 (.movRR 9 2) .movRR
      stp hdr hb 77 (.jmp ((a + 77 : Nat) + 5 - 82)) .jmp
      have next : ∀ m4 : X, m4.rip = a → (m4.reg 8).toNat = (m3.reg 8).toNat % 65521 → (m4.reg 9).toNat = (m3.reg 9).toNat % 65521 → m4.mem = m3.mem →
          (∀ p, p ≠ 0 → p ≠ 2 → p ≠ 8 → p ≠ 9 → m4.reg p = m3.reg p) → Reaches code base (fun m' => m'.rip = a + 82 ∧
          ((m'.reg 8).toNat, (m'.reg 9).toNat) = adler M (m.reg 6) (m.reg 8).toNat (m.reg 9).toNat n ∧ Stk sp M cap st m' ∧ KeptA m m') m4 := by
        intro m4 r4 a4 b4 e4 k4
        have ad := adler_raw M c (m.reg 6) (m.reg 8).toNat (m.reg 9).toNat _ _ rfl rfl
        rw [← v3'] at ad
        refine (ih (n - (c + 1)) (by omega) m4 r4 (by rw [k4 1 (by decide) (by decide) (by decide) (by decide)]; exact k1')
          (hS3.reg (k4 4 (by decide) (by decide) (by decide) (by decide)) e4) ?_ (by rw [k4 10 (by decide) (by decide) (by decide) (by decide)]; exact q10)
          (by omega) (by omega)).mono fun m5 ⟨r5, v5, s5, k5⟩ => ⟨r5, ?_, s5, k3'.trans (KeptA.trans (fun p p0 _ p2 _ p8 p9 _ => k4 p p0 p2 p8 p9) k5)⟩
        · rw [k4 6 (by decide) (by decide) (by decide) (by decide), s6']
          have hs' : Span sp cap (m.reg 6) ((c + 1) + (n - (c + 1))) := by rw [show (c + 1) + (n - (c + 1)) = n by omega]; exact hs
          exact hs'.tail.2
        · rw [v5, a4, b4, k4 6 (by decide) (by decide) (by decide) (by decide), s6']
          conv => rhs; rw [show n = (c + 1) + (n - (c + 1)) by omega, adler_app, ad]
      exact next _ (by show ((a + 77 : Nat) + 5 - 82 : Int).toNat = _; omega) (mod0 (xor32_self _) q10) (mod0 (xor32_self _) q10) rfl
        fun p p0 p2 p8 p9 => by simp [X.setFlags, upd, p0, p2, p8, p9]
    stp hdr hb 9 (.movRR 11 1) .movRR
    refine stepAt hdr hb (o := 12) (by decide) (i := .aluImm .cmp 11 5552) rfl rfl ⟨_, .cmpImm⟩ ?_
    intro _ hx
    cases hx with
    | aluImm h => exact absurd rfl h
    | cmpImm =>
    have e11 : (m1.reg 1).toNat = n := by rw [g1]; exact h1
    refine jccAt hdr hb (o := 19) (cc := .be) (t := (a + 19 : Nat) + 6 + 6) (by decide) rfl rfl (fun h => ?_) (fun h => ?_)
    · rw [cmp_be] at h
      have h' : (m1.reg 1).toNat ≤ 5552 := of_decide_eq_true h
      refine chunk (n - 1) _ (by omega) (by omega) (by show ((a + 19 : Nat) + 6 + 6 : Int).toNat = _; omega) (by show (m1.reg 1).toNat = _; omega)
        (fun p hp => by show upd m1.reg 11 _ p = _; rw [upd_ne hp, g1]) rfl
    · rw [cmp_be] at h
      have h' : ¬ (m1.reg 1).toNat ≤ 5552 := of_decide_eq_false h
      stp hdr hb 25 (.movImmZ 11 5552) .movImmZ
      refine chunk 5551 _ (by omega) (by omega) rfl rfl
        (fun p hp => by show upd (upd m1.reg 11 _) 11 _ p = _; rw [upd_ne hp, upd_ne hp, g1]) rfl

theorem adler_h {R : Nat → UInt64} (hs : Span sp cap (R 6) (R 1).toNat) (h10 : R 10 = 65521) (h8 : (R 8).toNat ≤ 65535) (h9 : (R 9).toNat < 2 ^ 48) :
    Hoare adlerT (fun m => m.reg = R ∧ Stk sp M cap st m) (fun m' => Stk sp M cap st m' ∧
      m'.reg 0 = (UInt64.ofNat (adler M (R 6) (R 8).toNat (R 9).toNat (R 1).toNat).2 <<< 16 ||| UInt64.ofNat (adler M (R 6) (R 8).toNat (R 9).toNat (R 1).toNat).1) ∧
      ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 2 → p ≠ 6 → p ≠ 8 → p ≠ 9 → p ≠ 11 → m'.reg p = R p) := by
  intro code rest base a hb hdr m hm ⟨hR, hS⟩
  subst hR
  refine (ad_outer hb hdr _ _ (Nat.le_refl _) m hm rfl hS hs h10 h8 h9).trans fun m1 ⟨r1, v1, s1, k1⟩ => ?_
  rw [← v1]
  stp hdr hb 82 (.movRR 0 9) .movRR
  stp hdr hb 85 (.shImm .shl 0 16) (.shImm (zf := false) (sf := false) (cf := false) (of := false))
  stp hdr hb 89 (.alu .or 0 8) (.alu (by decide))
  refine .done ⟨rfl, s1.reg rfl rfl, ?_, fun p p0 p1 p2 p6 p8 p9 p11 => ?_⟩
  · simp only [X.setFlags, upd, Nat.reduceEqDiff, ↓reduceIte, Alu.val, Sh.val, UInt64.ofNat_toNat]; rfl
  · rw [← k1 p p0 p1 p2 p6 p8 p9 p11]; simp [X.setFlags, upd, p0]
end
end Mvmproof
