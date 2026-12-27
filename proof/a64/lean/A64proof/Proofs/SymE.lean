import A64proof.Sym
import A64proof.Proofs.Instance3

/-!
# The expressions of `Sym` say what they are taken for
-/
namespace A64proof
namespace Sym
open Mvmproof

variable {ρ : Nat → UInt64} {F : List (C × Bool)}

theorem ev_plus (e : E) (c : UInt64) : (e.plus c).ev ρ = e.ev ρ + c := by
  unfold E.plus; split
  · rfl
  · rename_i a w
    split
    · rename_i h; simp only [E.ev]; rw [UInt64.add_assoc, h, UInt64.add_zero]
    · simp only [E.ev]; rw [UInt64.add_assoc]
  · split
    · rename_i h; rw [h, UInt64.add_zero]
    · rfl
theorem ev_mkAdd (a b : E) : (a.mkAdd b).ev ρ = a.ev ρ + b.ev ρ := by
  unfold E.mkAdd; split
  · rw [ev_plus]; rfl
  · rw [ev_plus]; exact UInt64.add_comm _ _
  · rfl
theorem ev_mkSub (a b : E) : (a.mkSub b).ev ρ = a.ev ρ - b.ev ρ := by
  unfold E.mkSub; split
  · rw [ev_plus]; simp only [E.ev]; rw [UInt64.zero_sub, ← UInt64.sub_eq_add_neg]
  · rfl
theorem ev_mk2 {f : UInt64 → UInt64 → UInt64} {g : E → E → E} (h : ∀ a b, (g a b).ev ρ = f (a.ev ρ) (b.ev ρ)) (a b : E) :
    (E.mk2 f g a b).ev ρ = f (a.ev ρ) (b.ev ρ) := by
  unfold E.mk2; split
  · rfl
  · exact h _ _
theorem ev_mk1 {f : UInt64 → UInt64} {g : E → E} (h : ∀ a, (g a).ev ρ = f (a.ev ρ)) (a : E) : (E.mk1 f g a).ev ρ = f (a.ev ρ) := by
  unfold E.mk1; split
  · rfl
  · exact h _
theorem ev_mkMul (a b : E) : (a.mkMul b).ev ρ = mulW (a.ev ρ) (b.ev ρ) := by
  unfold E.mkMul; split
  · show (0 : UInt64) = mulW 0 _
    unfold mulW; rw [show sarW 0 1 = 0 by decide, UInt64.zero_mul]
  · show _ = mulW 2 _
    unfold mulW; rw [show sarW 2 1 = 1 by decide, UInt64.one_mul]
  · exact ev_mk2 (fun _ _ => rfl) _ _
theorem ev_split (e : E) : e.split.1.ev ρ + e.split.2 = e.ev ρ := by
  unfold E.split; split
  · simp [E.ev]
  · rfl
  · simp

/-! ## Facts -/

/-- The facts hold. -/
def Facts (F : List (C × Bool)) (ρ : Nat → UInt64) : Prop := ∀ p ∈ F, p.1.ev ρ = p.2

theorem look_sound (hF : Facts F ρ) {c : C} {b : Bool} (h : look F c = some b) : c.ev ρ = b := by
  induction F with
  | nil => cases h
  | cons p F ih =>
    obtain ⟨d, b'⟩ := p
    simp only [look] at h; split at h
    · rename_i e; cases h; subst e; exact hF _ (List.mem_cons_self ..)
    · exact ih (fun p hp => hF p (List.mem_cons_of_mem _ hp)) h

theorem b0 (x : UInt64) : (x &&& 1 != 0) = x.toNat.testBit 0 := by
  have h : (x &&& 1).toNat = x.toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h2 | h2
  · have : x &&& 1 = 0 := UInt64.toNat_inj.mp (by rw [h, h2]; rfl)
    simp [this, h2]
  · have : x &&& 1 ≠ 0 := fun e => by rw [e] at h; rw [h2] at h; exact absurd h (by decide)
    simp [this, h2]

theorem bit0_sound (hF : Facts F ρ) : ∀ {e : E} {b : Bool}, bit0 F e = some b → (e.ev ρ &&& 1 != 0) = b := by
  intro e
  have X : ∀ {e : E} {b : Bool}, ((look F (.tz e (.k 1))).map (!·)) = some b → (e.ev ρ &&& 1 != 0) = b := by
    intro e b h
    obtain ⟨c, h1, h2⟩ := Option.map_eq_some_iff.mp h
    have := look_sound hF h1
    simp only [C.ev, E.ev] at this
    rw [← h2, ← this]; rfl
  induction e with
  | k w => intro b h; cases h; rfl
  | x i => intro b h; exact X h
  | shr a n ih => intro b h; exact X h
  | sar a n ih => intro b h; exact X h
  | mul x y ix iy =>
    intro b h
    simp only [bit0] at h
    split at h
    · rename_i hy; cases h
      have hy := iy hy
      rw [b0, Nat.testBit_zero] at hy ⊢
      simp only [E.ev, mulW, UInt64.toNat_mul]
      have hy := of_decide_eq_false hy
      have : (sarW (x.ev ρ) 1).toNat * (y.ev ρ).toNat % 2 = 0 := by rw [Nat.mul_mod, show (y.ev ρ).toNat % 2 = 0 by omega]; rfl
      rw [decide_eq_false_iff_not]; omega
    · cases h
  | add x y ix iy =>
    intro b h
    simp only [bit0, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [← ix hp, ← iy hq, b0, b0, b0]
    simp only [E.ev, UInt64.toNat_add, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one (x.ev ρ).toNat with h | h <;> rcases Nat.mod_two_eq_zero_or_one (y.ev ρ).toNat with h' | h' <;> simp [h, h'] <;> omega
  | sub x y ix iy =>
    intro b h
    simp only [bit0, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [← ix hp, ← iy hq, b0, b0, b0]
    simp only [E.ev, UInt64.toNat_sub, Nat.testBit_zero]
    have := (y.ev ρ).toNat_lt
    rcases Nat.mod_two_eq_zero_or_one (x.ev ρ).toNat with h | h <;> rcases Nat.mod_two_eq_zero_or_one (y.ev ρ).toNat with h' | h' <;> simp [h, h'] <;> omega
  | bxor x y ix iy =>
    intro b h
    simp only [bit0, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [← ix hp, ← iy hq, b0, b0, b0, E.ev, UInt64.toNat_xor, Nat.testBit_xor]
  | bor x y ix iy =>
    intro b h
    simp only [bit0, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    rw [← ix hp, ← iy hq, b0, b0, b0, E.ev, UInt64.toNat_or, Nat.testBit_or]
  | band x y ix iy =>
    intro b h
    simp only [bit0] at h
    have e : ((E.band x y).ev ρ &&& 1 != 0) = ((x.ev ρ &&& 1 != 0) && (y.ev ρ &&& 1 != 0)) := by
      rw [b0, b0, b0, E.ev, UInt64.toNat_and, Nat.testBit_and]
    rw [e]
    split at h
    · rename_i h1 h2; cases h; rw [ix h1, iy h2]
    · rename_i h1 _; cases h; rw [ix (by assumption)]; rfl
    · rename_i h1; cases h; rw [iy (by assumption)]; simp
    · cases h
  | shl a n ih =>
    intro b h
    simp only [bit0] at h
    split at h
    · rename_i hn; cases h
      rw [b0]; simp only [E.ev, shlW]; split
      · rename_i h64
        rw [UInt64.toNat_shiftLeft, Nat.testBit_zero, Nat.shiftLeft_eq]
        have : (n.toUInt64.toNat % 64) = n := by show (UInt64.ofNat n).toNat % 64 = n; rw [UInt64.toNat_ofNat']; omega
        rw [this]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.pow_succ]
        have : (a.ev ρ).toNat * (2 ^ k * 2) = (a.ev ρ).toNat * 2 ^ k * 2 := by rw [Nat.mul_assoc]
        rw [this]; simp
      · rfl
    · cases h
  | tag a ih =>
    intro b h; cases h
    rw [b0]; simp only [E.ev]
    rw [UInt64.toNat_shiftLeft, Nat.testBit_zero, Nat.shiftLeft_eq]
    simp only [show (1 : UInt64).toNat % 64 = 1 from rfl]; simp

theorem nmL_sound (hF : Facts F ρ) (e : E) : (nmL F e).ev ρ = e.ev ρ := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    have ih := ih fun p hp => hF p (List.mem_cons_of_mem _ hp)
    unfold nmL; split
    · rename_i h; cases h
    · rename_i i d F' h; cases h
      split
      · rename_i e'; subst e'
        have := hF _ (List.mem_cons_self ..)
        simp only [C.ev, beq_iff_eq] at this
        exact this
      · exact ih
    · rename_i h; cases h; exact ih
theorem nm_sound (hF : Facts F ρ) (e : E) : (nm F e).ev ρ = e.ev ρ := by
  unfold nm; split
  all_goals first | rfl | exact nmL_sound hF e

theorem roomN_sound (hF : Facts F ρ) {n : Nat} (h : roomN F = some n) : roomB (ρ 17) (ρ 18) (ρ 19) n = true := by
  induction F with
  | nil => cases h
  | cons p F ih =>
    unfold roomN at h; split at h
    · rename_i h'; cases h'
    · rename_i h'; cases h'; cases h; exact hF _ (List.mem_cons_self ..)
    · rename_i h'; cases h'; exact ih (fun p hp => hF p (List.mem_cons_of_mem _ hp)) h

theorem and15 (x : UInt64) : (x &&& 0xF).toNat = x.toNat % 16 := by
  rw [UInt64.toNat_and, show (0xF : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem and15_add {a c : UInt64} (h : a.toNat % 16 = 0) : (a + c) &&& 0xF = c &&& 0xF := by
  apply UInt64.toNat_inj.mp
  rw [and15, and15, UInt64.toNat_add]; omega
theorem ne_far {a c w : UInt64} {n : Nat} (hc : c.toNat < n) (h : n ≤ (w - a).toNat) : a + c ≠ w := by
  rintro rfl
  rw [UInt64.add_comm, UInt64.add_sub_cancel] at h; omega

theorem rm_sound {e : E} {c : UInt64} (h : e.rm = some c) : e.ev ρ = ρ 17 + c := by
  unfold E.rm at h; split at h
  · split at h
    · rename_i g; cases h; rw [g]; rfl
    · cases h
  · cases h

theorem inRoom_sound {n : Nat} (hr : roomB (ρ 17) (ρ 18) (ρ 19) n = true) {c : C} {b : Bool} (h : c.inRoom n = some b) : c.ev ρ = b := by
  simp only [roomB, decide_eq_true_eq] at hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  unfold C.inRoom at h; split at h
  · split at h
    · rename_i e; subst e
      split at h
      · rename_i e; subst e; cases h
        simp only [C.ev, E.ev, slt_ival, ival_eq, decide_eq_true_iff]
        rw [if_pos h3, if_pos (by omega)]; omega
      · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · rename_i g; cases h
          have e : (ρ 17 + c).toNat = (ρ 17).toNat + c.toNat := by rw [UInt64.toNat_add]; omega
          simp only [C.ev, rm_sound hc, E.ev, slt_ival, ival_eq, e, decide_eq_true_iff]
          rw [if_pos h3, if_pos (by omega)]; omega
        · cases h
    · cases h
  · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i g; cases h
      simp only [C.ev, rm_sound hc, isObj, and15_add h1]
      have : (ρ 17 + c != tWord) = true := bne_iff_ne.mpr (ne_far g h4)
      rw [this, Bool.and_true]
    · cases h
  · split at h
    · rename_i e; subst e
      obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i g; cases h
        simp only [C.ev, rm_sound hc, E.ev, isCons, and15_add h1]
        have : (ρ 17 + c != ρ 19) = true := bne_iff_ne.mpr (ne_far g h5)
        rw [this, Bool.true_and]
      · cases h
    · cases h
  · obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [C.ev, E.ev, rm_sound hc, and15_add h1]
  · split at h
    · rename_i e
      obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i g; cases h
        simp only [C.ev, rm_sound hc]
        rcases e with rfl | rfl
        · exact beq_eq_false_iff_ne.mpr (ne_far g h4)
        · exact beq_eq_false_iff_ne.mpr (ne_far g h5)
      · cases h
    · cases h
  · cases h

theorem par_sound (hF : Facts F ρ) {c : C} {b : Bool} (h : c.par F = some b) : c.ev ρ = b := by
  unfold C.par at h; split at h
  · rename_i a w
    split at h
    · rename_i g; cases h
      have h1 := bit0_sound hF g.2
      rw [b0, Nat.testBit_zero, decide_eq_false_iff_not] at h1
      simp only [C.ev, E.ev]
      rw [beq_eq_false_iff_ne]; intro e
      refine g.1 (UInt64.toNat_inj.mp ?_)
      have h3 : w.toNat = (a.ev ρ).toNat % 16 * 2 := by
        rw [← e, UInt64.toNat_shiftLeft, and15, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq]; omega
      have h4 : w.toNat % 4 = 0 := by omega
      rw [UInt64.toNat_and]
      show w.toNat &&& 2 = 0
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      match i with
      | 0 => rw [show Nat.testBit 2 0 = false from rfl, Bool.and_false]
      | 1 => rw [Nat.testBit_succ, Nat.testBit_zero, show w.toNat / 2 % 2 = 0 by omega]; rfl
      | i + 2 => rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]; simp
    · cases h
  · rename_i a w _
    split at h
    · rename_i g; cases h
      have h1 := bit0_sound hF g.2
      simp only [C.ev, E.ev]
      rw [beq_eq_false_iff_ne]; intro e
      rw [e, bne_eq_false_iff_eq] at h1; exact g.1 h1
    · cases h
  · cases h

theorem dec0_sound (hF : Facts F ρ) {c : C} {b : Bool} (h : c.dec0 F = some b) : c.ev ρ = b := by
  unfold C.dec0 at h; split at h <;> try (cases h; rfl)
  · rename_i a m w
    split at h
    · rename_i g; cases h
      obtain ⟨rfl, hm⟩ := g
      simp only [C.ev, E.ev, slt_ival, ival_eq]
      have h1 : (a.ev ρ &&& m).toNat ≤ m.toNat := by rw [UInt64.toNat_and]; exact Nat.and_le_right
      rw [sgn_toNat, decide_eq_false_iff_not] at hm
      rw [decide_eq_false_iff_not, show (0 : UInt64).toNat = 0 from rfl]
      split <;> omega
    · exact look_sound hF h
  · rename_i a b'
    split at h
    · rename_i g; cases h
      have := bit0_sound hF g.2
      rw [g.1]; simp only [C.ev, E.ev]
      simpa [bne] using this
    · split at h
      · rename_i g; cases h
        have := bit0_sound hF g.2
        simp only [C.ev]
        rcases g.1 with e | e
        · rw [← e, UInt64.and_self]
          rw [beq_eq_false_iff_ne]; intro e; rw [e] at this; exact absurd this (by decide)
        · rw [e]; simpa [bne, E.ev] using this
      · exact look_sound hF h
  · exact look_sound hF h

theorem dec_sound (hF : Facts F ρ) {c : C} {b : Bool} (h : c.dec F = some b) : c.ev ρ = b := by
  unfold C.dec at h; split at h
  · rename_i h'; cases h; exact dec0_sound hF h'
  · split at h
    · rename_i h'; cases h
      obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.mp h'
      exact inRoom_sound (roomN_sound hF h1) h2
    · exact par_sound hF h

/-! ## Memory -/

theorem apart_sound {o o' : UInt64} {n n' : Nat} (h : apart o n o' n' = true) {i : Nat} (hi : i < n) :
    n' ≤ (o + i.toUInt64 - o').toNat := by
  simp only [apart, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have a := o.toNat_lt; have b := o'.toNat_lt
  rw [UInt64.toNat_sub] at h1 h2 ⊢
  rw [UInt64.toNat_add, show i.toUInt64.toNat = i % 2 ^ 64 from UInt64.toNat_ofNat']
  omega

/-- What is read back, byte by byte. -/
theorem rd_sound {c : Env} {M : Nat → UInt8} {b : E} {o : UInt64} {n : Nat} : ∀ {l : List W} {v : E} {obs : List Ob}, rd l b o n = some (v, obs) →
    (∀ x ∈ obs, x.holds c ρ) → ∀ i : Nat, i < n → mems ρ M l (b.ev ρ + o + i.toUInt64).toNat = writeN M (b.ev ρ + o) (v.ev ρ) n (b.ev ρ + o + i.toUInt64).toNat := by
  intro l
  induction l with
  | nil => intro v obs h; cases h
  | cons w l ih =>
    intro v obs h hob i hi
    simp only [rd] at h
    split at h
    · rename_i hb
      split at h
      · rename_i e; cases h
        simp only [mems]; rw [hb, e.1, e.2]
        unfold writeN; split
        · rfl
        · rename_i g; exfalso; apply g
          have hx := (b.ev ρ + o + i.toUInt64).toNat_lt
          refine ⟨?_, hx⟩
          rw [UInt64.ofNat_toNat]
          have : b.ev ρ + o + i.toUInt64 - (b.ev ρ + o) = i.toUInt64 := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
          rw [this]; show (UInt64.ofNat i).toNat < n; rw [UInt64.toNat_ofNat']; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
      · split at h
        · rename_i g
          rw [← ih h hob i hi]
          simp only [mems]; rw [hb]
          refine writeN_other _ _ _ _ _ ?_
          have := apart_sound g hi
          rwa [show b.ev ρ + o + i.toUInt64 - (b.ev ρ + w.o) = o + i.toUInt64 - w.o from by grind]
        · cases h
    · obtain ⟨⟨v', obs'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      rw [← ih h1 (fun x hx => hob x (List.mem_cons_of_mem _ hx)) i hi]
      have hs := hob _ (List.mem_cons_self ..)
      simp only [mems]
      refine writeN_other _ _ _ _ _ ?_
      refine Nat.le_of_not_lt fun hlt => ?_
      have := hs i (b.ev ρ + o + i.toUInt64 - (w.b.ev ρ + w.o)).toNat hi hlt
      apply this
      show _ = _ + UInt64.ofNat _
      rw [UInt64.ofNat_toNat, UInt64.add_comm (w.b.ev ρ + w.o), UInt64.sub_add_cancel]

theorem readZ_writeN8 (M : Nat → UInt8) (a v : UInt64) : readZ (writeN M a v 8) a 8 = v := by
  rw [← write64_eq_writeN, Mvmproof.readZ_8, read64_write64]
theorem readZ_writeN4 (M : Nat → UInt8) (a v : UInt64) (h : v.toNat < 2 ^ 32) : readZ (writeN M a v 4) a 4 = v := by
  have e : readZ (writeN M a v 4) a 4 = readZ (writeN (writeN (fun _ => 0) (a + 4) 0 4) a v 4) a 4 := readZ_agree fun i hi => by
    unfold writeN; rw [UInt64.ofNat_toNat]
    have h1 : a + i.toUInt64 - a = i.toUInt64 := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
    have h2 : i.toUInt64.toNat < 4 := by show (UInt64.ofNat i).toNat < 4; rw [UInt64.toNat_ofNat']; omega
    rw [h1, if_pos ⟨h2, (a + i.toUInt64).toNat_lt⟩, if_pos ⟨h2, (a + i.toUInt64).toNat_lt⟩]
  rw [e]
  apply UInt64.toNat_inj.mp
  simp only [readZ, writeN, List.range, List.range.loop, List.foldr, UInt64.ofNat_toNat]
  have k : ∀ i : Nat, i < 4 → a + i.toUInt64 - a = UInt64.ofNat i := fun i _ => by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  rw [k 0 (by omega), k 1 (by omega), k 2 (by omega), k 3 (by omega)]
  have t : ∀ x : UInt64, x.toNat < 2 ^ 64 := fun x => x.toNat_lt
  simp only [t, and_true]
  simp only [show (UInt64.ofNat 0).toNat < 4 from by decide, show (UInt64.ofNat 1).toNat < 4 from by decide, show (UInt64.ofNat 2).toNat < 4 from by decide,
    show (UInt64.ofNat 3).toNat < 4 from by decide, if_true]
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, UInt64.toNat_mul,
    show (8 * UInt64.ofNat 0).toNat % 64 = 0 from by decide, show (8 * UInt64.ofNat 1).toNat % 64 = 8 from by decide,
    show (8 * UInt64.ofNat 2).toNat % 64 = 16 from by decide, show (8 * UInt64.ofNat 3).toNat % 64 = 24 from by decide]
  simp
  omega

theorem rd8 {c : Env} {M : Nat → UInt8} {b : E} {o : UInt64} {l : List W} {v : E} {obs : List Ob} (h : rd l b o 8 = some (v, obs))
    (ho : ∀ x ∈ obs, x.holds c ρ) : readZ (mems ρ M l) (b.ev ρ + o) 8 = v.ev ρ := by
  rw [readZ_agree (rd_sound (M := M) h ho), readZ_writeN8]
theorem rd4 {c : Env} {M : Nat → UInt8} {b : E} {o : UInt64} {l : List W} {v : E} {obs : List Ob} (h : rd l b o 4 = some (v, obs))
    (ho : ∀ x ∈ obs, x.holds c ρ) (hv : (v.ev ρ).toNat < 2 ^ 32) : readZ (mems ρ M l) (b.ev ρ + o) 4 = v.ev ρ := by
  rw [readZ_agree (rd_sound (M := M) h ho), readZ_writeN4 _ _ _ hv]

end Sym
end A64proof
