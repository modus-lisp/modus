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

theorem dec_sound (hF : Facts F ρ) {c : C} {b : Bool} (h : c.dec F = some b) : c.ev ρ = b := by
  unfold C.dec at h; split at h <;> try (cases h; rfl)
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
