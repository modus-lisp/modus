import Mvmproof.Proofs.CollCopy

/-!
# What copying an object does to memory
-/
namespace Mvmproof.Gcp
open Mvmproof
variable [Gca]

omit [Gca] in
theorem on {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

omit [Gca] in
/-- How far apart two addresses are. -/
theorem dist {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (UInt64.ofNat a - UInt64.ofNat b).toNat = if b ≤ a then a - b else 2 ^ 64 + a - b := by
  rw [UInt64.toNat_sub, on ha, on hb]; split <;> omega

theorem wr_other {M : Nat → UInt8} {a b : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : b < 2 ^ 64) (h : b < a ∨ a + 8 ≤ b) : write64 M (UInt64.ofNat a) v b = M b := by
  have := write64_other M (UInt64.ofNat a) v (UInt64.ofNat b) (by rw [dist hb (by omega)]; split <;> omega)
  rwa [on hb] at this

theorem rd_agree {M M' : Nat → UInt8} {a : Nat} (ha : a + 8 ≤ 2 ^ 64) (h : ∀ b, a ≤ b → b < a + 8 → M b = M' b) : read64 M (UInt64.ofNat a) = read64 M' (UInt64.ofNat a) :=
  read64_agree fun i hi => by
    have := an (a := a) (i := i) (by omega)
    rw [this]; exact h _ (by omega) (by omega)

theorem rd_wr {M : Nat → UInt8} {a b : Nat} {v : UInt64} (ha : a + 8 ≤ 2 ^ 64) (hb : b + 8 ≤ 2 ^ 64) (h : b + 8 ≤ a ∨ a + 8 ≤ b) : read64 (write64 M (UInt64.ofNat a) v) (UInt64.ofNat b) = read64 M (UInt64.ofNat b) :=
  rd_agree hb fun c h1 h2 => wr_other ha (by omega) (by omega)

theorem mv_other {M : Nat → UInt8} {d s k b : Nat} (hd : d + 8 * k ≤ 2 ^ 64) (hb : b < 2 ^ 64) (h : b < d ∨ d + 8 * k ≤ b) : movsqUp M (UInt64.ofNat d) (UInt64.ofNat s) k b = M b := by
  cases k with
  | zero => rfl
  | succ k =>
    have := movsqUp_other (x := UInt64.ofNat b) (k + 1) M (UInt64.ofNat d) (UInt64.ofNat s) (by rw [dist hb (by omega)]; split <;> omega)
    rwa [on hb] at this

theorem mv_rd : ∀ {k : Nat} {M : Nat → UInt8} {d s i : Nat}, d + 8 * k ≤ 2 ^ 64 → s + 8 * k ≤ 2 ^ 64 → (d + 8 * k ≤ s ∨ s + 8 * k ≤ d) → i < k →
    read64 (movsqUp M (UInt64.ofNat d) (UInt64.ofNat s) k) (UInt64.ofNat (d + 8 * i)) = read64 M (UInt64.ofNat (s + 8 * i))
  | k + 1, M, d, s, i, h1, h2, h3, hi => by
    show read64 (movsqUp (write64 M _ (read64 M _)) (UInt64.ofNat d + UInt64.ofNat 8) (UInt64.ofNat s + UInt64.ofNat 8) k) _ = _
    rw [← UInt64.ofNat_add, ← UInt64.ofNat_add]
    cases i with
    | zero =>
      rw [rd_agree (M' := write64 M (UInt64.ofNat d) (read64 M (UInt64.ofNat s))) (by omega) fun b h4 h5 => mv_other (by omega) (by omega) (by omega)]
      exact read64_write64 _ _ _
    | succ i =>
      have := mv_rd (k := k) (M := write64 M (UInt64.ofNat d) (read64 M (UInt64.ofNat s))) (d := d + 8) (s := s + 8) (i := i) (by omega) (by omega) (by omega) (by omega)
      rw [show d + 8 * (i + 1) = d + 8 + 8 * i by omega, show s + 8 * (i + 1) = s + 8 + 8 * i by omega, this]
      exact rd_wr (by omega) (by omega) (by omega)

/-- **An object of `n` bytes at `x` has been copied to `p`.**  `k`: it is a cons. -/
structure Cpd (G : Geo) (M M' : Nat → UInt8) (x p n : Nat) (k : Bool) : Prop where
  fwd : read64 M' (UInt64.ofNat x) = UInt64.ofNat (p + 15)
  wd : ∀ i, 8 * i < n → read64 M' (UInt64.ofNat (p + 8 * i)) = read64 M (UInt64.ofNat (x + 8 * i))
  bit : ∀ k' z, G.pb ≤ z → z < G.pe → bitAt M' (G.base k') G.pb z = (bitAt M (G.base k') G.pb z || ((!k' || k) && decide (gr G.pb p = gr G.pb z)))
  oth : ∀ a, a < 2 ^ 64 → ¬ (x ≤ a ∧ a < x + 8) → ¬ (p ≤ a ∧ a < p + n) → ¬ G.In a → M' a = M a

section
variable {G : Geo} {M : Nat → UInt8} {x p n : Nat}

theorem in_byte {B : Bm} (k : Bool) {y : Nat} (h1 : B.pb ≤ y) (h2 : y < B.pe) : B.In (B.base k + gr B.pb y / 8) := by
  have := (gr_lt (B := B) h1 h2).1
  cases k
  · exact .inl ⟨Nat.le_add_right _ _, by show B.b + _ < _; omega⟩
  · exact .inr ⟨Nat.le_add_right _ _, by show B.c + _ < _; omega⟩

theorem setBit_off (hA : G.toBm.At M) (ho : G.Ok) (k : Bool) {y a : Nat} (h1 : G.pb ≤ y) (h2 : y < G.pe) (ha : a < 2 ^ 64) (hn : ¬ G.In a) : setBit k M (UInt64.ofNat y) a = M a := by
  rw [setBit_byte hA ho.bm k h1 h2 ha, ite_eq_right fun e => hn (by rw [e]; exact in_byte k h1 h2)]

theorem At.of (hA : G.toBm.At M) {M' : Nat → UInt8} (h : ∀ a, Low a → M' a = M a) : G.toBm.At M' := by
  have r : ∀ a : Nat, 0x10000000 ≤ a → a + 8 ≤ 0x10001000 → read64 M' (UInt64.ofNat a) = read64 M (UInt64.ofNat a) := fun a h1 h2 =>
    rd_agree (by omega) fun b h3 h4 => h b ⟨by omega, by omega⟩
  exact ⟨(r 0x10000E00 (by decide) (by decide)).trans hA.pb, (r 0x10000E18 (by decide) (by decide)).trans hA.b,
    (congr (congrArg HAdd.hAdd (r 0x10000E18 (by decide) (by decide))) (r 0x10000F98 (by decide) (by decide))).trans hA.c⟩

theorem setBit_At (hA : G.toBm.At M) (ho : G.Ok) (k : Bool) {y : Nat} (h1 : G.pb ≤ y) (h2 : y < G.pe) : G.toBm.At (setBit k M (UInt64.ofNat y)) :=
  At.of hA fun a h => setBit_off hA ho k h1 h2 (by have := h.2; omega) fun q => ho.low _ q h

/-- The marks of the copy. -/
def marked (k : Bool) (M : Nat → UInt8) (p : UInt64) : Nat → UInt8 := if k then setBit true (setBit false M p) p else setBit false M p

theorem marked_off (hA : G.toBm.At M) (ho : G.Ok) (k : Bool) {y a : Nat} (h1 : G.pb ≤ y) (h2 : y < G.pe) (ha : a < 2 ^ 64) (hn : ¬ G.In a) : marked k M (UInt64.ofNat y) a = M a := by
  unfold marked; split
  · rw [setBit_off (setBit_At hA ho _ h1 h2) ho _ h1 h2 ha hn, setBit_off hA ho _ h1 h2 ha hn]
  · exact setBit_off hA ho _ h1 h2 ha hn

theorem marked_bit (hA : G.toBm.At M) (ho : G.Ok) (k k' : Bool) {y z : Nat} (h1 : G.pb ≤ y) (h2 : y < G.pe) (h3 : G.pb ≤ z) (h4 : z < G.pe) :
    bitAt (marked k M (UInt64.ofNat y)) (G.base k') G.pb z = (bitAt M (G.base k') G.pb z || ((!k' || k) && decide (gr G.pb y = gr G.pb z))) := by
  have a := fun k'' => setBit_bit hA ho.bm false k'' h1 h2 h3 h4
  have b := setBit_bit (setBit_At hA ho false h1 h2) ho.bm true k' h1 h2 h3 h4
  cases k
  · rw [show marked false M (UInt64.ofNat y) = setBit false M (UInt64.ofNat y) from rfl, a]
    cases k' <;> simp
  · rw [show marked true M (UInt64.ofNat y) = setBit true (setBit false M (UInt64.ofNat y)) (UInt64.ofNat y) from rfl, b, a]
    cases k' <;> simp

/-- Bits are in the bitmaps. -/
theorem bitAt_agree {M' : Nat → UInt8} (k : Bool) {z : Nat} (h1 : G.pb ≤ z) (h2 : z < G.pe) (h : ∀ a, G.In a → M' a = M a) : bitAt M' (G.base k) G.pb z = bitAt M (G.base k) G.pb z := by
  unfold bitAt; rw [h _ (in_byte k h1 h2)]

/-- Memory when the object at `x` has been copied to `p`. -/
def cpM (k : Bool) (M : Nat → UInt8) (x p n : Nat) : Nat → UInt8 :=
  write64 (movsqUp (marked k M (UInt64.ofNat p)) (UInt64.ofNat p) (UInt64.ofNat x) (n / 8)) (UInt64.ofNat x) (UInt64.ofNat (p + 15))

/-- What must be so of the object and of the place. -/
structure Plc (G : Geo) (x p n : Nat) : Prop where
  x16 : x % 16 = 0
  p16 : p % 16 = 0
  n16 : n % 16 = 0
  n0 : 0 < n
  src : (G.lo ≤ x ∧ x + n ≤ G.hi) ∨ (G.la ≤ x ∧ x + n ≤ G.lb)
  dst : G.ts ≤ p ∧ p + n ≤ G.te

theorem Plc.xH (h : Plc G x p n) : ∀ i, i < n → G.H (x + i) := fun i hi => h.src.elim (fun q => .inl ⟨by omega, by omega⟩) fun q => .inr (.inr ⟨by omega, by omega⟩)
theorem Plc.pH (h : Plc G x p n) : ∀ i, i < n → G.H (p + i) := fun i hi => .inr (.inl ⟨by have := h.dst; omega, by have := h.dst; omega⟩)
theorem Plc.apart (ho : G.Ok) (h : Plc G x p n) : p + n ≤ x ∨ x + n ≤ p := by
  have := h.dst; have := ho.ft; have := ho.tl; have := h.src; omega
theorem Plc.top (ho : G.Ok) (h : Plc G x p n) : x + n < 2 ^ 64 ∧ p + n < 2 ^ 64 := by
  have a := ho.cov _ (h.xH (n - 1) (by have := h.n0; omega)); have b := ho.cov _ (h.pH (n - 1) (by have := h.n0; omega))
  have := ho.bm.pe; have := h.n0; have := h.n16; have := h.x16; have := h.p16; omega

theorem cpM_ok (hA : G.toBm.At M) (ho : G.Ok) {x p n : Nat} (h : Plc G x p n) (k : Bool) : Cpd G M (cpM k M x p n) x p n k := by
  have ⟨t1, t2⟩ := h.top ho
  have ap := h.apart ho
  have n0 := h.n0; have n16 := h.n16
  have cp := ho.cov _ (h.pH 0 n0); rw [Nat.add_zero] at cp
  have k8 : 8 * (n / 8) = n := by omega
  have hh : ∀ a, G.In a → ¬ (x ≤ a ∧ a < x + n) ∧ ¬ (p ≤ a ∧ a < p + n) := fun a ha =>
    ⟨fun q => (ho.heap a (by have := h.xH (a - x) (by omega); rwa [show x + (a - x) = a by omega] at this)).2 ha,
     fun q => (ho.heap a (by have := h.pH (a - p) (by omega); rwa [show p + (a - p) = a by omega] at this)).2 ha⟩
  have out : ∀ a, a < 2 ^ 64 → ¬ (x ≤ a ∧ a < x + 8) → ¬ (p ≤ a ∧ a < p + n) → cpM k M x p n a = marked k M (UInt64.ofNat p) a := fun a h1 h2 h3 => by
    unfold cpM
    rw [wr_other (by omega) h1 (by omega), mv_other (by omega) h1 (by omega)]
  refine ⟨read64_write64 _ _ _, fun i hi => ?_, fun k' z h1 h2 => ?_, fun a h1 h2 h3 h4 => ?_⟩
  · unfold cpM
    rw [rd_wr (by omega) (by omega) (by omega), mv_rd (by omega) (by omega) (by omega) (by omega)]
    exact rd_agree (by omega) fun b h1 h2 => marked_off hA ho k cp.1 cp.2 (by omega) fun q => (hh b q).1 ⟨by omega, by omega⟩
  · rw [bitAt_agree (M := marked k M (UInt64.ofNat p)) k' h1 h2 fun a ha => out a ?_ ?_ (hh a ha).2, marked_bit hA ho k k' cp.1 cp.2 h1 h2]
    · have := ho.bm.b; have := ho.bm.c; rcases ha with ha | ha <;> omega
    · have := (hh a ha).1; omega
  · rw [out a h1 h2 h3, marked_off hA ho k cp.1 cp.2 h1 h4]

/-- A cons's two words, one by one. -/
theorem cpM_cons (hA : G.toBm.At M) (ho : G.Ok) {x p : Nat} (h : Plc G x p 16) :
    cpM true M x p 16 = write64 (write64 (write64 (marked true M (UInt64.ofNat p)) (UInt64.ofNat p) (read64 M (UInt64.ofNat x))) (UInt64.ofNat (p + 8)) (read64 M (UInt64.ofNat (x + 8))))
      (UInt64.ofNat x) (UInt64.ofNat (p + 15)) := by
  have ⟨t1, t2⟩ := h.top ho
  have ap := h.apart ho
  have cp := ho.cov _ (h.pH 0 (by decide)); rw [Nat.add_zero] at cp
  have hh : ∀ b, x ≤ b → b < x + 16 → marked true M (UInt64.ofNat p) b = M b := fun b h1 h2 =>
    marked_off hA ho true cp.1 cp.2 (by omega) (ho.heap b (by have := h.xH (b - x) (by omega); rwa [show x + (b - x) = b by omega] at this)).2
  unfold cpM
  congr 1
  show write64 (write64 _ _ (read64 _ _)) (UInt64.ofNat p + UInt64.ofNat 8) (read64 (write64 _ _ _) (UInt64.ofNat x + UInt64.ofNat 8)) = _
  rw [← UInt64.ofNat_add, ← UInt64.ofNat_add, rd_wr (by omega) (by omega) (by omega), rd_agree (M' := M) (a := x) (by omega) fun b h1 h2 => hh b h1 (by omega),
    rd_agree (M' := M) (a := x + 8) (by omega) fun b h1 h2 => hh b (by omega) (by omega)]
end
end Mvmproof.Gcp
