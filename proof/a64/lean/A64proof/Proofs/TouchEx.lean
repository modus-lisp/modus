import A64proof.Proofs.TouchColl
import A64proof.Proofs.CollExMem
import A64proof.Proofs.CollExCode

/-!
# The others have something

In the example with threads (`CollExMem.lean`) a thread collects its own space, and nobody is stopped.  Of the thread table the core touches only the end, where the lock arena's bounds are, and a
whole collection one word more, that says the table is in use: what is said there of the other threads is free (`table_free`, `table_free_w`).  `amid`: so while this thread collects the others may write into the
table as they like, and it collects all the same.
-/
namespace A64proof.Gcr.Use
open Mvmproof A64proof A64proof.Gcr
attribute [local instance] anyLoc
variable [Md]

theorem free {a b : Nat} (h1 : b < 2 ^ 63) (hG : b ≤ 0x2000000400 ∨ 0x2073100000 ≤ a) (hs : b ≤ sp - 16 ∨ sp ≤ a) (hd : ∀ c ∈ dl, c + 8 ≤ a ∨ b ≤ c)
    {l : List (UInt64 × Nat)} (hk : ∀ p ∈ l, p.1.toNat + p.2 < 2 ^ 63 ∧ (p.1.toNat + p.2 ≤ a ∨ b ≤ p.1.toNat)) {y : Nat} (ha : a ≤ y) (hb : y < b) : ¬ C.Tl l y := by
  have o := out (a := y) (by omega)
  rintro (q | q | q | ⟨c, q, q1, q2⟩ | ⟨p, hp, i, hi, e⟩)
  · exact o.1 q
  · obtain ⟨k, z, h, rfl⟩ := q
    have cz := ok.cov z h
    exact o.2 (in_byte (B := G.toBm) k cz.1 cz.2)
  · have q : sp - 16 ≤ y ∧ y < sp := q
    omega
  · have := hd c (dL q); omega
  · have r := hk p hp
    rw [← UInt64.ofNat_toNat (x := p.1), an (by omega)] at e; omega

/-- The core. -/
theorem table_free (h : Md.th = true) {y : Nat} (h1 : daN ≤ y) (h2 : y < daN + 0x13080) : ¬ C.Tc y :=
  free (a := daN) (b := daN + 0x13080) (by dk) (.inl (by dk)) (.inl (by dk)) (by revert h; dk) (by revert h; dk) h1 h2
/-- The whole collection. -/
theorem table_free_w (h : Md.th = true) {y : Nat} (h1 : daN ≤ y) (h2 : y < daN + 0x13050) : ¬ C.Tw y :=
  free (a := daN) (b := daN + 0x13050) (by dk) (.inl (by dk)) (.inl (by dk)) (by revert h; dk) (by revert h; dk) h1 h2

/-- **It collects, whatever the others write into the table meanwhile**, and that is there in the end. -/
theorem amid (h : Md.th = true) : ∃ (k : Nat) (m' : A64proof.A), (∃ ρ q p, Swept C m m' ρ q p) ∧ ∀ w : List (Option (Nat → UInt8)), w.countP (·.isNone) = k →
    ∃ L, runOK (fun y => daN ≤ y ∧ y < daN + 0x13050) κ C.code C.base w (m, []) = some (m'.lay (fun y => daN ≤ y ∧ y < daN + 0x13050) (lastO m.mem w), L) := by
  obtain ⟨k, m', l', a, b⟩ := call_among (κ := κ) (l := []) ent all at_ fin_ pg codE cod codF (by dk) (by dk) rfl (D := fun y => daN ≤ y ∧ y < daN + 0x13050) fun y q => table_free_w h q.1 q.2
  exact ⟨k, m', a.2, fun w hw => (b w hw).imp fun _ => And.right⟩
end A64proof.Gcr.Use
