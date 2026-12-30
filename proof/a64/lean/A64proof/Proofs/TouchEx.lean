import A64proof.Proofs.TouchCore
import A64proof.Proofs.CollExMem

/-!
# The others have something

In the example with threads (`CollExMem.lean`) a thread collects its own space, and nobody is stopped.  Of the thread table the core touches only the end, where the lock arena's bounds are: what
is said there of the other threads is free (`table_free`).
-/
namespace A64proof.Gcr.Use
open Mvmproof A64proof A64proof.Gcr
attribute [local instance] anyLoc
variable [Md]

theorem free {a b : Nat} (h1 : b < 2 ^ 63) (hG : b ≤ 0x2000000400 ∨ 0x2073100000 ≤ a) (hs : b ≤ sp - 16 ∨ sp ≤ a) (hd : ∀ c ∈ dl, c + 8 ≤ a ∨ b ≤ c)
    (hk : ∀ p ∈ C.kwL, p.1.toNat + p.2 < 2 ^ 63 ∧ (p.1.toNat + p.2 ≤ a ∨ b ≤ p.1.toNat)) {y : Nat} (ha : a ≤ y) (hb : y < b) : ¬ C.Tc y := by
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

theorem table_free (h : Md.th = true) {y : Nat} (h1 : daN ≤ y) (h2 : y < daN + 0x13080) : ¬ C.Tc y :=
  free (a := daN) (b := daN + 0x13080) (by dk) (.inl (by dk)) (.inl (by dk)) (by revert h; dk) (by revert h; dk) h1 h2
end A64proof.Gcr.Use
