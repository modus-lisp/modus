import A64proof.Proofs.Instance15Base
import A64proof.Proofs.ReadyOn

/-!
# A program that collects: its heap is ready at the start, and so at the check
-/
namespace A64proof
namespace DemoMv
open Mvmproof Gcr
open Demo (fs nil back cfg_lt win_lt)
open DemoB (G geo inG hG bt)

/-! ## The heap is ready at the start -/

variable [Use.Md]

/-- The system's addresses are in these. -/
def TR : List (Nat × Nat) := [(0x10000CE0, 0x10000CF8), (0x10000DB8, 0x10000DBC), (0x10000E00, 0x10000E08), (0x10000E18, 0x10000E20), (0x10000E40, 0x10000E48),
  (0x90000180, 0x90000198), (0x90010000, 0x90010FF8), (0x9000FFF0, 0x9000FFF8), (0x90000C10, 0x90000C28)]
theorem tr {x : UInt64} (h : env.T x) : ∃ r ∈ TR, r.1 ≤ x.toNat ∧ x.toNat < r.2 := by
  have := x.toNat_lt
  have k : ∀ {a : UInt64} {n : Nat}, (x - a).toNat < n → a.toNat + n < 2 ^ 64 → a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := fun {a n} h l => by rw [toNat_sub] at h; omega
  rcases h with (h | h | h) | (h | h) | (h | h)
  · exact ⟨(0x10000CE0, 0x10000CF8), by decide, k h (by decide)⟩
  · exact ⟨(0x10000DB8, 0x10000DBC), by decide, k h (by decide)⟩
  · unfold NotCfg at h
    simp only [Classical.not_forall] at h
    obtain ⟨cfg, hc, h⟩ := h
    have h := Nat.lt_of_not_le h
    rcases hc with rfl | rfl | rfl
    · exact ⟨(0x10000E00, 0x10000E08), by decide, k h (by decide)⟩
    · exact ⟨(0x10000E18, 0x10000E20), by decide, k h (by decide)⟩
    · exact ⟨(0x10000E40, 0x10000E48), by decide, k h (by decide)⟩
  · exact ⟨(0x90000180, 0x90000198), by decide, k h (by decide)⟩
  · exact ⟨(0x90010000, 0x90010FF8), by decide, k h (by decide)⟩
  · exact ⟨(0x9000FFF0, 0x9000FFF8), by decide, k h (by decide)⟩
  · exact ⟨(0x90000C10, 0x90000C28), by decide, k h (by decide)⟩

/-- Low memory below the stack, or the window. -/
def Far (a : Nat) : Prop := a + 8 ≤ 0x30000000 ∨ (0x90000000 ≤ a ∧ a < 0xA0000000)
theorem far {a y : Nat} (h : Far a) (h1 : a ≤ y) (h2 : y < a + 8) : ¬ G.H y ∧ ¬ G.In y ∧ ¬ Env.Sb env y := by
  unfold Far at h
  refine ⟨fun q => by have := hG q; omega, fun q => by have := inG q; omega, fun q => ?_⟩
  have q : 0x40000000 ≤ y + 352 ∧ y < 0x40100000 := q; omega
theorem free {a y : Nat} (h : Far a) (d : ∀ r ∈ TR, a + 8 ≤ r.1 ∨ r.2 ≤ a) (h1 : a ≤ y) (h2 : y < a + 8) : env.O (UInt64.ofNat y) := by
  have e : (UInt64.ofNat y).toNat = y := by rw [UInt64.toNat_ofNat']; unfold Far at h; omega
  refine ⟨?_, fun t => ?_⟩
  · rw [e]; show y < 0x40000000 ∨ 0x40100000 ≤ y; unfold Far at h; omega
  · obtain ⟨r, hr, t⟩ := tr t
    rw [e] at t; have := d r hr; omega

theorem hbA (M : Nat → UInt8) : hbW M fs = fs := by unfold hbW; exact ite_eq_right (by decide)
theorem hb : hbW g fs = fs := hbA _
instance : DecidableEq Use := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => decidable_of_iff (a = a' ∧ b = b' ∧ c = c' ∧ d = d') (by simp)
/-- Which block it is, by memory. -/
theorem uA_eq : useW g fs = uA := by dk
theorem hk : kws g fs = kwL uA fs fs := by show kwL (useW g fs) fs (hbW g fs) = _; rw [uA_eq, hb]
/-- A list looked through: `decide` by itself would look at every word there is. -/
theorem alls {l : List UInt64} {p : UInt64 → Prop} [DecidablePred p] (h : (l.all fun a => decide (p a)) = true) : ∀ a ∈ l, p a := fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)
theorem kwF : ∀ a ∈ kwL uA fs fs, a.toNat + 8 ≤ 2 ^ 64 ∧ Far a.toNat := by unfold Far; exact alls (by dk)
theorem kwT : ∀ a ∈ kwL uA fs fs, a ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40] → ∀ r ∈ TR, a.toNat + 8 ≤ r.1 ∨ r.2 ≤ a.toNat := alls (by dk)
theorem fxK : ∀ a ∈ kwL uA fs fs, ∀ c ∈ fixR, c + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ c := alls (by dk)
theorem fxF : ∀ c ∈ fixR, c % 8 = 0 ∧ c + 8 < 2 ^ 64 ∧ Far c ∧ ∀ r ∈ TR, c + 8 ≤ r.1 ∨ r.2 ≤ c := by unfold Far; dk
theorem trF : ∀ r ∈ TR, r.2 ≤ 0x30000000 ∨ (0x90000000 ≤ r.1 ∧ r.2 ≤ 0xA0000000) := by decide
theorem rw1 {c : Nat} (h : Rw g fs c) : c ∈ fixR := by
  rcases h with h | ⟨i, hi, _⟩ | ⟨i, hi, _⟩
  · exact h
  · rw [show (rootsAt g fs).xn = 0 by dk] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rw [show (rootsAt g fs).hn = 0 by dk] at hi; exact absurd hi (Nat.not_lt_zero _)

theorem ready0 : Ready env G g 0x50000000 fs where
  ok := geo
  kept := kept0
  mine := mine
  pb := by dk
  b := by dk
  c := by dk
  lo := by dk
  ts := by dk
  hi := by dk
  te := by dk
  whB := by dk
  nf := by dk
  lv _ := trivial
  cnt := by dk
  sn := by dk
  ft := by dk
  od := by dk
  old := by dk
  fc := by dk
  c88 := by dk
  la := rfl
  sz := by decide
  pos := by decide
  te64 := by decide
  cv := by decide
  b7 := by decide
  al := by decide
  tsp := by decide
  sb := by dk
  s0 := by dk
  s1 := by dk
  s2 := by dk
  s3 := by dk
  stk y h1 h2 := by
    have h1 : 0x40000000 ≤ y + 352 := h1
    have h2 : y ≤ 0x40100000 := h2
    exact ⟨fun q => by have := hG q; omega, fun q => by have := inG q; omega, by unfold Gcr.Low; omega⟩
  own a ha hc y hy := by rw [hk] at ha; exact free (kwF a ha).2 (kwT a ha hc) hy.1 hy.2
  kap a ha := by rw [hk] at ha; exact ⟨(kwF a ha).1, fun y hy => far (kwF a ha).2 hy.1 hy.2⟩
  ap := by rw [hk]; unfold Ap; dk
  rt c hc := by
    obtain ⟨h1, h2, h3, h5⟩ := fxF c (rw1 hc)
    refine ⟨h1, h2, fun y y1 y2 => ?_⟩
    obtain ⟨f1, f2, f3⟩ := far h3 y1 y2
    refine ⟨f1, f2, f3, fun a ha b => ?_, fun x e q => ?_⟩
    · rw [hk] at ha; have := fxK a ha c (rw1 hc); unfold Bw at b; omega
    · obtain ⟨r, hr, t⟩ := tr (x := x) (q.elim .inl fun q => .inr (.inl q))
      have := h5 r hr; omega
  d88 y hy := by
    have h := fxF 0x10000D88 (by decide)
    exact free h.2.2.1 h.2.2.2 hy.1 hy.2
  fix x hx := by
    obtain ⟨r, hr, t⟩ := tr (x := x) (hx.elim .inl fun q => .inr (.inl q))
    have f := trF r hr
    refine ⟨fun q => by have := hG q; omega, fun q => by have := inG q; omega, fun q => ?_, fun a ha b => ?_⟩
    · have q : 0x40000000 ≤ x.toNat + 352 ∧ x.toNat < 0x40100000 := q; omega
    · rw [hk] at ha
      have n : ∀ a ∈ (kwL uA fs fs).take 11, a ∉ [(0x10000E00 : UInt64), 0x10000E18, 0x10000E40] := alls (by dk)
      have := kwT a (List.mem_of_mem_take ha) (n a ha) r hr
      unfold Bw at b; omega

/-- The heap is ready before the program has made anything; the limit is lower than a collection would put it. -/
theorem alive0 {H : Geo → UInt64 → Prop} (h : H G fs) : Alive env H g 0x50000000 0x50000010 fs := ⟨G, h, ready0, by decide, by decide⟩
/-- **At the check**: the cons keeps it so. -/
theorem alive1 {H : Geo → UInt64 → Prop} (h : H G fs) (hG : ∀ G' tp, H G' tp → G' = G ∨ G' = G.sw) : Alive env H s1.mem (s1.reg 17) 0x50000010 fs := by
  refine Alive.opM (o := o1) (s := B0.s) (alive0 h) rfl k1 st1 (fun G' h => ?_) fun G' h => ?_
  · rcases hG _ _ h with rfl | rfl <;> dk
  · show ¬ Fwd G' (84 : UInt64).toNat
    rcases hG _ _ h with rfl | rfl <;> (unfold Fwd; decide)

end DemoMv
end A64proof
