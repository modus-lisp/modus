import Mvmproof.Proofs.SiteCallEx

/-!
# What `co_real'` asks of the code, in the example

`ret_`: so of the collector's code of `CollSweptEx.lean`, which is in place by `JoinEx.inCode`.  `swept`: called in the memory of `CoEx.lean` it comes back, with an answer as the coroutines ask; all that this needs of the call is from `Site`.
-/
namespace Mvmproof.Co.SiteEx
open Mvmproof
open Mvmproof.Gcp hiding Rng
attribute [local instance] Gcp.Ex.gca Gcp.Ex.hosted

theorem len_ : Ex3.code.length ≤ 0x100000 := by decide +kernel
theorem ret_ : Ex3.E0 + Ex3.code.length + 5 ≤ 2 ^ 64 ∧ ∀ a, Ex3.E0 ≤ a → a < Ex3.E0 + Ex3.code.length + 5 → Npt S.Hb (UInt64.ofNat a) := by
  have l := len_
  have e : Ex3.E0 = 0x1FE3D50 := rfl
  refine ⟨by omega, fun a h1 h2 => ?_⟩
  have t : ∀ w : UInt64, w.toNat < 0x20000000 → 9 ≤ w.toNat → Npt S.Hb w := fun w h h9 => by
    have k : ∀ {n : UInt64}, n.toNat ≤ 9 → ¬ S.Hb (w - n) := fun {n} hn q => by
      have q : Co.Ex.Rng Co.Ex.ob (w - n).toNat := q
      refine q.apart (l' := [(0, 0x20000000)]) (by decide) ⟨_, List.mem_singleton_self _, Nat.zero_le _, ?_⟩
      rw [UInt64.toNat_sub]; dsimp only; omega
    exact ⟨fun _ => k (by decide), fun _ => k (by decide)⟩
  have q : (UInt64.ofNat a).toNat = a := on (by omega)
  exact t _ (by omega) (by omega)

/-- **Called there, the collector's code comes back, and the coroutines keep all they count on.** -/
theorem swept : Reaches Ex3.code Ex3.E0 (fun m' => ∃ a, S.Y.Coll false JoinEx.mc a ∧ m' = JoinEx.mc.swept a m') (Gcp.called JoinEx.mc) := by
  obtain ⟨d, w⟩ := of_
  have h := w.c; rw [mc_] at h
  obtain rfl := h.uniq (cwd false) (by decide) (by decide)
  have c := JoinEx.inCode.same (C' := K.coll S Ex3.code Ex3.E0 Ex3.A (de false) JoinEx.mc) rfl rfl rfl
  exact ((w.held (by decide) ⟨fun q => absurd q (by decide), fun q => absurd q (by decide)⟩).swept c.parts c.swap c.ent c.at_ c.tab sok Co.Ex.Y_ok rfl (cols w tie) JoinEx.chk JoinEx.evok).sure (fits_ (mc_ ▸ hpx false))
end Mvmproof.Co.SiteEx
