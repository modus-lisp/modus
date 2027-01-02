import Mvmproof.Proofs.SiteCoEx

/-!
# After the coroutine's collection, in the example

`kept_co`: the closure that the coroutine had in a register and on its stack, and main, that waits, on its own, is one closure still, wherever it is now, with the code and the environment it had.
-/
namespace Mvmproof.Co.SiteEx
open Mvmproof
open Mvmproof.Gcp hiding Rng
attribute [local instance] Gcp.Ex.gca Gcp.Ex.hosted

/-! ## What the coroutine and main have after it -/

theorem par_t : S.Y.par false Mt = some 0x6000FEE8 :=
  (sok.par false Mt).trans (by decide +kernel)
theorem moved_co {a : Ans} (h : S.Y.Coll true mt a) : ∃ h1, Moved S.Y S.Hb S.Mk S.Ch rt Mt a h1 :=
  have ⟨h1, M, _⟩ := sok.col (h.col rt Mt (S.sb true) evok_t)
  ⟨h1, M⟩
/-- **After its collection** the coroutine goes on behind its call with a closure in RBX, the same as on its stack and as on that of main, which has not run meanwhile: with the code and the environment that the closure had. -/
theorem kept_co : Reaches Ex3.code Ex3.E0 (fun m' => m'.rip = 0x1F00000 ∧ ∃ p, m'.reg 3 = p ∧ Mvmproof.read64 m'.mem 0x6300FF08 = p ∧ Mvmproof.read64 m'.mem 0x6000FF00 = p ∧ p &&& 15 = 9 ∧
    Mvmproof.read64 m'.mem (p + 7) = Co.Ex.codeW ∧ Mvmproof.read64 m'.mem (p + 15) = Co.Ex.envW) (Gcp.called mt) := by
  refine swept_co.mono fun m' ⟨a, h, e⟩ => ?_
  obtain ⟨h1, M⟩ := moved_co h
  have mem : m'.mem = mvMem a.mv 0x6300FF00 0x63010008 Mt (a.oput Mt) := by
    have := congrArg X.mem e
    rw [this]; show mvMem _ _ a.top _ _ = _; rw [h.top]; rfl
  have lv : Live (S.Mk Mt) rt Mt 0x41000009 := .stk (.inl rfl)
  have po : PtrO (S.Mk Mt) 0x41000009 := ⟨by decide, ⟨(0x20000000, 0x40000000), by simp [Co.Ex.ob], by decide, by decide⟩, fun _ => ((Hpx.obs hpx_t.mem).mo 0x41000000 false).mp (by decide +kernel)⟩
  have hd : readZ Mt (0x41000009 - 9) 8 = 2 * 256 + 82 := by decide +kernel
  have el : ∀ i, i < 2 → ∀ v : UInt64, readZ Mt (0x41000009 + 7 + UInt64.ofNat (8 * i)) 8 = v → v &&& 7 ≠ 1 → Mvmproof.read64 m'.mem (a.mv 0x41000009 + 7 + UInt64.ofNat (8 * i)) = v := fun i hi v hv ne => by
    obtain ⟨hh, r⟩ := M.slot _ _ (.el (i := i) lv po (by rw [hd]; exact .inr (.inr (by decide))) (by rw [hd]; exact hi))
    rw [hv, M.low ne, readZ_8] at r
    rw [← r, mem]
    refine read64_agree fun k hk => mvMem_out ?_
    have o := (sok.hb (hh k hk).1).1
    refine Classical.byContradiction fun q => o (.inr ⟨true, .inl ?_⟩)
    show 0x63000000 ≤ _ ∧ _ < 0x63010008
    omega
  refine ⟨congrArg X.rip e, a.mv 0x41000009, congrArg (fun m : X => m.reg 3) e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, mvMem_read (by decide) (by decide) (by decide) (by decide)]
    exact congrArg a.mv (by decide +kernel)
  · have r : Mvmproof.read64 m'.mem 0x6000FF00 = Mvmproof.read64 (mvMem a.mv 0x6000FEE8 0x60020000 Mt Mt) 0x6000FF00 := by
      refine rd_agree (a := 0x6000FF00) (by decide) fun x h2 h3 => ?_
      rw [mem, mvMem_out (by omega)]
      exact h.par false nofun _ par_t x (by omega) (by show x < 0x60020000; omega)
    rw [r, mvMem_read (by decide) (by decide) (by decide) (by decide)]
    exact congrArg a.mv (by decide +kernel)
  · exact (M.tag lv).trans (by decide)
  · have := el 0 (by decide) Co.Ex.codeW (by decide +kernel) (by decide)
    rwa [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero] at this
  · have := el 1 (by decide) Co.Ex.envW (by decide +kernel) (by decide)
    rwa [UInt64.add_assoc, show (7 : UInt64) + UInt64.ofNat (8 * 1) = 15 from rfl] at this
end Mvmproof.Co.SiteEx
