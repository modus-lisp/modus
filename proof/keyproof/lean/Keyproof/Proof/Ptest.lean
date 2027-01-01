import Keyproof.Proof.CountBase

/-! # The zero tests: each PTEST is one of `zeroTests`, by its bytes -/

namespace Keyproof.Proof
open Keyproof

set_option autoImplicit false
set_option maxRecDepth 20000

theorem ptest_pub {c : C} (hc : CodeOK c) (off : Nat) (hr : c.rip = UInt64.ofNat (0x21000 + off)) (hoff : off + 16 ≤ 1472)
    (r : Nat) (next : UInt64) (hl : zeroTests.lookup c.rip = some r)
    (hb : (List.range 5).map (fun i => (bytesAt off).getD i 0) = ptestBytes r) : PubIns c next (.xop .ptest r r 0) := by
  refine ⟨rfl, hl, ?_⟩
  rw [← hb]
  apply List.map_congr_left
  intro i hi
  exact fetch_code hc off hr hoff i (by simp at hi; omega)

/-- `xstep` for a zero test. -/
syntax "pstep " ident num : tactic
set_option hygiene false in
macro_rules
  | `(tactic| pstep $a $off) => `(tactic| (
      refine reach_step ($a hc (by first | rfl | assumption | simp [C.setX, C.set, C.flags]) hok)
        (by first | rfl | (rw [hr]; rfl) | simp [C.setX, C.set, C.flags])
        (by first | simp [Inside, blockLo, blockHi, hr] | simp [Inside, blockLo, blockHi, C.setX, C.set, C.flags])
        (ptest_pub hc $off (by first | rfl | (rw [hr]; rfl) | simp [C.setX, C.set, C.flags]) (by omega) _ _
          (by first | (simp only [C.setX, C.set, C.flags]; decide) | (rw [hr]; decide) | decide) (by decide)) ?_ (by simp [exec])
      intro c1 e hx
      have hc1 := code_of_exec hx hc
      have hok1 := ram_of_exec hx hok
      simp only [exec, C.setX, C.set, C.flags, Option.some.injEq, Prod.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false,
        UInt8.toNat_ofNat, Nat.reduceMod, bv_and_self, bv_and_not_self] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨by simp [zr], ?_⟩
      clear hc hok
      have hc := hc1
      have hok := hok1
      clear hc1 hok1))

end Keyproof.Proof
