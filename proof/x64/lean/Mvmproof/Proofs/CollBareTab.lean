import Mvmproof.CollBare
import Mvmproof.Proofs.CxRun

/-!
# The table of the kernel's collector is its code

`colB_ok`: each instruction of `colB` is what its bytes decode to.
-/
namespace Mvmproof

theorem Rt.Ok.app : ∀ {a b : Rt} {o : Nat}, a.Ok o → b.Ok (o + a.bytes.length) → Rt.Ok (a ++ b) o
  | [], _, _, _, h => h
  | (x, i) :: a, b, o, h1, h2 => ⟨h1.1, h1.2.app (by
      have e : Rt.bytes ((x, i) :: a) = x ++ Rt.bytes a := rfl
      rw [e, List.length_append, ← Nat.add_assoc] at h2; exact h2)⟩

namespace Gcp

/-! The table, in pieces. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def bP0 : Rt := rt_val% (colB.drop 0).take 65
def bP1 : Rt := rt_val% (colB.drop 65).take 64
def bP2 : Rt := rt_val% (colB.drop 129).take 1
def bP3 : Rt := rt_val% (colB.drop 130).take 70
def bP4 : Rt := rt_val% (colB.drop 200).take 100
def bP5 : Rt := rt_val% (colB.drop 300).take 100
def bP6 : Rt := rt_val% (colB.drop 400).take 100
def bP7 : Rt := rt_val% (colB.drop 500).take 100
def bP8 : Rt := rt_val% (colB.drop 600).take 100
def bP9 : Rt := rt_val% (colB.drop 700).take 100
def bP10 : Rt := rt_val% (colB.drop 800).take 100
def bP11 : Rt := rt_val% (colB.drop 900).take 100
def bP12 : Rt := rt_val% (colB.drop 1000).take 100
def bP13 : Rt := rt_val% (colB.drop 1100).take 39
theorem bK0 : bP0.Ok 0 := by unfold bP0; rt_ok
theorem bK1 : bP1.Ok 288 := by unfold bP1; rt_ok
theorem raw_ok (b : List UInt8) (o : Nat) : Rt.Ok [(b, .raw)] o := ⟨fun h => absurd rfl h, trivial⟩
theorem bK2 : bP2.Ok 659 := raw_ok _ _
theorem bK3 : bP3.Ok 2185 := by unfold bP3; rt_ok
theorem bK4 : bP4.Ok 2544 := by unfold bP4; rt_ok
theorem bK5 : bP5.Ok 3028 := by unfold bP5; rt_ok
theorem bK6 : bP6.Ok 3499 := by unfold bP6; rt_ok
theorem bK7 : bP7.Ok 3994 := by unfold bP7; rt_ok
theorem bK8 : bP8.Ok 4491 := by unfold bP8; rt_ok
theorem bK9 : bP9.Ok 4940 := by unfold bP9; rt_ok
theorem bK10 : bP10.Ok 5412 := by unfold bP10; rt_ok
theorem bK11 : bP11.Ok 5830 := by unfold bP11; rt_ok
theorem bK12 : bP12.Ok 6219 := by unfold bP12; rt_ok
theorem bK13 : bP13.Ok 6611 := by unfold bP13; rt_ok
theorem colB_cut : colB = bP0 ++ (bP1 ++ (bP2 ++ (bP3 ++ (bP4 ++ (bP5 ++ (bP6 ++ (bP7 ++ (bP8 ++ (bP9 ++ (bP10 ++ (bP11 ++ (bP12 ++ bP13)))))))))))) := by kernel_rfl
theorem colB_ok : colB.Ok 0 := by
  rw [colB_cut]
  exact bK0.app (bK1.app (bK2.app (bK3.app (bK4.app (bK5.app (bK6.app (bK7.app (bK8.app (bK9.app (bK10.app (bK11.app (bK12.app bK13))))))))))))
end Gcp
end Mvmproof
