import A64proof.Proofs.GenMul
import A64proof.Proofs.Instance11

/-!
# Products that overflow, with nothing assumed

`DemoM`: function 0 multiplies V0 by V1 and returns.  `pow_run`: 2^31 times 2^31 is the bignum 2^62.  `max_run`: the square of 2^62 - 1, which takes two limbs and four
products of digits.  `min_run`: 2^62 - 1 times -(2^62 - 1).
-/
namespace A64proof
open Mvmproof
namespace DemoM
open Demo (fs cfg_lt win_lt)
open DemoG (env s0 B0 tblFn tblFn_ok off word win)
open Sym

def F0 : Fn := ⟨0, [.x (.mulc 16 0 1 0), .ret]⟩
def P : Prog where
  fn f := if f = 0 then some F0 else tblFn mulT f
  ptr _ := none
  gen k := match k with | .mul => some 2974 | _ => none

theorem has : Has P mulT := fun f pc n i h => by
  obtain ⟨Fn, h1, h2, h3⟩ := tblFn_ok (by decide +kernel) h
  have : f ≠ 0 := by
    rintro rfl; obtain ⟨l, h4, _⟩ := at_mem h
    exact absurd (show 0 ∈ mulT.map (·.1) from List.mem_map_of_mem (f := (·.1)) h4) (by decide +kernel)
  exact ⟨Fn, by show (if f = 0 then _ else _) = _; rw [if_neg this]; exact h1, h2, rfl, h3⟩

theorem small {i : Nat} (h : i < 600) : i.toUInt64.toNat = i := by show (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; omega
theorem at_cnt {j : Nat} (h : j < 600) : (fs + nargsA + j.toUInt64).toNat = 0x90000150 + j := by
  rw [toNat_add, small h, show (fs + nargsA).toNat = 0x90000150 by decide +kernel]; omega
theorem at_mv {j : Nat} (h : j < 600) : (fs + mvA + j.toUInt64).toNat = 0x90000090 + j := by
  rw [toNat_add, small h, show (fs + mvA).toNat = 0x90000090 by decide +kernel]; omega
theorem at_va {j : Nat} (h : j < 600) : ((0x50000000 : UInt64) + j.toUInt64).toNat = 0x50000000 + j := by
  rw [toNat_add, small h, show (0x50000000 : UInt64).toNat = 0x50000000 from rfl]; omega
theorem at_stop {j : Nat} (h : j < 600) : (stopFlag + j.toUInt64).toNat = stopFlag.toNat + j := by
  rw [toNat_add, small h]; have : stopFlag.toNat < 2 ^ 63 := by decide +kernel
  omega
theorem ne {a b : UInt64} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (congrArg _ e)

theorem own_mv {j : Nat} (h : j < 32) : env.O (fs + mvA + j.toUInt64) := by
  have e := at_mv (j := j) (by omega)
  refine ⟨.inr (by show 0x40100000 ≤ _; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · have := cfg_lt h'; omega
  · rw [hw_iff, hs_iff, toNat_sub, e, show fs.toNat = 0x80000000 from rfl] at h'; omega
theorem own_stop {j : Nat} (h : j < 4) : env.O (stopFlag + j.toUInt64) := by
  have e := at_stop (j := j) (by omega)
  rw [show stopFlag.toNat = 0x10000FC8 by decide +kernel] at e
  refine ⟨.inl (by show _ < 0x40000000; omega), fun h' => ?_⟩
  rcases h' with h' | h'
  · rcases h' with h | h | h
    · rw [toNat_sub, e, show hdr.toNat = 0x10000CE0 from rfl] at h; omega
    · rw [toNat_sub, e, show thr.toNat = 0x10000DB8 from rfl] at h; omega
    · unfold NotCfg at h
      simp only [Classical.not_forall] at h
      obtain ⟨cfg, hc, h⟩ := h
      rw [toNat_sub, e] at h
      rcases hc with rfl | rfl | rfl
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE00).toNat = 0x10000E00 from rfl] at h; omega
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE18).toNat = 0x10000E18 from rfl] at h; omega
      · rw [show ((0x10000000 : UInt64) + UInt64.ofNat 0xE40).toNat = 0x10000E40 from rfl] at h; omega
  · have := win_lt h'; omega

theorem room (a b : UInt64) {n : Nat} (hn : n ≤ 576) : Room env (B0 a b).s n 32 where
  heap := fun i hi h => by show ((0x50000000 : UInt64) + i.toUInt64).toNat % 16 = 0; rw [at_va (by omega)]; omega
  al := by show (0x50000000 : UInt64).toNat % 16 = 0; decide
  own := word (.inr (by show 0x40100000 ≤ 0x50000000 ∧ 0x50000000 + n ≤ 0x80000000; omega))
  room := by show 0x50000000 + n < 0x50100000; omega
  low := by show (0x50100000 : UInt64).toNat < 2 ^ 63; decide
  notT := fun i hi => ne (by show ((0x50000000 : UInt64) + i.toUInt64).toNat ≠ 0xDEAD1000; rw [at_va (by omega)]; omega)
  nil := by show (0x60000001 : UInt64) &&& 0xF ≠ 9; decide
  cnt := win (.inl (by decide +kernel))
  mv := fun i hi => own_mv hi
  sepC := fun i j hi hj => ne (by show ((0x50000000 : UInt64) + i.toUInt64).toNat ≠ (fs + nargsA + j.toUInt64).toNat; rw [at_va (by omega), at_cnt (by omega)]; omega)
  sepM := fun i j hi hj => ne (by show ((0x50000000 : UInt64) + i.toUInt64).toNat ≠ (fs + mvA + j.toUInt64).toNat; rw [at_va (by omega), at_mv (by omega)]; omega)
  long := fun _ => ⟨by show n ≤ ((0x60000001 : UInt64) - 0x50000000).toNat; exact Nat.le_trans hn (by decide), by show readZ (fun _ => 0) stopFlag 4 = 0; decide +kernel,
    fun i hi => ⟨own_stop hi,
      fun j hj => ne (by show _ ≠ ((0x50000000 : UInt64) + j.toUInt64).toNat; rw [at_va (by omega), at_stop (by omega), show stopFlag.toNat = 0x10000FC8 by decide +kernel]; omega),
      fun j hj => ne (by show _ ≠ (fs + nargsA + j.toUInt64).toNat; rw [at_cnt (by omega), at_stop (by omega), show stopFlag.toNat = 0x10000FC8 by decide +kernel]; omega),
      fun j hj => ne (by show _ ≠ (fs + mvA + j.toUInt64).toNat; rw [at_mv (by omega), at_stop (by omega), show stopFlag.toNat = 0x10000FC8 by decide +kernel]; omega)⟩⟩

theorem mul_run {a b : UInt64} {w : Int} (ha : isFix a) (hb : isFix b) (na : a.toNat ≠ 2 ^ 63) (nb : b.toNat ≠ 2 ^ 63) (hv : mulOv (sarW a 1) b = true) (e : untag a * untag b = w) :
    ∃ t Kt, Runs env P 0 0 4096 (B0 a b) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) w := by
  obtain ⟨B', K', h, k, _, _, _, _, big, _, _, _, _, hs, _, h1, h2, hw, _⟩ :=
    mul_slow (V := env) (P := P) (B := B0 a b) (K := fun _ => false) (f := 0) (pc := 0) (z := 4096) (Fn := F0) (d := 16) (a := 0) (b := 1) (off := 0) has rfl rfl rfl (by decide) rfl (by decide)
      rfl rfl rfl rfl rfl (room _ _ (by unfold mulN; split <;> decide)) (by show 112 + 80 + 16 * 2 + mulZ ≤ 4096; decide) ha hb na nb hv
  refine ⟨B'.s, K', h _ ?_, k, e ▸ big⟩
  have : (End.ret B'.s K' []) = .ret B'.s K' B'.w := by rw [hw]; rfl
  rw [this]
  exact .ret (F := F0) rfl (by rw [hs]; show 112 + (80 + 8 * 0) + 16 * 0 + 16 ≤ 4096; decide) rfl (by rw [h1, h2]; rfl)

/-- **2^31 times 2^31 is 2^62.** -/
theorem pow_run : ∃ t Kt, Runs env P 0 0 4096 (B0 0x100000000 0x100000000) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) (2 ^ 62) :=
  mul_run (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
/-- **The square of the greatest fixnum.** -/
theorem max_run : ∃ t Kt, Runs env P 0 0 4096 (B0 0x7FFFFFFFFFFFFFFE 0x7FFFFFFFFFFFFFFE) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) ((2 ^ 62 - 1) * (2 ^ 62 - 1)) :=
  mul_run (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
/-- **And times its negative.** -/
theorem min_run : ∃ t Kt, Runs env P 0 0 4096 (B0 0x7FFFFFFFFFFFFFFE 0x8000000000000002) (fun _ => false) (.ret t Kt []) ∧ Kt 16 = false ∧ IsBig t.mem (t.reg 16) (-((2 ^ 62 - 1) * (2 ^ 62 - 1))) :=
  mul_run (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end DemoM
end A64proof
