import A64proof.Proofs.GenBig
import A64proof.Proofs.MulDiv
import A64proof.SymMul

/-!
# The words of a product, as numbers

`Is w n`: the word `w` is the fixnum `n`, not negative.  `mulS_val`, `mulL_val`: with the names' meanings, the two limbs that `GENERIC-MULTIPLY` puts together
from digits of 31 bits are the product.
-/
namespace A64proof
open Mvmproof
namespace Sym

def Is (w : UInt64) (n : Nat) : Prop := w.toNat = 2 * n ∧ n < 2 ^ 62

theorem Is.fix {w : UInt64} {n : Nat} (h : Is w n) : isFix w := by unfold isFix; have := h.1; omega
theorem is_eq {w : UInt64} {n m : Nat} (h : Is w n) (e : n = m) : Is w m := e ▸ h
theorem Is.inj {w : UInt64} {n m : Nat} (h : Is w n) (h' : Is w m) : n = m := by have := h.1; have := h'.1; omega

theorem sar_toNat {w : UInt64} (h : w.toNat < 2 ^ 63) {n : Nat} (hn : n < 64) : (sarW w n).toNat = w.toNat / 2 ^ n := by
  have hm : w.toBitVec.msb = false := by
    rw [BitVec.msb_eq_decide]; exact decide_eq_false (by show ¬ _ ≤ w.toNat; omega)
  have e : (sarW w n).toBitVec = w.toBitVec >>> n := by
    unfold sarW
    show BitVec.sshiftRight' w.toBitVec _ = _
    rw [BitVec.sshiftRight', BitVec.sshiftRight_eq_of_msb_false hm]
    congr 1
    show (((min n 63).toUInt64.toBitVec.smod _).toNat) = n
    rw [show min n 63 = n by omega]
    revert n; decide
  show (sarW w n).toBitVec.toNat = _
  rw [e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem is_lo {w : UInt64} {n : Nat} (h : Is w n) : Is (w &&& 0xFFFFFFFE) (n % 2 ^ 31) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_and, show (0xFFFFFFFE : UInt64).toNat = 2 * (2 ^ 31 - 1) from rfl]
  have a : (w.toNat &&& 2 * (2 ^ 31 - 1)) / 2 = w.toNat / 2 % 2 ^ 31 := by
    rw [Nat.and_div_two, Nat.mul_div_cancel_left _ (by decide), Nat.and_two_pow_sub_one_eq_mod]
  have b : (w.toNat &&& 2 * (2 ^ 31 - 1)) % 2 = 0 := even_and _ (by omega)
  omega
theorem and_m1 (x : UInt64) : (x &&& 0xFFFFFFFFFFFFFFFE).toNat = 2 * (x.toNat / 2) := by
  have := x.toNat_lt
  rw [UInt64.toNat_and, show (0xFFFFFFFFFFFFFFFE : UInt64).toNat = 2 * (2 ^ 63 - 1) from rfl]
  have a : (x.toNat &&& 2 * (2 ^ 63 - 1)) / 2 = x.toNat / 2 % 2 ^ 63 := by
    rw [Nat.and_div_two, Nat.mul_div_cancel_left _ (by decide), Nat.and_two_pow_sub_one_eq_mod]
  have b : (x.toNat &&& 2 * (2 ^ 63 - 1)) % 2 = 0 := by rw [Nat.and_comm]; exact even_and _ (by omega)
  omega
theorem is_hi {w : UInt64} {n : Nat} (h : Is w n) : Is (sarW w 31 &&& 0xFFFFFFFFFFFFFFFE) (n / 2 ^ 31) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by omega⟩
  rw [and_m1, sar_toNat (by omega) (by decide), h1]; omega
theorem is_mul {v w : UInt64} {m n : Nat} (h : Is v m) (h' : Is w n) (hl : m * n < 2 ^ 62) : Is (mulW v w) (m * n) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  refine ⟨?_, hl⟩
  unfold mulW
  rw [UInt64.toNat_mul, sar_toNat (by omega) (by decide), h1, h3, show 2 * m / 2 ^ 1 = m by omega, Nat.mul_left_comm]; omega
theorem is_add {v w : UInt64} {m n : Nat} (h : Is v m) (h' : Is w n) (hl : m + n < 2 ^ 62) : Is (v + w) (m + n) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  refine ⟨?_, hl⟩
  rw [UInt64.toNat_add]; omega
theorem is_sh : Is 0x100000000 (2 ^ 31) := ⟨rfl, by decide⟩

theorem dig {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) : x * y ≤ 0x3FFFFFFF00000001 :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)) (by decide)
theorem cut (P Q : Nat) : P * Q = P % 2 ^ 31 * Q + P / 2 ^ 31 * Q * 2 ^ 31 := by
  conv => lhs; rw [← Nat.mod_add_div P (2 ^ 31)]
  rw [Nat.add_mul, Nat.mul_assoc (2 ^ 31), Nat.mul_comm (2 ^ 31)]
theorem cut4 (P Q : Nat) : P * Q = P % 2 ^ 31 * (Q % 2 ^ 31) + P % 2 ^ 31 * (Q / 2 ^ 31) * 2 ^ 31 + (P / 2 ^ 31 * (Q % 2 ^ 31) + P / 2 ^ 31 * (Q / 2 ^ 31) * 2 ^ 31) * 2 ^ 31 := by
  rw [cut P Q, Nat.mul_comm (P % 2 ^ 31) Q, Nat.mul_comm (P / 2 ^ 31) Q, cut Q (P % 2 ^ 31), cut Q (P / 2 ^ 31)]
  simp only [Nat.mul_comm]

variable {ρ : Nat → UInt64}

/-- The names mean what they are for. -/
def Named (ρ : Nat → UInt64) (D : List (Nat × E)) : Prop := ∀ d ∈ D, ρ d.1 = d.2.ev ρ
def Fixed (ρ : Nat → UInt64) (D : List (Nat × E)) : Prop := ∀ d ∈ D, ∃ n, Is (ρ d.1) n

theorem mulS_val {p q : E} {P Q : Nat} (hp : Is (p.ev ρ) P) (hq : Is (q.ev ρ) Q) (hQ : Q < 2 ^ 31) (h : Named ρ (mulS p q)) :
    Fixed ρ (mulS p q) ∧ Is (ρ 219) (P * Q % 2 ^ 62) ∧ Is (ρ 220) (P * Q / 2 ^ 62) := by
  have D : ∀ i e, (i, e) ∈ mulS p q → ρ i = e.ev ρ := fun i e hm => h (i, e) hm
  have hP := hp.2
  have b1 := dig (x := P % 2 ^ 31) (y := Q) (Nat.mod_lt _ (by decide)) hQ
  have b2 := dig (x := P / 2 ^ 31) (y := Q) (by omega) hQ
  have n210 : Is (ρ 210) (P % 2 ^ 31) := by rw [D 210 (loD p) (by simp [mulS])]; exact is_lo hp
  have n211 : Is (ρ 211) (P % 2 ^ 31 * Q) := by rw [D 211 (.mul (.x 210) q) (by simp [mulS])]; exact is_mul n210 hq (by omega)
  have n212 : Is (ρ 212) (P / 2 ^ 31) := by rw [D 212 (hiD p) (by simp [mulS])]; exact is_hi hp
  have n213 : Is (ρ 213) (P / 2 ^ 31 * Q) := by rw [D 213 (.mul (.x 212) q) (by simp [mulS])]; exact is_mul n212 hq (by omega)
  have e := cut P Q
  revert n211 n213 e b1 b2
  generalize P % 2 ^ 31 * Q = a; generalize P / 2 ^ 31 * Q = b
  intro b1 b2 n211 n213 e
  have n214 : Is (ρ 214) (a / 2 ^ 31) := by rw [D 214 (hiD (.x 211)) (by simp [mulS])]; exact is_hi n211
  have n215 : Is (ρ 215) (b + a / 2 ^ 31) := by rw [D 215 (.add (.x 213) (.x 214)) (by simp [mulS])]; exact is_add n213 n214 (by omega)
  have n216 : Is (ρ 216) (a % 2 ^ 31) := by rw [D 216 (loD (.x 211)) (by simp [mulS])]; exact is_lo n211
  have n217 : Is (ρ 217) ((b + a / 2 ^ 31) % 2 ^ 31) := by rw [D 217 (loD (.x 215)) (by simp [mulS])]; exact is_lo n215
  have n218 : Is (ρ 218) ((b + a / 2 ^ 31) % 2 ^ 31 * 2 ^ 31) := by rw [D 218 (.mul (.x 217) shE) (by simp [mulS])]; exact is_mul n217 is_sh (by omega)
  have n219 : Is (ρ 219) (a % 2 ^ 31 + (b + a / 2 ^ 31) % 2 ^ 31 * 2 ^ 31) := by rw [D 219 (.add (.x 216) (.x 218)) (by simp [mulS])]; exact is_add n216 n218 (by omega)
  have n220 : Is (ρ 220) ((b + a / 2 ^ 31) / 2 ^ 31) := by rw [D 220 (hiD (.x 215)) (by simp [mulS])]; exact is_hi n215
  refine ⟨fun d hd => ?_, is_eq n219 (by omega), is_eq n220 (by omega)⟩
  simp only [mulS, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, n210⟩ | exact ⟨_, n211⟩ | exact ⟨_, n212⟩ | exact ⟨_, n213⟩ | exact ⟨_, n214⟩ | exact ⟨_, n215⟩ | exact ⟨_, n216⟩ | exact ⟨_, n217⟩ | exact ⟨_, n218⟩ | exact ⟨_, n219⟩ | exact ⟨_, n220⟩

/-- Without the first digit's row. -/
theorem mulL0_val {p q : E} {P Q : Nat} (hp : Is (p.ev ρ) P) (hq : Is (q.ev ρ) Q) (h0 : P % 2 ^ 31 = 0) (h : Named ρ (mulL p q true)) :
    Fixed ρ (mulL p q true) ∧ Is (ρ 202) (P % 2 ^ 31) ∧ Is (ρ 203) (P / 2 ^ 31) ∧ Is (ρ 205) (Q / 2 ^ 31) ∧
      Is (ρ 217) (P * Q % 2 ^ 62) ∧ Is (ρ 215) (P * Q / 2 ^ 62 % 2 ^ 31) ∧ Is (ρ 216) (P * Q / 2 ^ 62 / 2 ^ 31) ∧ Is (ρ 219) (P * Q / 2 ^ 62) := by
  have D : ∀ i e, (i, e) ∈ mulL p q true → ρ i = e.ev ρ := fun i e hm => h (i, e) hm
  have hP := hp.2; have hQ := hq.2
  have b1 := dig (x := P / 2 ^ 31) (y := Q % 2 ^ 31) (by omega) (Nat.mod_lt _ (by decide))
  have b2 := dig (x := P / 2 ^ 31) (y := Q / 2 ^ 31) (by omega) (by omega)
  have n202 : Is (ρ 202) (P % 2 ^ 31) := by rw [D 202 (loD p) (by simp [mulL])]; exact is_lo hp
  have n203 : Is (ρ 203) (P / 2 ^ 31) := by rw [D 203 (hiD p) (by simp [mulL])]; exact is_hi hp
  have n204 : Is (ρ 204) (Q % 2 ^ 31) := by rw [D 204 (loD q) (by simp [mulL])]; exact is_lo hq
  have n205 : Is (ρ 205) (Q / 2 ^ 31) := by rw [D 205 (hiD q) (by simp [mulL])]; exact is_hi hq
  have n210 : Is (ρ 210) (P / 2 ^ 31 * (Q % 2 ^ 31)) := by rw [D 210 (.mul (.x 203) (.x 204)) (by simp [mulL])]; exact is_mul n203 n204 (by omega)
  have n213 : Is (ρ 213) (P / 2 ^ 31 * (Q / 2 ^ 31)) := by rw [D 213 (.mul (.x 203) (.x 205)) (by simp [mulL])]; exact is_mul n203 n205 (by omega)
  have e := cut4 P Q
  simp only [h0, Nat.zero_mul, Nat.zero_add] at e
  revert n210 n213 e b1 b2
  generalize P / 2 ^ 31 * (Q % 2 ^ 31) = a; generalize P / 2 ^ 31 * (Q / 2 ^ 31) = b
  intro b1 b2 n210 n213 e
  have n211 : Is (ρ 211) (a % 2 ^ 31) := by rw [D 211 (loD (.x 210)) (by simp [mulL])]; exact is_lo n210
  have n212 : Is (ρ 212) (a / 2 ^ 31) := by rw [D 212 (hiD (.x 210)) (by simp [mulL])]; exact is_hi n210
  have n214 : Is (ρ 214) (b + a / 2 ^ 31) := by rw [D 214 (.add (.x 213) (.x 212)) (by simp [mulL])]; exact is_add n213 n212 (by omega)
  have n215 : Is (ρ 215) ((b + a / 2 ^ 31) % 2 ^ 31) := by rw [D 215 (loD (.x 214)) (by simp [mulL])]; exact is_lo n214
  have n216 : Is (ρ 216) ((b + a / 2 ^ 31) / 2 ^ 31) := by rw [D 216 (hiD (.x 214)) (by simp [mulL])]; exact is_hi n214
  have n217 : Is (ρ 217) (a % 2 ^ 31 * 2 ^ 31) := by rw [D 217 (.mul (.x 211) shE) (by simp [mulL])]; exact is_mul n211 is_sh (by omega)
  have n218 : Is (ρ 218) ((b + a / 2 ^ 31) / 2 ^ 31 * 2 ^ 31) := by rw [D 218 (.mul (.x 216) shE) (by simp [mulL])]; exact is_mul n216 is_sh (by omega)
  have n219 : Is (ρ 219) ((b + a / 2 ^ 31) % 2 ^ 31 + (b + a / 2 ^ 31) / 2 ^ 31 * 2 ^ 31) := by
    rw [D 219 (.add (.x 215) (.x 218)) (by simp [mulL])]; exact is_add n215 n218 (by omega)
  refine ⟨fun d hd => ?_, n202, n203, n205, is_eq n217 (by omega), is_eq n215 (by omega), is_eq n216 (by omega), is_eq n219 (by omega)⟩
  simp only [mulL, if_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, n202⟩ | exact ⟨_, n203⟩ | exact ⟨_, n204⟩ | exact ⟨_, n205⟩ | exact ⟨_, n210⟩ | exact ⟨_, n211⟩ | exact ⟨_, n212⟩ | exact ⟨_, n213⟩ | exact ⟨_, n214⟩ | exact ⟨_, n215⟩ | exact ⟨_, n216⟩ | exact ⟨_, n217⟩ | exact ⟨_, n218⟩ | exact ⟨_, n219⟩

theorem mulL1_val {p q : E} {P Q : Nat} (hp : Is (p.ev ρ) P) (hq : Is (q.ev ρ) Q) (h : Named ρ (mulL p q false)) :
    Fixed ρ (mulL p q false) ∧ Is (ρ 202) (P % 2 ^ 31) ∧ Is (ρ 203) (P / 2 ^ 31) ∧ Is (ρ 205) (Q / 2 ^ 31) ∧
      Is (ρ 231) (P * Q % 2 ^ 62) ∧ Is (ρ 227) (P * Q / 2 ^ 62 % 2 ^ 31) ∧ Is (ρ 228) (P * Q / 2 ^ 62 / 2 ^ 31) ∧ Is (ρ 233) (P * Q / 2 ^ 62) := by
  have D : ∀ i e, (i, e) ∈ mulL p q false → ρ i = e.ev ρ := fun i e hm => h (i, e) hm
  have hP := hp.2; have hQ := hq.2
  have b1 := dig (x := P % 2 ^ 31) (y := Q % 2 ^ 31) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have b2 := dig (x := P % 2 ^ 31) (y := Q / 2 ^ 31) (Nat.mod_lt _ (by decide)) (by omega)
  have b3 := dig (x := P / 2 ^ 31) (y := Q % 2 ^ 31) (by omega) (Nat.mod_lt _ (by decide))
  have b4 := dig (x := P / 2 ^ 31) (y := Q / 2 ^ 31) (by omega) (by omega)
  have n202 : Is (ρ 202) (P % 2 ^ 31) := by rw [D 202 (loD p) (by simp [mulL])]; exact is_lo hp
  have n203 : Is (ρ 203) (P / 2 ^ 31) := by rw [D 203 (hiD p) (by simp [mulL])]; exact is_hi hp
  have n204 : Is (ρ 204) (Q % 2 ^ 31) := by rw [D 204 (loD q) (by simp [mulL])]; exact is_lo hq
  have n205 : Is (ρ 205) (Q / 2 ^ 31) := by rw [D 205 (hiD q) (by simp [mulL])]; exact is_hi hq
  have n210 : Is (ρ 210) (P % 2 ^ 31 * (Q % 2 ^ 31)) := by rw [D 210 (.mul (.x 202) (.x 204)) (by simp [mulL])]; exact is_mul n202 n204 (by omega)
  have n213 : Is (ρ 213) (P % 2 ^ 31 * (Q / 2 ^ 31)) := by rw [D 213 (.mul (.x 202) (.x 205)) (by simp [mulL])]; exact is_mul n202 n205 (by omega)
  have n220 : Is (ρ 220) (P / 2 ^ 31 * (Q % 2 ^ 31)) := by rw [D 220 (.mul (.x 203) (.x 204)) (by simp [mulL])]; exact is_mul n203 n204 (by omega)
  have n224 : Is (ρ 224) (P / 2 ^ 31 * (Q / 2 ^ 31)) := by rw [D 224 (.mul (.x 203) (.x 205)) (by simp [mulL])]; exact is_mul n203 n205 (by omega)
  have e := cut4 P Q
  revert n210 n213 n220 n224 e b1 b2 b3 b4
  generalize P % 2 ^ 31 * (Q % 2 ^ 31) = a; generalize P % 2 ^ 31 * (Q / 2 ^ 31) = b
  generalize P / 2 ^ 31 * (Q % 2 ^ 31) = a'; generalize P / 2 ^ 31 * (Q / 2 ^ 31) = b'
  intro b1 b2 b3 b4 n210 n213 n220 n224 e
  have n211 : Is (ρ 211) (a % 2 ^ 31) := by rw [D 211 (loD (.x 210)) (by simp [mulL])]; exact is_lo n210
  have n212 : Is (ρ 212) (a / 2 ^ 31) := by rw [D 212 (hiD (.x 210)) (by simp [mulL])]; exact is_hi n210
  have n214 : Is (ρ 214) (b + a / 2 ^ 31) := by rw [D 214 (.add (.x 213) (.x 212)) (by simp [mulL])]; exact is_add n213 n212 (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = b + a / 2 ^ 31 := ⟨_, rfl⟩
  rw [← hc] at n214
  have n215 : Is (ρ 215) (c % 2 ^ 31) := by rw [D 215 (loD (.x 214)) (by simp [mulL])]; exact is_lo n214
  have n216 : Is (ρ 216) (c / 2 ^ 31) := by rw [D 216 (hiD (.x 214)) (by simp [mulL])]; exact is_hi n214
  have n221 : Is (ρ 221) (c % 2 ^ 31 + a') := by rw [D 221 (.add (.x 215) (.x 220)) (by simp [mulL])]; exact is_add n215 n220 (by omega)
  obtain ⟨c', hc'⟩ : ∃ c', c' = c % 2 ^ 31 + a' := ⟨_, rfl⟩
  rw [← hc'] at n221
  have n222 : Is (ρ 222) (c' % 2 ^ 31) := by rw [D 222 (loD (.x 221)) (by simp [mulL])]; exact is_lo n221
  have n223 : Is (ρ 223) (c' / 2 ^ 31) := by rw [D 223 (hiD (.x 221)) (by simp [mulL])]; exact is_hi n221
  have n225 : Is (ρ 225) (c / 2 ^ 31 + b') := by rw [D 225 (.add (.x 216) (.x 224)) (by simp [mulL])]; exact is_add n216 n224 (by omega)
  have n226 : Is (ρ 226) (c / 2 ^ 31 + b' + c' / 2 ^ 31) := by rw [D 226 (.add (.x 225) (.x 223)) (by simp [mulL])]; exact is_add n225 n223 (by omega)
  obtain ⟨t, ht⟩ : ∃ t, t = c / 2 ^ 31 + b' + c' / 2 ^ 31 := ⟨_, rfl⟩
  rw [← ht] at n226
  have n227 : Is (ρ 227) (t % 2 ^ 31) := by rw [D 227 (loD (.x 226)) (by simp [mulL])]; exact is_lo n226
  have n228 : Is (ρ 228) (t / 2 ^ 31) := by rw [D 228 (hiD (.x 226)) (by simp [mulL])]; exact is_hi n226
  have n230 : Is (ρ 230) (c' % 2 ^ 31 * 2 ^ 31) := by rw [D 230 (.mul (.x 222) shE) (by simp [mulL])]; exact is_mul n222 is_sh (by omega)
  have n231 : Is (ρ 231) (a % 2 ^ 31 + c' % 2 ^ 31 * 2 ^ 31) := by rw [D 231 (.add (.x 211) (.x 230)) (by simp [mulL])]; exact is_add n211 n230 (by omega)
  have n232 : Is (ρ 232) (t / 2 ^ 31 * 2 ^ 31) := by rw [D 232 (.mul (.x 228) shE) (by simp [mulL])]; exact is_mul n228 is_sh (by have := n226.2; omega)
  have n233 : Is (ρ 233) (t % 2 ^ 31 + t / 2 ^ 31 * 2 ^ 31) := by rw [D 233 (.add (.x 227) (.x 232)) (by simp [mulL])]; exact is_add n227 n232 (by have := n226.2; omega)
  have b5 : t % 2 ^ 31 + t / 2 ^ 31 * 2 ^ 31 = t := by omega
  have b6 : P * Q = a % 2 ^ 31 + c' % 2 ^ 31 * 2 ^ 31 + t * 2 ^ 62 := by omega
  have b7 : a % 2 ^ 31 + c' % 2 ^ 31 * 2 ^ 31 < 2 ^ 62 := by omega
  have b8 : P * Q / 2 ^ 62 = t := by omega
  refine ⟨fun d hd => ?_, n202, n203, n205, is_eq n231 (by omega), is_eq n227 (by rw [b8]), is_eq n228 (by rw [b8]), is_eq n233 (by rw [b8, b5])⟩
  simp only [mulL, Bool.false_eq_true, if_false, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨_, n202⟩ | exact ⟨_, n203⟩ | exact ⟨_, n204⟩ | exact ⟨_, n205⟩ | exact ⟨_, n210⟩ | exact ⟨_, n211⟩ | exact ⟨_, n212⟩ | exact ⟨_, n213⟩ | exact ⟨_, n214⟩ | exact ⟨_, n215⟩ | exact ⟨_, n216⟩ | exact ⟨_, n220⟩ | exact ⟨_, n221⟩ | exact ⟨_, n222⟩ | exact ⟨_, n223⟩ | exact ⟨_, n224⟩ | exact ⟨_, n225⟩ | exact ⟨_, n226⟩ | exact ⟨_, n227⟩ | exact ⟨_, n228⟩ | exact ⟨_, n230⟩ | exact ⟨_, n231⟩ | exact ⟨_, n232⟩ | exact ⟨_, n233⟩

end Sym
end A64proof
