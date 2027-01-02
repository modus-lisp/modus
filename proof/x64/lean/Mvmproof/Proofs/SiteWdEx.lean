import Mvmproof.Proofs.SiteJoin
import Mvmproof.Proofs.JoinEx

/-!
# The example's words

The words the collector goes by in the memory of `CoEx.lean`, and that they are apart from all they should be apart from.
-/
namespace Mvmproof.Co.SiteEx
open Mvmproof
open Mvmproof.Gcp hiding Rng
open Mvmproof.Co.Ex (ws M0 PG CA CB fs1 look force force_eq osb os osb_in o0_ obs0 mk0 bmr chl chx tr cr hr Rng rng rng_iff O_iff win_iff cc_iff Y ncc vs0 vb apart S_ok)
open Mvmproof.Co.JoinEx (F1 look_app)
attribute [local instance] Gcp.Ex.gca Gcp.Ex.hosted

abbrev S : Sys Bool := Co.Ex.S true
/-- Binding stack: 400 places.  64 KB above each space, as much as the arena. -/
def K : Fxd Bool := { Co.Ex.K0 with pg := 0x62000000, d60 := 0, sn := 2, nc := 1, Zb := fun j c => j = true ∧ Evr 0x64800008 16 400 c, xt := 0x10000 }

/-! ## The words -/

/-- Ranges of roots: the fixed ones, the values beyond the first. -/
def rl : List (Nat × Nat) := [(0x10000080, 16), (0x10000148, 8), (0x10000170, 8), (0x10000F00, 8), (0x10000FA0, 8), (0x10000FB0, 8), (0x10000D88, 8), (0x10000098, 160), (F1 + 0x10000098, 160)]
theorem fsn (j : Bool) : (S.Y.fs j).toNat = if j then F1 else 0 := by cases j <;> rfl
theorem rwc {i : Bool} {c : Nat} (h : Rw S K i c) : (∃ r ∈ rl, r.1 ≤ c ∧ c + 8 ≤ r.1 + r.2 ∧ c % 8 = 0) ∨ (∃ k, k < 400 ∧ c = 0x64800008 + 16 * k) ∨ ∃ j, j ≠ i ∧ (c = (S.Y.fs j).toNat + 0x10000198 ∨ ∃ k, k < 512 ∧ c = (S.Y.fs j).toNat + 0x10001018 + 32 * k) := by
  have a : ∀ j, (S.Y.fs j + 0x10000198).toNat = (S.Y.fs j).toNat + 0x10000198 ∧ (S.Y.fs j + 0x10001018).toNat = (S.Y.fs j).toNat + 0x10001018 := by decide +kernel
  rcases h with ⟨q, hq, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨-, k, hk, rfl⟩ | ⟨j, n, h⟩
  · exact .inl ((by decide +kernel : ∀ q ∈ fixR, ∃ r ∈ rl, r.1 ≤ q.2 ∧ q.2 + 8 ≤ r.1 + r.2 ∧ q.2 % 8 = 0) q hq)
  · refine .inl ?_
    cases i
    · exact ⟨(0x10000098, 160), by simp [rl], by show 0x10000098 ≤ 0x10000098 + 8 * k; omega, by show 0x10000098 + 8 * k + 8 ≤ _; dsimp only; omega, by show (0x10000098 + 8 * k) % 8 = 0; omega⟩
    · exact ⟨(F1 + 0x10000098, 160), by simp [rl], by show F1 + 0x10000098 ≤ F1 + 0x10000098 + 8 * k; omega, by show F1 + 0x10000098 + 8 * k + 8 ≤ _; dsimp only; omega, by show (F1 + 0x10000098 + 8 * k) % 8 = 0; unfold F1; omega⟩
  · exact .inr (.inl ⟨k, hk, rfl⟩)
  · rcases h with h | ⟨k, hk, h⟩ | ⟨-, k, hk, rfl⟩
    · exact .inr (.inr ⟨j, n, .inl (h.trans (a j).1)⟩)
    · exact .inr (.inr ⟨j, n, .inr ⟨k, hk, by rw [h, (a j).2]⟩⟩)
    · exact .inr (.inl ⟨k, hk, rfl⟩)
/-- The same, in ranges. -/
def rr : List (Nat × Nat) := rl ++ [(0x64800000, 6400), (0x10000198, 8), (0x10001000, 0x4000), (F1 + 0x10000198, 8), (F1 + 0x10001000, 0x4000)]
theorem rwr {i : Bool} {c : Nat} (h : Rw S K i c) : c % 8 = 0 ∧ ∃ r ∈ rr, r.1 ≤ c ∧ c + 8 ≤ r.1 + r.2 := by
  rcases rwc h with ⟨r, h1, h2, h3, h4⟩ | ⟨k, h, rfl⟩ | ⟨j, -, h⟩
  · exact ⟨h4, r, List.mem_append_left _ h1, h2, h3⟩
  · exact ⟨by omega, (0x64800000, 6400), by simp [rr], by dsimp only; omega, by dsimp only; omega⟩
  · rw [fsn] at h
    cases j
    · rcases h with rfl | ⟨k, h, rfl⟩
      · exact ⟨by decide, (0x10000198, 8), by simp [rr], by decide, by decide⟩
      · exact ⟨by simp only [Bool.false_eq_true, ite_false]; omega, (0x10001000, 0x4000), by simp [rr], by simp only [Bool.false_eq_true, ite_false]; omega, by simp only [Bool.false_eq_true, ite_false]; omega⟩
    · rcases h with rfl | ⟨k, h, rfl⟩
      · exact ⟨by decide, (F1 + 0x10000198, 8), by simp [rr], by decide, by decide⟩
      · exact ⟨by simp only [ite_true]; unfold F1; omega, (F1 + 0x10001000, 0x4000), by simp [rr], by simp only [ite_true]; omega, by simp only [ite_true]; omega⟩

/-- What a word of the collector's must be away from. -/
def av : List (Nat × Nat) := Co.Ex.ob ++ bmr ++ [(0x60000000, 0x20000), (0x62FFFEE0, 0x10128)]
theorem hz_ {y : Nat} (h : K.Hz y) : Rng Co.Ex.ob y := by
  rcases h with h | h | h
  · exact ⟨(0x20000000, 0x40000000), by simp [Co.Ex.ob], h⟩
  · exact ⟨(0x80000000, 0x40000000), by simp [Co.Ex.ob], h⟩
  · exact ⟨(0xC8000000, 0x10000), by simp [Co.Ex.ob], h⟩
theorem hz_i {y : Nat} (h : Rng Co.Ex.ob y) : K.Hz y := by
  unfold Rng Co.Ex.ob at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h
  exact h
theorem stR (j : Bool) {y : Nat} (h : S.lz j ≤ y ∧ y < S.Y.hi j) : Rng [(0x60000000, 0x20000), (0x62FFFEE0, 0x10128)] y := by
  cases j
  · exact ⟨_, .head _, h⟩
  · exact ⟨_, .tail _ (.head _), h⟩
theorem outav {r : List (Nat × Nat)} (h : apart r av = true) {y : Nat} (q : Rng r y) : ¬ K.Hz y ∧ ¬ S.G.bm.In y ∧ ∀ j, ¬ (S.lz j ≤ y ∧ y < S.Y.hi j) := by
  have n := q.apart h
  exact ⟨fun h => n (Rng.app (.inl (Rng.app (.inl (hz_ h))))), fun h => n (Rng.app (.inl (Rng.app (.inr (Co.Ex.bm_iff.mp h))))), fun j h => n (Rng.app (.inr (stR j h)))⟩
theorem free_ {i : Bool} {a : UInt64} {r : Nat × Nat} (h1 : r.1 ≤ a.toNat ∧ a.toNat + 8 ≤ r.1 + r.2) (h2 : r.1 + r.2 ≤ 2 ^ 64) (h3 : apart [r] av = true) (h4 : apart [r] rr = true) : Free S K i a := by
  refine ⟨by omega, fun y q => outav h3 ⟨r, List.mem_singleton_self _, by unfold Bw at q; omega, by unfold Bw at q; omega⟩, fun c q => ?_⟩
  obtain ⟨-, s, hs, h5, h6⟩ := rwr q
  have := List.all_eq_true.mp (List.all_eq_true.mp h4 r (List.mem_singleton_self _)) s hs
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  omega

/-- The other words the collector reads. -/
def ol : List (Nat × Nat) := [(PG + 0x13060, 8), (PG + 0x13178, 8), (0x10000CC8, 8), (0x100050D0, 8), (0x10000D60, 8), (0x10000068, 8), (0x10000C30, 8), (0x10000090, 8), (F1 + 0x10000C30, 8), (F1 + 0x10000090, 8), (F1 + 0x10000C58, 16),
  (0x10000400, 8), (F1 + 0x10000400, 8), (CA + 0x1400, 3072), (PG + 0x131E8, 8), (CB + 40960, 56)]
theorem ct_ : S.ct = 0x61001400 := by decide +kernel
theorem ns_ : K.ns = 2 := by decide +kernel
/-- In one of them. -/
def Inl (a : UInt64) : Prop := ∃ r ∈ ol, r.1 ≤ a.toNat ∧ a.toNat + 8 ≤ r.1 + r.2
instance (a : UInt64) : Decidable (Inl a) := by unfold Inl; infer_instance
theorem oth1 (i : Bool) (a : UInt64) (h : a ∈ [K.tb + 96, K.tb + 376, 0x10000CC8, 0x100050D0, 0x10000D60, 0x10000068, S.Y.fs i + 0x10000C30, S.Y.fs i + 0x10000090]) : Inl a := by
  have t : ∀ i, ([K.tb + 96, K.tb + 376, 0x10000CC8, 0x100050D0, 0x10000D60, 0x10000068, S.Y.fs i + 0x10000C30, S.Y.fs i + 0x10000090].all fun a => force a.toNat fun n => ol.any fun r => Nat.ble r.1 n && Nat.ble (n + 8) (r.1 + r.2)) = true := by decide +kernel
  have := List.all_eq_true.mp (t i) a h
  simp only [force_eq, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at this
  exact this
theorem oth2 : ∀ j, bwin K.d60 (S.Y.fs j) ≠ 0 → Inl (bwin K.d60 (S.Y.fs j) + 0x10000C58) ∧ Inl (bwin K.d60 (S.Y.fs j) + 0x10000C60) := by decide +kernel
theorem oth3 : ∀ j, Inl (S.Y.fs j + 0x10000400) := by decide +kernel
theorem oth4 {k : Nat} {o : UInt64} (h1 : k < 64) (h2 : o ∈ [(0 : UInt64), 8, 16, 24, 32]) : Inl (S.ct + UInt64.ofNat (48 * k) + o) := by
  have o4 : o.toNat ≤ 32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl <;> decide
  have m : ((0x61001400, 3072) : Nat × Nat) ∈ ol := by decide +kernel
  have e : ((0x61001400 : UInt64) + UInt64.ofNat (48 * k) + o).toNat = 0x61001400 + 48 * k + o.toNat := by
    have c : (0x61001400 : UInt64).toNat = 0x61001400 := rfl
    have q : (UInt64.ofNat (48 * k)).toNat = 48 * k := on (by omega)
    rw [nt_add (by rw [nt_add (by rw [c, q]; omega), c, q]; omega), nt_add (by rw [c, q]; omega), c, q]
  rw [ct_]
  exact ⟨_, m, by rw [e]; show 0x61001400 ≤ _; omega, by rw [e]; show _ ≤ 0x61001400 + 3072; omega⟩
theorem oth5 : Inl (K.slot 1 + 104) ∧ Inl (K.slice 0) := by decide +kernel
theorem oth_ {i : Bool} {a : UInt64} (h : Oth S K i a) : Inl a := by
  rcases h with h | ⟨j, h1, h2⟩ | @⟨j, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact oth1 i _ h
  · exact h2.elim (fun h => h ▸ (oth2 j h1).1) fun h => h ▸ (oth2 j h1).2
  · exact oth3 j
  · exact oth4 h1 h2
  · rename_i k
    rw [ns_] at h2
    obtain rfl : k = 1 := by omega
    exact oth5.1
  · rename_i k
    obtain rfl : k = 0 := by have : K.nc.toNat = 1 := rfl; omega
    exact oth5.2
theorem ol_ok : apart ol av = true ∧ apart ol rr = true ∧ (ol.all fun r => Nat.ble (r.1 + r.2) (2 ^ 64)) = true := by decide +kernel
/-- The collector's own words, but the one that is a root. -/
theorem wl_ok : ∀ i, (K.wl S.gs (S.Y.fs i)).Pairwise Ap ∧ ((K.wl S.gs (S.Y.fs i)).all fun a => force a.toNat fun n => Nat.ble (n + 8) (2 ^ 64) && apart [(n, 8)] av && (Nat.beq n 0x10000D88 || apart [(n, 8)] rr) && apart [(n, 8)] ol) = true := by
  have : ∀ i, (K.wl S.gs (S.Y.fs i)).Pairwise (fun a b => a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) := by decide +kernel
  exact fun i => ⟨this i, by revert i; decide +kernel⟩
/-- What it writes. -/
theorem ww_ok : ∀ i, ((K.ww S.gs (S.Y.fs i)).all fun a => force a.toNat fun n => (Nat.beq n 0x10000FC8 || chl.any fun r => Nat.ble r.1 n && Nat.ble (n + 8) (r.1 + r.2)) && apart [(n, 8)] (hr 0 ++ hr F1)) = true := by decide +kernel

end Mvmproof.Co.SiteEx
