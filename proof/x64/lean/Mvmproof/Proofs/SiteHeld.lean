import Mvmproof.Proofs.Site

/-!
# At a call, all is as the collector needs it

`Held`, made from `Site`, the invariant and `Need`.
-/
namespace Mvmproof.Co
variable [Gca]
open Mvmproof Mvmproof.Gcp

section
variable {ι : Type} [DecidableEq ι] {S : Sys ι} {K : Fxd ι} {i : ι} {d : Dm} {m0 : X} {code : List UInt8} {base A : Nat}

/-- What is known at the call: where things are, the heap and the collector's words, in memory as the machine has it. -/
structure Now (S : Sys ι) (K : Fxd ι) (d : Dm) (i : ι) (m0 : X) : Prop where
  s : Site S K
  c : Cwd K.toCs0 d m0.mem
  n : Need S K d i m0
  /-- its bases are its own; the limit is not 0 -/
  sb : m0.sb = S.sb i
  r14 : m0.reg 14 ≠ 0
  /-- its stack pointer is on its stack, and a multiple of 8 -/
  lo : S.Y.lo i ≤ (m0.reg 4).toNat
  hi : (m0.reg 4).toNat < S.Y.hi i
  al : (m0.reg 4).toNat % 8 = 0
  ok : S.Ok
  y : S.Y.Ok
  top : Mvmproof.read64 m0.mem S.G.rtop = S.G.top (S.id i)
  marks : ∃ a b, Gcp.Mks S.G.bm d m0.mem a b
  /-- each entry of the coroutines' table is free, or that of another computation that waits -/
  tab : S.Tab i m0.mem
  /-- no other computation has more handlers than its window has room for -/
  dep : S.Y.Low i m0.mem
  /-- what is above the stacks' tops is what was there at the start -/
  vt : ∀ j, S.Y.V j m0.mem
  /-- what the computations have bound is where `K` says -/
  bnd : ∀ j c, Bnw m0.mem (bwin K.d60 (S.Y.fs j)) c → K.Zb j c

namespace Now
theorem lo1 (h : Now S K d i m0) (j : ι) : S.lz j + 280 = S.Y.lo j := by have := (h.s.low j).1; unfold Sys.lz; omega
/-- What is on a stack is not on another, nor in the 280 bytes below that. -/
theorem ast (h : Now S K d i m0) {j k : ι} (ne : j ≠ k) {y : Nat} (l : y < 2 ^ 64) (h1 : S.Y.lo j ≤ y ∧ y < S.Y.hi j) (h2 : S.lz k ≤ y ∧ y < S.Y.hi k) : False := by
  have e : (UInt64.ofNat y).toNat = y := on l
  have s : S.Y.stk j (UInt64.ofNat y) := by unfold Lay.stk; rw [e]; exact h1
  by_cases c : S.Y.lo k ≤ y
  · exact h.y.stk ne s (by unfold Lay.stk; rw [e]; exact ⟨c, h2.2⟩)
  · exact h.y.ts ((h.s.low k).2 _ (by rw [e]; exact h2.1) (by rw [e]; omega)) (.inl s)
/-- The program's bytes and the windows are on no stack, nor in the 280 bytes below one. -/
theorem nlz (h : Now S K d i m0) {y : UInt64} (o : S.Y.O y ∨ ∃ k, S.Y.win k y) (j : ι) : ¬ (S.lz j ≤ y.toNat ∧ y.toNat < S.Y.hi j) := fun q => by
  by_cases c : S.Y.lo j ≤ y.toNat
  · exact o.elim (fun o => o (.inr ⟨j, .inl ⟨c, q.2⟩⟩)) fun ⟨_, w⟩ => h.y.sw (j := j) ⟨c, q.2⟩ w
  · have t := (h.s.low j).2 y q.1 (by omega)
    exact o.elim (fun o => o (.inl t)) fun ⟨_, w⟩ => h.y.ts t (.inr w)
/-- RSP. -/
theorem rsp (h : Now S K d i m0) : S.lz i + 280 ≤ (m0.reg 4).toNat ∧ (m0.reg 4).toNat < 2 ^ 61 ∧ (m0.reg 4).toNat % 8 = 0 ∧ (m0.reg 4).toNat ≤ S.tpn i := by
  have := h.s.top i; have := h.lo1 i; have := h.lo; have := h.al; have := h.hi; omega
theorem bp (h : Now S K d i m0) : (m0.reg 4 - 104).toNat = (m0.reg 4).toNat - 104 := by
  have := h.rsp; rw [UInt64.toNat_sub]; show (2 ^ 64 - 104 + _) % 2 ^ 64 = _; omega
theorem sp (h : Now S K d i m0) : (m0.reg 4 - 104 - 64).toNat = (m0.reg 4).toNat - 168 := by
  have := h.rsp; rw [UInt64.toNat_sub, h.bp]; show (2 ^ 64 - 64 + _) % 2 ^ 64 = _; omega
/-- A word below RBP. -/
theorem fr (h : Now S K d i m0) {o : UInt64} {n : Nat} (e : o.toNat = 2 ^ 64 - n) (hn : 0 < n ∧ n ≤ 64) : (m0.reg 4 - 104 + o).toNat = (m0.reg 4).toNat - 104 - n := by
  have := h.rsp; rw [UInt64.toNat_add, h.bp, e]; omega
theorem fp (h : Now S K d i m0) {k : Nat} (hk : k < 13) : (UInt64.ofNat ((m0.reg 4 - 104).toNat + 8 * k)).toNat = (m0.reg 4).toNat - 104 + 8 * k := by
  have := h.rsp; have := h.bp; rw [on (by omega)]; omega

/-- A free word is on one side of a stack. -/
theorem _root_.Mvmproof.Co.Free.side {a : UInt64} (f : Free S K i a) (h : Now S K d i m0) : a.toNat + 8 ≤ S.lz i ∨ S.Y.hi i ≤ a.toNat := by
  have := h.rsp; have := h.hi
  have q1 := fun y h => (f.h y h).2.2 i
  have a1 := q1 a.toNat (by unfold Bw; omega)
  by_cases c : a.toNat ≤ S.lz i ∧ S.lz i < a.toNat + 8
  · have := q1 (S.lz i) c; omega
  · omega

/-- The spaces. -/
theorem ts (h : Now S K d i m0) : (d.lo = K.a0 ∧ K.ts d = K.a1) ∨ (d.lo = K.a1 ∧ K.ts d = K.a0) := by
  unfold Fxd.ts
  have := h.s.dj; have := h.s.big
  rcases h.c.sp with ⟨e, -⟩ | ⟨e, -⟩
  · exact .inl ⟨e, by rw [ite_eq_left e]⟩
  · exact .inr ⟨e, by rw [ite_eq_right (by omega)]⟩
theorem num (h : Now S K d i m0) : d.hi = d.lo + K.n ∧ d.la = K.la ∧ d.la ≤ d.lb ∧ d.lb ≤ K.lb ∧ 128 ∣ d.lb - d.la ∧ 65536 ≤ K.n ∧ d.hi < 2 ^ 61 ∧ K.ts d + K.n < 2 ^ 61 ∧ 0 < d.la ∧ d.lb < 2 ^ 64 := by
  have a := h.c.hi; obtain ⟨b1, b2, b3, b4⟩ := h.c.ar; have := h.s.big
  rw [b1]
  rcases h.ts with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e'] <;> exact ⟨a, rfl, b2, b3, b4, by omega, by omega, by omega, by omega, by omega⟩

/-! ## The words the entry goes by -/

/-- Its bases are the computation's. -/
theorem fs (h : Now S K d i m0) : m0.fs = S.Y.fs i := congrArg Bases.fs h.sb
theorem gs (h : Now S K d i m0) : m0.gs = S.gs := congrArg Bases.gs h.sb

/-- How far below RSP a word of the frame is. -/
def no (j : Nat) : Nat := if j < 13 then 104 - 8 * j else if j = 16 then 152 else 8 * j + 8
theorem eaL (h : Now S K d i m0) {j : Nat} (hj : j < 17) : (K.eaX m0 j).toNat = (m0.reg 4).toNat - no j := by
  have r := h.rsp
  by_cases c : j < 13
  · have e : K.eaX m0 j = UInt64.ofNat ((m0.reg 4 - 104).toNat + 8 * j) := by
      match j, c with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => rfl
      | j + 13, h => exact absurd h (by omega)
    rw [e, h.fp c]; unfold no; rw [ite_eq_left c]; omega
  · rcases (by omega : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16) with rfl | rfl | rfl | rfl
    · exact (h.fr (o := 18446744073709551608) (n := 8) rfl (by omega)).trans (by show _ = _ - 112; omega)
    · exact (h.fr (o := 18446744073709551600) (n := 16) rfl (by omega)).trans (by show _ = _ - 120; omega)
    · exact (h.fr (o := 18446744073709551592) (n := 24) rfl (by omega)).trans (by show _ = _ - 128; omega)
    · exact (h.fr (o := 18446744073709551568) (n := 48) rfl (by omega)).trans (by show _ = _ - 152; omega)
/-- Which of the words `wl` the others are. -/
def ix (j : Nat) : Nat := [9, 7, 6, 44, 45, 10, 2, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 11, 56, 0, 1, 57, 58, 59].getD (j - 17) 0
theorem eaH (h : Now S K d i m0) {j : Nat} (h1 : 17 ≤ j) (h2 : j < 41) : (K.wl S.gs (S.Y.fs i))[ix j]? = some (K.eaX m0 j) := by
  rw [← h.fs, ← h.gs]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 17 := ⟨j - 17, by omega⟩
  have h2 : k < 24 := by omega
  match k, h2 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ => rfl
  | k + 24, h => exact absurd h (by omega)
theorem ix_inj : ∀ a, a < 24 → ∀ b, b < 24 → ix (a + 17) = ix (b + 17) → a = b := by decide
theorem ix_d88 : ∀ a, a < 23 → ix (a + 17) ≠ 59 := by decide

theorem wlF (h : Now S K d i m0) {n : Nat} {a : UInt64} (e : (K.wl S.gs (S.Y.fs i))[n]? = some a) (n0 : n ≠ 59) : Free S K i a :=
  h.s.free i a (List.mem_of_getElem? e) fun q => by
    have t : (K.wl S.gs (S.Y.fs i))[59]? = some 0x10000D88 := rfl
    have := pw_ix (h.s.pw i) e t n0
    rw [q] at this; unfold Ap at this; omega
theorem eaF (h : Now S K d i m0) {j : Nat} (h1 : 17 ≤ j) (h2 : j < 40) : Free S K i (K.eaX m0 j) :=
  h.wlF (h.eaH h1 (by omega)) (by have := ix_d88 (j - 17) (by omega); rwa [show j - 17 + 17 = j by omega] at this)
/-- The word that is 0 is on no stack. -/
theorem d88 (h : Now S K d i m0) : ∀ j, ∀ y, Bw 0x10000D88 y → ¬ (S.lz j ≤ y ∧ y < S.Y.hi j) := fun j y q =>
  ((h.s.rw_ i 0x10000D88 (.inl ⟨(193, 0x10000D88), by decide, rfl⟩)).2.2 y q.1 q.2).2.2 j
theorem eaS (h : Now S K d i m0) {j : Nat} (h1 : 17 ≤ j) (h2 : j < 41) : (K.eaX m0 j).toNat + 8 ≤ 2 ^ 64 ∧ ((K.eaX m0 j).toNat + 8 ≤ S.lz i ∨ S.Y.hi i ≤ (K.eaX m0 j).toNat) := by
  by_cases c : j < 40
  · have f := h.eaF h1 c; exact ⟨f.l, f.side h⟩
  · obtain rfl : j = 40 := by omega
    refine ⟨(by decide : (0x10000D88 : UInt64).toNat + 8 ≤ 2 ^ 64), ?_⟩
    show (0x10000D88 : UInt64).toNat + 8 ≤ _ ∨ _ ≤ (0x10000D88 : UInt64).toNat
    have := h.rsp; have := h.hi
    have q := h.d88 i
    have q1 := q (0x10000D88 : UInt64).toNat (by unfold Bw; omega)
    by_cases c : (0x10000D88 : UInt64).toNat ≤ S.lz i ∧ S.lz i < (0x10000D88 : UInt64).toNat + 8
    · have := q _ c; omega
    · omega
/-- **The entry's words are apart.** -/
theorem eaA (h : Now S K d i m0) {j k : Nat} (hj : j < 41) (hk : k < 41) (n : j ≠ k) : Ap (K.eaX m0 j) (K.eaX m0 k) := by
  have r := h.rsp; have := h.hi
  have low : ∀ {j}, j < 17 → 8 ≤ no j ∧ no j ≤ 152 ∧ no j % 8 = 0 := fun {j} h => by unfold no; split <;> (try split) <;> omega
  have cr : ∀ {j k}, j < 17 → 17 ≤ k → k < 41 → Ap (K.eaX m0 j) (K.eaX m0 k) := fun {j k} h1 h2 h3 => by
    have := h.eaL h1; have := h.eaS h2 h3; have := low h1; unfold Ap; omega
  by_cases c1 : j < 17 <;> by_cases c2 : k < 17
  · have := h.eaL c1; have := h.eaL c2; have l1 := low c1; have l2 := low c2
    have : no j ≠ no k := by unfold no; split <;> split <;> (try split) <;> (try split) <;> omega
    unfold Ap; omega
  · exact cr c1 (by omega) hk
  · exact (cr c2 (by omega) hj).symm
  · refine pw_ix (h.s.pw i) (h.eaH (by omega) hj) (h.eaH (by omega) hk) fun q => n ?_
    have := ix_inj (j - 17) (by omega) (k - 17) (by omega) (by rwa [show j - 17 + 17 = j by omega, show k - 17 + 17 = k by omega])
    omega
theorem ea8 (h : Now S K d i m0) {j : Nat} (hj : j < 41) : (K.eaX m0 j).toNat + 8 ≤ 2 ^ 64 := by
  by_cases c : j < 17
  · have := h.eaL c; have := h.rsp; omega
  · exact (h.eaS (by omega) hj).1

/-! ## Memory when the first root is looked at -/

theorem mem_ents {p : UInt64 × UInt64} (h : p ∈ K.ents d m0) : ∃ j, j < 24 ∧ p = (K.eaX m0 j, K.evX d m0 j) := by
  obtain ⟨j, h1, rfl⟩ := List.mem_map.mp h; exact ⟨j, List.mem_range.mp h1, rfl⟩
theorem rd (h : Now S K d i m0) {j : Nat} (hj : j < 24) : Mvmproof.read64 (K.M1 d m0) (K.eaX m0 j) = K.evX d m0 j := by
  refine puts_rd (fun p hp => ?_) (List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} ha hb q => ?_) List.pairwise_lt_range)) (List.mem_map_of_mem (List.mem_range.mpr hj))
  · obtain ⟨j, h1, rfl⟩ := mem_ents hp; exact h.ea8 (by omega)
  · have := List.mem_range.mp ha; have := List.mem_range.mp hb; exact h.eaA (by omega) (by omega) (by omega)
theorem kept (h : Now S K d i m0) {y : Nat} (hy : ∀ j, j < 24 → ¬ Bw (K.eaX m0 j) y) : K.M1 d m0 y = m0.mem y :=
  puts_out fun p hp => by obtain ⟨j, h1, rfl⟩ := mem_ents hp; exact ⟨h.ea8 (by omega), hy j h1⟩
theorem far (h : Now S K d i m0) {a : UInt64} (l : a.toNat + 8 ≤ 2 ^ 64) (f : ∀ j, j < 24 → Ap a (K.eaX m0 j)) : Mvmproof.read64 (K.M1 d m0) a = Mvmproof.read64 m0.mem a :=
  puts_far l fun p hp => by obtain ⟨j, h1, rfl⟩ := mem_ents hp; exact ⟨h.ea8 (by omega), f j h1⟩
/-- A word on no stack is away from the frame's. -/
theorem apS (h : Now S K d i m0) {a : UInt64} (s : a.toNat + 8 ≤ S.lz i ∨ S.Y.hi i ≤ a.toNat) {j : Nat} (hj : j < 17) : Ap a (K.eaX m0 j) := by
  have := h.eaL hj; have := h.rsp; have := h.hi
  have : 8 ≤ no j ∧ no j ≤ 152 := by unfold no; split <;> (try split) <;> omega
  unfold Ap; omega
theorem farW (h : Now S K d i m0) {n : Nat} {a : UInt64} (e : (K.wl S.gs (S.Y.fs i))[n]? = some a) (n0 : n ∉ [59, 9, 7, 6, 44, 45, 10, 2]) : Mvmproof.read64 (K.M1 d m0) a = Mvmproof.read64 m0.mem a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n0
  have f := h.wlF e n0.1
  refine h.far f.l fun j hj => ?_
  by_cases c : j < 17
  · exact h.apS (f.side h) c
  · refine pw_ix (h.s.pw i) e (h.eaH (by omega) (by omega)) ?_
    rcases (by omega : j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0.2.1
    · exact n0.2.2.1
    · exact n0.2.2.2.1
    · exact n0.2.2.2.2.1
    · exact n0.2.2.2.2.2.1
    · exact n0.2.2.2.2.2.2.1
    · exact n0.2.2.2.2.2.2.2
theorem farO (h : Now S K d i m0) {a : UInt64} (o : Oth S K i a) : Mvmproof.read64 (K.M1 d m0) a = Mvmproof.read64 m0.mem a := by
  obtain ⟨f, q⟩ := h.s.oth i a o
  refine h.far f.l fun j hj => ?_
  by_cases c : j < 17
  · exact h.apS (f.side h) c
  · exact q _ (List.mem_of_getElem? (h.eaH (by omega) (by omega)))
theorem cst (h : Now S K d i m0) {a v : UInt64} (c : K.Cst a v) : Mvmproof.read64 m0.mem a = v :=
  (read64_agree fun k hk => h.c.st _ (c.1 k hk)).trans c.2

/-! ## What the collector finds in its words -/

theorem v (h : Now S K d i m0) {a w : UInt64} (hm : (a, w) ∈ [((0x10000DA8 : UInt64), K.pg), (S.gs + 16, 0), (0x10000EF0, 0), (0x10000F08, 0), (K.tb + 248, K.sn), (K.tb + 88, K.cb), (K.cb + 48128, UInt64.ofNat K.la), (0x10000050, UInt64.ofNat K.n), (K.pg + 0x130c8, 0), (K.tb + 96, K.nc),
    (0x10000CC8, 0), (0x100050D0, S.ct), (0x10000D60, K.d60), (0x10000068, 0)]) : Mvmproof.read64 (K.M1 d m0) a = w := by
  have c := h.cst (h.s.vs _ hm)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h.farW (n := 46) rfl (by decide)).trans c
  · exact (h.farW (n := 48) rfl (by decide)).trans c
  · exact (h.farW (n := 49) rfl (by decide)).trans c
  · exact (h.farW (n := 51) rfl (by decide)).trans c
  · exact (h.farW (n := 52) rfl (by decide)).trans c
  · exact (h.farW (n := 54) rfl (by decide)).trans c
  · exact (h.farW (n := 55) rfl (by decide)).trans c
  · exact (h.farW (n := 57) rfl (by decide)).trans c
  · exact (h.farW (n := 64) rfl (by decide)).trans c
  all_goals exact (h.farO (.low (by simp))).trans c

end Now
end
end Mvmproof.Co
