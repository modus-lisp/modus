import Mvmproof.Proofs.CoSwitch

/-!
# The words a switch writes

`coroutine-transfer` and `%co-enter` together write seventeen words before they leave.  Here: which words of the control page
they are, and what the ones that matter to the others hold then.
-/
namespace Mvmproof.Co
variable [Gca] [Hosted]
open Mvmproof

/-- Words written one after another. -/
def wrs : List (UInt64 × UInt64) → (Nat → UInt8) → Nat → UInt8
  | [], M => M
  | (a, v) :: l, M => wrs l (writeN M a v 8)

theorem wrs_rd {a : UInt64} : ∀ {l : List (UInt64 × UInt64)} {M : Nat → UInt8}, (∀ q ∈ l, Dj q.1 a) → readZ (wrs l M) a 8 = readZ M a 8
  | [], _, _ => rfl
  | (b, v) :: l, M, h => by
    rw [wrs, wrs_rd fun q hq => h q (List.mem_cons_of_mem _ hq), readZ_8, readZ_8]
    exact read64_write64_dj _ _ (h _ (List.mem_cons_self ..))
theorem wrs_app : ∀ {l l' : List (UInt64 × UInt64)} {M : Nat → UInt8}, wrs (l ++ l') M = wrs l' (wrs l M)
  | [], _, _ => rfl
  | (_, _) :: l, _, _ => by rw [List.cons_append, wrs, wrs, wrs_app]
theorem wrs_set {a v : UInt64} {l l' : List (UInt64 × UInt64)} {M : Nat → UInt8} (h : ∀ q ∈ l', Dj q.1 a) : readZ (wrs (l ++ (a, v) :: l') M) a 8 = v := by
  rw [wrs_app, wrs, wrs_rd h, readZ_8]; exact read64_write64 _ _ _
theorem wrs_in {W : UInt64 → Prop} {y : UInt64} (hy : ¬ W y) : ∀ {l : List (UInt64 × UInt64)} {M : Nat → UInt8}, (∀ q ∈ l, In8 W q.1) → wrs l M y.toNat = M y.toNat
  | [], _, _ => rfl
  | (b, v) :: l, M, h => by
    rw [wrs, wrs_in hy fun q hq => h q (List.mem_cons_of_mem _ hq), writeN_in (h _ (List.mem_cons_self ..)) hy]

/-- What `x` writes to park itself on the way to `y`; and what is written to enter `y`. -/
def trA (G : Gc) (p : Gp) (x y v sp bp ip : UInt64) : List (UInt64 × UInt64) :=
  [(p.c2 + 7, v), (G.last y, shrW x 1), (G.save x, sp), (G.save x + 0x18, G.save x), (G.save x + 0x38, bp), (G.save x + 0x28, ip),
   (shrW (G.scan x + 16) 1, sp), (shrW (G.scan x + 32) 1, G.top x), (shrW (G.scan x + 48) 1, shrW (G.dlt x) 1), (shrW (G.scan x + 64) 1, 0), (shrW (G.scan x) 1, 1)]
def trB (G : Gc) (y : UInt64) : List (UInt64 × UInt64) :=
  [(G.rtop, shrW (shlW (G.top y) 1) 1), (mtop, shrW (shlW (G.top y) 1) 1), (G.rwin, shrW (G.dlt y) 1), (G.cur, shrW y 1), (shrW (G.scan y) 1, 0), (schedLock, 0)]

/-- Memory when `y` is entered. -/
def left (G : Gc) (p : Gp) (x y v sp bp ip : UInt64) (M : Nat → UInt8) : Nat → UInt8 := wrs (trA G p x y v sp bp ip ++ trB G y) M

theorem left_eq {G : Gc} {p : Gp} {x y v sp bp ip : UInt64} {M : Nat → UInt8} :
    left G p x y v sp bp ip M = Mvmproof.write64 (enter2 G y (enter1 G y (gone G p x y v sp bp ip M))) schedLock 0 := rfl

/-- The words that are not in the control page are apart from it, and from the value in flight. -/
structure Clr (G : Gc) (c2 : UInt64) : Prop where
  cp : ∀ a ∈ [G.rtop, G.rwin, mtop, schedLock, c2 + 7], (a.toNat + 8 ≤ G.c.toNat / 2 ∨ G.c.toNat / 2 + 11264 ≤ a.toNat) ∧ a.toNat + 8 ≤ 2 ^ 64
  v : ∀ a ∈ [G.rtop, G.rwin, mtop, schedLock], a.toNat + 8 ≤ (c2 + 7).toNat ∨ (c2 + 7).toNat + 8 ≤ a.toNat
  /-- the thread's word for its stack's top is none of the other three -/
  r : ∀ a ∈ [G.rwin, mtop, schedLock], a.toNat + 8 ≤ G.rtop.toNat ∨ G.rtop.toNat + 8 ≤ a.toNat

/-- `a` is the number `m` (a structure, so that `omega` does not look inside `a`). -/
structure IsAt (a : UInt64) (m : Nat) : Prop where
  eq : a.toNat = m
theorem IsAt.dj {a b : UInt64} {m l : Nat} (ha : IsAt a m) (hb : IsAt b l) (h : m + 8 ≤ 2 ^ 64 ∧ l + 8 ≤ 2 ^ 64 ∧ (m + 8 ≤ l ∨ l + 8 ≤ m)) : Dj a b :=
  dj_nat (by rw [ha.eq]; exact h.1) (by rw [hb.eq]; exact h.2.1) (by rw [ha.eq, hb.eq]; exact h.2.2)
theorem Clr.dj {G : Gc} {c2 : UInt64} (hf : Clr G c2) (c3 : G.c.toNat < 2 ^ 48) : ∀ a ∈ [G.rtop, G.rwin, mtop, schedLock, c2 + 7], ∀ b : UInt64,
    G.c.toNat / 2 ≤ b.toNat → b.toNat + 8 ≤ G.c.toNat / 2 + 11264 → Dj a b := by
  intro a ha b h1 h2
  obtain ⟨q1, q2⟩ := hf.cp a ha
  have h3 : b.toNat + 8 ≤ 2 ^ 64 := by omega
  refine dj_nat q2 h3 ?_
  generalize G.c.toNat / 2 = n at *
  rcases q1 with q | q
  · exact .inl (Nat.le_trans q h1)
  · exact .inr (Nat.le_trans h2 q)
theorem Clr.at {G : Gc} {c2 : UInt64} (hf : Clr G c2) (c3 : G.c.toNat < 2 ^ 48) {a : UInt64} (ha : a ∈ [G.rtop, G.rwin, mtop, schedLock, c2 + 7]) {b : UInt64} {m : Nat} (hb : IsAt b m)
    (h : G.c.toNat / 2 ≤ m ∧ m + 8 ≤ G.c.toNat / 2 + 11264) : Dj a b := hf.dj c3 a ha b (by rw [hb.eq]; exact h.1) (by rw [hb.eq]; exact h.2)
theorem Clr.djv {G : Gc} {c2 : UInt64} (hf : Clr G c2) : ∀ a ∈ [G.rtop, G.rwin, mtop, schedLock], Dj a (c2 + 7) := fun a ha =>
  dj_nat (hf.cp a (List.mem_append_left [c2 + 7] ha)).2 (hf.cp (c2 + 7) (List.mem_append_right [G.rtop, G.rwin, mtop, schedLock] (List.mem_singleton_self _))).2 (hf.v a ha)
theorem Clr.djr {G : Gc} {c2 : UInt64} (hf : Clr G c2) : ∀ a ∈ [G.rwin, mtop, schedLock], Dj a G.rtop := fun a ha =>
  dj_nat (hf.cp a (List.mem_cons_of_mem _ (List.mem_append_left [c2 + 7] ha))).2 (hf.cp G.rtop (List.mem_cons_self ..)).2 (hf.r a ha)

/-- Where the words are. -/
theorem cpAt {G : Gc} (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) {x : UInt64} (hx : IdOk x) :
    IsAt (G.save x) (G.c.toNat / 2 + 64 * (x.toNat / 2) + 256) ∧ IsAt (G.save x + 0x18) (G.c.toNat / 2 + 64 * (x.toNat / 2) + 280) ∧
    IsAt (G.save x + 0x38) (G.c.toNat / 2 + 64 * (x.toNat / 2) + 312) ∧ IsAt (G.save x + 0x28) (G.c.toNat / 2 + 64 * (x.toNat / 2) + 296) ∧
    IsAt (G.last x) (G.c.toNat / 2 + 8 * (x.toNat / 2) + 10752) ∧ IsAt (G.state x) (G.c.toNat / 2 + 8 * (x.toNat / 2) + 10240) ∧ IsAt G.cur (G.c.toNat / 2 + 8) ∧
    IsAt (shrW (G.scan x) 1) (G.c.toNat / 2 + 48 * (x.toNat / 2) + 5120) ∧ IsAt (shrW (G.scan x + 16) 1) (G.c.toNat / 2 + 48 * (x.toNat / 2) + 5128) ∧
    IsAt (shrW (G.scan x + 32) 1) (G.c.toNat / 2 + 48 * (x.toNat / 2) + 5136) ∧ IsAt (shrW (G.scan x + 48) 1) (G.c.toNat / 2 + 48 * (x.toNat / 2) + 5144) ∧
    IsAt (shrW (G.scan x + 64) 1) (G.c.toNat / 2 + 48 * (x.toNat / 2) + 5152) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨c1, c2, c3⟩ := hc
  obtain ⟨-, -, -, -, -, -, s⟩ := lin (k := 128) (d := 512) h1 h2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, -, l⟩ := lin (k := 16) (d := 21504) h1 h2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, -, t⟩ := lin (k := 16) (d := 20480) h1 h2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, -, n⟩ := lin (k := 96) (d := 10240) h1 h2 (by decide) (by decide) (by decide) (by decide)
  simp only [UInt64.reduceToNat] at s l t n
  have s' : (G.save x).toNat = G.c.toNat / 2 + 64 * (x.toNat / 2) + 256 := by unfold Gc.save; rw [nt_shr1, nt_add (by omega)]; omega
  have n' : (G.scan x).toNat = G.c.toNat + (x.toNat / 2 * 96 + 10240) := by unfold Gc.scan; rw [nt_add (by omega)]; omega
  have o : ∀ (a : UInt64) (k : UInt64), a.toNat < 2 ^ 50 → k.toNat < 2 ^ 10 → (a + k).toNat = a.toNat + k.toNat := fun a k h1 h2 => nt_add (by omega)
  refine ⟨⟨s'⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rw [o _ _ (by omega) (by decide), s']; rfl
  · rw [o _ _ (by omega) (by decide), s']; rfl
  · rw [o _ _ (by omega) (by decide), s']; rfl
  · unfold Gc.last; rw [nt_shr1, nt_add (by omega)]; omega
  · unfold Gc.state; rw [nt_shr1, nt_add (by omega)]; omega
  · unfold Gc.cur; rw [nt_shr1, o _ _ (by omega) (by decide)]; show (G.c.toNat + 16) / 2 = _; omega
  · rw [nt_shr1, n']; omega
  · rw [nt_shr1, o _ _ (by omega) (by decide), n']; show (_ + 16) / 2 = _; omega
  · rw [nt_shr1, o _ _ (by omega) (by decide), n']; show (_ + 32) / 2 = _; omega
  · rw [nt_shr1, o _ _ (by omega) (by decide), n']; show (_ + 48) / 2 = _; omega
  · rw [nt_shr1, o _ _ (by omega) (by decide), n']; show (_ + 64) / 2 = _; omega

/-- The words of the entry of `x` in the table the collector scans the waiting stacks by. -/
def Gc.Tw (G : Gc) (x a : UInt64) : Prop := a = shrW (G.scan x) 1 ∨ ∃ o ∈ [(16 : UInt64), 32, 48, 64], a = shrW (G.scan x + o) 1
theorem Gc.Tw.at {G : Gc} (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) {x a : UInt64} (hx : IdOk x) (h : G.Tw x a) : ∃ t, IsAt a (G.c.toNat / 2 + 48 * (x.toNat / 2) + 5120 + t) ∧ t ≤ 32 := by
  obtain ⟨-, -, -, -, -, -, -, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  rcases h with rfl | ⟨o, ho, rfl⟩
  · exact ⟨0, a8, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact ⟨8, a9, by decide⟩
    · exact ⟨16, a10, by decide⟩
    · exact ⟨24, a11, by decide⟩
    · exact ⟨32, a12, by decide⟩

section
variable {G : Gc} {p : Gp} {x y v sp bp ip : UInt64} {M : Nat → UInt8}

/-! What the words hold then. -/
theorem left_st (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) :
    ∀ k, IdOk k → readZ (left G p x y v sp bp ip M) (G.state k) 8 = readZ M (G.state k) 8 := by
  intro k hk
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2
  obtain ⟨-, -, -, -, -, c6, -⟩ := cpAt hc hk
  have k2 := hk.2
  refine wrs_rd ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.at c3 (by simp) c6 (by omega),
    b5.dj c6 (by omega),
    a1.dj c6 (by omega),
    a2.dj c6 (by omega),
    a3.dj c6 (by omega),
    a4.dj c6 (by omega),
    a9.dj c6 (by omega),
    a10.dj c6 (by omega),
    a11.dj c6 (by omega),
    a12.dj c6 (by omega),
    a8.dj c6 (by omega),
    hf.at c3 (by simp) c6 (by omega),
    hf.at c3 (by simp) c6 (by omega),
    hf.at c3 (by simp) c6 (by omega),
    a7.dj c6 (by omega),
    b8.dj c6 (by omega),
    hf.at c3 (by simp) c6 (by omega)⟩

theorem left_oth (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) :
    ∀ k, IdOk k → k ≠ x → ∀ o ∈ [(0 : UInt64), 0x18, 0x38, 0x28], readZ (left G p x y v sp bp ip M) (G.save k + o) 8 = readZ M (G.save k + o) 8 := by
  intro k hk hn o ho
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2
  obtain ⟨c1, c2, c4, c5, -⟩ := cpAt hc hk
  have k2 := hk.2
  have ne : k.toNat / 2 ≠ x.toNat / 2 := by have k1 := hk.1; have x1 := hx.1; have : k.toNat ≠ x.toNat := fun h => hn (u64_eq h); omega
  obtain ⟨t, c, t2⟩ : ∃ t, IsAt (G.save k + o) (G.c.toNat / 2 + 64 * (k.toNat / 2) + 256 + t) ∧ t ≤ 56 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact ⟨0, ⟨by rw [UInt64.add_zero]; exact c1.eq⟩, by decide⟩
    · exact ⟨24, c2, by decide⟩
    · exact ⟨56, c4, by decide⟩
    · exact ⟨40, c5, by decide⟩
  refine wrs_rd ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.at c3 (by simp) c (by omega),
    b5.dj c (by omega),
    a1.dj c (by omega),
    a2.dj c (by omega),
    a3.dj c (by omega),
    a4.dj c (by omega),
    a9.dj c (by omega),
    a10.dj c (by omega),
    a11.dj c (by omega),
    a12.dj c (by omega),
    a8.dj c (by omega),
    hf.at c3 (by simp) c (by omega),
    hf.at c3 (by simp) c (by omega),
    hf.at c3 (by simp) c (by omega),
    a7.dj c (by omega),
    b8.dj c (by omega),
    hf.at c3 (by simp) c (by omega)⟩

theorem left_sp (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) :
    readZ (left G p x y v sp bp ip M) (G.save x) 8 = sp := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := (trA G p x y v sp bp ip).take 2) (l' := (trA G p x y v sp bp ip).drop 3 ++ trB G y) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨a2.dj a1 (by omega),
    a3.dj a1 (by omega),
    a4.dj a1 (by omega),
    a9.dj a1 (by omega),
    a10.dj a1 (by omega),
    a11.dj a1 (by omega),
    a12.dj a1 (by omega),
    a8.dj a1 (by omega),
    hf.at c3 (by simp) a1 (by omega),
    hf.at c3 (by simp) a1 (by omega),
    hf.at c3 (by simp) a1 (by omega),
    a7.dj a1 (by omega),
    b8.dj a1 (by omega),
    hf.at c3 (by simp) a1 (by omega)⟩

theorem left_bp (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) :
    readZ (left G p x y v sp bp ip M) (G.save x + 0x38) 8 = bp := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := (trA G p x y v sp bp ip).take 4) (l' := (trA G p x y v sp bp ip).drop 5 ++ trB G y) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨a4.dj a3 (by omega),
    a9.dj a3 (by omega),
    a10.dj a3 (by omega),
    a11.dj a3 (by omega),
    a12.dj a3 (by omega),
    a8.dj a3 (by omega),
    hf.at c3 (by simp) a3 (by omega),
    hf.at c3 (by simp) a3 (by omega),
    hf.at c3 (by simp) a3 (by omega),
    a7.dj a3 (by omega),
    b8.dj a3 (by omega),
    hf.at c3 (by simp) a3 (by omega)⟩

theorem left_ip (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) :
    readZ (left G p x y v sp bp ip M) (G.save x + 0x28) 8 = ip := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := (trA G p x y v sp bp ip).take 5) (l' := (trA G p x y v sp bp ip).drop 6 ++ trB G y) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨a9.dj a4 (by omega),
    a10.dj a4 (by omega),
    a11.dj a4 (by omega),
    a12.dj a4 (by omega),
    a8.dj a4 (by omega),
    hf.at c3 (by simp) a4 (by omega),
    hf.at c3 (by simp) a4 (by omega),
    hf.at c3 (by simp) a4 (by omega),
    a7.dj a4 (by omega),
    b8.dj a4 (by omega),
    hf.at c3 (by simp) a4 (by omega)⟩

theorem left_cur (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) :
    readZ (left G p x y v sp bp ip M) G.cur 8 = shrW y 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := (trA G p x y v sp bp ip) ++ (trB G y).take 3) (l' := (trB G y).drop 4) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨b8.dj a7 (by omega),
    hf.at c3 (by simp) a7 (by omega)⟩

/-- The thread's word for the top of its stack: that of `y`'s. -/
theorem left_rtop (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hy : IdOk y) :
    readZ (left G p x y v sp bp ip M) G.rtop 8 = shrW (shlW (G.top y) 1) 1 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := trA G p x y v sp bp ip) (l' := (trB G y).drop 1) ?_
  simp only [trB, List.drop, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.djr _ (by simp), hf.djr _ (by simp), (hf.at c3 (by simp) b7 (by omega)).symm, (hf.at c3 (by simp) b8 (by omega)).symm, hf.djr _ (by simp)⟩

theorem left_v (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) :
    readZ (left G p x y v sp bp ip M) (p.c2 + 7) 8 = v := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2
  refine wrs_set (l := []) (l' := (trA G p x y v sp bp ip).drop 1 ++ trB G y) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨(hf.at c3 (by simp) b5 (by omega)).symm,
    (hf.at c3 (by simp) a1 (by omega)).symm,
    (hf.at c3 (by simp) a2 (by omega)).symm,
    (hf.at c3 (by simp) a3 (by omega)).symm,
    (hf.at c3 (by simp) a4 (by omega)).symm,
    (hf.at c3 (by simp) a9 (by omega)).symm,
    (hf.at c3 (by simp) a10 (by omega)).symm,
    (hf.at c3 (by simp) a11 (by omega)).symm,
    (hf.at c3 (by simp) a12 (by omega)).symm,
    (hf.at c3 (by simp) a8 (by omega)).symm,
    hf.djv _ (by simp),
    hf.djv _ (by simp),
    hf.djv _ (by simp),
    (hf.at c3 (by simp) a7 (by omega)).symm,
    (hf.at c3 (by simp) b8 (by omega)).symm,
    hf.djv _ (by simp)⟩

theorem id_ne {x y : UInt64} (hx : IdOk x) (hy : IdOk y) (h : y ≠ x) : y.toNat / 2 ≠ x.toNat / 2 := fun e =>
  h (u64_eq (by have := hx.1; have := hy.1; omega))

/-- The parked one's entry in the collector's table: the flag and the stack pointer. -/
theorem left_fl (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) (hn : y ≠ x) :
    readZ (left G p x y v sp bp ip M) (shrW (G.scan x) 1) 8 = 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2; have ne := id_ne hx hy hn
  refine wrs_set (l := (trA G p x y v sp bp ip).take 10) (l' := trB G y) ?_
  simp only [trB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.at c3 (by simp) a8 (by omega), hf.at c3 (by simp) a8 (by omega), hf.at c3 (by simp) a8 (by omega), a7.dj a8 (by omega), b8.dj a8 (by omega), hf.at c3 (by simp) a8 (by omega)⟩
theorem left_ss (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) (hn : y ≠ x) :
    readZ (left G p x y v sp bp ip M) (shrW (G.scan x + 16) 1) 8 = sp := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2; have ne := id_ne hx hy hn
  refine wrs_set (l := (trA G p x y v sp bp ip).take 6) (l' := (trA G p x y v sp bp ip).drop 7 ++ trB G y) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨a10.dj a9 (by omega), a11.dj a9 (by omega), a12.dj a9 (by omega), a8.dj a9 (by omega),
    hf.at c3 (by simp) a9 (by omega), hf.at c3 (by simp) a9 (by omega), hf.at c3 (by simp) a9 (by omega), a7.dj a9 (by omega), b8.dj a9 (by omega), hf.at c3 (by simp) a9 (by omega)⟩
theorem left_tp (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) (hn : y ≠ x) :
    readZ (left G p x y v sp bp ip M) (shrW (G.scan x + 32) 1) 8 = G.top x := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2; have ne := id_ne hx hy hn
  refine wrs_set (l := (trA G p x y v sp bp ip).take 7) (l' := (trA G p x y v sp bp ip).drop 8 ++ trB G y) ?_
  simp only [trA, trB, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨a11.dj a10 (by omega), a12.dj a10 (by omega), a8.dj a10 (by omega),
    hf.at c3 (by simp) a10 (by omega), hf.at c3 (by simp) a10 (by omega), hf.at c3 (by simp) a10 (by omega), a7.dj a10 (by omega), b8.dj a10 (by omega), hf.at c3 (by simp) a10 (by omega)⟩
/-- The entry of one who neither leaves nor is entered. -/
theorem left_scan (hc : G.c.toNat % 2 = 0 ∧ 2 ^ 17 ≤ G.c.toNat ∧ G.c.toNat < 2 ^ 48) (hf : Clr G p.c2) (hx : IdOk x) (hy : IdOk y) {k : UInt64} (hk : IdOk k) (nx : k ≠ x) (ny : k ≠ y) {a : UInt64}
    (ha : G.Tw k a) : readZ (left G p x y v sp bp ip M) a 8 = readZ M a 8 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cpAt hc hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := cpAt hc hy
  have x2 := hx.2; have y2 := hy.2; have c3 := hc.2.2; have k2 := hk.2
  have n1 := id_ne hx hk nx; have n2 := id_ne hy hk ny
  obtain ⟨t, c, t2⟩ := ha.at hc hk
  refine wrs_rd ?_
  simp only [trA, trB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hf.at c3 (by simp) c (by omega), b5.dj c (by omega), a1.dj c (by omega), a2.dj c (by omega), a3.dj c (by omega), a4.dj c (by omega),
    a9.dj c (by omega), a10.dj c (by omega), a11.dj c (by omega), a12.dj c (by omega), a8.dj c (by omega),
    hf.at c3 (by simp) c (by omega), hf.at c3 (by simp) c (by omega), hf.at c3 (by simp) c (by omega), a7.dj c (by omega), b8.dj c (by omega), hf.at c3 (by simp) c (by omega)⟩

end
end Mvmproof.Co
