import A64proof.Proofs.CollStopExBase

/-!
# The example's memory is as `call_stopped` asks
-/
namespace A64proof.Gcr.UseS
open Mvmproof A64proof A64proof.Gcr
open A64proof.Gcr.Use (mm pad sp κ)
attribute [local instance] anyLoc

theorem ok : G.Ok where
  bm := ⟨by decide, by decide, by decide, by decide⟩
  cov y h := by simp only [Geo.H, G, Use.G] at h ⊢; omega
  heap y h := by simp only [Geo.H, Low, Bm.In, Bm.len, G, Use.G] at h ⊢; omega
  low y h := by simp only [Low, Bm.In, Bm.len, G, Use.G] at h ⊢; omega
  ft := by dc
  fl := by dc
  tl := by dc
  al := by dc
  ne := by dc
  lim := by dc

theorem kw {a : UInt64} (h : ∃ p ∈ kl, p.1 ≤ a.toNat ∧ a.toNat + 8 ≤ p.1 + p.2) : C.Kw a := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := (by dc : ∀ p ∈ kl, p.1 + p.2 < 2 ^ 63) p hp
  intro i hi
  have e := an (a := a.toNat) (i := i) (by omega)
  rw [UInt64.ofNat_toNat] at e
  exact ⟨p, hp, by rw [e]; omega, by rw [e]; omega⟩

/-- A word more in the list is a word written. -/
theorem mm_cons {l : List (Nat × Nat)} {a v : Nat} (ha : a + 8 ≤ 2 ^ 63) (hv : v < 2 ^ 64) : mm ((a, v) :: l) = write64 (mm l) (UInt64.ofNat a) (UInt64.ofNat v) := by
  funext y
  have ea : (UInt64.ofNat a).toNat = a := on (by omega)
  by_cases h : a ≤ y ∧ y < a + 8
  · have s : (UInt64.ofNat y - UInt64.ofNat a).toNat = y - a := subN (on (by omega)) ea h.1
    have e1 : mm ((a, v) :: l) y = UInt8.ofNat (v / 256 ^ (y - a)) := by unfold mm; rw [List.find?_cons_of_pos (by exact decide_eq_true h)]
    unfold write64
    rw [e1, if_pos ⟨by omega, by omega⟩]
    have hj : y - a < 8 := by omega
    have e : UInt64.ofNat y - UInt64.ofNat a = UInt64.ofNat (y - a) := UInt64.toNat_inj.mp (s.trans (on (by omega)).symm)
    rw [e]
    generalize y - a = j at hj
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, on hv, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    have : (8 * UInt64.ofNat j).toNat % 64 = 8 * j := by revert j; decide
    rw [this, show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  · rw [wr_out (by omega) (by unfold Bw; rw [ea]; exact h)]
    unfold mm; rw [List.find?_cons_of_neg (by simpa using h)]

theorem mem : C.M0 = C.sm ac m.mem N := by
  unfold Rcx.sm
  rw [ite_eq_left (by dc : Rcx.arU ac m.mem)]
  show mm (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: (nw ++ ws)) = _
  rw [mm_cons (by dc) (by dc), mm_cons (by dc) (by dc), mm_cons (by dc) (by dc), mm_cons (by dc) (by dc), mm_cons (by dc) (by dc), mm_cons (by dc) (by dc), mm_cons (by dc) (by dc), mm_cons (by dc) (by dc), mm_cons (by dc) (by dc)]
  unfold Rcx.sC Rcx.sK Rcx.sB Rcx.sA
  rw [show C.sa ac 0 = UInt64.ofNat sp by dc, show C.sa ac 1 = UInt64.ofNat (sp + 8) by dc, show C.sa ac 2 = UInt64.ofNat 0x10000FC8 by dc, show C.sa ac 3 = UInt64.ofNat (sp + 16) by dc,
    show C.sa ac 4 = UInt64.ofNat (sp + 24) by dc, show C.sa ac 5 = UInt64.ofNat 0x300130C0 by dc, show C.sa ac 6 = UInt64.ofNat 0x30013088 by dc, show C.sa ac 7 = UInt64.ofNat 0x30013080 by dc,
    show C.da + 0x13000 = UInt64.ofNat tbN by dc, show C.tok = UInt64.ofNat 2 by dc, show read64 m.mem (ac + 0xBC00) = UInt64.ofNat 0x2070000000 by dc, show read64 m.mem (ac + 0xBC08) = UInt64.ofNat 0x2070010000 by dc]
  rfl

/-! ## The heap -/

theorem nzb {l : List (Nat × Nat)} {a j : Nat} (h : (mm l a).toNat.testBit j = true) : ∃ p ∈ l, p.1 ≤ a ∧ a < p.1 + 8 := @Use.nzb ⟨false⟩ l a j h

/-- The words among the marks. -/
theorem wsb : ∀ p ∈ sw ++ (nw ++ ws), p.1 + 8 ≤ 0x2071071000 ∨ 0x2073100000 ≤ p.1 ∨ p.1 = 0x2071071018 ∨ p.1 = 0x2072055018 ∨ p.1 = 0x2071E70FF8 ∨ p.1 = 0x2071E80FF8 ∨ p.1 = 0x2071770FF0 ∨ p.1 = 0x2072754FF0 := by dc

theorem sta {x : Nat} {k : Bool} (h : Sta G M x k) : (x = 0x2000001000 ∧ k = true) ∨ (x = 0x2000001010 ∧ k = false) ∨ (x = 0x2000001030 ∧ k = false) ∨ (x = 0x2000001050 ∧ k = true) ∨ (x = 0x2070000000 ∧ k = false) ∨ (x = 0x2037FFFFF0 ∧ k = true) := by
  have src : (0x2000000400 ≤ x ∧ x < 0x2038000000) ∨ (0x2070000000 ≤ x ∧ x < 0x2070010000) := by
    have := h.src; unfold Geo.F at this; simp only [G, Use.G] at this; omega
  have al := h.al
  have s : (M (0x2071071000 + (x - 0x2000000400) / 16 / 8)).toNat.testBit ((x - 0x2000000400) / 16 % 8) = true := h.start
  have e : (0x2071071018 ≤ 0x2071071000 + (x - 0x2000000400) / 16 / 8 ∧ 0x2071071000 + (x - 0x2000000400) / 16 / 8 < 0x2071071020) ∨
      (0x2071E70FF8 ≤ 0x2071071000 + (x - 0x2000000400) / 16 / 8 ∧ 0x2071071000 + (x - 0x2000000400) / 16 / 8 < 0x2071E71000) ∨
      (0x2071770FF0 ≤ 0x2071071000 + (x - 0x2000000400) / 16 / 8 ∧ 0x2071071000 + (x - 0x2000000400) / 16 / 8 < 0x2071770FF8) := by
    obtain ⟨p, hp, q⟩ := nzb s
    have := wsb p hp; omega
  have hx : x = 0x2000001000 ∨ x = 0x2000001010 ∨ x = 0x2000001030 ∨ x = 0x2000001050 ∨ x = 0x2070000000 ∨ x = 0x2037FFFFF0 := by
    rcases e with e | e | e
    · have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x2071071018 + j)).toNat.testBit b = true → j = 0 ∧ (b ≤ 1 ∨ b = 3 ∨ b = 5) := by dc
      have := t ((x - 0x2000000400) / 16 / 8 - 0x18) (by omega) ((x - 0x2000000400) / 16 % 8) (by omega) (by rw [show 0x2071071018 + ((x - 0x2000000400) / 16 / 8 - 0x18) = 0x2071071000 + (x - 0x2000000400) / 16 / 8 by omega]; exact s)
      omega
    · have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x2071E70FF8 + j)).toNat.testBit b = true → j = 0 ∧ b = 0 := by dc
      have := t ((x - 0x2000000400) / 16 / 8 - 0xDFFFF8) (by omega) ((x - 0x2000000400) / 16 % 8) (by omega) (by rw [show 0x2071E70FF8 + ((x - 0x2000000400) / 16 / 8 - 0xDFFFF8) = 0x2071071000 + (x - 0x2000000400) / 16 / 8 by omega]; exact s)
      omega
    · have t : ∀ j, j < 8 → ∀ b, b < 8 → (M (0x2071770FF0 + j)).toNat.testBit b = true → j = 7 ∧ b = 7 := by dc
      have := t ((x - 0x2000000400) / 16 / 8 - 0x6FFFF0) (by omega) ((x - 0x2000000400) / 16 % 8) (by omega) (by rw [show 0x2071770FF0 + ((x - 0x2000000400) / 16 / 8 - 0x6FFFF0) = 0x2071071000 + (x - 0x2000000400) / 16 / 8 by omega]; exact s)
      omega
  have hk := h.kind
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, hk.symm.trans (by dc)⟩
  · exact .inr (.inl ⟨rfl, hk.symm.trans (by dc)⟩)
  · exact .inr (.inr (.inl ⟨rfl, hk.symm.trans (by dc)⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, hk.symm.trans (by dc)⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hk.symm.trans (by dc)⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, hk.symm.trans (by dc)⟩))))

theorem z1 : szs M 0x2000001000 true = 16 := by dc
theorem z2 : szs M 0x2000001010 false = 32 := by dc
theorem z3 : szs M 0x2000001030 false = 32 := by dc
theorem z4 : szs M 0x2000001050 true = 16 := by dc
theorem z5 : szs M 0x2070000000 false = 32 := by dc
theorem z6 : szs M 0x2037FFFFF0 true = 16 := by dc

/-- The one that no one points to is not among those that can be got at; all others are. -/
theorem alive {x : Nat} {k : Bool} (h : Sta G M x k) (n : ¬ (x = 0x2037FFFFF0 ∧ k = true)) : G.live x := by
  rcases sta h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | q <;> first | exact absurd q n | (show _ ∈ lvl; decide)
/-- What can be got at has room: 128 bytes. -/
theorem fit (l : List (Nat × Bool)) (nd : l.Pairwise fun a b => a.1 ≠ b.1) (h : ∀ a ∈ l, Sta G M a.1 a.2 ∧ G.live a.1) : (l.map fun a => szs M a.1 a.2).sum ≤ G.te - G.ts := by
  refine Nat.le_trans (sum_sub _ l [(0x2000001000, true), (0x2000001010, false), (0x2000001030, false), (0x2000001050, true), (0x2070000000, false)] (nd.imp fun h e => h (congrArg _ e)) fun ⟨x, k⟩ ha => ?_) ?_
  · obtain ⟨s, v⟩ := h _ ha
    rcases sta s with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> cases e <;> cases e'
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact absurd (show 0x2037FFFFF0 ∈ lvl from v) (by decide)
  · simp only [List.map_cons, List.map_nil, z1, z2, z3, z4, z5]; decide
/-- All that there is has none. -/
theorem full : ¬ (0x2038000000 - G.lo) + (G.lb - G.la) ≤ G.te - G.ts := by decide

theorem wf : Wf G M 0x2038000000 where
  obj x k h := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [z1]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z2]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z3]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z4]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
    · rw [z5]; exact ⟨by decide, .inr ⟨by decide, by decide⟩⟩
    · rw [z6]; exact ⟨by decide, .inl ⟨by decide, by decide⟩⟩
  dj x k y j h h' ne := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases sta h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [z1, z2, z3, z4, z5, z6] <;> omega
  fw x k h e := by
    rcases sta h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd e (by dc)
  clr k z h1 h2 := by
    simp only [G, Use.G] at h1 h2
    cases e : bitAt M (G.base k) G.pb z with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨p, hp, q⟩ := nzb (show (M (G.base k + (z - 0x2000000400) / 16 / 8)).toNat.testBit ((z - 0x2000000400) / 16 % 8) = true from e)
      have hb : G.base k = 0x2071071000 ∨ G.base k = 0x2072055000 := by cases k; exact .inl rfl; exact .inr rfl
      have := wsb p hp; omega
  hi := by dc
  room := .inr fit
  lt := by dc
  cls x k i y j s v hi _ q := alive q.sta fun ⟨e, e'⟩ => by
    have q := q.eq
    rw [e, e'] at q
    have n : ∀ x ∈ lvl, ∀ i, i < 4 → (read64 M (UInt64.ofNat (x + 8 * i))).toNat ≠ 0x2037FFFFF0 + tg true := by dc
    refine n x v i ?_ q
    have v : x ∈ lvl := v
    rcases sta s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [z1, z2, z3, z4, z5, z6] at hi <;> omega

/-! ## Which the roots are -/

theorem act1 : ∀ k, k < 16 → C0.act k → k = 1 := by dc
theorem st0 : C0.st = sp := by dc

theorem oL {c : Nat} (h : C0.Oth PL [] c) : c ∈ [0x30100000, 0x30100008, 0x30100010, 0x30100018, 0x10200098, 0x10200C78, 0x2070800010, 0x2070800018] := by
  rcases h with ⟨k, hk, ha, h⟩ | ⟨j, hj, -, o, ho, i, hi, hs, rfl⟩ | ⟨⟨h, -⟩, -⟩
  · cases act1 k hk ha
    rcases h with ⟨i, rfl, h⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [show (C0.r (C0.rw_ 1 368)).toNat = 0x30100000 by dc] at h ⊢
      rw [show (C0.r (C0.rw_ 1 376)).toNat = 0x30100020 by dc] at h
      have : i < 4 := by omega
      exact (by dc : ∀ i, i < 4 → 0x30100000 + 8 * i ∈ [0x30100000, 0x30100008, 0x30100010, 0x30100018, 0x10200098, 0x10200C78, 0x2070800010, 0x2070800018]) i this
    · rw [show (C0.at_ (C0.win 1)).xn = 1 by dc] at hi
      cases Nat.lt_one_iff.mp hi; dc
    · rw [show (C0.at_ (C0.win 1)).hn = 1 by dc] at hi
      cases Nat.lt_one_iff.mp hi; dc
  · cases List.mem_singleton.mp ho
    have hi : 8 * i < 32 := hi
    have hi : i < 4 := by omega
    rcases hs with hs | ⟨-, h2, -⟩
    · exact absurd hs (by decide)
    · exact (by dc : ∀ i, i < 4 → 2 ≤ i → 0x2070800000 + 8 * i ∈ [0x30100000, 0x30100008, 0x30100010, 0x30100018, 0x10200098, 0x10200C78, 0x2070800010, 0x2070800018]) i hi h2
  · exact absurd h (by dc)

theorem wL {c : Nat} (h : C0.W c) : ∃ i, i < 40 ∧ c = sp + 8 * i := by
  obtain ⟨j, hj, rfl⟩ := h
  exact (by dc : ∀ j, j < 4 → ∃ i, i < 40 ∧ (UInt64.ofNat sp + UInt64.ofNat (24 + 8 * j)).toNat = sp + 8 * i) j hj

theorem dL {c : Nat} (h : C.D c) : c ∈ dl := by
  have own : ∀ i, i < 40 → sp + 8 * i ∈ dl := by dc
  rcases h with ⟨i, rfl, h2⟩ | h | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h | h
  · rw [st0] at h2 ⊢
    have h2 : sp + 8 * i < 0x7FFC736FC140 := h2
    exact own i (by unfold sp at h2; omega)
  · exact (by dc : ∀ c ∈ fixR, c ∈ dl) c h
  · rw [show C0.xn = 1 by dc] at hi
    cases Nat.lt_one_iff.mp hi; dc
  · rw [show C0.hn = 1 by dc] at hi
    cases Nat.lt_one_iff.mp hi; dc
  · obtain ⟨i, h1, rfl⟩ := wL h; exact own i h1
  · exact List.mem_append_right _ (oL h)
theorem dst {i : Nat} (h : i < 40) : C.D (sp + 8 * i) := .inl ⟨i, by rw [st0], by show sp + 8 * i < 0x7FFC736FC140; unfold sp; omega⟩
/-- A word of the frame that is not one of the collector's four. -/
theorem nW {i : Nat} (h : i < 3 ∨ 7 ≤ i) (h' : i < 40) : ¬ C.W (sp + 8 * i) := fun ⟨j, hj, e⟩ =>
  (by dc : ∀ i, i < 40 → (i < 3 ∨ 7 ≤ i) → ∀ j, j < 4 → sp + 8 * i ≠ (UInt64.ofNat sp + UInt64.ofNat (24 + 8 * j)).toNat) i h' h j hj e

theorem klr : ∀ p ∈ kl, (p.1 + p.2 ≤ 0x2000000400 ∨ 0x2073100000 ≤ p.1 ∨ (0x2070010000 ≤ p.1 ∧ p.1 + p.2 ≤ 0x2071000000)) ∧ p.1 + p.2 < 2 ^ 63 ∧ (p.1 + p.2 ≤ sp - 16 ∨ sp ≤ p.1) := by dc
theorem dlr : ∀ c ∈ dl, c % 8 = 0 ∧ (c + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ c ∨ (0x2070010000 ≤ c ∧ c + 8 ≤ 0x2071000000)) ∧ c + 8 < 2 ^ 63 ∧ (c + 8 ≤ sp - 16 ∨ sp ≤ c) := by dc
theorem dkl : ∀ c ∈ dl, ∀ p ∈ kl, c + 8 ≤ p.1 ∨ p.1 + p.2 ≤ c := by dc
theorem out {a : Nat} (h : a < 0x2000000400 ∨ 0x2073100000 ≤ a ∨ (0x2070010000 ≤ a ∧ a < 0x2071000000)) : ¬ G.H a ∧ ¬ G.In a := by
  constructor <;> intro q
  · simp only [Geo.H, G, Use.G] at q; omega
  · simp only [Bm.In, Bm.len, G, Use.G] at q; omega

/-! ## What the theorem asks -/

theorem ari : ∀ i : Nat, i < 16 → (arW M + i.toUInt64).toNat = 0x30013080 + i := by dc

theorem stk : G.Stk M sp where
  fit := by dc
  lt := by dc
  heap y h := by
    unfold SB sp at h
    have o := out (a := y) (by omega)
    exact ⟨o.1, o.2, by unfold Low; omega⟩
  arw i hi := by rw [ari i hi]; unfold SB sp; omega

theorem at_ : G.At M where
  ar := by rw [ite_eq_right (by dc)]; exact .inl ⟨by dc, by dc⟩
  arw i hi := by rw [ari i hi]; exact out (.inl (by omega))

theorem cok : C.Ok where
  ok := ok
  wf := wf
  stk := stk
  kp a h := by
    obtain ⟨p, hp, h1, h2⟩ := h
    have := klr p hp
    have o := out (a := a) (by omega)
    exact ⟨o.1, o.2, fun q => by have q : sp - 16 ≤ a ∧ a < sp := q; omega⟩
  rt c h := by
    have h := dL h
    have := dlr c h
    refine ⟨this.1, by omega, fun i hi => ?_⟩
    have o := out (a := c + i) (by omega)
    exact ⟨o.1, o.2, fun ⟨p, hp, q⟩ => by have := dkl c h p hp; omega, fun q => by have q : sp - 16 ≤ c + i ∧ c + i < sp := q; omega⟩
  k1 := kw (by dc)
  k2 := .inl (kw (by dc))
  k3 i hi := by
    show C.K (arW M + i.toUInt64).toNat
    rw [ari i hi]; exact ⟨(0x30013080, 16), by dc, by omega, by omega⟩
  lv c h x k q := alive q.sta fun ⟨e, e'⟩ => by
    have q := q.eq
    rw [e, e'] at q
    exact (by dc : ∀ c ∈ dl, (read64 M (UInt64.ofNat c)).toNat ≠ 0x2037FFFFF0 + tg true) c (dL h) q

theorem thr : C.Thr M := ⟨by dc, by dc, by dc, by dc, by dc⟩
theorem who : C.Who m := .inr ⟨⟨by dc, by dc, by dc, by dc, by dc⟩, by dc, by dc, by dc, by dc, by dc, by unfold Ap; dc⟩

theorem alb : C.Alb where
  ok := cok
  look := .inr thr
  kg i hi := by have := kw (a := 0x10000FF8) (by dc) i (by omega); exact this
  kr := kw (by dc)
  kt _ j hj := kw ((by dc : ∀ j, j < 3 → ∃ p ∈ kl, p.1 ≤ (C.xa j).toNat ∧ (C.xa j).toNat + 8 ≤ p.1 + p.2) j hj)
  ks := kw (by dc)
  kz := .inr ⟨dst (i := 2) (by dc), nW (i := 2) (by dc) (by dc)⟩
  dx c h := ⟨.inr (.inl h), fun w => by
    obtain ⟨i, h1, rfl⟩ := wL w; exact (by dc : ∀ i, i < 40 → sp + 8 * i ∉ fixR) i h1 h⟩
  kx := kw (by dc)
  kd _ := kw (by dc)
  kc _ := kw (by dc)
  ke _ := kw (by dc)
  ko := kw (by dc)
  old _ := by dc

theorem low {w : UInt64} (h : w.toNat < 0x2000000400) (x : Nat) (k : Bool) : ¬ Isp G M w x k := fun q => by
  have := q.eq; have := q.src; unfold Geo.F at this; simp only [G, Use.G] at this; omega

theorem als : C.Als PL [] where
  toAlb := alb
  lt := by dc
  ws _ := Iff.rfl
  f0 := ⟨.inr ⟨dst (i := 0) (by dc), nW (i := 0) (by dc) (by dc)⟩, by dc, low (by dc)⟩
  f1 := ⟨.inr ⟨dst (i := 1) (by dc), nW (i := 1) (by dc) (by dc)⟩, by dc, low (by dc)⟩
  f2 := ⟨by dc, low (by dc)⟩
  own := ⟨kw (by dc), by dc⟩
  rs k hk := kw ((by dc : ∀ k, k < 16 → ∃ p ∈ kl, p.1 ≤ (C.rw_ k 360).toNat ∧ (C.rw_ k 360).toNat + 8 ≤ p.1 + p.2) k hk)
  rc k hk ha := by
    cases act1 k hk ha
    exact ⟨kw (by dc), kw (by dc), kw (by dc), kw (by dc), fun _ => kw (by dc), fun _ => kw (by dc), fun _ => kw (by dc)⟩
  pn := ⟨kw (by dc), kw (by dc)⟩
  pk j hj := by
    rw [show C.np = 1 by dc] at hj
    cases Nat.lt_one_iff.mp hj
    refine ⟨kw (by dc), fun _ => ⟨kw (by dc), ⟨⟨by dc, by dc, by show (_ : Nat) = _; dc⟩, by dc, by dc, by dc, by dc, fun o ho _ => ?_, fun _ _ => id⟩⟩⟩
    cases List.mem_singleton.mp ho; exact kw (by dc)
  ak := ⟨kw (by dc), fun h => absurd h (by dc), fun h => absurd h.1 (by dc)⟩
  nw c h w := by
    obtain ⟨i, h1, rfl⟩ := wL w
    exact (by dc : ∀ i, i < 40 → sp + 8 * i ∉ [0x30100000, 0x30100008, 0x30100010, 0x30100018, 0x10200098, 0x10200C78, 0x2070800010, 0x2070800018]) i h1 (oL h)
  rt _ := Iff.rfl

theorem loc : C.Loc := ⟨by dc, by unfold Ap; dc⟩
theorem eas : ∀ i, i < 52 → (C.ea i).toNat + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ (C.ea i).toNat := by dc

theorem fin_ : C.Fin where
  loc := loc
  off i hi y h := by have := eas i hi; unfold Bw at h; exact (out (by omega)).2
  kw i h1 h2 h3 := kw ((by dc : ∀ i, i < 52 → 29 ≤ i → i ≠ 50 → ∃ p ∈ kl, p.1 ≤ (C.ea i).toNat ∧ (C.ea i).toNat + 8 ≤ p.1 + p.2) i h2 h1 h3)
  col := by dc
  od _ := by dc
  c88 _ := by dc
  c := by dc
  sz := by dc
  te := by dc
  cv := by dc
  b7 := by dc

theorem pg : C.Pg where
  fr i hi := by
    obtain ⟨j, h1, h0, h2⟩ := (by dc : ∀ i, i < 28 → ∃ j, j < 40 ∧ 7 ≤ j ∧ (C.ea i).toNat = sp + 8 * j) i hi
    rw [h2]; exact ⟨dst h1, nW (.inr h0) h1⟩
  al := by dc

theorem fas : ∀ i, i < 52 → (C.fa ac i).toNat + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ (C.fa ac i).toNat := by dc
theorem fs : C.Fs ac where
  lw := ⟨by dc, by dc, by unfold Ap; dc⟩
  ae := by unfold Ap; dc
  nh i hi y h := by have := fas i hi; unfold Bw at h; exact out (by omega)
  nd i hi c h := (by dc : ∀ i, i < 44 → ∀ c ∈ dl, c + 8 ≤ (C.fa ac i).toNat ∨ (C.fa ac i).toNat + 8 ≤ c) i hi c (dL h)
  first := rfl
  tab := by dc
  band := by dc
  flag := by dc
  bp := by dc
  wt := ⟨kw (by dc), by dc⟩
  ar _ := by dc

theorem sas : ∀ j, j < 8 → (C.sa ac j).toNat + 8 ≤ 0x2000000400 ∨ 0x2073100000 ≤ (C.sa ac j).toNat := by dc
theorem so : C.So ac where
  nh j hj y h := by have := sas j hj; unfold Bw at h; exact out (by omega)
  fr := by unfold Ap; dc
  rt j hj c h := (by dc : ∀ j, j < 8 → ∀ c ∈ dl, c = (C.sa ac j).toNat ∨ c + 8 ≤ (C.sa ac j).toNat ∨ (C.sa ac j).toNat + 8 ≤ c) j hj c (dL h)

theorem entB : EntB C m 1000 N where
  loc := loc
  em := by
    refine ⟨fun a h => ?_, by dc⟩
    show mm (nw ++ ws) a = mm ws a
    unfold mm
    rw [List.find?_append, show nw.find? (fun p => decide (p.1 ≤ a ∧ a < p.1 + 8)) = none from List.find?_eq_none.mpr fun p hp q => ?_]
    · rfl
    · have q := of_decide_eq_true q
      obtain ⟨i, h1, h2⟩ := (by dc : ∀ p ∈ nw, ∃ i, i < 40 ∧ (C.ea i).toNat = p.1) p hp
      exact h i h1 (by unfold Bw; omega)
  sp := by dc
  lt := by dc
  x18 := rfl
  fx := rfl
  who := who
  cnt := by dc
  sn := by dc
  ft := by dc
  old _ := by dc
  lo := by dc
  ts := by dc
  hi := by dc
  te := by dc
  sb := by dc
  pb := by dc
  b := by dc
  c := by dc

theorem stops : Stops C m 1000 ac N where
  toEntB := entB
  first := rfl
  tab := by dc
  band := by dc
  ln := by dc
  ap := by unfold Ap; dc
  ae := by unfold Ap; dc
  ea := by unfold Ap; dc
  still := by dc
  mem := mem

end A64proof.Gcr.UseS
