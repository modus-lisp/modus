import Mvmproof.Proofs.CoEx

/-!
# A collector that does what is asked

`coll_ex`: for the memory of `CoEx.lean`, a collection that moves nothing is one (`Moved`).  `coll_all`: whatever words the callers hold, also words that look like pointers and are not, for a pointer is one to an object that is marked.  So `Moved` can be met, and the
theorems over collections are not about nothing.
-/
namespace Mvmproof.Co.Ex
variable [Gca] [Hosted]
open Mvmproof Mvmproof.Co

/-- A word of this memory, or 0, or one of the two functions that nothing here points to. -/
def Vl (w : UInt64) : Prop := (w = 0 ∨ ∃ p ∈ ws, w = UInt64.ofNat p.2) ∨ w = 0x34002009 ∨ w = 0x51000071

theorem look_al {a : Nat} (ha : a % 8 = 0) : ∀ l : List (Nat × Nat), (l.all fun p => p.1 % 8 == 0) = true → ∃ v, (v = 0 ∨ ∃ p ∈ l, v = p.2) ∧ ∀ i, i < 8 → look l (a + i) = UInt8.ofNat (v / 256 ^ i)
  | [], _ => ⟨0, .inl rfl, fun i _ => by rw [Nat.zero_div]; rfl⟩
  | (b, v) :: l, h => by
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    by_cases e : b = a
    · refine ⟨v, .inr ⟨_, List.mem_cons_self, rfl⟩, fun i hi => ?_⟩
      unfold look
      rw [if_pos (by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega), show a + i - b = i by omega]
    · obtain ⟨v', h1, h2⟩ := look_al ha l h.2
      refine ⟨v', h1.imp id fun ⟨p, h3, h4⟩ => ⟨p, List.mem_cons_of_mem _ h3, h4⟩, fun i hi => ?_⟩
      unfold look
      have h1 := h.1
      dsimp only at h1
      rw [if_neg (by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega)]
      exact h2 i hi
theorem ws_al : (ws.all fun p => p.1 % 8 == 0) = true := by kernel_rfl
theorem word_ {a : UInt64} (ha : a.toNat % 8 = 0) : Vl (readZ M0 a 8) := by
  obtain ⟨v, h1, h2⟩ := look_al ha ws ws_al
  have b : ∀ i, i < 8 → (M0 (a + i.toUInt64).toNat).toNat = v / 256 ^ i % 256 := fun i hi => by
    have e : (a + i.toUInt64).toNat = a.toNat + i := by have := toNat_lt64 a; rw [nt_add (by rw [toU hi]; omega), toU hi]
    rw [e, show M0 (a.toNat + i) = look ws (a.toNat + i) from force_eq _ _, h2 i hi, UInt8.toNat_ofNat']
  have e : readZ M0 a 8 = UInt64.ofNat v := by
    unfold readZ
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    simp only [List.range, List.range.loop, List.foldr]
    rw [b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide), b 5 (by decide), b 6 (by decide), b 7 (by decide)]
    simp only [Nat.reducePow]
    omega
  rw [e]
  rcases h1 with rfl | ⟨p, hp, rfl⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨p, hp, rfl⟩)

/-- Eight bytes at `a` where objects live, not in the free part. -/
def bt (a : UInt64) : Bool := (List.range 8).all fun i => force (a + i.toUInt64).toNat fun y => rng ob y && !(Nat.ble 0x41000020 y && Nat.blt y 0x50000000)
/-- If `w` points to an object, that is there. -/
def ckw (w : UInt64) : Bool :=
  (!(w &&& 15 == 1 && rng ob (w - 1).toNat) || (bt (w - 1) && bt (w + 7))) &&
  (!(w &&& 15 == 9 && rng ob (w - 9).toNat) || (bt (w - 9) && force (w.toNat + 7 + 8 * ((readZ M0 (w - 9) 8).toNat / 256)) fun e => ob.any fun r => Nat.ble r.1 w.toNat && Nat.ble e (r.1 + r.2) && (Nat.ble e 0x41000020 || Nat.ble 0x50000000 w.toNat)))
theorem ws_ck : (ws.all fun p => ckw (UInt64.ofNat p.2)) = true := by decide +kernel
theorem vl_ck {w : UInt64} (h : Vl w) : ckw w = true := by
  rcases h with (rfl | ⟨p, hp, rfl⟩) | rfl | rfl
  · decide +kernel
  · exact List.all_eq_true.mp ws_ck p hp
  · decide +kernel
  · decide +kernel

def Free1 (y : UInt64) : Prop := 0x41000020 ≤ y.toNat ∧ y.toNat < 0x50000000
theorem bt_ok {a : UInt64} (h : bt a = true) (i : Nat) (hi : i < 8) : G.hb (a + i.toUInt64) ∧ ¬ Free1 (a + i.toUInt64) := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [force_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, rng_iff] at this
  refine ⟨this.1, fun ⟨q1, q2⟩ => ?_⟩
  rcases this.2 with h | h
  · rw [Nat.ble_eq_true_of_le q1] at h; exact nomatch h
  · rw [Nat.blt_eq.mpr q2] at h; exact nomatch h
theorem tag_mod {w : UInt64} {n : Nat} (h : w &&& 15 = UInt64.ofNat n) (hn : n < 16) : w.toNat % 16 = n := by
  have e := congrArg UInt64.toNat h
  rwa [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega)] at e
theorem ob_lt : ∀ r ∈ ob, r.1 + r.2 < 2 ^ 62 := by decide

variable {gc : Bool}

/-- A pointer among these words: its object's words are aligned, and there. -/
theorem car_a {w : UInt64} (h : PtrC (mkg gc M0) w) : (w - 1).toNat % 8 = 0 ∧ (w + 7).toNat % 8 = 0 := by
  have := tag_mod (n := 1) h.1 (by decide)
  have l := toNat_lt64 w
  rw [UInt64.toNat_sub, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, show (7 : UInt64).toNat = 7 from rfl]; omega
theorem obj_a {w : UInt64} (h : PtrO (mkg gc M0) w) (i : Nat) : (w + 7 + UInt64.ofNat (8 * i)).toNat % 8 = 0 := by
  have := tag_mod (n := 9) h.1 (by decide)
  have l := toNat_lt64 w
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', show (7 : UInt64).toNat = 7 from rfl]; omega
theorem car_b {w : UInt64} (h : PtrC (mkg gc M0) w) (v : Vl w) : bt (w - 1) = true ∧ bt (w + 7) = true := by
  have c := vl_ck v
  unfold ckw at c
  rw [Bool.and_eq_true] at c
  have c := c.1
  rwa [show (w &&& 15 == 1) = true from beq_iff_eq.mpr h.1, rng_iff.mpr h.2.1, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at c
theorem obj_b {w : UInt64} (h : PtrO (mkg gc M0) w) (v : Vl w) : bt (w - 9) = true ∧ ∀ i, i < (readZ M0 (w - 9) 8).toNat / 256 → ∀ k : Nat, k < 8 → G.hb (w + 7 + UInt64.ofNat (8 * i) + k.toUInt64) ∧ ¬ Free1 (w + 7 + UInt64.ofNat (8 * i) + k.toUInt64) := by
  have c := vl_ck v
  unfold ckw at c
  rw [Bool.and_eq_true] at c
  have c := c.2
  rw [show (w &&& 15 == 9) = true from beq_iff_eq.mpr h.1, rng_iff.mpr h.2.1, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, force_eq, List.any_eq_true] at c
  obtain ⟨c1, r, hr, c2⟩ := c
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at c2
  refine ⟨c1, fun i hi k hk => ?_⟩
  have := tag_mod (n := 9) h.1 (by decide)
  have := ob_lt r hr
  have e : (w + 7 + UInt64.ofNat (8 * i) + k.toUInt64).toNat = w.toNat + 7 + 8 * i + k := by
    have e1 : (w + 7).toNat = w.toNat + 7 := nt_add (by show _ + 7 < _; omega)
    have e2 : (UInt64.ofNat (8 * i)).toNat = 8 * i := by rw [UInt64.toNat_ofNat']; omega
    have e3 : (w + 7 + UInt64.ofNat (8 * i)).toNat = w.toNat + 7 + 8 * i := by rw [nt_add (by rw [e1, e2]; omega), e1, e2]
    rw [nt_add (by rw [e3, toU hk]; omega), e3, toU hk]
  refine ⟨⟨r, hr, by rw [e]; omega, by rw [e]; omega⟩, fun ⟨q1, q2⟩ => ?_⟩
  rw [e] at q1 q2
  omega

section
variable {r : Roots} (hr : ∀ w, (∃ i, r.reg i = some w) ∨ r.stk w → Vl w ∨ (¬ PtrC (mkg gc M0) w ∧ ¬ PtrO (mkg gc M0) w))
include hr
/-- So what is reached is a word of this memory, or no pointer. -/
theorem live_ {w : UInt64} (h : Live (mkg gc M0) r M0 w) : Vl w ∨ (¬ PtrC (mkg gc M0) w ∧ ¬ PtrO (mkg gc M0) w) := by
  induction h with
  | reg h => exact hr _ (.inl ⟨_, h⟩)
  | stk h => exact hr _ (.inr h)
  | @root a h =>
    simp only [Rts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact .inl (word_ (by decide))
  | car _ p _ => exact .inl (word_ (car_a p).1)
  | cdr _ p _ => exact .inl (word_ (car_a p).2)
  | el _ p _ _ _ => exact .inl (word_ (obj_a p _))

/-- The answer of a collection that does nothing: the allocation pointer and its limit are what they were. -/
def nop : Ans := { ret := 0, reg := fun v => if v = 12 then va0 else vl0 }

/-- **A collection that moves nothing does what is asked.** -/
theorem coll_ex : Moved (Y gc) G.hb (mkg gc) (fun y => Chn y.toNat) r M0 nop 0x50000000 where
  fix _ _ _ := rfl
  ptc _ _ h := h
  pto _ _ h := h
  slot p p' h := by
    have k : ∀ {w}, Live (mkg gc M0) r M0 w → PtrC (mkg gc M0) w ∨ PtrO (mkg gc M0) w → Vl w := fun h q => (live_ hr h).resolve_right fun n => q.elim n.1 n.2
    have e : p' = p := by cases h <;> rfl
    subst e
    refine ⟨?_, rfl⟩
    cases h with
    | car l q => exact bt_ok (car_b q (k l (.inl q))).1
    | cdr l q => exact bt_ok (car_b q (k l (.inl q))).2
    | hd l q _ => exact bt_ok (obj_b q (k l (.inr q))).1
    | el l q _ hi => exact (obj_b q (k l (.inr q))).2 _ hi
  inj p q p' h h' := by
    have e : p' = p := by cases h <;> rfl
    have e' : p' = q := by cases h' <;> rfl
    exact e.symm.trans e'
  root _ _ := rfl
  rest _ _ _ _ _ := rfl
  free y h1 h2 := ⟨(0x20000000, 0x40000000), by simp [ob], by have : 0x41000020 ≤ y.toNat := h1; dsimp only; omega, by dsimp only; omega⟩
  al := by decide
  l8 := by decide
  room := by decide
  top := by decide
  lo := by show (readZ M0 268435520 8).toNat ≤ va0.toNat; decide +kernel
  hi := by show vl0.toNat + 4096 ≤ (readZ M0 268435520 8).toNat + (readZ M0 268435536 8).toNat ∧ (readZ M0 268435520 8).toNat + (readZ M0 268435536 8).toNat < 2 ^ 61; decide +kernel
end
/-- A word that points to a marked object is one of those. -/
theorem os_vl : (os.all fun p => force (p.1 + if p.2 then 1 else 9) fun n => n == 0x34002009 || n == 0x51000071 || ws.any fun q => q.2 == n) = true := by decide +kernel
theorem ptr_vl {w : UInt64} (h : PtrC (mkg true M0) w ∨ PtrO (mkg true M0) w) : Vl w := by
  have k : ∀ {k : Bool} {t : UInt64}, t = (if k then 1 else 9) → mkg true M0 k (w - t) → Vl w := fun {k t} ht h => by
    have := List.all_eq_true.mp os_vl _ (osb_in ((obs0.mo _ k).mpr (h.2 rfl)))
    have e : w = UInt64.ofNat ((w - t).toNat + if k then 1 else 9) := by
      have e : t = UInt64.ofNat (if k then 1 else 9) := by rw [ht]; cases k <;> rfl
      rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← e, UInt64.sub_add_cancel]
    rw [force_eq] at this
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
    rcases this with (h | h) | ⟨p, hp, h⟩
    · exact .inr (.inl (by rw [e, h]; rfl))
    · exact .inr (.inr (by rw [e, h]; rfl))
    · exact .inl (.inr ⟨p, hp, by rw [h]; exact e⟩)
  rcases h with h | h
  · exact k (k := true) rfl h.2
  · exact k (k := false) rfl h.2
/-- **Whatever words the callers hold.** -/
theorem coll_all {r : Roots} : Moved Y G.hb (mkg true) (fun y => Chn y.toNat) r M0 nop 0x50000000 := coll_ex fun w _ => by
  by_cases h : PtrC (mkg true M0) w ∨ PtrO (mkg true M0) w
  · exact .inl (ptr_vl h)
  · exact .inr (not_or.mp h)
/-- Its marks are what they were. -/
theorem coll_mk : MkC M0 nop 0x50000000 := fun _ => ⟨d0, cwd0, mk0⟩
end Mvmproof.Co.Ex
