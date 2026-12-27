import A64proof.Proofs.SymRun
import A64proof.SymImg
import A64proof.SymAdd

/-!
# A run of `Sym` that makes a bignum

`IsBig`: a pointer to an object as `MAKE-BIGNUM` makes it, and the integer it stands for.  `big_sound`: when `run` ends as `bigB` wants it, the program
returns such an object, and has written nothing but the object and the two words of the thread's window.
-/
namespace A64proof
open Mvmproof

/-- `w` points to a bignum of two limbs, the integer `v`: the low limb has 62 bits, the high one the sign. -/
def IsBig (mem : Nat → UInt8) (w : UInt64) (v : Int) : Prop :=
  isObj w = true ∧ header mem w = objHeader 2 0x30 ∧ isFix (read64 mem (w + 7)) ∧ isFix (read64 mem (w + 15)) ∧
    0 ≤ untag (read64 mem (w + 7)) ∧ v = untag (read64 mem (w + 7)) + untag (read64 mem (w + 15)) * 2 ^ 62

/-- There are `n` bytes of room at VA, below VL; they, the argument count and `w` bytes of the thread's window from the count of values on are the program's, and apart.
NIL's tag is not an object's.  Where `w` is more than the count of values (8), a run may be long: it asks whether the threads are to stop, and it makes conses, so NIL must not be in
the room. -/
structure Room (V : Env) (s : S) (n : Nat) (w : Nat := 8) : Prop where
  heap : ∀ i : Nat, i < n → i % 16 = 0 → V.H (s.reg 17 + i.toUInt64)
  al : (s.reg 17).toNat % 16 = 0
  own : ∀ i : Nat, i < n → V.O (s.reg 17 + i.toUInt64)
  room : (s.reg 17).toNat + n < (s.reg 18).toNat
  low : (s.reg 18).toNat < 2 ^ 63
  notT : ∀ i : Nat, i < n → s.reg 17 + i.toUInt64 ≠ 0xDEAD1000
  nil : s.reg 19 &&& 0xF ≠ 9
  cnt : ∀ i : Nat, i < 4 → V.O (V.fs + nargsA + i.toUInt64)
  mv : ∀ i : Nat, i < w → V.O (V.fs + mvA + i.toUInt64)
  sepC : ∀ i j : Nat, i < n → j < 4 → s.reg 17 + i.toUInt64 ≠ V.fs + nargsA + j.toUInt64
  sepM : ∀ i j : Nat, i < n → j < w → s.reg 17 + i.toUInt64 ≠ V.fs + mvA + j.toUInt64
  long : 8 < w → n ≤ (s.reg 19 - s.reg 17).toNat ∧ readZ s.mem stopFlag 4 = 0 ∧ ∀ i : Nat, i < 4 → V.O (stopFlag + i.toUInt64) ∧
    (∀ j : Nat, j < n → stopFlag + i.toUInt64 ≠ s.reg 17 + j.toUInt64) ∧ (∀ j : Nat, j < 4 → stopFlag + i.toUInt64 ≠ V.fs + nargsA + j.toUInt64) ∧
    ∀ j : Nat, j < w → stopFlag + i.toUInt64 ≠ V.fs + mvA + j.toUInt64

/-- What the `n` bytes and the thread's words are apart from. -/
def Room.Else (V : Env) (s : S) (n : Nat) (x : UInt64) (w : Nat := 8) : Prop :=
  (∀ i : Nat, i < n → x ≠ s.reg 17 + i.toUInt64) ∧ (∀ i : Nat, i < 4 → x ≠ V.fs + nargsA + i.toUInt64) ∧ ∀ i : Nat, i < w → x ≠ V.fs + mvA + i.toUInt64

namespace Sym

/-- The words of a run. -/
def rho (V : Env) (s : S) : Nat → UInt64 := fun i => if i = fsI then V.fs else if i = stI then readZ s.mem stopFlag 4 else s.reg i
/-- With names for others, from 200 on. -/
def More (V : Env) (s : S) (ρ : Nat → UInt64) : Prop := ∀ i, i < 200 → ρ i = rho V s i

variable {V : Env} {P : Prog} {B : Act} {K : Nat → Bool} {n w : Nat} {ρ : Nat → UInt64}
theorem more_rho {s : S} : More V s (rho V s) := fun _ _ => rfl

theorem at_off (a o : UInt64) (i : Nat) : a + o + i.toUInt64 = a + (o.toNat + i).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']; omega

theorem okAt_iff {b : E} {o : UInt64} {m : Nat} (h : okAt n w b o m = true) :
    (b = .x 17 ∧ o.toNat + m ≤ n) ∨ (b = .x fsI ∧ o = nargsA ∧ m = 4) ∨ (b = .x fsI ∧ mvA.toNat ≤ o.toNat ∧ o.toNat + m ≤ mvA.toNat + w) := by
  simp only [okAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h, h' | h'⟩
  · exact .inl h
  · exact .inr (.inl ⟨h, h'⟩)
  · exact .inr (.inr ⟨h, h'⟩)

theorem mv_off {o : UInt64} {a : UInt64} {i : Nat} (h : mvA.toNat ≤ o.toNat) : a + o + i.toUInt64 = a + mvA + (o.toNat - mvA.toNat + i).toUInt64 := by
  rw [at_off, at_off, show mvA.toNat + (o.toNat - mvA.toNat + i) = o.toNat + i by omega]

/-- A place that is allowed, byte by byte: where it is. -/
theorem okAt_at {s : S} (hρ : More V s ρ) {b : E} {o : UInt64} {m i : Nat} (h : okAt n w b o m = true) (hi : i < m) :
    (∃ j, j < n ∧ b.ev ρ + o + i.toUInt64 = s.reg 17 + j.toUInt64) ∨ (∃ j, j < 4 ∧ b.ev ρ + o + i.toUInt64 = V.fs + nargsA + j.toUInt64) ∨
      ∃ j, j < w ∧ b.ev ρ + o + i.toUInt64 = V.fs + mvA + j.toUInt64 := by
  rcases okAt_iff h with ⟨rfl, g⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, g1, g2⟩
  · exact .inl ⟨o.toNat + i, by omega, by rw [show (E.x 17).ev ρ = s.reg 17 from hρ 17 (by decide), at_off]⟩
  · exact .inr (.inl ⟨i, hi, by rw [show (E.x fsI).ev ρ = V.fs from hρ fsI (by decide)]⟩)
  · exact .inr (.inr ⟨o.toNat - mvA.toNat + i, by omega, by rw [show (E.x fsI).ev ρ = V.fs from hρ fsI (by decide), mv_off g1]⟩)

theorem inWin_ok {b : E} {o : UInt64} {m : Nat} (h : inWin w b o m = true) : okAt 0 w b o m = true := by
  unfold okAt; unfold inWin at h; rw [h, Bool.or_true]

theorem ob_hold (hr : Room V B.s n w) (hρ : More V B.s ρ) {x : Ob} (h : okOb n w x = true) : x.holds V ρ := by
  have h1 := hr.room; have h2 := hr.low
  have r17 : ρ 17 = B.s.reg 17 := hρ 17 (by decide)
  have r18 : ρ 18 = B.s.reg 18 := hρ 18 (by decide)
  have S : ∀ {b : E} {o : UInt64} {m : Nat} {b' : E} {o' : UInt64} {m' : Nat}, b = .x 17 → o.toNat + m ≤ n → inWin w b' o' m' = true →
      ∀ i j : Nat, i < m → j < m' → b.ev ρ + o + i.toUInt64 ≠ b'.ev ρ + o' + j.toUInt64 := by
    intro b o m b' o' m' e g h i j hi hj
    subst e
    show ρ 17 + o + _ ≠ _
    rw [r17, at_off]
    rcases okAt_at hρ (inWin_ok h) hj with ⟨_, g, _⟩ | ⟨k, g', e⟩ | ⟨k, g', e⟩
    · omega
    · rw [e]; exact hr.sepC _ _ (by omega) g'
    · rw [e]; exact hr.sepM _ _ (by omega) g'
  unfold okOb at h; split at h
  · intro i hi
    rcases okAt_at hρ h hi with ⟨j, g, e⟩ | ⟨j, g, e⟩ | ⟨j, g, e⟩ <;> rw [e]
    · exact hr.own _ g
    · exact hr.cnt _ g
    · exact hr.mv _ g
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · show (ρ 18).toNat < _
      rw [r18]; exact h2
    · show (ρ 17).toNat < _
      rw [r17]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, g⟩ := h
    rename_i c
    show (ρ 17 + c).toNat < 2 ^ 63
    rw [r17, UInt64.toNat_add]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, g⟩ := h
    have := hr.heap 0 g rfl
    rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at this
    show V.H (ρ 17) ∧ (ρ 17).toNat % 16 = 0
    rw [r17]; exact ⟨this, hr.al⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, g⟩, g'⟩ := h
    rename_i c
    have := hr.heap c.toNat g g'
    rw [show c.toNat.toUInt64 = c from UInt64.ofNat_toNat] at this
    show V.H (ρ 17 + c) ∧ (ρ 17 + c).toNat % 16 = 0
    rw [r17]
    refine ⟨this, ?_⟩
    have := hr.al
    rw [UInt64.toNat_add]; omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i j hi hj
    rcases h with ⟨⟨e, g⟩, h⟩ | ⟨⟨e, g⟩, h⟩
    · exact S e g h i j hi hj
    · exact (S e g h j i hj hi).symm
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hw, h⟩ := h
    obtain ⟨_, l0, l1⟩ := hr.long hw
    refine ⟨(hρ stI (by decide)).trans l0, fun i hi => (l1 i hi).1, fun x hx i j hi hj => ?_⟩
    obtain ⟨_, a1, a2, a3⟩ := l1 i hi
    rcases okAt_at hρ (List.all_eq_true.mp h x hx) hj with ⟨k, g, e⟩ | ⟨k, g, e⟩ | ⟨k, g, e⟩ <;> rw [e]
    · exact a1 _ g
    · exact a2 _ g
    · exact a3 _ g
  · cases h

theorem two_rel (hρ : More V B.s ρ) (hB : B.hd = B.hd0) (hl : B.stack = []) (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false) :
    Rel ρ B.s.mem two B K where
  regs := ⟨rfl, fun r e he => by
    have hr : r < 20 := Nat.lt_of_not_le fun h => by rw [List.getElem?_eq_none (by simpa [two] using h)] at he; cases he
    have : ∀ r, r < 20 → ((two.reg)[r]?).join = none ∨ ((r = 0 ∨ r = 1 ∨ r = 17 ∨ r = 18 ∨ r = 19) ∧ ((two.reg)[r]?).join = some (.x r)) := by decide
    obtain h' | ⟨g, h'⟩ := this r hr
    · rw [h'] at he; cases he
    rw [h'] at he; cases he
    rcases g with rfl | rfl | rfl | rfl | rfl
    · exact ⟨h0, (hρ 0 (by decide)).symm⟩
    · exact ⟨h1, (hρ 1 (by decide)).symm⟩
    · exact ⟨h17, (hρ 17 (by decide)).symm⟩
    · exact ⟨h18, (hρ 18 (by decide)).symm⟩
    · exact ⟨h19, (hρ 19 (by decide)).symm⟩⟩
  cc := fun c h => by cases h
  stl := by rw [hl]; rfl
  st := fun i e h => by simp [two] at h
  sl := fun i e h => by cases h
  mem := rfl
  hd := hB

/-- What was not written is as it was. -/
theorem mems_else {ρ : Nat → UInt64} {M : Nat → UInt8} {x : UInt64} : ∀ {l : List W}, (∀ w ∈ l, ∀ i : Nat, i < w.n → x ≠ w.b.ev ρ + w.o + i.toUInt64) → mems ρ M l x.toNat = M x.toNat
  | [], _ => rfl
  | w :: l, h => by
    simp only [mems]
    rw [writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hlt => h w (List.mem_cons_self ..) _ hlt (by
      show x = _ + UInt64.ofNat _
      rw [UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]))]
    exact mems_else fun w hw => h w (List.mem_cons_of_mem _ hw)


theorem facts_append {ρ : Nat → UInt64} {F G : List (C × Bool)} (hF : Facts F ρ) (hG : Facts G ρ) : Facts (F ++ G) ρ := fun p hp => by
  rcases List.mem_append.mp hp with hp | hp
  · exact hF p hp
  · exact hG p hp

theorem obj_ev (s : S) (m : Nat) : (objE m).ev (rho V s) = s.reg 17 + m.toUInt64 + 9 := (UInt64.add_assoc _ _ _).symm

/-- What a new object is. -/
theorem new_obj (hr : Room V B.s n w) {m : Nat} (h : m < n) (ha : m % 16 = 0) :
    isObj (B.s.reg 17 + m.toUInt64 + 9) = true ∧ (B.s.reg 17 + m.toUInt64 + 9) &&& 0xF = 9 ∧ ((B.s.reg 17 + m.toUInt64 + 9).toNat % 16 = 9) := by
  have h1 := hr.room; have h2 := hr.low; have h3 := hr.al
  have e : (B.s.reg 17 + m.toUInt64 + 9).toNat % 16 = 9 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, show m.toUInt64.toNat = m % 2 ^ 64 from UInt64.toNat_ofNat', show (9 : UInt64).toNat = 9 from rfl]; omega
  have t : (B.s.reg 17 + m.toUInt64 + 9) &&& 0xF = 9 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xF : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact e
  refine ⟨?_, t, e⟩
  simp only [isObj, t, beq_self_eq_true, Bool.true_and, bne_iff_ne]
  intro e; apply hr.notT m h
  have := congrArg (· - 9) e
  simpa [UInt64.add_sub_cancel, tWord] using this

theorem obj_facts (hr : Room V B.s n w) {m : Nat} (h : m + 32 ≤ n) (ha : m % 16 = 0) : Facts (objFact m) (rho V B.s) := by
  obtain ⟨o1, o2, o3⟩ := new_obj hr (show m < n by omega) ha
  have h1 := hr.room; have h2 := hr.low
  have ne : B.s.reg 17 + m.toUInt64 + 9 ≠ B.s.reg 19 := fun e => hr.nil (by rw [← e]; exact o2)
  intro p hp
  simp only [objFact, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [C.ev, obj_ev, E.ev, lbE]
  · show slt (B.s.reg 17 + UInt64.ofNat (m + 32)) (B.s.reg 18) = true
    have e : (B.s.reg 17 + UInt64.ofNat (m + 32)).toNat = (B.s.reg 17).toNat + (m + 32) := by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
    rw [slt_ival, ival_eq, ival_eq, e, if_pos h2, if_pos (by omega), decide_eq_true_iff]; omega
  · exact o1
  · show isCons _ (B.s.reg 19) = false
    simp only [isCons, o2]; simp
  · show (_ == B.s.reg 19) = false
    rw [beq_eq_false_iff_ne]; exact ne
  · rw [beq_eq_false_iff_ne]; intro e
    have := (Bool.and_eq_true _ _ ▸ o1 : _ ∧ _).2
    rw [e] at this; exact absurd this (by decide)
  · rw [o2]; rfl
  · rw [o2]; rfl
  · rw [UInt64.and_self, beq_eq_false_iff_ne]; intro e
    have e := congrArg (fun x => (x ^^^ 5).toNat % 16) e
    simp only [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero] at e
    rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show ((0 : UInt64) ^^^ 5).toNat % 16 = 5 from rfl] at e
    omega

theorem even_and {x : Nat} (y : Nat) (h : x % 2 = 0) : (x &&& y) % 2 = 0 := by
  have : (x &&& y).testBit 0 = false := by rw [Nat.testBit_and, Nat.testBit_zero, h]; rfl
  rw [Nat.testBit_zero] at this
  have := of_decide_eq_false this; omega
theorem low_toNat {x : UInt64} (h : isFix x) : (x &&& 0x7FFFFFFFFFFFFFFE).toNat = x.toNat % 2 ^ 63 := by
  unfold isFix at h
  rw [UInt64.toNat_and, show (0x7FFFFFFFFFFFFFFE : UInt64).toNat = 2 * (2 ^ 62 - 1) from rfl]
  have h1 : (x.toNat &&& 2 * (2 ^ 62 - 1)) / 2 = x.toNat / 2 % 2 ^ 62 := by
    rw [Nat.and_div_two, Nat.mul_div_cancel_left _ (by decide), Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (x.toNat &&& 2 * (2 ^ 62 - 1)) % 2 = 0 := even_and _ h
  omega
theorem fix_and {x y : UInt64} (h : isFix x) : isFix (x &&& y) := by
  unfold isFix at *; rw [UInt64.toNat_and]; exact even_and _ h
theorem fix_ne {x y : UInt64} (h : isFix x) (hy : y.toNat % 2 = 1) : (x == y) = false := by
  rw [beq_eq_false_iff_ne]; rintro rfl; unfold isFix at h; omega
theorem fix_tz {x : UInt64} (h : isFix x) : (x &&& 1 == 0) = true := by
  rw [beq_iff_eq]; apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]; show x.toNat &&& 1 = 0
  rw [Nat.and_one_is_mod]; exact h
theorem fix_obj {x : UInt64} (h : isFix x) : isObj x = false := by
  simp only [isObj, fix_ne (fix_and h) (y := 9) rfl, Bool.false_and]
theorem fix_tag {x : UInt64} (h : isFix x) : ((x &&& 0xF) <<< 1 == 18) = false := by
  rw [beq_eq_false_iff_ne]; intro e
  have h1 : (x &&& 0xF).toNat = x.toNat % 16 := by
    rw [UInt64.toNat_and, show (0xF : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_shiftLeft, h1, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq, show (18 : UInt64).toNat = 18 from rfl] at this
  unfold isFix at h; omega

theorem fix_facts (hr : Room V B.s n w) (ha : isFix (B.s.reg 0)) (hb : isFix (B.s.reg 1)) : Facts fixFacts (rho V B.s) := by
  intro p hp
  simp only [fixFacts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine fix_tz (x := B.s.reg 17) ?_
    have := hr.al; unfold isFix; omega
  · exact fix_tz ha
  · exact fix_tz hb
  · exact fix_obj ha
  · exact fix_obj hb
  · exact fix_tag ha
  · exact fix_tag hb
  · show (tW == B.s.reg 19) = false
    rw [beq_eq_false_iff_ne]; intro e; exact hr.nil (by rw [← e]; rfl)
  · exact beq_self_eq_true _

/-- `run` has found a run that makes the bignum with the limbs `lo` and `hi`, the last of the objects in the `n` bytes. `s0` is what it starts from. -/
theorem big_from {T : Tbl} {G : Option Nat} {s0 : Sy} {F : List (C × Bool)} {fuel f z z0 : Nat} {lo hi : E} (hT : Has P T) (hG : ∀ g, G = some g → P.gen .sub = some g) (h0 : Rel ρ B.s.mem s0 B K) (hρ : More V B.s ρ) (hF : Facts F ρ) (hb : bigB n w z0 lo hi (run T F G fuel f 0 s0) = true)
    (htp : tpOf V B.w = V.fs)
    (hr : Room V B.s n w) (hn : 32 ≤ n ∧ n % 16 = 0) (hz : z0 ≤ z) (f1 : isFix (lo.ev (ρ))) (f2 : isFix (hi.ev (ρ))) (f3 : 0 ≤ untag (lo.ev (ρ))) :
    ∃ t Kt, Runs V P f 0 z B K (.ret t Kt B.w) ∧ Kt 16 = false ∧ Kt 17 = false ∧ Kt 18 = false ∧ Kt 19 = false ∧
      t.reg 16 = B.s.reg 17 + (n - 32).toUInt64 + 9 ∧ IsBig t.mem (t.reg 16) (untag (lo.ev (ρ)) + untag (hi.ev (ρ)) * 2 ^ 62) ∧
      t.reg 17 = B.s.reg 17 + n.toUInt64 ∧ t.reg 18 = B.s.reg 18 ∧ t.reg 19 = B.s.reg 19 ∧ ∀ x : UInt64, Room.Else V B.s n x w → t.mem x.toNat = B.s.mem x.toNat := by
  unfold bigB at hb
  split at hb
  · rename_i r obs need hrun
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨r16, r17⟩, r18⟩, r19⟩, w0⟩, w1⟩, w2⟩, hw⟩, ho⟩, hn'⟩ := hb
    have hmem : ∀ {l : List Ob}, l.all (okOb n w) = true → ∀ x ∈ l, x.holds V (ρ) := fun h x hx => ob_hold hr hρ (List.all_eq_true.mp h x hx)
    obtain ⟨t, Kt, h, hg, hm⟩ := run_sound (M := B.s.mem) hF hT hG (hρ fsI (by decide)) (hρ stI (by decide)) fuel f 0 s0 B K z r obs need hrun h0 htp (hmem ho) (Nat.le_trans hn' hz)
    have L : ∀ {o : Nat} {v : E}, last n w r.mem o v = true → read64 t.mem (B.s.reg 17 + UInt64.ofNat o) = v.ev (ρ) := by
      intro o v h
      unfold last at h; split at h
      · rename_i w l e
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        have := rd8 (M := B.s.mem) e (hmem h.2)
        rw [h.1, show (E.x 17).ev ρ = B.s.reg 17 from hρ 17 (by decide)] at this
        rw [hm, ← Mvmproof.readZ_8]; exact this
      · cases h
    obtain ⟨a16, b16⟩ := hg.2 16 _ r16; obtain ⟨a17, b17⟩ := hg.2 17 _ r17; obtain ⟨a18, b18⟩ := hg.2 18 _ r18; obtain ⟨a19, b19⟩ := hg.2 19 _ r19
    have q17 : ρ 17 = B.s.reg 17 := hρ 17 (by decide)
    have b16 : t.reg 16 = B.s.reg 17 + (n - 32).toUInt64 + 9 := by rw [b16, ← q17]; exact (UInt64.add_assoc _ _ _).symm
    have b17 : t.reg 17 = B.s.reg 17 + n.toUInt64 := by rw [b17, ← q17]; rfl
    have b18 : t.reg 18 = B.s.reg 18 := b18.trans (hρ 18 (by decide))
    have b19 : t.reg 19 = B.s.reg 19 := b19.trans (hρ 19 (by decide))
    refine ⟨t, Kt, h, a16, a17, a18, a19, b16, ?_, b17, b18, b19, fun x hx => ?_⟩
    · have L0 := L w0; have L1 := L w1; have L2 := L w2
      have e7 : B.s.reg 17 + (n - 32).toUInt64 + 9 + 7 = B.s.reg 17 + UInt64.ofNat (n - 16) := by
        rw [show n - 16 = (n - 32) + 16 from by omega, UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_assoc]; rfl
      have e15 : B.s.reg 17 + (n - 32).toUInt64 + 9 + 15 = B.s.reg 17 + UInt64.ofNat (n - 8) := by
        rw [show n - 8 = (n - 32) + 24 from by omega, UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_assoc]; rfl
      unfold IsBig header
      rw [b16, e7, e15, L1, L2, UInt64.add_sub_cancel]
      exact ⟨(new_obj hr (by omega) (by omega)).1, L0, f1, f2, f3, rfl⟩
    · rw [hm]
      refine mems_else fun w' hw' i hi => ?_
      obtain ⟨x1, x2, x3⟩ := hx
      rcases okAt_at hρ (List.all_eq_true.mp hw w' hw') hi with ⟨k, g, e⟩ | ⟨k, g, e⟩ | ⟨k, g, e⟩ <;> rw [e]
      · exact x1 _ g
      · exact x2 _ g
      · exact x3 _ g
  · cases hb

theorem big_sound {T : Tbl} {F : List (C × Bool)} {fuel f z z0 : Nat} {lo hi : E} (hT : Has P T) (hρ : More V B.s ρ) (hF : Facts F ρ) (hb : bigB n w z0 lo hi (run T F none fuel f 0 two) = true)
    (htp : tpOf V B.w = V.fs) (hB : B.hd = B.hd0) (hl : B.stack = []) (h0 : K 0 = false) (h1 : K 1 = false) (h17 : K 17 = false) (h18 : K 18 = false) (h19 : K 19 = false)
    (hr : Room V B.s n w) (hn : 32 ≤ n ∧ n % 16 = 0) (hz : z0 ≤ z) (f1 : isFix (lo.ev (ρ))) (f2 : isFix (hi.ev (ρ))) (f3 : 0 ≤ untag (lo.ev (ρ))) :
    ∃ t Kt, Runs V P f 0 z B K (.ret t Kt B.w) ∧ Kt 16 = false ∧ Kt 17 = false ∧ Kt 18 = false ∧ Kt 19 = false ∧
      t.reg 16 = B.s.reg 17 + (n - 32).toUInt64 + 9 ∧ IsBig t.mem (t.reg 16) (untag (lo.ev (ρ)) + untag (hi.ev (ρ)) * 2 ^ 62) ∧
      t.reg 17 = B.s.reg 17 + n.toUInt64 ∧ t.reg 18 = B.s.reg 18 ∧ t.reg 19 = B.s.reg 19 ∧ ∀ x : UInt64, Room.Else V B.s n x w → t.mem x.toNat = B.s.mem x.toNat :=
  big_from hT (fun g h => by cases h) (two_rel hρ hB hl h0 h1 h17 h18 h19) hρ hF hb htp hr hn hz f1 f2 f3

end Sym
end A64proof
