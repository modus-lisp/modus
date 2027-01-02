import A64proof.Proofs.AmongCollB

/-!
# A whole run that comes back from a collection, 3: the run

* `f t`: the first thread after `t` steps: those of `AmongCollT.lean`, the collection and the way back, and from then on the program's second word, a branch to itself.  `Nb`: how many steps it takes to be back.
* `u c`: the second thread, which sleeps in a safe region, after `c` steps, as if it were alone: it counts in a word of its own stack, below the SP that it has published (`Q`).
* `rs n`: memory and the machines when the two have made `n` steps.  They take turns, always.
  `thr`: each is where it would be alone; memory is the first one's, with the second one's word in it.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoCo
open DemoAm
open DemoSt (env s1 readyS1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] b

/-! ## The first thread -/

theorem Stps.fn {κ : Nat → Ans} {code : List UInt32} {base : Nat} {x y : Sx} (h : Stps κ code base x y) : ∃ (g : Nat → Sx) (n : Nat), g 0 = x ∧ g n = y ∧ ∀ t, t < n → OwnX κ code base (g t) (g (t + 1)) ∧ Ov κ code base (g t) (g (t + 1)) := by
  induction h with
  | refl x => exact ⟨fun _ => x, 0, rfl, rfl, fun t h => by omega⟩
  | @step x y z o v r ih =>
    obtain ⟨g, n, a, b, c⟩ := ih
    refine ⟨fun t => match t with | 0 => x | t + 1 => g t, n + 1, rfl, b, fun t h => ?_⟩
    cases t with
    | zero => show OwnX κ code base x (g 0) ∧ Ov κ code base x (g 0); rw [a]; exact ⟨o, v⟩
    | succ t => exact c t (by omega)
/-- What it is at is said by where it is. -/
theorem insAt_pc {code : List UInt32} {base : Nat} {m m' : A} (h : m.pc = m'.pc) : insAt code base m = insAt code base m' := by unfold insAt; rw [h]
/-- From where it is, if that is no exclusive, there is one step only. -/
theorem own_nxt {x y : Sx} (o : OwnX κ0 code 0x400000 x y) {i : I} (hi : insAt code 0x400000 x.1.1 = some i) (n : isEx i = false) : y = nxt x := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have hi : insAt code 0x400000 m = some i := hi
  rw [o.ins hi n]; unfold nxt; dsimp only; rw [hi]
  cases i <;> first | rfl | cases n

/-- Back in the program, at its second word. -/
def ho (x : Sx) : Sx := (({ x.1.1 with pc := 0x400004 }, x.1.2), x.2)
theorem ins0 {m : A} (h : m.pc = 0x400000) : insAt code 0x400000 m = some (.b 1) := (insAt_pc (m' := { mc with pc := 0x400000 }) h).trans (by decide +kernel)
theorem ins1 {m : A} (h : m.pc = 0x400004) : insAt code 0x400000 m = some (.b 0) := (insAt_pc (m' := { mc with pc := 0x400004 }) h).trans (by decide +kernel)
theorem ho0 {x : Sx} (h : x.1.1.pc = 0x400000) : OwnX κ0 code 0x400000 x (ho x) := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have i := ins0 h
  have e : exec (.b 1) m = { m with pc := 0x400004 } := by
    show ({ m with pc := m.pc + UInt64.ofInt (4 * 1) } : A) = _
    rw [show m.pc = 0x400000 from h, show (0x400000 + UInt64.ofInt (4 * 1) : UInt64) = 0x400004 by decide +kernel]
  have s := stepK_m (κ := κ0) (l := l) (mstep_ins i)
  rw [e] at s
  exact .other s fun j q => by rw [i] at q; cases q; rfl
theorem ho1 (x : Sx) : OwnX κ0 code 0x400000 (ho x) (ho x) := by
  obtain ⟨⟨m, l⟩, v⟩ := x
  have i := ins1 (m := { m with pc := 0x400004 }) rfl
  have e : exec (.b 0) ({ m with pc := 0x400004 } : A) = { m with pc := 0x400004 } := by
    show ({ m with pc := 0x400004 + UInt64.ofInt (4 * 0) } : A) = _
    rw [show (0x400004 + UInt64.ofInt (4 * 0) : UInt64) = 0x400004 by decide +kernel]
  have s := stepK_m (κ := κ0) (l := l) (mstep_ins i)
  rw [e] at s
  refine .other s fun j q => ?_
  have q : some _ = some j := i.symm.trans q
  cases q; rfl

/-- None of these looks at the second thread's word. -/
theorem mt01 {m : A} (h : m.pc = 0x400000 ∨ m.pc = 0x400004) : mtouch code 0x400000 m = [] := by
  rcases h with h | h
  · rw [mt_ins (ins0 h)]; rfl
  · rw [mt_ins (ins1 h)]; rfl
theorem ho0v {x : Sx} (h : x.1.1.pc = 0x400000) : Ov κ0 code 0x400000 x (ho x) :=
  ov_of (ho0 h) (by rw [mt01 (.inl h)]; exact fun _ h => by cases h) (.inl (by rw [mstep_ins (ins0 h)]; rfl))
theorem ho1v (x : Sx) : Ov κ0 code 0x400000 (ho x) (ho x) :=
  ov_of (ho1 x) (by rw [mt01 (.inr rfl)]; exact fun _ h => by cases h) (.inl (by rw [mstep_ins (ins1 (m := (ho x).1.1) rfl)]; rfl))
theorem b_ov {t : Nat} (h : t ≤ 403) : Ov κ0 code 0x400000 (b t) (b (t + 1)) := by
  refine ov_of (b_own h) (offb_ok (offT t h)) ?_
  have g := (stT t h).2
  unfold good at g
  cases hi : insAt code 0x400000 (b t).1.1 with
  | some i => exact .inl (by rw [mstep_ins hi]; rfl)
  | none => rw [hi] at g; exact .inr (eq_of_beq g)

theorem pc_b {t : Nat} (h : t ≤ 403) : (b t).1.1.pc.toNat = 0x400000 + 4 * wd t := by
  rw [(stT t h).1, UInt64.toNat_ofNat']; have := wdT.2.2 t h; omega
theorem b_no {t : Nat} (h : t ≤ 403) : (b t).1.1.pc ≠ 0x400000 := fun q => by
  have := pc_b h; rw [q] at this; have := (wdT.2.2 t h).1
  have : (0x400000 : UInt64).toNat = 0x400000 := rfl
  omega

/-- **The first thread's run**: the computed steps; back at the word where the call returns to, which it was not at before; and there it stays. -/
theorem run_ex : ∃ (f : Nat → Sx) (N : Nat), (∀ t, t ≤ 403 → f t = b t) ∧ (∀ t, OwnX κ0 code 0x400000 (f t) (f (t + 1)) ∧ Ov κ0 code 0x400000 (f t) (f (t + 1))) ∧ 403 < N ∧ (f N).1.1.pc = 0x400000 ∧ (∀ t, t < N → (f t).1.1.pc ≠ 0x400000) ∧
    ∀ t, N < t → (f t).1.1.pc = 0x400004 ∧ (f t).1.1.mem = (f N).1.1.mem := by
  obtain ⟨x, s, e⟩ := tail_
  obtain ⟨g, n, g0, gn, gs⟩ := Stps.fn s
  have n0 : n ≠ 0 := fun q => by subst q; rw [g0] at gn; rw [← gn] at e; exact b_no (by decide) e
  have g1 : g 1 = b 403 := by
    have o := (gs 0 (by omega)).1
    rw [g0] at o
    obtain ⟨i, hi, hx⟩ : ∃ i, insAt code 0x400000 (b 402).1.1 = some i ∧ isEx i = false := by
      have q := (insAt_pc (code := code) (base := 0x400000) (m := (b 402).1.1) (m' := { mc with pc := UInt64.ofNat (0x400000 + 4 * 1842) }) (by rw [(stT 402 (by decide)).1, at_ex.2.2.1]))
      have a : (insAt code 0x400000 { mc with pc := UInt64.ofNat (0x400000 + 4 * 1842) }).any (fun i => !isEx i) = true := by decide +kernel
      rw [← q] at a
      obtain ⟨i, hi, hx⟩ := (Option.any_eq_true ..).mp a
      exact ⟨i, hi, by simpa using hx⟩
    exact (own_nxt o hi hx).trans (b_s 402).symm
  obtain ⟨h, hh⟩ : ∃ h : Nat → Sx, h = fun t => if t ≤ 402 then b t else g (t - 402) := ⟨_, rfl⟩
  have h1 : ∀ t, t ≤ 402 → h t = b t := fun t q => by rw [hh]; exact ite_eq_left q
  have h2 : ∀ d, h (402 + d) = g d := fun d => by
    rw [hh]; dsimp only
    by_cases c : d = 0
    · subst c; rw [ite_eq_left (by omega), g0]
    · rw [ite_eq_right (by omega)]; exact congrArg g (by omega)
  have h3 : ∀ t, t ≤ 403 → h t = b t := fun t q => by
    by_cases c : t ≤ 402
    · exact h1 t c
    · obtain rfl : t = 402 + 1 := by omega
      rw [h2, g1]
  have hs : ∀ t, t < 402 + n → OwnX κ0 code 0x400000 (h t) (h (t + 1)) ∧ Ov κ0 code 0x400000 (h t) (h (t + 1)) := fun t q => by
    by_cases c : t < 402
    · rw [h1 t (by omega), h1 (t + 1) (by omega)]; exact ⟨b_own (by omega), b_ov (by omega)⟩
    · obtain ⟨d, rfl⟩ : ∃ d, t = 402 + d := ⟨t - 402, by omega⟩
      rw [h2, Nat.add_assoc, h2]; exact gs d (by omega)
  obtain ⟨N, ⟨l1, l2⟩, l3⟩ := least (p := fun t => t ≤ 402 + n ∧ (h t).1.1.pc = 0x400000) (d := 402 + n) ⟨Nat.le_refl _, by rw [h2, gn]; exact e⟩
  have lN : 403 < N := Nat.lt_of_not_le fun q => by rw [h3 N q] at l2; exact b_no q l2
  refine ⟨fun t => if t ≤ N then h t else ho (h N), N, fun t q => ?_, fun t => ?_, lN, ?_, fun t q => ?_, fun t q => ?_⟩ <;> dsimp only
  · rw [ite_eq_left (by omega)]; exact h3 t q
  · by_cases c : t + 1 ≤ N
    · rw [ite_eq_left (by omega), ite_eq_left c]; exact hs t (by omega)
    · rw [ite_eq_right c]
      by_cases c' : t ≤ N
      · obtain rfl : t = N := by omega
        rw [ite_eq_left c']; exact ⟨ho0 l2, ho0v l2⟩
      · rw [ite_eq_right c']; exact ⟨ho1 _, ho1v _⟩
  · rw [ite_eq_left (Nat.le_refl _)]; exact l2
  · rw [ite_eq_left (by omega)]; exact fun q' => l3 t q ⟨by omega, q'⟩
  · rw [ite_eq_right (by omega), ite_eq_left (Nat.le_refl _)]; exact ⟨rfl, rfl⟩

noncomputable def f : Nat → Sx := Classical.choose run_ex
/-- After so many steps it is back. -/
noncomputable def Nb : Nat := Classical.choose (Classical.choose_spec run_ex)
theorem f_all : (∀ t, t ≤ 403 → f t = b t) ∧ (∀ t, OwnX κ0 code 0x400000 (f t) (f (t + 1)) ∧ Ov κ0 code 0x400000 (f t) (f (t + 1))) ∧ 403 < Nb ∧ (f Nb).1.1.pc = 0x400000 ∧ (∀ t, t < Nb → (f t).1.1.pc ≠ 0x400000) ∧
    ∀ t, Nb < t → (f t).1.1.pc = 0x400004 ∧ (f t).1.1.mem = (f Nb).1.1.mem := Classical.choose_spec (Classical.choose_spec run_ex)
theorem f_b {t : Nat} (h : t ≤ 403) : f t = b t := f_all.1 t h
theorem f_own (t : Nat) : OwnX κ0 code 0x400000 (f t) (f (t + 1)) := (f_all.2.1 t).1
theorem f_ov (t : Nat) : Ov κ0 code 0x400000 (f t) (f (t + 1)) := (f_all.2.1 t).2
theorem Nb_gt : 403 < Nb := f_all.2.2.1
theorem f_N : (f Nb).1.1.pc = 0x400000 := f_all.2.2.2.1
theorem f_lt {t : Nat} (h : t < Nb) : (f t).1.1.pc ≠ 0x400000 := f_all.2.2.2.2.1 t h
theorem f_gt {t : Nat} (h : Nb < t) : (f t).1.1.pc = 0x400004 ∧ (f t).1.1.mem = (f Nb).1.1.mem := f_all.2.2.2.2.2 t h
/-- Its first step takes it to the call. -/
theorem f_1 : (f 1).1.1 = w0.m 0 := by
  rw [f_b (by decide), b_s, b_0]
  unfold nxt; dsimp only
  rw [show insAt code 0x400000 mc = some (.b 1279) by decide +kernel]
  show ({ mc with pc := mc.pc + UInt64.ofInt (4 * 1279) } : A) = { mc with pc := UInt64.ofNat (C.A + 4 * 1278) }
  rw [show mc.pc + UInt64.ofInt (4 * 1279) = UInt64.ofNat (C.A + 4 * 1278) by decide +kernel]
theorem f_0 : f 0 = ((mc, []), 0) := (f_b (by decide)).trans b_0

/-! ## The second thread -/

/-- Its loop: it stores x1, goes back and adds 1 to that. -/
def iu (c : Nat) : I := if c % 3 = 0 then .str 1 2 0 else if c % 3 = 1 then .b (-2) else .addsub false false 1 1 (.imm 1)
/-- It starts at the store, with 0 in x1. -/
def t2 : A := { mc with pc := 0x40000C, reg := fun i => if i = 2 then 0x24FFFF00 else 0 }
def u : Nat → A | 0 => t2 | c + 1 => exec (iu c) (u c)
theorem u_s (c : Nat) : u (c + 1) = exec (iu c) (u c) := rfl
/-- Where it is, and what it has in x1, x2 and its word. -/
structure Uat (c : Nat) (m : A) : Prop where
  pc : m.pc = UInt64.ofNat (0x400008 + 4 * ((c + 1) % 3))
  x1 : m.reg 1 = UInt64.ofNat (c / 3)
  x2 : m.reg 2 = 0x24FFFF00
  wd : read64 m.mem 0x24FFFF00 = UInt64.ofNat ((c - 1) / 3)
theorem exA (m : A) : exec (.addsub false false 1 1 (.imm 1)) m = { m with pc := m.pc + 4, reg := upd m.reg 1 (m.reg 1 + 1) } := by
  simp [exec, addWithCarry, Op2.val, A64proof.A.rs, A64proof.A.ws]
theorem exS (m : A) : exec (.str 1 2 0) m = { m with pc := m.pc + 4, mem := write64 m.mem (m.reg 2 + UInt64.ofNat 0) (m.reg 1) } := rfl
theorem exB (m : A) : exec (.b (-2)) m = { m with pc := m.pc + UInt64.ofInt (4 * -2) } := rfl
theorem iu3 (c : Nat) : (c % 3 = 0 → iu c = .str 1 2 0) ∧ (c % 3 = 1 → iu c = .b (-2)) ∧ (c % 3 = 2 → iu c = .addsub false false 1 1 (.imm 1)) := by
  unfold iu; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] <;> rfl
theorem u_at (c : Nat) : Uat c (u c) := by
  induction c with
  | zero => exact ⟨by decide, rfl, rfl, by decide +kernel⟩
  | succ c ih =>
    obtain ⟨a, x1, x2, w⟩ := ih
    rw [u_s]
    obtain ⟨i0, i1, i2⟩ := iu3 c
    have c3 : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases c3 with h | h | h
    · rw [i0 h, exS]
      refine ⟨?_, ?_, x2, ?_⟩
      · show (u c).pc + 4 = _; rw [a, show (c + 1) % 3 = 1 by omega, show (c + 1 + 1) % 3 = 2 by omega]; decide
      · show (u c).reg 1 = _; rw [x1, show (c + 1) / 3 = c / 3 by omega]
      · show read64 (write64 (u c).mem ((u c).reg 2 + UInt64.ofNat 0) ((u c).reg 1)) _ = _
        rw [x2, show (0x24FFFF00 + UInt64.ofNat 0 : UInt64) = 0x24FFFF00 by decide, read64_write64, x1, Nat.add_sub_cancel]
    · rw [i1 h, exB]
      refine ⟨?_, ?_, x2, ?_⟩
      · show (u c).pc + UInt64.ofInt (4 * -2) = _; rw [a, show (c + 1) % 3 = 2 by omega, show (c + 1 + 1) % 3 = 0 by omega]; decide
      · show (u c).reg 1 = _; rw [x1, show (c + 1) / 3 = c / 3 by omega]
      · show read64 (u c).mem _ = _; rw [w, show (c - 1) / 3 = (c + 1 - 1) / 3 by omega]
    · rw [i2 h, exA]
      refine ⟨?_, ?_, (show upd (u c).reg 1 ((u c).reg 1 + 1) 2 = (u c).reg 2 from upd_ne (by decide) _).trans x2, ?_⟩
      · show (u c).pc + 4 = _; rw [a, show (c + 1) % 3 = 0 by omega, show (c + 1 + 1) % 3 = 1 by omega]; decide
      · show upd (u c).reg 1 ((u c).reg 1 + 1) 1 = _
        rw [upd_eq, x1, show (c + 1) / 3 = c / 3 + 1 by omega, UInt64.ofNat_add]; rfl
      · show read64 (u c).mem _ = _; rw [w, show (c - 1) / 3 = (c + 1 - 1) / 3 by omega]
/-- What it is at, and what it looks at: nothing but its word. -/
theorem iu_at {m : A} {c : Nat} (h : m.pc = UInt64.ofNat (0x400008 + 4 * ((c + 1) % 3))) : insAt code 0x400000 m = some (iu c) := by
  have q : insAt code 0x400000 m = insAt code 0x400000 { mc with pc := UInt64.ofNat (0x400008 + 4 * ((c + 1) % 3)) } := insAt_pc h
  rw [q, show (c + 1) % 3 = (c % 3 + 1) % 3 by omega]
  have k := (by decide +kernel : ∀ r, r < 3 → insAt code 0x400000 { mc with pc := UInt64.ofNat (0x400008 + 4 * ((r + 1) % 3)) } = some (iu r)) (c % 3) (Nat.mod_lt _ (by decide))
  rw [k]; unfold iu; rw [Nat.mod_mod]
theorem iu_x (c : Nat) : isEx (iu c) = false := by
  unfold iu; split
  · rfl
  · split <;> rfl
theorem iu_off {m : A} (c : Nat) (h : m.reg 2 = 0x24FFFF00) : Off (fun y => ¬ Q y) ((iu c).touch m) := by
  unfold iu
  split
  · intro p hp i hi
    rw [show I.touch (.str 1 2 0) m = [(0x24FFFF00, 8)] from congrArg (fun a => [(a, 8)]) (show m.reg 2 + UInt64.ofNat 0 = _ by rw [h]; decide)] at hp
    obtain rfl := List.mem_singleton.mp hp
    have hi : i < 8 := hi
    have := (by decide +kernel : ∀ i, i < 8 → (0x24FFFF00 + i.toUInt64 : UInt64).toNat = 0x24FFFF00 + i) i hi
    show ¬ ¬ Q (0x24FFFF00 + i.toUInt64 : UInt64).toNat
    unfold Q; rw [this]; omega
  · split
    · exact fun _ h => by cases h
    · exact fun _ h => by cases h

/-- The word is none of the handshake's. -/
theorem q_Shd {z : Nat} (h : Q z) : ¬ Shd z := fun s => by unfold Q at h; unfold Shd at s; omega
/-- Who writes his word only writes none of the handshake's and to no other's stack. -/
theorem q_Prg {M M' : Nat → UInt8} (h : ∀ y, ¬ Q y → M' y = M y) : L.Prg 1 M M' := fun a ha ne y hy => by
  refine h y fun q => ?_
  have v := Wl.has_iv hy
  have ap : (L.iv a).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv a).1 := by
    cases a with
    | fix k => exact (by decide +kernel : ∀ k, k < 3 → (L.iv (.fix k)).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv (.fix k)).1) k ha
    | fi j k => exact (by decide +kernel : ∀ j, j < 16 → ∀ k, k < 3 → (L.iv (.fi j k)).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv (.fi j k)).1) j ha.1 k ha.2
    | sh k => exact (by decide +kernel : ∀ k, k < 7 → (L.iv (.sh k)).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv (.sh k)).1) k ha
    | r0 k => exact (by decide +kernel : ∀ k, k < 2 → (L.iv (.r0 k)).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv (.r0 k)).1) k ha
    | fr j => exact (by decide +kernel : ∀ k, k < 16 → (L.iv (.fr k)).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv (.fr k)).1) j ha
    | st j => exact (by decide +kernel : ∀ k, k < 16 → (L.iv (.st k)).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv (.st k)).1) j ha
    | sk j => exact (by decide +kernel : ∀ k, k < 16 → k ≠ 1 → (L.iv (.sk k)).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv (.sk k)).1) j ha fun e => ne (by rw [e])
    | mi j k => exact (by decide +kernel : ∀ j, j < 16 → ∀ k, k < 2 → (L.iv (.mi j k)).2 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (L.iv (.mi j k)).1) j ha.1 k ha.2
  unfold Q at q; omega

/-! ## The two in turn -/

/-- Whose step is the next, and how many each has made after `n`. -/
def ks (n : Nat) : Nat := n % 2
def tm (n : Nat) : Nat := (n + 1) / 2
def cn (n : Nat) : Nat := n / 2
theorem ks2 (n : Nat) : ks n = 0 ∨ ks n = 1 := by unfold ks; omega
theorem tm0 {n : Nat} (h : ks n = 0) : tm (n + 1) = tm n + 1 ∧ cn (n + 1) = cn n := by unfold ks at h; unfold tm cn; omega
theorem tm1 {n : Nat} (h : ks n ≠ 0) : tm (n + 1) = tm n ∧ cn (n + 1) = cn n + 1 := by unfold ks at h; unfold tm cn; omega
noncomputable def rs : Nat → Ws
  | 0 => ⟨s1.mem, fun i => if i = 0 then mc else t2, fun _ => 0, fun _ => []⟩
  | n + 1 => (rs n).put (ks n) (if ks n = 0 then (((f (tm n + 1)).1.1.lay Q (u (cn n)).mem, lgn (f (tm n)) (f (tm n + 1)) (rs n).mem ((rs n).lg 0)), (f (tm n + 1)).2) else ((exec (iu (cn n)) ((rs n).m 1), (rs n).lg 1), (rs n).v 1))
theorem rs0 {n : Nat} (h : ks n = 0) : rs (n + 1) = (rs n).put 0 (((f (tm n + 1)).1.1.lay Q (u (cn n)).mem, lgn (f (tm n)) (f (tm n + 1)) (rs n).mem ((rs n).lg 0)), (f (tm n + 1)).2) := by
  show (rs n).put (ks n) _ = _; rw [ite_eq_left h, h]
theorem rs1 {n : Nat} (h : ks n ≠ 0) : rs (n + 1) = (rs n).put 1 ((exec (iu (cn n)) ((rs n).m 1), (rs n).lg 1), (rs n).v 1) := by
  show (rs n).put (ks n) _ = _; rw [ite_eq_right h, (ks2 n).resolve_left h]
/-- **Each is where it would be alone**, but for the other's bytes in memory. -/
structure Thr (n : Nat) (w : Ws) : Prop where
  m0 : w.m 0 = (f (tm n)).1.1.lay Q (u (cn n)).mem
  v0 : w.v 0 = (f (tm n)).2
  l0 : (w.lg 0).length = (f (tm n)).1.2.length
  m1 : w.m 1 = (u (cn n)).lay (fun y => ¬ Q y) w.mem
theorem lay_not {g M : Nat → UInt8} {y : Nat} : A64proof.lay (fun y => ¬ Q y) (A64proof.lay Q g M) g y = A64proof.lay Q g M y := by
  by_cases c : Q y
  · rw [lay_out (fun n => n c), lay_in c]
  · rw [lay_in (D := fun y => ¬ Q y) c]
theorem thr (n : Nat) : Thr n (rs n) := by
  induction n with
  | zero =>
    have e : A64proof.lay Q t2.mem mc.mem = mc.mem := lay_self
    refine ⟨?_, by rw [show tm 0 = 0 from rfl, f_0]; rfl, by rw [show tm 0 = 0 from rfl, f_0]; rfl, ?_⟩
    · rw [show tm 0 = 0 from rfl, f_0]; exact (A64proof.A.lay_self mc).symm
    · exact (A64proof.A.lay_self t2).symm
  | succ n ih =>
    have mm : (rs n).mem = A64proof.lay Q (u (cn n)).mem (f (tm n)).1.1.mem := congrArg A.mem ih.m0
    by_cases h : ks n = 0
    · obtain ⟨e2, e3⟩ := tm0 h
      have o := f_ov (tm n) (u (cn n)).mem ((rs n).lg 0) ih.l0
      rw [rs0 h]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Ws.put_eq.1, e2, e3]
      · rw [Ws.put_eq.2.2, e2]
      · rw [Ws.put_eq.2.1, mm, e2]; exact o.2
      · rw [(Ws.put_ne (by decide)).1, ih.m1, e3]
        unfold A64proof.A.lay; dsimp only
        congr 1; funext y; exact lay_not.symm
    · obtain ⟨e2, e3⟩ := tm1 h
      have ua := u_at (cn n)
      have ex1 : exec (iu (cn n)) ((rs n).m 1) = (u (cn n + 1)).lay (fun y => ¬ Q y) (rs n).mem := by rw [ih.m1, u_s]; exact exec_lay _ _ (iu_off _ ua.x2)
      have mm' : (exec (iu (cn n)) ((rs n).m 1)).mem = A64proof.lay Q (u (cn n + 1)).mem (f (tm n)).1.1.mem := by
        rw [ex1]; funext y
        show A64proof.lay (fun y => ¬ Q y) (rs n).mem (u (cn n + 1)).mem y = _
        by_cases c : Q y
        · rw [lay_out (fun n => n c), lay_in c]
        · rw [lay_in (D := fun y => ¬ Q y) c, lay_out c, mm, lay_out c]
      rw [rs1 h]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(Ws.put_ne (by decide)).1, ih.m0, e2, e3]
        show A.mk .. = A.mk ..
        unfold A64proof.A.lay; dsimp only
        rw [mm']
      · rw [(Ws.put_ne (by decide)).2.2, e2]; exact ih.v0
      · rw [(Ws.put_ne (by decide)).2.1, e2]; exact ih.l0
      · rw [Ws.put_eq.1, e3]
        show _ = (u (cn n + 1)).lay (fun y => ¬ Q y) (exec (iu (cn n)) ((rs n).m 1)).mem
        rw [ex1]
        show _ = (u (cn n + 1)).lay _ (A64proof.lay _ _ _)
        unfold A64proof.A.lay; dsimp only
        congr 1; funext y
        by_cases c : Q y
        · rw [lay_out (fun n => n c), lay_out (fun n => n c)]
        · rw [lay_in (D := fun y => ¬ Q y) c, lay_in (D := fun y => ¬ Q y) c, lay_in (D := fun y => ¬ Q y) c]
theorem mem_eq (n : Nat) : (rs n).mem = A64proof.lay Q (u (cn n)).mem (f (tm n)).1.1.mem := congrArg A.mem (thr n).m0
/-- The second thread's step writes its word and no other byte. -/
theorem mem_1 {n : Nat} (h : ks n ≠ 0) {y : Nat} (q : ¬ Q y) : (rs (n + 1)).mem y = (rs n).mem y := by rw [mem_eq, mem_eq, (tm1 h).1, lay_out q, lay_out q]
/-- **Each step is one of the machine's.** -/
theorem own_ (n : Nat) : (rs n).Own κ0 L (ks n) (rs (n + 1)) := by
  have T := thr n
  by_cases h : ks n = 0
  · have o := f_ov (tm n) (u (cn n)).mem ((rs n).lg 0) T.l0
    rw [rs0 h, h]
    refine ⟨_, ?_, rfl⟩
    rw [T.m0, T.v0, mem_eq n]; exact o.1
  · rw [rs1 h, (ks2 n).resolve_left h]
    have i : insAt L.code L.base ((rs n).m 1) = some (iu (cn n)) := by rw [T.m1]; exact iu_at (m := (u (cn n)).lay _ _) (u_at (cn n)).pc
    exact ⟨_, .other (stepK_m (mstep_ins i)) fun j q => by rw [i] at q; cases q; exact iu_x _, rfl⟩
end DemoCo
end A64proof
