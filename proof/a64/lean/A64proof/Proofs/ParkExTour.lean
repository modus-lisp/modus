import A64proof.Proofs.ParkExPlace

/-!
# A whole run in which another thread's cons moves, 13: how things stand at each moment

* `Zp`: the second thread comes to the look at the flag at word 1563; all else that the two do is the program's or the collector's.
* `J`: where the two are after `n` steps of the run.  `J.turn`, `J.go`: so it stays.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a d

/-- **What the two are about to do**, and the collection's heap. -/
def Zp : Su := ⟨fun w k => if k = 1 ∧ (w.m 1).pc = 0x40186C then .look (K1 (w.m 1).reg) else .on, fun _ => gb⟩
theorem act_ne {w : Ws} {k : Nat} (h : ¬ (k = 1 ∧ (w.m 1).pc = 0x40186C)) : Zp.act w k = .on := ite_eq_right h
theorem act_lk {w : Ws} (h : (w.m 1).pc = 0x40186C) : Zp.act w 1 = .look (K1 (w.m 1).reg) := ite_eq_left ⟨rfl, h⟩
theorem act_no (w : Ws) (k : Nat) : (∀ C, Zp.act w k ≠ .enter C ∧ Zp.act w k ≠ .leave C) ∧ ∀ X, Zp.act w k ≠ .call X := by
  show (∀ C, (ite _ _ _) ≠ _ ∧ (ite _ _ _) ≠ _) ∧ ∀ X, (ite _ _ _) ≠ _
  split <;> exact ⟨fun _ => ⟨nofun, nofun⟩, nofun⟩

/-! ## How many steps each has made -/

noncomputable def u0 (n : Nat) : Nat := if n ≤ 158 then 0 else if n ≤ 158 + T0 then n - 158 else T0
noncomputable def u1 (n : Nat) : Nat := if n ≤ 158 then n else if n ≤ 158 + T0 then 158 else n - T0
theorem u1A {n : Nat} (h : n ≤ 158) : u1 n = n := ite_eq_left h
theorem u1B {t : Nat} (h : t ≤ T0) : u1 (158 + t) = 158 := by unfold u1; repeat' split
                                                              all_goals omega
theorem u1C (t : Nat) : u1 (158 + T0 + t) = 158 + t := by unfold u1; repeat' split
                                                          all_goals omega
theorem u0A {n : Nat} (h : n ≤ 158) : u0 n = 0 := ite_eq_left h
theorem u0B {t : Nat} (h : t ≤ T0) : u0 (158 + t) = t := by unfold u0; repeat' split
                                                            all_goals omega
theorem mk2_1 (M : Nat → UInt8) (x y : Sx) : (mk2 M x y).m 1 = { y.1.1 with mem := M } := rfl
theorem mk2_0 (M : Nat → UInt8) (x y : Sx) : (mk2 M x y).m 0 = { x.1.1 with mem := M } := rfl
theorem pc_mem (m : A) (M : Nat → UInt8) : ({ m with mem := M } : A).pc = m.pc := rfl
theorem m1A {n : Nat} (h : n ≤ 158) : (rs n).m 1 = (c n).1.1 := by rw [rsA h]; rfl
theorem m1B {t : Nat} (h : t ≤ T0) : (rs (158 + t)).m 1 = { (c 158).1.1 with mem := (F t).1.1.mem } := by rw [rsB h, mk2_1]
theorem m1C (t : Nat) : (rs (158 + T0 + t)).m 1 = (e t).1.1 := by
  cases t with
  | zero => rw [Nat.add_zero, m1B (Nat.le_refl _), e_z]; rfl
  | succ t => rw [rsC]; rfl
theorem m0B {t : Nat} (h : t ≤ T0) : (rs (158 + t)).m 0 = (F t).1.1 := by rw [rsB h]; rfl
theorem cP {t : Nat} (h : t ≤ 158) : (c t).1.1.pc = UInt64.ofNat (0x400000 + 4 * wu t) := by rw [(cT t h).1]; unfold wu; rw [ite_eq_left h]
theorem eP (t : Nat) : (e t).1.1.pc = UInt64.ofNat (0x400000 + 4 * wu (158 + t)) := by
  rw [show (e t).1.1.pc = _ from (dA (t := t)).1]
  unfold wu
  by_cases z : t = 0
  · subst z; decide
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
/-- Where the second thread is. -/
theorem pc1 (n : Nat) : ((rs n).m 1).pc = UInt64.ofNat (0x400000 + 4 * wu (u1 n)) := by
  rcases parts n with h | ⟨t, rfl, h⟩ | ⟨t, rfl⟩
  · rw [m1A (by omega), u1A (by omega), cP (by omega)]
  · rw [m1B (by omega), u1B (by omega), pc_mem]; exact cP (Nat.le_refl _)
  · rw [m1C, u1C, eP]
theorem pc73 (n : Nat) : ((rs n).m 1).pc = 0x40186C ↔ u1 n = 73 := by
  have w := wuT (u1 n)
  rw [pc1]
  constructor
  · intro h; exact w.2.1.mp (wd_inj (h.trans (by decide : (0x40186C : UInt64) = UInt64.ofNat (0x400000 + 4 * 1563))) (by omega) (by decide))
  · intro h; rw [h, show wu 73 = 1563 by decide]; decide
/-- Whose step it is, it makes one; the other none. -/
theorem us (n : Nat) : (ks n = 1 ∧ u1 (n + 1) = u1 n + 1 ∧ u0 (n + 1) = u0 n) ∨ (ks n = 0 ∧ u1 (n + 1) = u1 n ∧ u0 (n + 1) = u0 n + 1 ∧ u0 n < T0 ∧ n = 158 + u0 n) := by
  rcases parts n with h | ⟨t, rfl, h⟩ | ⟨t, rfl⟩
  · exact .inl ⟨ksA h, by rw [u1A (by omega), u1A (by omega)], by rw [u0A (by omega), u0A (by omega)]⟩
  · exact .inr ⟨ksB h, by rw [Nat.add_assoc, u1B (by omega), u1B (by omega)], by rw [Nat.add_assoc, u0B (by omega), u0B (by omega)], by rw [u0B (by omega)]; exact h, by rw [u0B (by omega)]⟩
  · refine .inl ⟨ksC t, by rw [Nat.add_assoc, u1C, u1C]; rfl, ?_⟩
    unfold u0; repeat' split
    all_goals omega

/-! ## What the second thread writes in its program -/

/-- On its stack, and the limit in its CPU's block, which the poll keeps there. -/
def S1 (y : Nat) : Prop := (0x24FFFD00 ≤ y ∧ y < 0x25000010) ∨ (0x26001038 ≤ y ∧ y < 0x26001040)
/-- What a step writes is there. -/
def wst (x : Sx) : Bool :=
  match insAt code 0x400000 x.1.1 with
  | some i => !isSto i || (i.touch x.1.1).all fun p => (Nat.ble 0x24FFFD00 p.1.toNat && Nat.ble (p.1.toNat + p.2) 0x25000010) || (Nat.ble 0x26001038 p.1.toNat && Nat.ble (p.1.toNat + p.2) 0x26001040)
  | none => true
set_option maxRecDepth 100000 in
theorem wstC : ∀ t, t < 73 → wst (c t) = true := by decide +kernel
theorem nosD : ∀ t, t < 99 → 42 ≤ t → nos (d t) = true := dAll.1.2
theorem wst_fr {x : Sx} (w : wst x = true) {y : Nat} (n : ¬ S1 y) : (nxt x).1.1.mem y = x.1.1.mem y := by
  refine nxt_fr fun i hi hs p hp k hk e => n ?_
  unfold wst at w; rw [hi] at w; dsimp only at w
  rw [hs, Bool.not_true, Bool.false_or] at w
  have e : (p.1 + k.toUInt64).toNat = y := e
  unfold S1
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp w p hp) with q | q <;>
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp q
    have h1 := Nat.le_of_ble_eq_true h1; have h2 := Nat.le_of_ble_eq_true h2
    have s := an (a := p.1.toNat) (i := k) (by omega)
    rw [UInt64.ofNat_toNat, e] at s
    omega
theorem nos_fr {x : Sx} (w : nos x = true) (y : Nat) : (nxt x).1.1.mem y = x.1.1.mem y := by
  refine nxt_fr fun i hi hs => ?_
  unfold nos at w; rw [hi] at w; dsimp only at w
  rw [hs] at w; cases w
theorem d_fr {t : Nat} (h : 42 ≤ t) (y : Nat) : (d (t + 1)).1.1.mem y = (d t).1.1.mem y := by
  by_cases l : t < 99
  · rw [d_s]; exact nos_fr (nosD t l h) y
  · rw [d_ge (t := t) (by omega), d_ge (t := t + 1) (by omega)]
/-- **Once it is out of the piece it writes nothing any more.** -/
theorem mem2 {n : Nat} (k : ks n = 1) (b : 200 ≤ u1 n) (y : Nat) : (rs (n + 1)).mem y = (rs n).mem y := by
  have e : ∀ n, (rs n).mem = ((rs n).m 1).mem := fun _ => rfl
  rw [e, e]
  rcases parts n with h' | ⟨t, rfl, h'⟩ | ⟨t, rfl⟩
  · rw [u1A (by omega)] at b; omega
  · rw [ksB h'] at k; cases k
  · rw [u1C] at b
    rw [Nat.add_assoc, m1C, m1C]
    show A64proof.lay NT _ _ y = A64proof.lay NT _ _ y
    by_cases z : NT y
    · rw [lay_in z, lay_in z]
    · rw [lay_out z, lay_out z]; exact d_fr (by omega) y
/-- **Its steps in the program leave all but its stack, and one word.** -/
theorem mem1 {n : Nat} (k : ks n = 1) (b : u1 n < 73 ∨ 200 ≤ u1 n) {y : Nat} (h : ¬ S1 y) : (rs (n + 1)).mem y = (rs n).mem y := by
  rcases b with b | b
  · have e : ∀ n, (rs n).mem = ((rs n).m 1).mem := fun _ => rfl
    rw [e, e]
    rcases parts n with h' | ⟨t, rfl, h'⟩ | ⟨t, rfl⟩
    · rw [u1A (by omega)] at b
      rw [m1A (by omega), m1A (by omega), c_s]; exact wst_fr (wstC n b) h
    · rw [ksB h'] at k; cases k
    · rw [u1C] at b; omega
  · exact mem2 k b y

/-! ## How things stand -/

/-- The first thread's place after `t` steps. -/
def P0 (t : Nat) : Pl → Prop
  | .flag X _ _ => X = X0 ∧ t ≤ 273
  | .coll X _ r g m1 _ _ | .give X _ r g m1 _ _ | .p3 X _ r g m1 _ _ _ _ => (X = X0 ∧ g = gb) ∧ m1.mem = W ∧ r 18 = 0x10000000 ∧ r 24 = 0x50000010 ∧ r 25 = 0x50000010
  | _ => False
/-- What the second one is at after `u` steps. -/
def One (u : Nat) (x : Tst) : Prop :=
  ((∃ g, x.R 1 = .prog g) ∧ (x.s.th 1).pc = .run ∧ x.μ 1 = 0 ∧ (u ≤ 73 ∨ 200 ≤ u)) ∨ ∃ r g, x.R 1 = .cm (K1 r) g ∧ 73 ≤ u ∧ u ≤ 200
/-- **How things stand after `n` steps.** -/
structure J (n : Nat) (x : Tst) : Prop where
  T : Tour L 0 κ0 x (rs n)
  z : P0 (u0 n) x.p
  one : One (u1 n) x
  oth : ∀ j, j < 16 → j ≠ 0 → j ≠ 1 → (∃ g, x.R j = .prog g) ∧ (x.s.th j).pc = .out
  /-- as long as the first thread has the flag the second one is not past it -/
  np : n < 158 + T0 → (x.s.th 1).pc ≠ .p3 false
  /-- and until the second one waits the first one has made no step -/
  ph : n < 158 → ∃ X m r, x.p = .flag X m r
/-- On the way to where it waits it is not. -/
theorem np_of {n : Nat} {x : Tst} (T : Tour L 0 κ0 x (rs n)) (o : One (u1 n) x) (h : n ≤ 158) : (x.s.th 1).pc ≠ .p3 false := fun q => by
  rcases o with ⟨-, r, -⟩ | ⟨r, g, hr, -⟩
  · rw [r] at q; cases q
  · have i := T.all.is 1 (by decide)
    rw [hr, q, m1A h] at i; exact no_p3 h i.2.2
theorem P0.np {t : Nat} {p : Pl} (h : P0 t p) : p ≠ .prog := by rintro rfl; exact h

theorem J.start : J 0 xs where
  T := start_
  z := ⟨rfl, by rw [u0A (by omega)]; omega⟩
  one := .inl ⟨⟨_, rfl⟩, atS.1.2, rfl, by rw [u1A (by omega)]; omega⟩
  oth j hj n0 n1 := ⟨⟨⟨0, 0, 0⟩, by show RS j = _; unfold RS; exact ite_eq_right n0⟩, atS.2 j hj n0 n1⟩
  np _ := by rw [show (xs.s.th 1).pc = .run from atS.1.2]; nofun
  ph _ := ⟨_, _, _, rfl⟩

section
variable {n : Nat} {x y : Tst} {w' : Ws}
/-- What the piece says of the second thread's machine. -/
theorem J.cm (j : J n x) {r : Nat → UInt64} {g : Gh} (h : x.R 1 = .cm (K1 r) g) : (K1 r).On (x.s.th 1).pc g ((rs n).m 1) := by
  have q := j.T.all.is 1 (by decide)
  rw [h] at q; exact q.2.2
/-- It is at its end after 200 steps, and not before. -/
theorem J.end_ (j : J n x) {r : Nat → UInt64} {g : Gh} (h : x.R 1 = .cm (K1 r) g) : (K1 r).End (x.s.th 1).pc g ((rs n).m 1) ↔ u1 n = 200 := by
  constructor
  · intro f
    have w := wuT (u1 n)
    obtain ⟨-, q⟩ := fin_pc f
    rw [pc1] at q
    rcases q with q | q
    · exact w.2.2.1.mp (wd_inj q (by omega) (by decide))
    · exact absurd (wd_inj q (by omega) (by decide)) w.2.2.2.1
  · intro u
    have o := j.cm h
    rcases parts n with h' | ⟨t, rfl, h'⟩ | ⟨t, rfl⟩
    · rw [u1A (by omega)] at u; omega
    · rw [u1B (by omega)] at u; omega
    · rw [u1C] at u
      obtain rfl : t = 42 := by omega
      rw [m1C] at o ⊢; exact fin_w o

open Classical in
/-- **The second one goes from one thing to the next, or makes a step.** -/
theorem J.one1 (j : J n x) (N : Nx Zp 1 x (rs n) y w') (hw : w' = rs n ∨ (w' = rs (n + 1) ∧ ks n = 1)) : One (if w' = rs n then u1 n else u1 n + 1) y := by
  have O := N.ot (by decide)
  have t := N.nt (.inl (by decide))
  have ne : w' ≠ rs n → w' = rs (n + 1) ∧ ks n = 1 := fun q => hw.resolve_left q
  obtain ⟨v, eμ, cn⟩ := N.μ
  have cn := cn (.inr (by decide))
  rcases j.one with ⟨⟨g, hr⟩, run, μ0, b⟩ | ⟨r, g, hr, b1, b2⟩
  · rw [hr] at t O
    obtain ⟨o1, o2⟩ := O.1 trivial
    have look : ∀ {C}, Zp.act (rs n) 1 = .look C → u1 n = 73 ∧ C = K1 ((rs n).m 1).reg := fun q => by
      by_cases pc : ((rs n).m 1).pc = 0x40186C
      · rw [act_lk pc] at q; cases q; exact ⟨(pc73 n).mp pc, rfl⟩
      · rw [act_ne fun h => pc h.2] at q; cases q
    generalize hy : y.R 1 = ry at t o1 o2
    cases t with
    | to t =>
      cases t
      obtain ⟨on, pc⟩ := o1 trivial
      have b' : w' ≠ rs n → u1 n ≠ 73 := fun _ q => by rw [act_lk ((pc73 n).mpr q)] at on; cases on
      refine .inl ⟨⟨g, hy⟩, pc.trans run, ?_, ?_⟩
      · rw [eμ, upm_eq]
        have c := cn.c
        rw [μ0] at c
        have e : read64 w'.mem 0x10000EE0 = read64 (rs n).mem 0x10000EE0 := by
          by_cases q : w' = rs n
          · rw [q]
          · obtain ⟨rfl, k⟩ := ne q
            have b' := b' q
            exact rd_bytes (by decide) fun z hz => mem1 k (by omega) (by have hz : 0x10000EE0 ≤ z ∧ z < 0x10000EE0 + 8 := hz; unfold S1; omega)
        rw [e] at c
        exact (UInt64.add_right_inj _).mp c.symm
      · split
        · exact b
        · have b' := b' ‹_›; omega
    | «fin» h => exact absurd trivial h
    | enter q => exact absurd q ((act_no _ _).1 _).1
    | leave q => exact absurd q ((act_no _ _).1 _).2
    | @look g C g' q =>
      obtain ⟨u, rfl⟩ := look q
      have e := o2 (fun h => h)
      rw [ite_eq_left e, u]
      exact .inr ⟨_, _, hy, by omega, by omega⟩
  · rw [hr] at t O
    obtain ⟨o1, o2⟩ := O.2 (fun h => h)
    have μx : x.μ 1 = 0 := j.T.rest.z 1 (by decide) (by decide) (.inl fun h => by rw [hr] at h; exact h)
    generalize hy : y.R 1 = ry at t o1 o2
    cases t with
    | to t =>
      obtain ⟨g', rfl⟩ := t
      refine .inr ⟨r, g', hy, ?_, ?_⟩ <;> split <;> try omega
      have n200 : u1 n ≠ 200 := fun q => o2 (fun h => h) ((j.end_ hr).mpr q)
      omega
    | «fin» h =>
      obtain ⟨e, f, pc⟩ := o1 trivial
      have u := (j.end_ hr).mp f
      refine .inl ⟨⟨_, hy⟩, pc.trans f.1, ?_, ?_⟩
      · rw [eμ, upm_eq]
        have c := cn.c
        rw [μx, e] at c
        exact (UInt64.add_right_inj _).mp c.symm
      · rw [ite_eq_left e]; omega

/-- At a word that touches the others' bytes a way is at its end. -/
theorem way_at {D K : Nat → Prop} {cd : List UInt32} {base : Nat} {Q : A → Prop} {m : A} (h : Way D K cd base Q m) (n : ¬ Off D (mtouch cd base m)) : ∃ m', Q m' ∧ m'.pc = m.pc := by
  obtain ⟨k, m', q, f⟩ := h
  cases q with
  | refl => exact ⟨_, f m.mem, rfl⟩
  | step o _ _ _ _ => exact absurd o n
/-- None of the words of the wait is at 0x23013088; so at step 274 it does not wait any more. -/
theorem no274 {r : Nat → UInt64} {s : Stw.S} {w : Ws} {R : Nat → Rl} (A : All L 0 s w R) (hr : R 0 = .tk (X0.t r)) (e : (w.m 0).pc = UInt64.ofNat (0x400000 + 4 * 1843)) (tc : mtouch code 0x400000 (w.m 0) = [(0x23013088, 8)]) : False := by
  have is0 := A.is 0 (by decide)
  rw [hr] at is0
  obtain ⟨ok, -, o⟩ := is0
  have no : ∀ {D : Nat → Prop}, D 0x23013088 → ¬ Off D (mtouch code 0x400000 (w.m 0)) := fun d q => by
    rw [tc] at q; exact q _ List.mem_cons_self 0 (by decide) d
  rcases o with ⟨c, j, -, t, -⟩ | ⟨R0, hc, ⟨c, -, t, -⟩, -⟩
  · obtain ⟨m', h, pc⟩ := way_at t (no fun ⟨i, hi, b⟩ => by rw [tw] at b; exact tlW i (by omega) b)
    have hc := h.cut
    obtain ⟨R, H, -⟩ := h
    have l := (by decide : ∀ c ∈ tcuts, c < 428) c hc
    have q := H.pc
    rw [pc, e, Ptw] at q
    have := wd_inj (b := 1415 + c) (q.trans (by congr 1; omega)) (by decide) (by omega); omega
  · have hi := (by decide : ∀ c ∈ Gcr.cuts, c < 120 ∧ Pk.ph c ≤ 19) c t.cut
    obtain ⟨m', h, pc⟩ := way_at t (no fun ⟨i, hi', _, b⟩ => by rw [Tk.pw hc (by omega), tw] at b; exact tlW _ (Tk.g_lt ok.me i) b)
    obtain ⟨R, H, -⟩ := h
    have q := H.pc
    rw [pc, e, show ((X0.t r).pk R0).P = (X0.t r).P from rfl, Ptw] at q
    have := wd_inj (b := 1415 + c) (q.trans (by congr 1; omega)) (by decide) (by omega); omega

theorem m0_30 (X : Cll) (r : Nat → UInt64) (m1 : A) : (Gb.m0 X r m1).reg 30 = read64 (Gb.wm X m1.mem) (frA (UInt64.ofNat X.C.sp) 26) := by
  unfold Gb.m0 callNow Gb.mz
  dsimp only
  rw [show frO.findIdx? (· == 30) = some 26 by decide]
  rfl
theorem w30 : read64 (Gb.wm X0 W) (frA (UInt64.ofNat X0.C.sp) 26) = 0x400000 := by rw [wmW]; decide +kernel
/-- **The collection comes back where the call was made from.** -/
theorem m5pc {r : Nat → UInt64} {m0 m1 m m5 : A} {M : Nat → UInt8} (hm : m1.mem = W) (h1 : r 18 = 0x10000000) (h2 : r 24 = 0x50000010) (h3 : r 25 = 0x50000010) (d : X0.Did r gb m0 m1 m m5 M) : m5.pc = 0x400000 := by
  obtain ⟨ρ, q, p, S⟩ := d.back.sw
  have R := rdW hm h1 h2 h3
  have e : (Gb.m0 X0 r m1).reg 30 = 0x400000 := by rw [m0_30, hm]; exact w30
  rw [S.pc, e]
  exact S.mv.non _ (no_ptr R.rs.ok R.rs.stk (.inr (by decide)))

/-- **The first one goes from one thing to the next.** -/
theorem J.z0 (j : J n x) (k : ks n = 0) (N : Nx Zp 0 x (rs n) y (rs n)) (T : Tour L 0 κ0 y (rs n)) : P0 (u0 n) y.p := by
  have z := j.z
  rcases N.p with ⟨e, -⟩ | ⟨-, tu⟩
  · rw [e]; exact z
  have hist := T.hist
  have at0 := j.T.at_
  generalize y.p = p at tu ⊢; generalize y.H = H at tu hist; generalize x.p = p' at tu z at0; generalize x.H = H' at tu
  have l : u0 n < T0 ∧ n = 158 + u0 n := by rcases us n with q | q; rw [q.1] at k; cases k; exact q.2.2.2
  have hm : (rs n).m 0 = (F (u0 n)).1.1 := by
    have q := m0B (Nat.le_of_lt l.1)
    rw [← l.2] at q; exact q
  cases tu with
  | call => exact z.elim
  | look => exact z.elim
  | back => exact z.elim
  | wants => exact z.elim
  | flag => exact z.elim
  | coll h =>
    obtain ⟨rfl, ht⟩ := z
    rw [hm, F_a (by omega)] at h
    have s := scanP ht h
    exact ⟨⟨rfl, rfl⟩, by rw [hm, F_a (by omega)]; exact s.1, s.2⟩
  | give => exact z
  | out => exact z
  | home =>
    obtain ⟨⟨rfl, rfl⟩, h0, h1, h2, h3⟩ := z
    obtain ⟨d, -, -, pc, -⟩ := hist _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    exact F_lt l.1 (by rw [← hm]; exact pc.trans (m5pc h0 h1 h2 h3 d))
  | none => exact z.elim
theorem J.oth1 (j : J n x) {k : Nat} (hk : k = 0 ∨ k = 1) (N : Nx Zp k x (rs n) y w') : ∀ i, i < 16 → i ≠ 0 → i ≠ 1 → (∃ g, y.R i = .prog g) ∧ (y.s.th i).pc = .out := fun i hi n0 n1 => by
  obtain ⟨r, e⟩ := N.R
  have n : i ≠ k := by omega
  rw [e, upt_ne n, N.pc i n]; exact j.oth i hi n0 n1
/-- What the first one does leaves the second one where it is. -/
theorem J.one0 (j : J n x) (N : Nx Zp 0 x (rs n) y w') : One (u1 n) y := by
  obtain ⟨r, e⟩ := N.R
  obtain ⟨v, eμ, -⟩ := N.μ
  unfold One
  rw [e, upt_ne (by decide), N.pc 1 (by decide), eμ, upm_ne (by decide)]; exact j.one
/-- **From one thing to the next.** -/
theorem J.turn (j : J n x) (N : Nx Zp (ks n) x (rs n) y (rs n)) (T : Tour L 0 κ0 y (rs n)) : J n y := by
  rcases ks2 n with k | k <;> rw [k] at N
  · exact ⟨T, j.z0 k N T, j.one0 N, j.oth1 (.inl rfl) N, fun h => by rw [N.pc 1 (by decide)]; exact j.np h, fun h => by rw [ksA h] at k; cases k⟩
  · have o := j.one1 N (.inl rfl)
    have ep := (N.p.resolve_right fun q => absurd q.1 (by decide)).1
    rw [ite_eq_left rfl] at o
    exact ⟨T, by rw [ep]; exact j.z, o, j.oth1 (.inr rfl) N, fun h => np_of T o (Nat.le_of_not_lt fun q => by rw [show ks n = 0 from ite_eq_left ⟨by omega, h⟩] at k; cases k), by rw [ep]; exact j.ph⟩
/-- **Whoever makes the next step.** -/
theorem J.go (j : J n x) (N : Nx Zp (ks n) x (rs n) y (rs (n + 1))) (T : Tour L 0 κ0 y (rs (n + 1))) (e : y.p = x.p) : J (n + 1) y := by
  rcases us n with ⟨k, e1, e0⟩ | ⟨k, e1, e0, l, hn⟩ <;> rw [k] at N
  · suffices o : One (u1 (n + 1)) y from
      ⟨T, by rw [e, e0]; exact j.z, o, j.oth1 (.inr rfl) N, fun h => np_of T o (Nat.le_of_not_lt fun q => by rw [show ks n = 0 from ite_eq_left ⟨by omega, by omega⟩] at k; cases k), fun h => by rw [e]; exact j.ph (by omega)⟩
    have o := j.one1 N (.inr ⟨rfl, k⟩)
    rw [e1]
    split at o
    case isFalse => exact o
    rename_i q
    -- it stays at the branch to itself
    have ge : 256 ≤ u1 n := Nat.le_of_not_lt fun l => by
      have q := congrArg (fun w : Ws => (w.m 1).pc) q
      replace q : ((rs (n + 1)).m 1).pc = ((rs n).m 1).pc := q
      rw [pc1, pc1, e1] at q
      exact (wuT (u1 n)).2.2.2.2 l (wd_inj q (by have := (wuT (u1 n + 1)).1; omega) (by have := (wuT (u1 n)).1; omega)).symm
    rcases o with ⟨a, b, c, -⟩ | ⟨r, g, a, b, c⟩
    · exact .inl ⟨a, b, c, .inr (by omega)⟩
    · omega
  · refine ⟨T, ?_, by rw [e1]; exact j.one0 N, j.oth1 (.inl rfl) N, fun h => by rw [N.pc 1 (by decide)]; exact j.np (by omega), fun h => by omega⟩
    have z := j.z
    have at_ := T.at_
    have hm : (rs (n + 1)).m 0 = (F (u0 n + 1)).1.1 := by
      have := m0B (t := u0 n + 1) (by omega)
      rw [← Nat.add_assoc, ← hn] at this; exact this
    have A := T.all
    rw [← e] at z; rw [e0]
    generalize y.p = p at z at_ ⊢
    cases p with
    | flag X m0 r =>
      obtain ⟨rfl, ht⟩ := z
      refine ⟨rfl, Nat.lt_of_le_of_ne ht fun q => ?_⟩
      obtain ⟨-, hr, -⟩ := at_
      rw [q, F_a (by omega)] at hm
      exact no274 (r := r) A hr (by rw [hm, (aT 274 (by omega)).1]; rfl) (by rw [hm]; exact tc274)
    | coll | give | p3 => exact z
    | _ => exact z.elim
theorem J.rea (h : Rea L 0 κ0 Zp rs ks xs n x) : J n x := by
  induction h with
  | start => exact .start
  | turn _ N T ih => exact ih.turn N T
  | go _ N T e ih => exact ih.go N T e.1
theorem J.tns {w' : Ws} (h : Tns L 0 κ0 Zp (ks n) (rs n) w' x y) (j : J n x) : J n y := by
  induction h with
  | nil => exact j
  | cons _ N B _ ih => exact ih (j.turn N B)
end
end DemoWt
end A64proof
