import A64proof.Proofs.AmongCollE

/-!
# A whole run that comes back from a collection, 6: the theorem

* `asks_`: what is asked of each step (`Asks`) holds: thread 0 finds the flag taken by no one else, thread 1 sleeps and writes its own word only; and when all have been waited for, what `Gb.Rd` asks is `rd_`.
* `alone_`: and what is asked of the first thread's program, and of the other one (`Pth.Alone`).
* `counts`: the second thread's word, from where the collection begins on.
* `back`: **the first thread calls the collector, waits, collects and comes back**, while the second one, in a safe region, writes on its stack; from some step on it is in its program, and the list has that one collection, which did what it should (`Ev.Ok`).
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoCo
open DemoAm
open DemoSt (env s1 readyS1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] b

section
variable {t n : Nat} {w : Ws} {x y : Tst}

/-! ## What is asked of a step -/

theorem tQ : ∀ i, i < 40 → ((X'.t fun _ => 0).w i).toNat + 8 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ ((X'.t fun _ => 0).w i).toNat := by decide +kernel
/-- No other has the flag. -/
theorem calm0 (j : J t w x) (T : Tour L 0 κ0 x w) (a : Stw.Act) : Stw.Calm x.s 0 a := fun ⟨n, n0⟩ => by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp n
  have hh := (T.inv.hold k).mpr hk
  have lt := T.inv.lt hk
  obtain ⟨g, hr⟩ := j.oth k lt fun e => n0 (by rw [hk, e])
  have q := T.all.is k lt
  rw [hr] at q
  obtain ⟨a, -⟩ := q
  exfalso
  generalize (x.s.th k).pc = p at a hh
  rcases a with rfl | rfl | a
  · cases hh
  · cases hh
  · cases p <;> first | (cases hh; done) | (cases a)
theorem calm1 (j : J t w x) (a : Stw.Act) : Stw.Calm x.s 1 a := fun _ => by rw [j.sl.1]; trivial

/-- It begins in order. -/
theorem start_ : Tour L 0 κ0 xs (rs 0) :=
  ⟨reach0, all_of wd0, ⟨rfl, .inl ⟨_, rfl⟩⟩, tour0.rest (κ := κ0), fun _ => ⟨by decide +kernel, 0, by decide +kernel⟩, fun _ h => by cases h⟩
theorem J.start : J (tm 0) (rs 0) xs :=
  ⟨mch_ 0, fun _ _ _ => ⟨_, rfl⟩, ⟨by decide +kernel, by show read64 s1.mem _ = 2; decide +kernel⟩, .inl (Nat.zero_le _), fun h => absurd rfl h, fun _ => ⟨_, rfl⟩, fun _ _ => rfl,
    fun _ h => absurd h (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) Nb_gt))⟩
theorem J.one (j : J (tm n) (rs n) x) (N : Nx Zr (ks n) x (rs n) y (rs n)) (T : Tour L 0 κ0 y (rs n)) : J (tm n) (rs n) y := by
  rcases ks2 n with e | e <;> rw [e] at N
  · exact j.turn N T
  · exact j.go1 N T (mch_ n)
/-- **Whoever makes the next step**, so it stays. -/
theorem J.goes (j : J (tm n) (rs n) x) (N : Nx Zr (ks n) x (rs n) y (rs (n + 1))) (T : Tour L 0 κ0 y (rs (n + 1))) (e : y.p = x.p ∧ y.H = x.H) : J (tm (n + 1)) (rs (n + 1)) y := by
  have M := mch_ (n + 1)
  by_cases c : ks n = 0
  · rw [c] at N; rw [(tm0 c).1] at M ⊢
    exact j.go0 N T e M
  · rw [(ks2 n).resolve_left c] at N; rw [(tm1 c).1] at M ⊢
    exact j.go1 N T M
theorem J.rea (h : Rea L 0 κ0 Zr rs ks xs n x) : J (tm n) (rs n) x := by
  induction h with
  | start => exact .start
  | turn _ N T ih => exact ih.one N T
  | @go n x y _ N T e ih =>
    exact ih.goes N T e
theorem J.tns {w' : Ws} (h : Tns L 0 κ0 Zr (ks n) (rs n) w' x y) (j : J (tm n) (rs n) x) : J (tm n) (rs n) y := by
  induction h with
  | nil => exact j
  | cons _ N B _ ih => exact ih (j.one N B)

theorem mem01 : (w0.m 0).mem = s1.mem ∧ read64 s1.mem (L.ad (.st 0)) = 3 ∧ (read64 W (L.ad (.r0 0))).toNat < 1000 := ⟨rfl, by decide +kernel, by decide +kernel⟩
/-- Its own steps in the program leave memory. -/
theorem mem_p (h : t = 0 ∨ Nb ≤ t) : (f (t + 1)).1.1.mem = (f t).1.1.mem := by
  rcases h with rfl | h
  · rw [f_0, f_1]; rfl
  · rw [(f_gt (show Nb < t + 1 by omega)).2]
    by_cases c : t = Nb
    · rw [c]
    · rw [(f_gt (show Nb < t by omega)).2]

/-- The first thread's steps in the program leave memory; the second one's leave all but its word, which is its own. -/
theorem mem_0 (h : ks n = 0) (p : tm n = 0 ∨ Nb ≤ tm n) : (rs (n + 1)).mem = (rs n).mem := by rw [mem_eq, mem_eq, (tm0 h).1, (tm0 h).2, mem_p p]
theorem q_Shd {z : Nat} (h : Q z) : ¬ Shd z := fun s => by unfold Q at h; unfold Shd at s; omega
theorem q_Prg (h : ks n ≠ 0) : L.Prg 1 (rs n).mem (rs (n + 1)).mem := fun a ha ne y hy => by
  refine mem_1 h fun q => ?_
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
/-- And none that the first one is at, wherever that is. -/
theorem J.q_D (j : J t w x) {z : Nat} (q : Q z) : x.p.D z := by
  have wS := q_wS q
  by_cases c : x.p = .prog
  · rw [c]; trivial
  · have I := (j.inn c).1
    have b := j.bd
    unfold In at I
    generalize x.p = p at I b c ⊢
    cases p with
    | prog => exact absurd rfl c
    | coll => obtain ⟨rfl, -⟩ := b; exact DemoCo.q_D q
    | p1 | look | p2 | flag | give | p3 | p4 => obtain ⟨⟨rfl, -⟩, -⟩ := I; exact wS

/-- **What is asked of each step holds.** -/
theorem asks_ (n : Nat) (x : Tst) (hx : Rea L 0 κ0 Zr rs ks xs n x) (T : Tour L 0 κ0 x (rs n)) : Asks L 0 Zr x (rs n) (ks n) (rs (n + 1)) := by
  have j := J.rea hx
  have no := fun k C => act_no (rs n) k C
  by_cases h : ks n = 0
  · rw [h]
    have a0 := act_0 (rs n)
    rw [j.m.pc] at a0
    by_cases c : x.p = .prog
    · have b := j.bd
      rw [c] at b
      have b : tm n ≤ 1 ∨ Nb ≤ tm n := b
      refine ⟨calm0 j T, fun _ _ _ q => ?_, fun _ _ _ _ q => absurd q (no _ _).1, fun _ _ _ _ q => absurd q (no _ _).2.1, fun _ _ _ _ q => absurd q (no _ _).2.2, fun _ g X hr q => ?_, fun X m0 ρ _ hp => ?_⟩
      · have z : x.μ 0 = 0 := by have q := T.at_; rw [c] at q; exact q.1
        have n1 : tm n ≠ 1 := fun e => by
          rw [a0, ite_eq_left ((pcf b).mpr e)] at q; cases q
        have m := mem_0 h (by omega)
        exact ⟨fun _ _ _ _ _ => by rw [m], ⟨0, by rw [z]; exact .same fun _ _ => by rw [m], fun _ => rfl⟩, fun q => absurd rfl q⟩
      · rw [a0] at q
        split at q
        case isFalse => cases q
        rename_i pc
        cases q
        have e := (pcf b).mp pc
        have m := j.m.e (.inl (by omega))
        rw [e, f_1] at m
        refine ⟨rfl, ?_, okX', by rw [m]; exact here'⟩
        have i := T.all.is 0 (by decide)
        rw [hr] at i
        obtain ⟨a, b, -⟩ := i
        have b : read64 (rs n).mem (L.ad (.st 0)) = _ := b
        rw [show (rs n).mem = s1.mem from congrArg A.mem m, mem01.2.1] at b
        rcases a with a | a | a
        · exact a
        · rw [a] at b; exact absurd b (by decide)
        · rw [a] at b; exact absurd b (by decide)
      · rw [c] at hp; cases hp
    · refine Asks.way c (calm0 j T) fun X m0 r hp hs => ?_
      obtain ⟨I, -⟩ := j.inn c
      have b := j.bd
      have at_ := T.at_
      have i := T.all.is 0 (by decide)
      unfold In at I
      rw [hp] at I b at_
      obtain ⟨⟨rfl, rfl⟩, -⟩ := I
      obtain ⟨-, hr, -⟩ := at_
      rw [hr, hs] at i
      obtain ⟨tk, -, i⟩ := i
      have i : (X'.t r).At (.scan 0) _ { (rs n).m 0 with mem := (f (tm n)).1.1.mem } := Tk.At.oth tk i fun i hi y hy => by
        refine (j.m.mem fun q => ?_).symm
        have i40 : i < 40 := (by decide : ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 24], i < 40) i hi
        have l := tQ i i40
        have b : Bw ((X'.t fun _ => 0).w i) y := hy
        unfold Bw at b; unfold Q at q; omega
      rw [← j.m.alone] at i
      obtain ⟨lo, hm, h1, h2, h3⟩ := scan_ b.2 i
      have hm : ((rs n).m 0).mem = W := by rw [j.m.e (.inr ⟨lo, b.2⟩)]; exact hm
      have R := rd_ hm h1 h2 h3
      refine ⟨R, fun i hi n0 => ?_, ?_⟩
      · obtain ⟨g, e⟩ := j.oth i hi n0
        rw [e]; exact R.rp i hi n0 g _
      · have q := T.all.cnt fun i hi => by
          by_cases i0 : i = 0
          · subst i0; rw [hr]; nofun
          · obtain ⟨g, e⟩ := j.oth i hi i0; rw [e]; nofun
        have q := congrArg UInt64.toNat q
        rw [show (rs n).mem = W from hm, on T.all.cntB] at q
        have := mem01.2.2
        omega
  · rw [(ks2 n).resolve_left h]
    refine ⟨calm1 j, fun _ g hr q => ⟨q_Prg h, ⟨x.μ 1, .same fun _ s => mem_1 h fun q => q_Shd q s, fun c => ?_⟩, fun _ _ d => mem_1 h fun q => d (j.q_D q)⟩, fun _ _ _ _ q => absurd q (no _ _).1, fun _ _ _ _ q => absurd q (no _ _).2.1, fun _ _ _ _ q => absurd q (no _ _).2.2, fun _ _ X _ q => ?_, fun _ _ _ q => by cases q⟩
    · exact T.rest.z 1 (by decide) (by decide) (.inr (c.resolve_left (by decide)))
    · rw [act_1 _ (by decide)] at q; cases q

/-! ## What is asked of the program -/

/-- The program's four places: the collector's first word, word 1278, and its own two. -/
theorem pc4 (h : t ≤ 1 ∨ Nb ≤ t) : f t = ((mc, []), 0) ∨ (f t).1.1 = w0.m 0 ∨ (f t).1.1.pc = 0x400000 ∨ (f t).1.1.pc = 0x400004 := by
  rcases h with h | h
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact .inl f_0
    · exact .inr (.inl f_1)
  · by_cases c : t = Nb
    · subst c; exact .inr (.inr (.inl f_N))
    · exact .inr (.inr (.inr (f_gt (by omega)).1))
theorem pcs4 (h : t ≤ 1 ∨ Nb ≤ t) : (f t).1.1.pc ∈ [0x400400, 0x4017FC, 0x400000, 0x400004] := by
  rcases pc4 h with e | e | e | e <;> rw [e]
  · rw [pcP.2.2.2]; decide
  · rw [pcP.2.1]; decide
  · decide
  · decide
theorem tch_b {m : A} (h : m.pc = 0x400000 ∨ m.pc = 0x400004) : tch code 0x400000 m = [] := by
  have a0 : ((fetch code 0x400000 (0x400000 : UInt64).toNat).bind fun w => decode w.toNat) = some (.b 1) := by decide +kernel
  have a1 : ((fetch code 0x400000 (0x400004 : UInt64).toNat).bind fun w => decode w.toNat) = some (.b 0) := by decide +kernel
  have c0 : ((fetch code 0x400000 (0x400000 : UInt64).toNat).bind fun w => decodeF w.toNat) = none := by decide +kernel
  have c1 : ((fetch code 0x400000 (0x400004 : UInt64).toNat).bind fun w => decodeF w.toNat) = none := by decide +kernel
  unfold tch mtouch
  rcases h with h | h
  · rw [h, a0, c0]; rfl
  · rw [h, a1, c1]; rfl
theorem tch01 : tch code 0x400000 mc = [] ∧ tch code 0x400000 (w0.m 0) = [(0x4007FF10, 8), (0x4007FF18, 8)] := by decide +kernel
theorem ins01 : insAt code 0x400000 mc = some (.b 1279) ∧ insAt code 0x400000 (w0.m 0) = some (.stpPre 0 1 31 (-240)) := by decide +kernel
theorem ftc : ∀ p ∈ [(0x400400 : UInt64), 0x4017FC, 0x400000, 0x400004], fetch code 0x400000 p.toNat ≠ some wClrex ∧ fetch code 0x400000 p.toNat ≠ some wSvc := fun p h => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel⟩
/-- Nor has the program a trap that is one step. -/
theorem no_tp4 {pc : UInt64} {out : Bool} (h : pc ∈ [(0x400400 : UInt64), 0x4017FC, 0x400000, 0x400004]) : ¬ Tp code' L.base pc out := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact no_tp (.inl h)
  · exact no_tp (.inr (h.trans pcP.1.symm))
  · rintro ⟨i, e, t⟩
    have q : i = 0 ∨ i = 1 := by
      have a1 : (0x400000 : UInt64).toNat = 0x400000 := rfl
      have a2 : (0x400004 : UInt64).toNat = 0x400004 := rfl
      have b : L.base = 0x400000 := rfl
      rcases h with rfl | rfl <;> omega
    exact (by decide +kernel : ∀ out, ∀ i ∈ [0, 1], ¬ trapT out <+: code'.drop i) out i (by rcases q with rfl | rfl <;> decide) t

theorem alone_ (P : Pth L 0 κ0 Zr rs ks) (jx : ∀ n, J (tm n) (rs n) (P.X n)) : P.Alone code' DemoAm.Wr env 0x400400 := by
  have jb : ∀ n y, P.Bt n y → J (tm n) (rs n) y := fun n y b => (jx n).tns b.1
  have jy : ∀ n, J (tm n) (rs n) (P.Y n) := fun n => (jx n).tns (P.tn n)
  have tp : ∀ {n y}, J (tm n) (rs n) y → y.P0 → tm n ≤ 1 ∨ Nb ≤ tm n := fun j p => by have b := j.bd; rw [p.1] at b; exact b
  have pcs : ∀ {n y}, J (tm n) (rs n) y → y.P0 → ((rs n).m 0).pc ∈ [(0x400400 : UInt64), 0x4017FC, 0x400000, 0x400004] := fun j p => by rw [j.m.pc]; exact pcs4 (tp j p)
  exact {
    env := DemoSt.ok
    tr := by decide +kernel
    off := fun n _ p => by
      obtain ⟨G, e⟩ := (jy n).m.m
      rw [e, tch_lay]
      show Off _ (tch code 0x400000 _)
      rcases pc4 (tp (jy n) p) with e | e | e
      · rw [e, show tch code 0x400000 ((mc, ([] : List KEv)), (0 : UInt64)).1.1 = [] from tch01.1]; intro _ h; cases h
      · rw [e, tch01.2]; intro p hp i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact off_of DemoAm.inS (by decide +kernel) hi
        · exact off_of DemoAm.inS (by decide +kernel) hi
      · rw [tch_b e]; intro _ h; cases h
    oth := fun n k0 _ z d => mem_1 k0 fun q => d (q_wS q)
    ex := fun n _ p i h => by
      have h : insAt code 0x400000 (f (tm n)).1.1 = some i := (insAt_pc (jy n).m.pc).symm.trans h
      rcases pc4 (tp (jy n) p) with e | e | e | e
      · rw [e] at h; have h := ins01.1.symm.trans h; cases h; rfl
      · rw [e] at h; have h := ins01.2.symm.trans h; cases h; rfl
      · have h := (ins0 e).symm.trans h; cases h; rfl
      · have h := (ins1 e).symm.trans h; cases h; rfl
    clr := fun n _ p => (ftc _ (pcs (jy n) p)).1
    svc := fun n _ p h => absurd h (ftc _ (pcs (jy n) p)).2
    on := fun n y _ _ _ h => by
      rw [act_0]; exact ite_eq_right fun c => h.elim (fun q => absurd (q.symm.trans c) (by rw [pcP.1]; decide)) fun q => q.1 c
    call := fun n y _ _ _ h => ⟨X', by rw [act_0]; exact ite_eq_left h⟩
    trap := fun n y out _ b p h => absurd h (no_tp4 (pcs (jb n y b) p))
    vis := fun n y X _ b p q v hv => by
      have j := jb n y b
      rw [act_0, j.m.pc] at q
      split at q
      case isFalse => cases q
      rename_i pc
      cases q
      have t1 := (pcf (tp j p)).mp pc
      have m := j.m.e (.inl (by omega))
      rw [t1, f_1] at m
      rw [m] at hv; exact vis0 hv
    gb := fun n y X m0 ρ _ b h => by
      obtain ⟨I, -⟩ := (jb n y b).inn (by rw [h]; nofun)
      unfold In at I; rw [h] at I
      obtain ⟨⟨-, rfl⟩, -⟩ := I
      exact ⟨rfl, fun v hv => (gb0 hv).2⟩
    tvis := fun n y C out _ _ _ q => by
      have a := act_no (rs n) 0 C
      cases out
      · exact absurd q a.1
      · exact absurd q a.2.1
    toth := fun n C g k0 hp hr => by
      obtain ⟨g', e⟩ := (jy n).pr hp
      rw [hr] at e; cases e }

/-! ## What the second thread writes -/

/-- What its word says. -/
theorem word_ (n : Nat) (h : 2 ≤ cn n) : read64 (rs n).mem 0x24FFFF00 = 0 - 131 + UInt64.ofNat ((cn n + 1) / 3) := by
  rw [← (u_at (cn n)).wd h]
  refine rd_bytes (by decide) fun y hy => ?_
  rw [mem_eq]; exact lay_in (D := Q) hy
theorem cn_ge (n : Nat) : 402 < tm n → 394 ≤ cn n := by
  induction n with
  | zero => exact fun h => absurd h (by decide)
  | succ n ih =>
    intro h
    have c := cnts n
    rcases ks2 n with e | e
    · obtain ⟨a, b⟩ := tm0 e
      by_cases q : tm n = 402
      · have := c.2.2.2 (by omega) (by omega); omega
      · have := ih (by omega); omega
    · obtain ⟨a, b⟩ := tm1 (n := n) (by omega)
      have := ih (by omega); omega
theorem two (n : Nat) (h : 402 < tm n) : 402 < tm (n + 2) ∧ cn (n + 2) = cn n + 1 := by
  have step : ∀ n, 402 < tm n → 402 < tm (n + 1) ∧ cn (n + 1) = cn n + n % 2 := fun n h => by
    have k := ks_i n
    rcases ks2 n with e | e
    · obtain ⟨a, b⟩ := tm0 e
      have : ¬ (n % 2 = 1 ∧ ¬ (394 < tm n ∧ tm n ≤ 402)) := fun q => by rw [k.mpr q] at e; cases e
      omega
    · obtain ⟨a, b⟩ := tm1 (n := n) (by omega)
      have := k.mp e
      omega
  obtain ⟨a, b⟩ := step n h
  obtain ⟨c, d⟩ := step (n + 1) a
  exact ⟨c, by show cn (n + 1 + 1) = _; omega⟩
/-- **From where the collection begins it goes on all the while**: after any six steps of the run its word is one more. -/
theorem counts (n : Nat) (h : 402 < tm n) : read64 (rs (n + 6)).mem 0x24FFFF00 = read64 (rs n).mem 0x24FFFF00 + 1 := by
  obtain ⟨a, a'⟩ := two n h
  obtain ⟨b, b'⟩ := two (n + 2) a
  obtain ⟨-, c'⟩ := two (n + 4) b
  have g := cn_ge n h
  have e : cn (n + 6) = cn n + 3 := by
    have c' : cn (n + 6) = cn (n + 4) + 1 := c'
    have b' : cn (n + 4) = cn (n + 2) + 1 := b'
    omega
  rw [word_ _ (by omega), word_ _ (by omega), e, show (cn n + 3 + 1) / 3 = (cn n + 1) / 3 + 1 by omega, UInt64.ofNat_add, UInt64.add_assoc]; rfl
theorem st797 : st 797 = (403, 394) ∧ st 798 = (403, 395) ∧ ks 797 = 1 := by decide +kernel

/-- **A whole run that comes back from a collection, while another thread writes.**  The first thread calls the collector, waits for the others, collects, gives the flag back and returns.  The second one, which is in a safe region, counts all the while in a word of its stack below the SP that it has published (`counts`); it rests only for the eight steps in which the first one, that has looked at all records, goes to where the collection begins.
All that is asked of such a run holds of it.  While the first thread is collecting the second one writes its word (step 797).  From some step on the first thread is in its program, at the second word after the call; the list has one collection, of the call that it made, and that did what it should, and came back to the word after the call. -/
theorem back : ∃ P : Pth L 0 κ0 Zr rs ks, P.X 0 = xs ∧ P.Alone code' DemoAm.Wr env 0x400400 ∧ ((rs 0).m 0).pc = 0x400400 ∧
    ((∃ X m0 r g m1 n l, (P.X 797).p = .coll X m0 r g m1 n l) ∧ ks 797 = 1 ∧ read64 (rs 797).mem 0x24FFFF00 = 0 ∧ read64 (rs 798).mem 0x24FFFF00 = 1) ∧
    ∃ n0, ∀ n, n0 ≤ n → (P.X n).P0 ∧ ((rs n).m 0).pc = 0x400004 ∧ ∃ r m1 m m5 m2, (P.X n).H = [.gc X' r gb (w0.m 0) m1 m m5 m2] ∧ Ev.Ok (.gc X' r gb (w0.m 0) m1 m m5 m2) ∧ gb.Kn L X' r m1 ∧ m2.pc = 0x400000 := by
  obtain ⟨P, e, h⟩ : ∃ P : Pth L 0 κ0 Zr rs ks, P.X 0 = xs ∧ ∀ n, J (tm n) (rs n) (P.X n) := by
    obtain ⟨P, e⟩ := Tour.path ok κ0_put nshA start_ (fun n => by rcases ks2 n with e | e <;> rw [e] <;> decide) own_ asks_
    refine ⟨P, e, fun n => ?_⟩
    induction n with
    | zero => rw [e]; exact .start
    | succ n ih =>
      have j := ih.tns (P.tn n)
      have N := P.go n
      have T := P.tX (n + 1)
      exact j.goes N T ⟨P.sp n, P.sH n⟩
  refine ⟨P, e, alone_ P h, by rw [(mch_ 0).pc, show tm 0 = 0 from rfl, f_0]; exact pcP.2.2.2, ⟨?_, st797.2.2, ?_, ?_⟩, 2 * Nb + 1, fun n hn => ?_⟩
  · have b := (h 797).bd
    rw [show tm 797 = 403 from congrArg Prod.fst st797.1] at b
    have gt := Nb_gt
    generalize (P.X 797).p = p at b
    cases p with
    | prog => have b : 403 ≤ 1 ∨ Nb ≤ 403 := b; omega
    | p1 | look | p4 | p2 | flag => have := b.2; omega
    | give | p3 => have := b.2.1; omega
    | coll => exact ⟨_, _, _, _, _, _, _, rfl⟩
  · have e : cn 797 = 394 := congrArg Prod.snd st797.1
    rw [word_ _ (by omega), e]; decide
  · have e : cn 798 = 395 := congrArg Prod.snd st797.2.1
    rw [word_ _ (by omega), e]; decide
  have j := h n
  have t : Nb < tm n := by have := (cnts n).2.1; omega
  have gt := Nb_gt
  have hp : (P.X n).p = .prog := by
    have b := j.bd
    generalize (P.X n).p = p at b
    cases p with
    | prog => rfl
    | p1 | look | p4 | p2 | flag => have := b.2; omega
    | coll | give | p3 => have := b.2.2; omega
  obtain ⟨r, m1, m, m5, m2, eH, kn⟩ := j.hN hp (by omega)
  have o := (P.tX n).hist _ (by rw [eH]; exact List.mem_singleton.mpr rfl)
  exact ⟨⟨hp, j.pr hp⟩, by rw [j.m.pc]; exact (f_gt t).1, r, m1, m, m5, m2, eH, o, kn, o.2.2.2.1.trans (m5pc kn o.1)⟩
end
end DemoCo
end A64proof
