import A64proof.Proofs.AmongCollE

/-!
# A whole run that comes back from a collection, 6: the theorem

* `asks_`: what is asked of each step (`Asks`) holds: thread 0 finds the flag taken by no one else, thread 1 sleeps; and when all have been waited for, what `Gb.Rd` asks is `rd_`.
* `alone_`: and what is asked of the first thread's program, and of the other one (`Pth.Alone`).
* `back`: **the first thread calls the collector, waits, collects and comes back**, while the second one runs on, asleep; from some step on it is in its program, and the list has that one collection, which did what it should (`Ev.Ok`).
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

theorem J.start : J (tm 0) (rs 0) xs :=
  ⟨m0_ 0, fun _ _ _ => ⟨_, rfl⟩, ⟨by decide +kernel, by show read64 s1.mem _ = 2; decide +kernel⟩, .inl (Nat.zero_le _), fun h => absurd rfl h, fun _ => ⟨_, rfl⟩, fun _ _ => rfl,
    fun _ h => absurd h (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) Nb_gt))⟩
theorem ks2 (n : Nat) : ks n = 0 ∨ ks n = 1 := by unfold ks; omega
theorem J.one (j : J (tm n) (rs n) x) (N : Nx Zr (ks n) x (rs n) y (rs n)) (T : Tour L 0 κ0 y (rs n)) : J (tm n) (rs n) y := by
  rcases ks2 n with e | e <;> rw [e] at N
  · exact j.turn N T
  · exact j.go1 N T rfl
theorem J.rea (h : Rea L 0 κ0 Zr rs ks xs n x) : J (tm n) (rs n) x := by
  induction h with
  | start => exact .start
  | turn _ N T ih => exact ih.one N T
  | @go n x y _ N T e ih =>
    by_cases c : n % 2 = 0
    · obtain ⟨e1, -, e3⟩ := tm0 c
      rw [e1] at N; rw [e3]
      exact ih.go0 N T e (by rw [m0_, e3])
    · obtain ⟨e1, -, e3⟩ := tm1 c
      rw [e1] at N; rw [e3]
      exact ih.go1 N T (by rw [m0_, m0_, e3])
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

/-- **What is asked of each step holds.** -/
theorem asks_ (n : Nat) (x : Tst) (hx : Rea L 0 κ0 Zr rs ks xs n x) (T : Tour L 0 κ0 x (rs n)) : Asks L 0 Zr x (rs n) (ks n) (rs (n + 1)) := by
  have j := J.rea hx
  have no := fun k C => act_no (rs n) k C
  by_cases h : n % 2 = 0
  · obtain ⟨e1, -, e3⟩ := tm0 h
    rw [e1]
    have a0 := act_0 (rs n)
    rw [j.m] at a0
    by_cases c : x.p = .prog
    · have b := j.bd
      rw [c] at b
      have b : tm n ≤ 1 ∨ Nb ≤ tm n := b
      refine ⟨calm0 j T, fun _ _ _ q => ?_, fun _ _ _ _ q => absurd q (no _ _).1, fun _ _ _ _ q => absurd q (no _ _).2.1, fun _ _ _ _ q => absurd q (no _ _).2.2, fun _ g X hr q => ?_, fun X m0 ρ _ hp => ?_⟩
      · have z : x.μ 0 = 0 := by have q := T.at_; rw [c] at q; exact q.1
        have n1 : tm n ≠ 1 := fun e => by
          rw [a0, ite_eq_left ((pcf b).mpr e)] at q; cases q
        have m : (rs (n + 1)).mem = (rs n).mem := by rw [mem_eq, mem_eq, e3]; exact mem_p (by omega)
        exact ⟨fun _ _ _ _ _ => by rw [m], ⟨0, by rw [z]; exact .same fun _ _ => by rw [m], fun _ => rfl⟩, fun q => absurd rfl q⟩
      · rw [a0] at q
        split at q
        case isFalse => cases q
        rename_i pc
        cases q
        have e := (pcf b).mp pc
        have m := j.m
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
      obtain ⟨-, -, i⟩ := i
      rw [j.m] at i
      obtain ⟨hm, h1, h2, h3⟩ := scan_ b.2 i
      have hm : ((rs n).m 0).mem = W := by rw [j.m]; exact hm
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
  · obtain ⟨e1, -, -⟩ := tm1 h
    have m := mem_1 h
    rw [e1]
    refine ⟨calm1 j, fun _ g hr q => ⟨fun _ _ _ _ _ => by rw [m], ⟨x.μ 1, .same fun _ _ => by rw [m], fun c => ?_⟩, fun _ _ _ => by rw [m]⟩, fun _ _ _ _ q => absurd q (no _ _).1, fun _ _ _ _ q => absurd q (no _ _).2.1, fun _ _ _ _ q => absurd q (no _ _).2.2, fun _ _ X _ q => ?_, fun _ _ _ q => by cases q⟩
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
  have pcs : ∀ {n y}, J (tm n) (rs n) y → y.P0 → ((rs n).m 0).pc ∈ [(0x400400 : UInt64), 0x4017FC, 0x400000, 0x400004] := fun j p => by rw [j.m]; exact pcs4 (tp j p)
  exact {
    env := DemoSt.ok
    tr := by decide +kernel
    off := fun n _ p => by
      rw [(jy n).m]
      show Off _ (tch code 0x400000 _)
      rcases pc4 (tp (jy n) p) with e | e | e
      · rw [e, show tch code 0x400000 ((mc, ([] : List KEv)), (0 : UInt64)).1.1 = [] from tch01.1]; intro _ h; cases h
      · rw [e, tch01.2]; intro p hp i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact off_of DemoAm.inS (by decide +kernel) hi
        · exact off_of DemoAm.inS (by decide +kernel) hi
      · rw [tch_b e]; intro _ h; cases h
    oth := fun n k0 _ z _ => by rw [mem_1 k0]
    ex := fun n _ p i h => by
      rw [(jy n).m] at h
      have h : insAt code 0x400000 _ = some i := h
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
      rw [act_0, j.m] at q
      split at q
      case isFalse => cases q
      rename_i pc
      cases q
      have m := j.m
      rw [(pcf (tp j p)).mp pc, f_1] at m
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
    toth := fun n C g k0 _ _ x _ => by rw [mem_1 k0] }

/-- **A whole run that comes back from a collection.**  The first thread calls the collector, waits for the others, collects, gives the flag back and returns; the second one, which sleeps, makes a step after each of its.  All that is asked of such a run holds of it.  From some step on the first thread is in its program, at the second word after the call; the list has one collection, of the call that it made, and that did what it should, and came back to the word after the call. -/
theorem back : ∃ P : Pth L 0 κ0 Zr rs ks, P.X 0 = xs ∧ P.Alone code' DemoAm.Wr env 0x400400 ∧ ((rs 0).m 0).pc = 0x400400 ∧
    ∃ n0, ∀ n, n0 ≤ n → (P.X n).P0 ∧ ((rs n).m 0).pc = 0x400004 ∧ ∃ r m1 m m5 m2, (P.X n).H = [.gc X' r gb (w0.m 0) m1 m m5 m2] ∧ Ev.Ok (.gc X' r gb (w0.m 0) m1 m m5 m2) ∧ gb.Kn L X' r m1 ∧ m2.pc = 0x400000 := by
  obtain ⟨P, e, h⟩ : ∃ P : Pth L 0 κ0 Zr rs ks, P.X 0 = xs ∧ ∀ n, J (tm n) (rs n) (P.X n) := by
    obtain ⟨P, e⟩ := Tour.path ok κ0_put nshA (show Tour L 0 κ0 xs (rs 0) from startT) (fun n => by unfold ks; omega) own_ asks_
    refine ⟨P, e, fun n => ?_⟩
    induction n with
    | zero => rw [e]; exact .start
    | succ n ih =>
      have j := ih.tns (P.tn n)
      have N := P.go n
      have T := P.tX (n + 1)
      by_cases c : n % 2 = 0
      · obtain ⟨e1, -, e3⟩ := tm0 c
        rw [e1] at N; rw [e3]
        exact j.go0 N T ⟨P.sp n, P.sH n⟩ (by rw [m0_, e3])
      · obtain ⟨e1, -, e3⟩ := tm1 c
        rw [e1] at N; rw [e3]
        exact j.go1 N T (by rw [m0_, m0_, e3])
  refine ⟨P, e, alone_ P h, by rw [m0_, show tm 0 = 0 from rfl, f_0]; exact pcP.2.2.2, 2 * Nb + 1, fun n hn => ?_⟩
  have j := h n
  have t : Nb < tm n := by unfold tm; omega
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
  exact ⟨⟨hp, j.pr hp⟩, by rw [j.m]; exact (f_gt t).1, r, m1, m, m5, m2, eH, o, kn, o.2.2.2.1.trans (m5pc kn o.1)⟩
end
end DemoCo
end A64proof
