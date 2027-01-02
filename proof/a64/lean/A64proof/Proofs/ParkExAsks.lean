import A64proof.Proofs.ParkExTour

/-!
# A whole run in which another thread's cons moves, 14: what is asked of each step

* `rest1`: where the second thread sleeps in `park` the collection leaves it alone, and it the collection.
* `asks_`: what is asked of each step (`Asks`) holds.
* `path_`: so the run can be followed from its beginning on, and at each moment things stand as `J` says.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoWt
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] c a d

theorem park1 : (∀ k ∈ [2, 3], L.lo 1 ≤ ((K1 fun _ => 0).w k).toNat ∧ ((K1 fun _ => 0).w k).toNat + 8 ≤ 0x24FFFE10) ∧ L.rb 0 = 0x10000040 := by decide +kernel
/-- **In `park`**: what it needs and what it writes. -/
theorem rest1 {r : Nat → UInt64} {g : Gh} {b : Bool} : AtRest L Dg Ug 1 (.cm (K1 r) g) (.pWait b) := by
  have low : ∀ {k y}, k = 2 ∨ k = 3 → Bw ((K1 r).w k) y → Dg y := fun {k y} hk hy => by
    have q := park1.1 k (by rcases hk with rfl | rfl <;> decide)
    have hy : ((K1 fun _ => 0).w k).toNat ≤ y ∧ y < ((K1 fun _ => 0).w k).toNat + 8 := hy
    exact .inr ⟨1, by decide, by decide, by omega, by show y < 0x24FFFE10; omega⟩
  have has : ∀ {k y}, k < 26 → Bw ((K1 r).w k) y → L.has (Sf.lc 1 1 k) y := fun hk hy => (k1of r).has park1.2 hk hy
  have fx : ∀ {k y}, k < 3 → Bw (L.ad (.fix k)) y → Ug y := fun hk h => .inr (.inl ⟨_, hk, h⟩)
  have j1 : (1 : Nat) < 16 := by decide
  have n1 : (1 : Nat) ≠ 0 := by decide
  constructor
  · rintro y ⟨k, hk, hy⟩
    simp only [Sf.ownP, List.mem_cons, List.not_mem_nil, or_false] at hk
    by_cases c : k = 2 ∨ k = 3
    · exact .inl (low c hy)
    have q := has (by omega) hy
    refine .inr ?_
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 25 := by omega
    · exact fx (k := 0) (by decide) q
    · exact frE_fi j1 n1 (k := 0) (by decide) q
    · exact frE_fi j1 n1 (k := 1) (by decide) q
    · exact frE_fi j1 n1 (k := 2) (by decide) q
    · exact fx (k := 1) (by decide) q
    · exact fx (k := 2) (by decide) q
    · exact frE_mi j1 n1 (k := 0) (by decide) q
    · exact frE_mi j1 n1 (k := 1) (by decide) q
    · exact .inr (.inr (.inl ⟨1, j1, q⟩))
  · rintro y ⟨k, hk, -, hy⟩
    simp only [Sf.mayP, List.mem_cons, List.not_mem_nil, or_false] at hk
    by_cases c : k = 2 ∨ k = 3
    · exact low c hy
    have q := has (by omega) hy
    obtain rfl | rfl | rfl | rfl : k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
    · exact .inl ⟨1, by decide, q⟩
    · exact .inl ⟨2, by decide, q⟩
    · exact .inl ⟨5, by decide, q⟩
    · exact .inl ⟨6, by decide, q⟩

/-- What is there when it comes to look at the flag. -/
def At73 : Prop := (((K1 fun _ => 0).Fix (c 73).1.1.mem) ∧ (c 73).1.1.tp = 0x200000 ∧ (c 73).1.1.sp = (K1 fun _ => 0).sp) ∧ (c 73).1.1.reg 9 = (K1 fun _ => 0).tb
set_option maxRecDepth 100000 in
theorem at73 : At73 := by
  have h : ((read64 (c 73).1.1.mem ((K1 fun _ => 0).w 8) = (K1 fun _ => 0).da ∧ read64 (c 73).1.1.mem ((K1 fun _ => 0).w 9) = (K1 fun _ => 0).cb ∧ read64 (c 73).1.1.mem ((K1 fun _ => 0).w 10) = (K1 fun _ => 0).cpu ∧
      read64 (c 73).1.1.mem ((K1 fun _ => 0).w 11) = (K1 fun _ => 0).rb ∧ readZ (c 73).1.1.mem ((K1 fun _ => 0).w 12) 4 ≠ 0 ∧ read64 (c 73).1.1.mem ((K1 fun _ => 0).w 13) ≠ 0) ∧ (c 73).1.1.tp = 0x200000 ∧ (c 73).1.1.sp = (K1 fun _ => 0).sp) ∧ (c 73).1.1.reg 9 = (K1 fun _ => 0).tb := by decide +kernel
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩, h8⟩ := h
  exact ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩, h8⟩
/-- So all is as it has to be there, whatever machine it is that this is known of. -/
theorem look73 {m : A} {M : Nat → UInt8} (hM : m.mem = M) (fe : (K1 fun _ => 0).Fix m.mem) (pc : m.pc = 0x40186C) (tp : m.tp = 0x200000) (q : m.q = DemoAm.mc.q) (sp : m.sp = (K1 fun _ => 0).sp) (r9 : m.reg 9 = (K1 fun _ => 0).tb) :
    (K1 m.reg).Cok ∧ (K1 m.reg).Of L 1 ∧ (K1 m.reg).Fix M ∧ m.pc = UInt64.ofNat ((K1 m.reg).P + 4 * 648) ∧ (m.tp, m.q) = (K1 m.reg).z ∧ m.sp = (K1 m.reg).sp ∧ (∀ i ∈ Sf.krs 3, m.reg i = (K1 m.reg).K0 i) ∧ m.reg 9 = (K1 m.reg).tb ∧ m.reg 24 = (K1 m.reg).K0 13 := by
  subst hM
  refine ⟨kokr _, k1of _, ⟨fe.tab, fe.tls, fe.num, fe.blk, fe.gate, fe.arm⟩, by rw [pc, P1w]; decide, by rw [tp, q]; rfl, sp, fun i hi => ?_, r9, rfl⟩
  exact (ite_eq_right ((by decide : ∀ i ∈ Sf.krs 3, i ≠ 13) i hi)).symm
theorem ws_mem (w : Ws) (i : Nat) : (w.m i).mem = w.mem := rfl
/-- Its stack is its own, and the others know that it is. -/
theorem skS : L.lo 1 ≤ 0x24FFFD00 ∧ 0x25000010 ≤ L.hi 1 := by decide +kernel
theorem elN : ∀ r ∈ EL.map L.iv, r.2 ≤ 0x26001038 ∨ 0x26001040 ≤ r.1 := by decide +kernel
/-- It writes none of the handshake's words, and nothing on another's stack. -/
theorem s1_no {y : Nat} (h : S1 y) : ¬ L.wE 1 y := fun ⟨p, hp, n, hz⟩ => by
  rcases h with h | h
  · exact n (ok.sep p (.sk 1) hp (show (1 : Nat) < 16 by decide) y hz ⟨Nat.le_trans skS.1 h.1, Nat.lt_of_lt_of_le h.2 skS.2⟩)
  · obtain ⟨r, hr, a, b⟩ := inE ⟨p, hp, n, hz⟩
    have := elN r hr; omega
theorem s1_D {y : Nat} (h : S1 y) : X0.D y := h.elim
  (fun h => .inl (.inl ⟨1, .asleep, .sk 1, by decide, by decide, nofun, (by decide : (1 : Nat) < 16), rfl, ⟨Nat.le_trans skS.1 h.1, Nat.lt_of_lt_of_le h.2 skS.2⟩⟩)) .inr

/-! ## The flag is down when the first thread is back -/

theorem dfl : ∀ t, t ≤ 98 → read64 (d t).1.1.mem 0x10000FC8 = 0 := fun t h => (dAll.1.1 t h).2.1
theorem flC (t : Nat) : read64 (rs (158 + T0 + t)).mem 0x10000FC8 = 0 := by
  have h : read64 (d t).1.1.mem 0x10000FC8 = 0 := by
    by_cases l : t ≤ 98
    · exact dfl t l
    · rw [d_ge (by omega)]; exact dfl 98 (by decide)
  rw [show (rs (158 + T0 + t)).mem = ((rs (158 + T0 + t)).m 1).mem from rfl, m1C]
  exact (rd_bytes (by decide) fun y hy => lay_out fun n => n ⟨(0x10000FC8, 0x10000FD0), by decide, hy⟩).trans h

section
variable {n : Nat} {x y : Tst}
/-- None but the first thread has the flag. -/
theorem J.fl (j : J n x) : x.s.flag = none ∨ x.s.flag = some 0 := by
  cases hf : x.s.flag with
  | none => exact .inl rfl
  | some k =>
    have hh := (j.T.inv.hold k).mpr hf
    have lt := j.T.inv.lt hf
    by_cases k0 : k = 0
    · rw [k0]; exact .inr rfl
    exfalso
    by_cases k1 : k = 1
    · subst k1
      rcases j.one with ⟨-, r, -⟩ | ⟨r, g, hr, -⟩
      · rw [r] at hh; cases hh
      · rw [on_hold (j.cm hr)] at hh; cases hh
    · rw [(j.oth k lt k0 k1).2] at hh; cases hh
theorem J.calm0 (j : J n x) (ac : Stw.Act) : Stw.Calm x.s 0 ac := fun ⟨n, n0⟩ => (j.fl.elim n n0).elim
theorem J.calm1 (j : J n x) (k : ks n = 1) (ac : Stw.Act) : Stw.Calm x.s 1 ac := by
  rcases parts n with h | ⟨t, rfl, h⟩ | ⟨t, rfl⟩
  · rcases j.one with ⟨-, r, -⟩ | ⟨r, g, hr, -⟩
    · exact calm_of r trivial ac
    · exact calm_of rfl (on_stop (j.cm hr) (j.np (by omega))) ac
  · rw [ksB h] at k; cases k
  · refine fun ⟨n, _⟩ => ?_
    have f := j.T.all.flag
    rw [show L.ad (.sh 0) = 0x10000FC8 from by decide +kernel, flC] at f
    exact absurd f (by rw [j.fl.resolve_left n]; decide)
theorem wr0 : read64 W (L.ad (.r0 0)) = 0 ∧ read64 W (L.ad (.st 1)) = 1 := by decide +kernel
/-- **What is asked of each step holds.** -/
theorem J.asks (j : J n x) : Asks L 0 Zp x (rs n) (ks n) (rs (n + 1)) := by
  have no := act_no (rs n)
  rcases us n with ⟨k, -⟩ | ⟨k, -, -, l, hn⟩ <;> rw [k]
  · refine ⟨j.calm1 k, fun _ g hr q => ?_, fun _ _ _ _ q => absurd q ((no _).1 _).1, fun _ _ _ _ q => absurd q ((no _).1 _).2, fun _ g C hr q => ?_, fun _ _ _ _ q => absurd q ((no _).2 _), fun _ _ _ q => by cases q⟩
    · obtain ⟨-, run, μ0, b⟩ : _ := j.one.resolve_right fun ⟨_, _, h, _⟩ => by rw [hr] at h; cases h
      have n73 : u1 n ≠ 73 := fun h => by rw [act_lk ((pc73 n).mpr h)] at q; cases q
      have m : ∀ z, ¬ S1 z → (rs (n + 1)).mem z = (rs n).mem z := fun z => mem1 k (by omega)
      refine ⟨fun p hp np z hz => m z fun s => s1_no s ⟨p, hp, np, hz⟩, ⟨x.μ 1, .same fun z hz => m z fun s => ?_, fun _ => μ0⟩, fun _ z d => ?_⟩
      · unfold Shd at hz; unfold S1 at s; omega
      · -- where its place is the collection it writes nothing any more
        by_cases h : n < 158
        · obtain ⟨X, m0, r, e⟩ := j.ph h
          have z' := j.z
          rw [e] at z' d
          obtain ⟨rfl, -⟩ := z'; exact m z fun s => d (s1_D s)
        · refine mem2 k ?_ z
          rcases parts n with h' | ⟨t, rfl, h'⟩ | ⟨t, rfl⟩
          · exact absurd h' h
          · rw [ksB h'] at k; cases k
          · rw [u1C] at b n73 ⊢; omega
    · obtain ⟨-, run, μ0, b⟩ : _ := j.one.resolve_right fun ⟨_, _, h, _⟩ => by rw [hr] at h; cases h
      have pc : ((rs n).m 1).pc = 0x40186C := Classical.byContradiction fun h => by rw [act_ne fun q => h q.2] at q; cases q
      rw [act_lk pc] at q; cases q
      have u := (pc73 n).mp pc
      have n73 : n = 73 := by
        rcases parts n with h | ⟨t, rfl, h⟩ | ⟨t, rfl⟩
        · rw [u1A (by omega)] at u; exact u
        · rw [u1B (by omega)] at u; omega
        · rw [u1C] at u; omega
      have e : (rs n).m 1 = (c 73).1.1 := by rw [n73]; exact m1A (by decide)
      obtain ⟨⟨f, tp, sp⟩, r9⟩ := at73
      rw [← e] at f tp sp r9
      exact ⟨by decide, run, μ0, look73 (ws_mem _ _) f pc tp (by rw [e, c_q]) sp r9⟩
  · refine Asks.way j.z.np j.calm0 fun X m0 r hp hs => ?_
    have z := j.z
    have at_ := j.T.at_
    have i := j.T.all.is 0 (by decide)
    rw [hp] at z at_
    obtain ⟨rfl, ht⟩ := z
    obtain ⟨-, hr, -⟩ := at_
    have hm : (rs n).m 0 = (F (u0 n)).1.1 := by
      have q := m0B (Nat.le_of_lt l)
      rw [← hn] at q; exact q
    rw [hr, hs, hm, F_a (by omega)] at i
    obtain ⟨-, -, i⟩ := i
    obtain ⟨s0, s1, s2, s3⟩ := scanP ht i
    have mW : (rs n).mem = W := by show ((rs n).m 0).mem = W; rw [hm, F_a (by omega)]; exact s0
    have u : u1 n = 158 := by
      have := u1B (t := u0 n) (by omega)
      rw [← hn] at this; exact this
    obtain ⟨r1, g1, hr1, -⟩ := j.one.resolve_left fun h => by obtain ⟨-, -, -, b⟩ := h; omega
    have R := rdW (m := (rs n).m 0) mW s1 s2 s3
    refine ⟨R, fun i hi n0 => ?_, ?_⟩
    · by_cases i1 : i = 1
      · subst i1
        rw [hr1]
        have st : (x.s.th 1).pc.st = 1 := by
          have q := (j.T.all.is 1 (by decide)).st (by decide)
          rw [show ((rs n).m 1).mem = W from mW, wr0.2] at q
          have := (by decide : ∀ p ∈ [0, 1, 2, 3], (1 : UInt64) = UInt64.ofNat p → p = 1) (x.s.th 1).pc.st (by cases (x.s.th 1).pc <;> simp [Stw.Pc.st] <;> rename_i b <;> cases b <;> simp) q
          exact this
        have np := j.np (by omega)
        have on := j.cm hr1
        generalize (x.s.th 1).pc = p at st np on ⊢
        have hp : ∃ b, p = .pWait b := by
          cases p <;> first | exact ⟨_, rfl⟩ | (cases st; done) | skip
          all_goals (rename_i b; cases b <;> first | (cases st; done) | (exact absurd rfl np) | skip)
          rcases on with ⟨c, h, -⟩ | h
          · exact absurd h (by unfold Sf.pl; split <;> nofun)
          · have := h.places; simp at this
        obtain ⟨b, rfl⟩ := hp
        exact rest1
      · obtain ⟨⟨g, e⟩, -⟩ := j.oth i hi n0 i1
        rw [e]; exact R.rp i hi n0 g _
    · have q := j.T.all.cnt fun i hi => by
        by_cases i0 : i = 0
        · subst i0; rw [hr]; nofun
        by_cases i1 : i = 1
        · subst i1; rw [hr1]; nofun
        · obtain ⟨⟨g, e⟩, -⟩ := j.oth i hi i0 i1; rw [e]; nofun
      have q := congrArg UInt64.toNat q
      rw [mW, wr0.1, on j.T.all.cntB] at q
      have q : 0 = 2 * (0 + x.s.count) := q
      omega
end

theorem nshL : ∀ a, a.ok → ∀ y, L.has a y → ¬ Shd y := fun a ha y h => DemoAm.nshA a ha y h
/-- **The run can be followed.** -/
theorem path_ : ∃ P : Pth L 0 κ0 Zp rs ks, P.X 0 = xs ∧ ∀ n, J n (P.X n) := by
  obtain ⟨P, e⟩ := Tour.path ok DemoCo.κ0_put nshL start_ (fun n => by rcases ks2 n with e | e <;> rw [e] <;> decide) own_ fun n x h _ => (J.rea h).asks
  refine ⟨P, e, fun n => ?_⟩
  induction n with
  | zero => rw [e]; exact .start
  | succ n ih => exact (ih.tns (P.tn n)).go (P.go n) (P.tX (n + 1)) (P.sp n)
end DemoWt
end A64proof
