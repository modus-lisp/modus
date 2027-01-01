import A64proof.Proofs.ReadyStopAls

/-!
# At a call that the program has made ready for all, the collector runs

`als_of`, `at_of`, `fin_of`, `pg_of`, `fs_of`, `so_of`: the rest of what `call_stopped` asks.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A}
variable (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
local notation "𝐂" => rcx E G m M code base a t
local notation "𝐒" => rcxS E G PL AL m M code base a t
local notation "𝐎" => othAt G M tp

include h r
theorem s_u : (𝐒).rb = 0x10000040 ∧ (𝐒).cpu = (useW M tp).cpu ∧ (𝐒).da = (useW M tp).da ∧ (𝐒).z.1 = tp ∧ (𝐒).sp = m.sp.toNat - 304 ∧ (𝐒).sb = E.hi ∧ (𝐒).G = G := by
  have u := use_eq h r.toRdy (code := code) (base := base) (t := t)
  exact ⟨u.1.trans r.first, u.2.2.1, u.2.2.2, h.tp, rfl, rfl, rfl⟩
/-- What is read of the first list. -/
theorem s_vK {i : Nat} {x : UInt64} (hx : (kws M tp)[i]? = some x) (h1 : 11 ≤ i) (hi : i < 34) (d : i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 24) : (𝐒).r x = read64 M x :=
  vS h r ((r.ixK hi).trans hx) (by omega) (by omega)
theorem s_hb : (𝐒).hb = hbW M tp := by
  unfold Rcx.hb hbW; rw [(s_u h r (code := code) (base := base) (t := t)).2.2.2.1, s_vK h r (i := 27) rfl (by decide) (by decide) (by decide)]
theorem s_hw : (𝐒).hw = (rootsAt M tp).hw := by unfold Rcx.hw; rw [s_hb h r, s_vK h r (i := 28) rfl (by decide) (by decide) (by decide)]; rfl
theorem s_hs : (𝐒).hs = (rootsAt M tp).hs := by unfold Rcx.hs; rw [s_hb h r, s_vK h r (i := 29) rfl (by decide) (by decide) (by decide)]; rfl
theorem s_hn : (𝐒).hn = (rootsAt M tp).hn := by unfold Rcx.hn; rw [s_hw h r, s_hb h r]; rfl
theorem s_xw : (𝐒).xw = (rootsAt M tp).xw := by unfold Rcx.xw; rw [(s_u h r (code := code) (base := base) (t := t)).2.2.2.1, s_vK h r (i := 26) rfl (by decide) (by decide) (by decide)]; rfl
theorem s_st : (𝐒).st = m.sp.toNat - 304 := by
  have s0 := r.s0; rw [r.first] at s0
  have e : (𝐒).r (0x10000040 + 40) = 0 := (s_vK h r (i := 25) (by show some ((useW M tp).rb + 40) = _; rw [r.first]) (by decide) (by decide) (by decide)).trans s0
  unfold Rcx.st Rcx.stw; rw [(s_u h r (code := code) (base := base) (t := t)).1, e]; rfl

theorem alb_of (F : (𝐒).Fits) : (𝐒).Alb where
  ok := ok_of h r F
  look := (stops_of h r).lk
  kg i hi := s_kw h r (kwM 13 rfl) i (by omega)
  kr := s_kw h r (kwM 14 rfl)
  kt _ j hj := (xa_kw h r.toRdy (code := code) (t := t) r.da (Nat.lt_succ_of_lt hj)).elim fun _ e => s_kw h r (kwM _ e.2)
  ks := by rw [(s_u h r).1]; exact s_kw h r (kwM 25 (by show some ((useW M tp).rb + 40) = _; rw [r.first]))
  kz := by
    obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
    have e : (UInt64.ofNat (𝐒).sp + 16).toNat = m.sp.toNat - 304 + 8 * 2 := addN (a := m.sp.toNat - 304) (b := 16) (on (show m.sp.toNat - 304 < 2 ^ 64 by omega)) rfl (by omega)
    rw [e]
    exact .inr ⟨s_frD h r (by omega), fun q => by obtain ⟨j, hj, e⟩ := s_W h r q; omega⟩
  kx := by rw [(s_u h r).2.2.2.1]; exact s_kw h r (kwM 26 rfl)
  kd _ := s_kw h r (kwM 27 rfl)
  kc _ := by rw [s_hb h r]; exact s_kw h r (kwM 28 rfl)
  ke _ := by rw [s_hb h r]; exact s_kw h r (kwM 29 rfl)
  ko := s_kw h r (kwM 30 rfl)
  old _ := (s_vK h r (i := 30) rfl (by decide) (by decide) (by decide)).trans (r.old r.first)
  dx c hc := ⟨s_Dd.mpr (.inr (.inl (.inl hc))), s_nW h r (.inl (.inl hc))⟩

omit h r in
/-- An even number is no pointer. -/
theorem even_np {G : Geo} {N : Nat → UInt8} {w : UInt64} (hw : w.toNat % 2 = 0) (x : Nat) (k : Bool) : ¬ Isp G N w x k := fun q => by
  have e := q.eq; have a := q.al
  have tk : tg k = 1 ∨ tg k = 9 := by cases k <;> simp [tg]
  omega
theorem s_va : (𝐒).r (UInt64.ofNat (𝐒).sp) = (𝐒).tb ∧ (𝐒).r (UInt64.ofNat (𝐒).sp + 8) = (𝐒).tok ∧ (𝐒).r 0x10000FC8 = (𝐒).tok ∧ (𝐒).r (UInt64.ofNat (𝐒).sp + 16) = 1 ∧
    (Rcx.arU (acW M tp) M → (𝐒).r ((useW M tp).da + 0x13080) = read64 M (acW M tp + 0xBC00) ∧ (𝐒).r ((useW M tp).da + 0x13088) = read64 M (acW M tp + 0xBC08)) ∧ (¬ Rcx.arU (acW M tp) M → (𝐒).r ((useW M tp).da + 0x13088) = 0) := by
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := (stops_of h r (code := code) (t := t)).vals
  obtain ⟨a1, a2⟩ := ac_rd h r
  rw [arU_iff h r] at v4 v5
  rw [a1, a2, show (𝐒).sa (acW M tp) 7 = (𝐒).da + 0x13080 from rfl, show (𝐒).sa (acW M tp) 6 = (𝐒).da + 0x13088 from rfl, (s_u h r).2.2.1] at v4
  rw [show (𝐒).sa (acW M tp) 6 = (𝐒).da + 0x13088 from rfl, (s_u h r).2.2.1] at v5
  exact ⟨v0, v1, v2, v3, v4, v5⟩

theorem s_Wr {c : Nat} (hc : (𝐒).W c) : ∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi := by
  have q := s_W h r hc
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a := h.al; have l2 := r.s2
  obtain ⟨j, hj, e⟩ := q
  have lt : c < E.hi := by omega
  exact ⟨3 + j, by omega, lt⟩

/-- **What must be so of memory when the first root is looked at.** -/
theorem als_of (F : (𝐒).Fits) : (𝐒).Als PL AL := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a := h.al; have l2 := r.s2
  have s := same_of h r (code := code) (t := t)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := s_u h r (code := code) (base := base) (t := t)
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := s_va h r (code := code) (base := base) (t := t)
  have fw : ∀ (n : UInt64) (i : Nat), i < 3 → n.toNat = 8 * i → (𝐒).D (UInt64.ofNat (𝐒).sp + n).toNat ∧ ¬ (𝐒).W (UInt64.ofNat (𝐒).sp + n).toNat := fun n i hi e => by
    have e : (UInt64.ofNat (𝐒).sp + n).toNat = m.sp.toNat - 304 + 8 * i := addN (a := m.sp.toNat - 304) (on (show m.sp.toNat - 304 < 2 ^ 64 by omega)) e (by omega)
    rw [e]; exact ⟨s_frD h r (by omega), fun q => by obtain ⟨j, hj, e⟩ := s_W h r q; omega⟩
  have b48 : (𝐎).r ((𝐎).tb + 88) = acW M tp := by
    rw [← s.rp _ .bd, ← s.tb, show (𝐒).tb + 88 = (useW M tp).da + 0x13058 by unfold Rcx.tb; rw [u3, UInt64.add_assoc]; rfl]
    exact vS h r (i := 34 + 38) ((r.ixX 38).trans (by rfl)) (by decide) (by decide)
  exact
  { toAlb := alb_of h r F
    lt := by rw [u5]; omega
    ws := fun c => Iff.rfl
    f0 := ⟨.inr (by have := fw 0 0 (by decide) rfl; rwa [UInt64.add_zero] at this), v0, even_np (by have := r.tb4; rw [← s.tb] at this; omega)⟩
    f1 := ⟨.inr (fw 8 1 (by decide) rfl), v1, even_np (by
      have := r.cp2; unfold Rcx.tok; rw [u2, UInt64.toNat_add]; show (_ + 2) % 2 ^ 64 % 2 = 0; omega)⟩
    f2 := ⟨v3, fun x k q => by
      have e := q.eq; have n := q.src
      have x0 : x = 0 := by have : (1 : UInt64).toNat = 1 := rfl; cases k <;> simp [tg] at e <;> omega
      rw [x0] at n; exact r.z1 (n.elim .inl fun n => .inr (.inr n))⟩
    own := by rw [s.cpu, s.tb, s.rp _ .own]; exact ⟨s_kp h r .own, r.sbr⟩
    rs := fun k hk => by rw [s.rw_]; exact s_kp h r (.r0 hk)
    rc := fun k hk a => by
      have a := (s.act hk).mp a
      rw [s.hb hk a, s.hn hk a, s.win hk a, s.rw_, s.rw_, s.rw_]
      exact ⟨s_kp h r (.r1 hk a), s_kp h r (.r2 hk a), s_kp h r (.r3 hk a), s_kp h r (.w1 hk a), fun z => s_kp h r (.w2 hk a z), fun z => s_kp h r (.w3 hk a z), fun z => s_kp h r (.w4 hk a z)⟩
    pn := by rw [s.tb]; exact ⟨s_kp h r .np, s_kp h r .bd⟩
    pk := fun j hj => by
      rw [s.np] at hj; rw [s.pw, s.ps hj]
      exact ⟨s_kp h r (.p0 hj), fun n => ⟨s_kp h r (.p1 hj n), by
        rw [s.pe hj n]; exact s.wlk (r.pk j hj n) fun o ho e => ⟨s_kp h r (.po hj n ho e), s.rp _ (.po hj n ho e)⟩⟩⟩
    ak := by
      rw [s.anA, s.tb, s.r _ .ar, s.rp _ .bd]
      refine ⟨s_ko h r .ar, fun z => s_ko h r (.a0 z), fun a => ⟨s_ko h r (.a1 a), ?_⟩⟩
      rw [s.r _ (.a0 a.1), s.r _ (.a1 a), b48]
      exact s.wlk (r.ak a) fun o ho e => ⟨s_kp h r (.ao a ho e), s.rp _ (.ao a ho e)⟩
    nw := fun c hc => s_nW h r (.inr ((s.oth (fun j hj n o ho => ((r.pk j hj n).ob o ho).1) (fun a o ho => ((r.ak a).ob o ho).1) c).mp hc))
    rt := fun c => by
      rw [s.oth (fun j hj n o ho => ((r.pk j hj n).ob o ho).1) (fun a o ho => ((r.ak a).ob o ho).1) c, s_Dd, h.tp]
      have e1 : (𝐒).RS c ↔ ∃ i, c = m.sp.toNat - 304 + 8 * i ∧ c < E.hi := by unfold Rcx.RS; rw [s_st h r]; exact Iff.rfl
      have e2 : (𝐒).RX c ↔ (rootsAt M tp).RX c := by unfold Rcx.RX Rcx.xn; rw [s_xw h r, u4]; exact Iff.rfl
      have e3 : (𝐒).RB c ↔ (rootsAt M tp).RB c := by unfold Rcx.RB; rw [s_hn h r, s_hs h r]
      rw [e1, e2, e3]; unfold Rw
      have w := s_Wr h r (code := code) (base := base) (t := t) (c := c)
      constructor
      · rintro (q | (q | q | q) | q)
        · exact .inl q
        · exact .inr (.inl q)
        · exact .inr (.inr (.inl q))
        · exact .inr (.inr (.inr (.inl q)))
        · exact .inr (.inr (.inr (.inr (.inr q))))
      · rintro (q | q | q | q | q | q)
        · exact .inl q
        · exact .inr (.inl (.inl q))
        · exact .inr (.inl (.inr (.inl q)))
        · exact .inr (.inl (.inr (.inr q)))
        · exact .inl (w q)
        · exact .inr (.inr q) }

theorem at_of : (𝐒).G.At (𝐒).M0 := by
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := s_va h r (code := code) (base := base) (t := t)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := s_u h r (code := code) (base := base) (t := t)
  have n0 : (𝐒).tok ≠ 0 := fun q => by
    have q := congrArg UInt64.toNat q
    have := r.cp2; unfold Rcx.tok at q; rw [u2, UInt64.toNat_add] at q
    have z : (0 : UInt64).toNat = 0 := rfl
    have z2 : (2 : UInt64).toNat = 2 := rfl
    omega
  refine ⟨?_, fun i hi => by have := s_Ko h r (s_arK h r (code := code) (t := t) i hi); exact ⟨this.1, this.2.1⟩⟩
  rw [ite_eq_right (show ¬ read64 (𝐒).M0 0x10000FC8 = 0 by rw [show read64 (𝐒).M0 0x10000FC8 = _ from v2]; exact n0), s_arW h r, show (useW M tp).da + 0x13080 + 8 = (useW M tp).da + 0x13088 by rw [UInt64.add_assoc]; rfl]
  have k := r.ar
  by_cases c : Rcx.arU (acW M tp) M
  · rw [ite_eq_left c] at k
    exact .inl ⟨(v4 c).1.trans k.1.1, (v4 c).2.trans k.1.2⟩
  · rw [ite_eq_right c] at k
    exact .inr ⟨v5 c, k⟩

theorem fin_of : (𝐒).Fin := by
  have Q := stops_of h r (code := code) (t := t)
  have u := s_u h r (code := code) (base := base) (t := t)
  obtain ⟨l1, l2, l3, l4⟩ := Q.low
  refine ⟨Q.loc, fun i hi y hy => ((eaS h r hi).nh h r hy).2, fun i h1 h2 h3 => ?_, ?_, fun _ => ?_, fun _ => ?_, ?_, r.sz, r.te64, r.cv, r.b7⟩
  · unfold rcxS; rw [wi_ea]
    exact s_kw h r (hbL h.tp h1 h2 h3)
  · exact Q.low1 fun j hj => (eaS h r (show 30 < 52 by decide)).ap h r (saS h r (show j < 31 by omega)) ((by decide : ∀ j, j < 8 → (eaL 30).ap (saL j) = true) j hj)
  · exact l1.trans ((at_rd h (by decide) r.d88).trans (r.od r.first))
  · rw [s_vK h r (i := 21) rfl (by decide) (by decide) (by decide)]; exact (r.c88 r.first).1
  · rw [l4]; exact Q.c

theorem pg_of : (𝐒).Pg := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  refine ⟨fun i hi => ?_, r.al⟩
  have q := ea_fr' (C := 𝐂) (by show m.sp.toNat - 304 + 304 < _; omega) (show i < 29 by omega)
  rw [ite_eq_right (by omega)] at q
  have e' : (𝐂).sp = m.sp.toNat - 304 := rfl
  have : ∃ n, 7 < n ∧ n < 38 ∧ ((𝐒).ea i).toNat = m.sp.toNat - 304 + 8 * n := by
    unfold rcxS; rw [wi_ea, q]; split
    · exact ⟨8 + i, by omega, by omega, by omega⟩
    · exact ⟨9 + i, by omega, by omega, by omega⟩
  obtain ⟨n, n1, n2, e⟩ := this
  rw [e]; exact ⟨s_frD h r (by omega), fun q => by obtain ⟨j, hj, e⟩ := s_W h r q; omega⟩

/-- A root is none of the words of the list. -/
theorem s_rL {i : Nat} (hi : i < 91) {x : UInt64} (hx : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some x) {c : Nat} (hc : (𝐒).D c) : c + 8 ≤ x.toNat ∨ x.toNat + 8 ≤ c := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a := h.al; have l2 := r.s2
  have key : (∀ y, c ≤ y → y < c + 8 → ¬ Bw x y) → c + 8 ≤ x.toNat ∨ x.toNat + 8 ≤ c := fun q => by
    have q1 := q c; have q2 := q x.toNat; have q3 := q (c + 7); unfold Bw at q1 q2 q3; omega
  refine key fun y h1 h2 b => ?_
  rcases s_Dd.mp hc with ⟨i, rfl, q⟩ | q
  · exact ((lOk r hx).2 y b).2.2 (by unfold Env.Sb; omega)
  · rw [h.tp] at q
    obtain ⟨⟨-, -, q3⟩, q4⟩ := s_R h r q
    by_cases c35 : i < 34
    · exact (q3 y h1 h2).2.2.2.1 x (List.mem_of_getElem? ((r.ixK c35).symm.trans hx)) b
    · obtain ⟨j, rfl⟩ : ∃ j, i = 34 + j := ⟨i - 34, by omega⟩
      have e := (r.ixX j).symm.trans hx
      have l : (xws M tp).length = 57 := by show (xwW _ _ _ ++ xwR _ _).length = 57; rw [List.length_append]; unfold xwW xwR; rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]; rfl
      rw [List.getElem?_append_left (by omega)] at e
      exact (q4 y h1 h2).1 x (List.mem_of_getElem? e) b

theorem so_of : (𝐒).So (acW M tp) := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a := h.al; have l2 := r.s2
  have S := fun {i} (hi : i < 31) => saS h r (code := code) (t := t) hi
  refine ⟨fun j hj y hy => (S (show j < 31 by omega)).nh h r hy, fun i hi j hj => (eaS h r (show i < 52 by omega)).ap h r (S (by omega)) ((by decide : ∀ i, i < 28 → ∀ j, j < 8 → (eaL i).ap (saL j) = true) i hi j hj), fun j hj c hc => ?_⟩
  have key : ∀ n, n % 8 = 0 → n ≤ 72 → 48 ≤ n → ((𝐒).sa (acW M tp) j).toNat + 352 = m.sp.toNat + n → c = ((𝐒).sa (acW M tp) j).toNat ∨ c + 8 ≤ ((𝐒).sa (acW M tp) j).toNat ∨ ((𝐒).sa (acW M tp) j).toNat + 8 ≤ c := fun n n1 n2 n3 e => by
    have := (s_D h r hc).1; omega
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 48 (by decide) (by decide) (by decide) (S (i := 0) (by decide)).2
  · exact key 56 (by decide) (by decide) (by decide) (S (i := 1) (by decide)).2
  · exact .inr (s_rL h r (i := 22) (by decide) (S (i := 2) (by decide)) hc)
  · exact key 64 (by decide) (by decide) (by decide) (S (i := 3) (by decide)).2
  · exact key 72 (by decide) (by decide) (by decide) (S (i := 4) (by decide)).2
  · exact .inr (s_rL h r (i := 34) (by decide) (S (i := 5) (by decide)) hc)
  · exact .inr (s_rL h r (i := 24) (by decide) (S (i := 6) (by decide)) hc)
  · exact .inr (s_rL h r (i := 23) (by decide) (S (i := 7) (by decide)) hc)

theorem fs_of : (𝐒).Fs (acW M tp) := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a := h.al; have l2 := r.s2
  have F := fun {i} (hi : i < 52) => faS h r (code := code) (t := t) hi
  have Q := stops_of h r (code := code) (t := t)
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := s_va h r (code := code) (base := base) (t := t)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := s_u h r (code := code) (base := base) (t := t)
  have tb : ∀ n c : UInt64, 0x13000 + n = c → (𝐒).tb + n = (useW M tp).da + c := fun n c e => by unfold Rcx.tb; rw [u3, UInt64.add_assoc, e]
  exact
  { lw := ⟨by decide, fun i hi => (F hi).lt h r, fun i hi j hj n => (F hi).ap h r (F (by omega)) ((by decide : ∀ i, i < 52 → ∀ j, j < 44 → i ≠ j → (faL i).ap (faL j) = true) i hi j hj n)⟩
    ae := fun i hi j hj q => (F hi).ap h r (eaS h r hj) ((by decide : ∀ i, i < 52 → ∀ j, j < 52 → i < 44 ∨ (j < 40 ∧ (i = 50 → j ≠ 34)) → (faL i).ap (eaL j) = true) i hi j hj q)
    nh := fun i hi y hy => (F hi).nh h r hy
    nd := fun i hi c hc => by
      by_cases k : 4 ≤ i ∧ i < 10
      · have e := F (show i < 52 by omega)
        have q : ∃ n, faL i = .f n ∧ n + 8 ≤ 48 := (by decide : ∀ i, i < 10 → 4 ≤ i → ∃ n, n < 48 ∧ faL i = .f n ∧ n + 8 ≤ 48) i k.2 k.1 |>.imp fun n q => q.2
        obtain ⟨n, q1, q2⟩ := q
        rw [q1] at e; obtain ⟨-, e⟩ := e
        have e : ((𝐒).fa (acW M tp) i).toNat + 352 = m.sp.toNat + n := e
        rcases s_Dd.mp hc with ⟨i, rfl, -⟩ | q
        · right; omega
        · rw [h.tp] at q
          have R := (s_R h r q).1.2.2
          have r1 := (R c (Nat.le_refl _) (by omega)).2.2.1; have r2 := (R (c + 7) (by omega) (by omega)).2.2.1
          unfold Env.Sb at r1 r2; omega
      · have q : ∃ n, faL i = .l n ∧ n < 91 := (by decide +kernel : ∀ i, i < 44 → ¬ (4 ≤ i ∧ i < 10) → ∃ n, n < 91 ∧ faL i = .l n) i hi k |>.imp fun n q => ⟨q.2, q.1⟩
        obtain ⟨n, q1, q2⟩ := q
        have e := F (show i < 52 by omega); rw [q1] at e
        exact s_rL h r q2 e hc
    first := u1
    tab := by rw [s_vK h r (i := 11) rfl (by decide) (by decide) (by decide), u3, use_da r.toRdy]
    band := by rw [tb 88 0x13058 (by decide)]; exact vS h r (i := 34 + 38) ((r.ixX 38).trans (by rfl)) (by decide) (by decide)
    flag := by
      rw [v2]; intro q
      have q := congrArg UInt64.toNat q
      have := r.cp2; unfold Rcx.tok at q; rw [u2, UInt64.toNat_add] at q
      have z : (0 : UInt64).toNat = 0 := rfl
      have z2 : (2 : UInt64).toNat = 2 := rfl
      omega
    bp := by
      rw [Q.low.2.1, Q.low.2.2.1]; exact ⟨Q.pb, Q.b⟩
    wt := by
      have s := same_of h r (code := code) (t := t)
      refine ⟨by rw [s.tb]; exact s_kp h r .wt, ?_⟩
      have e : (𝐒).tb + 200 = (useW M tp).da + 0x13000 + 200 := by unfold Rcx.tb; rw [u3]
      rw [e]; exact (vS h r (i := 34 + 40) ((r.ixX 40).trans (by rfl)) (by decide) (by decide)).trans r.wt
    ar := fun n => by
      rw [tb 136 0x13088 (by decide)] at n
      have c : Rcx.arU (acW M tp) M := Classical.byContradiction fun c => n (v5 c)
      have k := r.ar; rw [ite_eq_left c] at k; exact k.2 }
end
end A64proof.Gcr
