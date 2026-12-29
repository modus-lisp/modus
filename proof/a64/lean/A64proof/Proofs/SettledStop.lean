import A64proof.Proofs.ReadyStopFit
import A64proof.Proofs.SettledHomes

/-!
# Runs in which a collection is for all

What `Settled.lean` says of a run whose collections are of a space that is the caller's alone, for one whose collections may also be of the first thread's space, with other threads stopped.
`all`: that kind.  `readyS_run`: the collector does that; `didS_of`: and it is all that a run takes for granted.  `either_does`: so `returnsX` and `gcX` are about runs with collections of both kinds;
`stopped_returns` and `stopped_gc` say it for them; with `_homes`, for code with slots in registers.

The machine is that of one thread.  So it is assumed that the others leave its words, and all those that `ReadyS` is about, alone, and that they are stopped when it collects: `ReadyS` asks that of each such collection.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- The collector is in the code, called at `a`: what it has for other threads, too. -/
structure CollAtS (code : List UInt32) (base : Nat) (a : UInt64) : Prop extends CollAt code base a where
  stp : ∀ C : Rcx, C.code = code → C.base = base → C.A = a.toNat + 4 → C.StpC ∧ C.StrC ∧ C.RelC

section
variable {E : Env} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp a t : UInt64} {code : List UInt32} {base : Nat} {m : A64proof.A}

/-- **At a call the program has made ready for all, the collector runs.** -/
theorem readyS_run {κ : Nat → Ans} {l : List KEv} (hc : CollAtS code base a) (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
    (F : (rcxS E G PL AL m M code base a (κ l.length).ret).Fits) :
    GoesK κ code base m l fun m' l' => (∃ N1 N2, l' = ⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) ∧ ∃ ρ q p, SweptS (rcxS E G PL AL m M code base a (κ l.length).ret) (acW M tp) m m' ρ q p := by
  obtain ⟨c1, c2, c3, c4⟩ := hc.all (rcxS E G PL AL m M code base a (κ l.length).ret) rfl rfl rfl
  obtain ⟨c5, c6, c7⟩ := hc.stp (rcxS E G PL AL m M code base a (κ l.length).ret) rfl rfl rfl
  refine call_stopped (stops_of h r) (als_of h r F) (at_of h r) (fin_of h r) (pg_of h r) (fs_of h r) (so_of h r) c1 c2 c3 c5 c6 c7 (Nat.le_add_left _ _) c4 ?_
  rw [h.pc]; show a = UInt64.ofNat (a.toNat + 4 - 4); rw [Nat.add_sub_cancel, UInt64.ofNat_toNat]

variable (h : AtGc E base a M va tp m) (r : ReadyS E G PL AL M va tp)
local notation "𝐒" => rcxS E G PL AL m M code base a t

include h r in
/-- A word of the caller's stack is one that it can get at. -/
theorem s_pd {c : Nat} (c1 : m.sp.toNat ≤ c) (c2 : c % 8 = 0) (c3 : c + 8 ≤ E.hi) : (𝐒).PdS (acW M tp) c := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a8 := h.al
  have nf : ∀ {x : UInt64} {u : Wh}, IsAt M tp m.sp x u → c ≠ x.toNat := fun {x u} hx e => by
    cases u
    · obtain ⟨p, q⟩ := hx; omega
    · exact ((lOk r hx).2 c (by unfold Bw; omega)).2.2 (by unfold Env.Sb; omega)
  have hd : (𝐒).D c := s_Dd.mpr (.inl ⟨38 + (c - m.sp.toNat) / 8, by omega, by omega⟩)
  exact ⟨⟨hd, fun i hi => nf (eaS h r (show i < 52 by omega)), fun q => by obtain ⟨j, hj, e⟩ := s_W h r q; omega⟩, fun j hj => nf (saS h r (show j < 31 by omega))⟩

include h r in
/-- **So is every word where another thread has a root**: with `SweptS.rt` it has afterwards what became of the word there. -/
theorem s_oth {c : Nat} (o : (othAt G M tp).Oth PL AL c) : (𝐒).PdS (acW M tp) c := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have b0 : ∀ {x : UInt64}, c = x.toNat → Bw x c := fun e => by unfold Bw; omega
  have k := (r.rO c o).2.2 c (Nat.le_refl c) (by omega)
  have x := (r.rX c (.inr o) c (Nat.le_refl c) (by omega)).1
  have nf : ∀ {n : Nat}, n + 8 ≤ 352 → c + 352 ≠ m.sp.toNat + n := fun p e => k.2.2.1 (by unfold Env.Sb; omega)
  have n1 : ∀ {x : UInt64} {n : Nat}, IsAt M tp m.sp x (.f n) → c ≠ x.toNat := fun hx e => nf hx.1 (by have := hx.2; omega)
  have n2 : ∀ {x : UInt64} {i : Nat}, IsAt M tp m.sp x (.l i) → i < 91 → c ≠ x.toNat := fun {y i} hy hi e => by
    have hy : (kws M tp ++ (xws M tp ++ [0x10000D88]))[i]? = some y := hy
    rw [← List.append_assoc, List.getElem?_append_left (by rw [List.length_append, r.len]; unfold xws xwW xwR; simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega)] at hy
    exact (List.mem_append.mp (List.mem_of_getElem? hy)).elim (fun q => k.2.2.2.1 y q (b0 e)) fun q => x y q (b0 e)
  have ne : ∀ {x : UInt64} {u : Wh}, IsAt M tp m.sp x u → (∀ i, u = .l i → i < 91) → c ≠ x.toNat := fun {x u} hx hu => by
    cases u
    · exact n1 hx
    · exact n2 hx (hu _ rfl)
  have ke : ∀ i, i < 40 → (∃ n, n < 400 ∧ eaL i = .f n) ∨ ∃ n, n < 91 ∧ eaL i = .l n := by decide +kernel
  have ks : ∀ i, i < 8 → (∃ n, n < 400 ∧ saL i = .f n) ∨ ∃ n, n < 91 ∧ saL i = .l n := by decide +kernel
  exact ⟨⟨s_Dd.mpr (.inr (.inr (by rw [h.tp]; exact o))), fun i hi => ne (eaS h r (show i < 52 by omega)) (fun n e => (ke i hi).elim (fun ⟨_, _, e'⟩ => nomatch e.symm.trans e') fun ⟨_, l, e'⟩ => Wh.l.inj (e.symm.trans e') ▸ l),
    fun q => by obtain ⟨j, hj, e⟩ := s_W h r q; exact nf (n := 72 + 8 * j) (by omega) (by omega)⟩, fun j hj => ne (saS h r (show j < 31 by omega)) (fun n e => (ks j hj).elim (fun ⟨_, _, e'⟩ => nomatch e.symm.trans e') fun ⟨_, l, e'⟩ => Wh.l.inj (e.symm.trans e') ▸ l)⟩

include h r in
/-- **What a run's activations hold the collector knows.** -/
theorem known_ofS {x : UInt64} (hx : Rooted E.hi m x) : (𝐒).KnS (acW M tp) m x := by
  rcases hx with ⟨p, hp, e⟩ | ⟨c, c1, c2, c3, e⟩
  · obtain ⟨q1, q2⟩ := rt_fr p hp
    exact .inl ⟨_, q1, by rw [q2]; exact e.symm⟩
  · have := h.al
    exact .inr ⟨c, s_pd h r (by omega) (by omega) (by omega), e.symm⟩

include h r in
/-- **It does what a run takes for granted.** -/
theorem didS_of (he : E.Ok) (hc : CollAt code base a) {m' : A64proof.A} {ρ : UInt64 → UInt64} {q : Nat → Nat} {p : Nat} (S : SweptS 𝐒 (acW M tp) m m' ρ q p) {N1 N2 : Nat → UInt8} {l : List KEv} :
    (gcM m' ρ N1 N2).Did E m l m' (⟨clkCall false, N2⟩ :: ⟨clkCall false, N1⟩ :: l) := by
  obtain ⟨s1, s2, s3, s4⟩ := sp352 h r
  have a8 := h.al; have l2 := r.s2
  have b4 := hc.base4
  have cod : ∀ {w : UInt64} {b : Nat}, w.toNat = base + 4 * b → ρ w = w := fun e => S.mv.non _ (no_ptr r.ok r.stk (.inr (by omega)))
  refine ⟨?_, S.fx, ⟨fun i h1 h2 h3 h4 => ?_, S.sp, fun x hx => ?_⟩, N1, N2, rfl, fun x _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨b, hb⟩ := h.r30; exact S.pc.trans (cod hb)
  · show _ = if i = 18 ∨ i = 28 then m.reg i else if i = 24 then m'.reg 24 else if i = 25 then m'.reg 25 else ρ (m.reg i)
    by_cases c : i = 18
    · subst c; exact S.x18
    by_cases c1 : i = 28
    · subst c1
      obtain ⟨b, hb⟩ := hc.at_
      exact (S.reg 27 (by decide)).trans (cod (by show (m.reg 28).toNat = _; rw [h.r28]; exact hb))
    rw [ite_eq_right (by omega)]
    by_cases c2 : i = 24
    · subst c2; rfl
    by_cases c3 : i = 25
    · subst c3; rfl
    rw [ite_eq_right c2, ite_eq_right c3]
    have : ∃ j, j < 28 ∧ frO.getD j 0 = i := (by decide : ∀ i, i < 31 → i ≠ 18 → i ≠ 24 → i ≠ 25 → ∃ j, j < 28 ∧ frO.getD j 0 = i) i h4 c c2 c3
    obtain ⟨j, hj, rfl⟩ := this
    exact S.reg j hj
  · by_cases st : E.lo ≤ x.toNat ∧ x.toNat < E.hi
    · rcases hx with hx | hx | hx
      · have hx : m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi := hx
        rw [Gc.mach_in st.1 st.2]
        have q8 : m.sp.toNat + 8 * ((x.toNat - m.sp.toNat) / 8) + 8 ≤ E.hi := by omega
        generalize hc : m.sp.toNat + 8 * ((x.toNat - m.sp.toNat) / 8) = c at q8
        have oc : (UInt64.ofNat c).toNat = c := on (by omega)
        have B : Bw (UInt64.ofNat c) x.toNat := by unfold Bw; rw [oc]; omega
        have pd := s_pd h r (code := code) (base := base) (t := t) (c := c) (by omega) (by omega) q8
        unfold stkM; rw [hc, ite_eq_left ⟨by omega, q8⟩]
        show _ = write64 m.mem _ (ρ _) _
        rw [← S.rt c pd]; exact word_byte (by omega) B
      · exact absurd hx.1 (by omega)
      · have := he.apart x (he.fixT hx); omega
    · rcases hx with hx | hx | hx
      · have hx : m.sp.toNat ≤ x.toNat ∧ x.toNat < E.hi := hx
        omega
      · show (gcM m' ρ N1 N2).mem x.toNat = _; exact (Gc.mach_O hx).symm
      · rw [Gc.mach_T he (he.fixT hx)]
        obtain ⟨f1, f2, f3, f4⟩ := r.fix x hx
        have fS := r.fixS x hx
        have fr : ∀ {y : UInt64} {n : Nat}, IsAt M tp m.sp y (.f n) → ¬ Bw y x.toNat := fun hy b => by
          obtain ⟨p, q⟩ := hy; unfold Bw at b; exact f3 (by unfold Env.Sb; omega)
        have ks : ∀ {y : UInt64} {i : Nat}, IsAt M tp m.sp y (.l i) → i < 11 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ (34 ≤ i ∧ i < 71) → ¬ Bw y x.toNat := fun {y i} hy hi b => by
          by_cases c : i < 34
          · have e := (r.ixK c).symm.trans hy
            rcases hi with hi | rfl | rfl | rfl | hi
            · refine f4 y (List.mem_of_getElem? (i := i) ?_) b
              rw [List.getElem?_take, ite_eq_left hi]; exact e
            · have e : some (0x10000FC8 : UInt64) = some y := e
              exact fS y (by rw [← Option.some.inj e]; exact List.mem_cons_self ..) b
            · have e : some ((useW M tp).da + 0x13080) = some y := e
              exact fS y (by rw [← Option.some.inj e]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) b
            · have e : some ((useW M tp).da + 0x13088) = some y := e
              exact fS y (by rw [← Option.some.inj e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) b
            · omega
          · obtain ⟨j, rfl⟩ : ∃ j, i = 34 + j := ⟨i - 34, by omega⟩
            have e := (r.ixX j).symm.trans hy
            have lW : (xwW (useW M tp).da (acW M tp) tp).length = 37 := by unfold xwW; rw [List.length_append, List.length_map, List.length_range]; rfl
            rw [List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_left (by omega)] at e
            exact fS y (List.mem_append_right _ (List.mem_of_getElem? e)) b
        refine S.rest _ f1 f2 (fun q => f3 ?_) (fun c hc q => ?_) (fun i hi => ?_) (fun i hi => ?_) fun j hj => ?_
        · have q : m.sp.toNat - 304 - 16 ≤ x.toNat ∧ x.toNat < m.sp.toNat - 304 := q
          unfold Env.Sb; omega
        · rcases s_Dd.mp hc with ⟨i, rfl, hc⟩ | hc
          · exact f3 (by unfold Env.Sb; omega)
          · rw [h.tp] at hc
            exact ((s_R h r hc).1.2.2 _ q.1 q.2).2.2.2.2 x rfl hx
        · have e := eaS h r (code := code) (t := t) (show i < 52 by omega)
          have k : (∃ n, n < 400 ∧ eaL i = .f n) ∨ ∃ n, n < 11 ∧ eaL i = .l n := (by decide +kernel : ∀ i, i < 40 → (∃ n, n < 400 ∧ eaL i = .f n) ∨ ∃ n, n < 11 ∧ eaL i = .l n) i hi
          rcases k with ⟨n, -, k⟩ | ⟨n, n1, k⟩ <;> rw [k] at e
          · exact fr e
          · exact ks e (.inl n1)
        · have e := faS h r (code := code) (t := t) (show i < 52 by omega)
          have k : (∃ n, n < 100 ∧ faL i = .f n) ∨ ∃ n, n < 71 ∧ faL i = .l n ∧ (n = 22 ∨ n = 23 ∨ n = 24 ∨ 34 ≤ n) :=
            (by decide +kernel : ∀ i, i < 44 → (∃ n, n < 100 ∧ faL i = .f n) ∨ ∃ n, n < 71 ∧ faL i = .l n ∧ (n = 22 ∨ n = 23 ∨ n = 24 ∨ 34 ≤ n)) i hi
          rcases k with ⟨n, -, k⟩ | ⟨n, n1, k, n2⟩ <;> rw [k] at e
          · exact fr e
          · exact ks e (by omega)
        · have e := saS h r (code := code) (t := t) (show j < 31 by omega)
          have k : (∃ n, n < 100 ∧ saL j = .f n) ∨ ∃ n, n < 71 ∧ saL j = .l n ∧ (n = 22 ∨ n = 23 ∨ n = 24 ∨ 34 ≤ n) :=
            (by decide +kernel : ∀ i, i < 8 → (∃ n, n < 100 ∧ saL i = .f n) ∨ ∃ n, n < 71 ∧ saL i = .l n ∧ (n = 22 ∨ n = 23 ∨ n = 24 ∨ 34 ≤ n)) j hj
          rcases k with ⟨n, -, k⟩ | ⟨n, n1, k, n2⟩ <;> rw [k] at e
          · exact fr e
          · exact ks e (by omega)
end

/-! ## The kind -/

/-- What a program must have brought about for a collection for all; and that there is room for what counts, which may be no more than what can be got at (`Rcx.gt_fits`).  That depends on the machine `m`:
the collector goes by all registers, and by what is in the stack below the caller's SP.  `t`: whatever the time is. -/
def PreS (E : Env) (H : Geo → UInt64 → Prop) (code : List UInt32) (base : Nat) (a : UInt64) (M : Nat → UInt8) (va tp : UInt64) (m : A64proof.A) : Prop :=
  ∃ G PL AL, H G tp ∧ ReadyS E G PL AL M va tp ∧ ∀ t, (rcxS E G PL AL m M code base a t).Fits
/-- As `FitS` says it, of the machine at the call. -/
theorem FitS.pre {E : Env} {H : Geo → UInt64 → Prop} {code : List UInt32} {base : Nat} {a : UInt64} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp : UInt64} {m : A64proof.A}
    (f : FitS E G PL AL M va tp m) (r : ReadyS E G PL AL M va tp) (hg : H G tp) (h : AtGc E base a M va tp m) : PreS E H code base a M va tp m := ⟨G, PL, AL, hg, r, fun _ => f.fits h r⟩
/-- Whatever the machine is, if the other space holds as much as there is. -/
theorem ReadyS.pre {E : Env} {H : Geo → UInt64 → Prop} {code : List UInt32} {base : Nat} {a : UInt64} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} {M : Nat → UInt8} {va tp : UInt64} {m : A64proof.A}
    (r : ReadyS E G PL AL M va tp) (hg : H G tp) (lv : ∀ x, G.live x) (hr : (va.toNat - G.lo) + (G.lb - G.la) ≤ G.te - G.ts) (h : AtGc E base a M va tp m) : PreS E H code base a M va tp m :=
  ⟨G, PL, AL, hg, r, fun _ => .all (by show ((m.reg 24).toNat - G.lo) + (G.lb - G.la) ≤ G.te - G.ts; rw [h.r24]; exact hr) lv⟩
/-- **A collection of the first thread's space, the other threads stopped.** -/
def all (E : Env) (H : Geo → UInt64 → Prop) (code : List UInt32) (base : Nat) (a : UInt64) : Kd where
  pr := PreS E H code base a
  sp M va tp m m' ρ := ∃ G PL AL t q p, H G tp ∧ ReadyS E G PL AL M va tp ∧ SweptS (rcxS E G PL AL m M code base a t) (acW M tp) m m' ρ q p

section
variable {E : Env} {H HS : Geo → UInt64 → Prop} {code : List UInt32} {base k : Nat} {a : UInt64}
theorem all_does (hs : Settled E code base k a) (hc : CollAtS code base a) : (all E H code base a).Does E code base a where
  run {M va tp m l} h r := by
    obtain ⟨G, PL, AL, hg, r, F⟩ := r
    exact (readyS_run (κ := E.kern) (l := l) hc h r (F _)).mono fun _ _ ⟨h1, ρ, q, p, h2⟩ => ⟨h1, ρ, G, PL, AL, _, q, p, hg, r, h2⟩
  did h := fun ⟨_, _, _, _, _, _, _, r, S⟩ => didS_of h r hs.env hs.coll S
  fix := fun ⟨_, _, _, _, _, _, _, r, S⟩ hw => by
    have b4 := hs.coll.base4
    exact S.mv.non _ (no_ptr r.ok r.stk (hw.imp id fun ⟨b, e⟩ => by omega))

/-- Either kind: `H` is what the spaces of the first may be, `HS` those of the other. -/
abbrev either (E : Env) (H HS : Geo → UInt64 → Prop) (code : List UInt32) (base : Nat) (a : UInt64) : Kd := (own E H code base a).or (all E HS code base a)
theorem either_does (hs : Settled E code base k a) (hc : CollAtS code base a) : (either E H HS code base a).Does E code base a := (own_does hs).or (all_does hs hc)

end

/-! ## The program's runs -/

section
variable {E : Env} {H HS : Geo → UInt64 → Prop} {code : List UInt32} {base k : Nat} {a : UInt64} {m0 : A64proof.A} {l0 : List KEv} {hs : Nat → List (Nat × Nat)} {C : Nat → Nat → Cache} {P P' : Prog}
  {ent obj : Nat → Nat} {adr : Nat → Nat → Nat} {cch : Nat → Nat → Cache} {f z hd : Nat} {F : Fn} {s t r : S} {up : List (Option UInt64)} {ce : Option UInt64} {L : List Hfr} {w w' : List Ev}
  {K Kt Kr : Nat → Bool} {gs : List Nat}
local notation "𝐄" => E.stX (either E H HS code base a) code base k a m0 l0

/-- Where all is ready for a collection for all, it is one. -/
theorem either_sp {M M' : Nat → UInt8} {va va' tp : UInt64} {m m' : A64proof.A} {ρ : UInt64 → UInt64} {G : Geo} {PL : Nat → List Ob} {AL : List Ob} (r' : ReadyS E G PL AL M va tp) (hm : ∀ x : UInt64, E.O x → M x.toNat = M' x.toNat)
    (h : (either E H HS code base a).sp M' va' tp m m' ρ) : (all E HS code base a).sp M' va' tp m m' ρ := h.elim (fun ⟨_, _, _, _, _, r, _⟩ => by
  have r := r.mach hm
  exact absurd r'.first (r.nf r'.on)) id

/-- **It returns**, with nothing taken for granted of the collector, be a collection for this thread or for all. -/
theorem stopped_returns (hc : Settled E code base k a) (hc' : CollAtS code base a) (hP : Placed P (blank code k) base ent obj adr cch) (hf : P.fn f = some F)
    (h : Runs 𝐄 P f 0 z (start s up ce hd hd w) K (.ret r Kr w' gs))
    (hp : P.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) : GoesK E.kern code base m0 l0 (Back 𝐄 gs L r Kr w' m0) :=
  returnsX hc (either_does hc hc') hP hf h hp hE hz htp hW hL hlog h28

/-- **What a collection for all was**: if the run comes to a GC check that finds no room, and all is ready there for such a one, then the collection there is what `SweptS` says.
Every word that the run's activations hold there, in V9-V13 apart, is one that it reached. -/
theorem stopped_gc {W : Bool → UInt64 → Prop} (hc : Settled E code base k a) (hc' : CollAtS code base a) (hP : Placed P (blank code k) base ent obj adr cch) (hf : P.fn f = some F)
    (h : Runs 𝐄 P f 0 z (start s up ce hd hd w) K (.coll t Kt w' gs W)) (h17 : Kt 17 = false) (h18 : Kt 18 = false) (hv0 : t.reg 18 ≠ 0) (q : (𝐄.gc w'.length).pre t.mem (t.reg 17) (tpOf E w'))
    {G' : Geo} {PL' : Nat → List Ob} {AL' : List Ob} (r : ReadyS E G' PL' AL' t.mem (t.reg 17) (tpOf E w'))
    (hp : P.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) (h8 : m0.sp.toNat % 8 = 0) :
    ∃ m1 m2 M1 va1 tp1 G PL AL t1 ρ q p N1 N2, AtColl 𝐄 m0 t Kt w' gs W m1 ∧ AtGc E base a M1 va1 tp1 m1 ∧ HS G tp1 ∧ ReadyS E G PL AL M1 va1 tp1 ∧
      SweptS (rcxS E G PL AL m1 M1 code base a t1) (acW M1 tp1) m1 m2 ρ q p ∧ (∀ b x, W b x → Reach G m1.mem ((rcxS E G PL AL m1 M1 code base a t1).KnS (acW M1 tp1) m1) x) ∧
      𝐄.gc w'.length = { gcM m2 ρ N1 N2 with pre := E.prX (either E H HS code base a) code base k a m0 l0 w'.length } := by
  obtain ⟨m1, m2, M1, va1, tp1, ρ, N1, N2, T, y1, y2, y5⟩ := gcX hc (either_does hc hc') hP hf h h17 h18 hv0 q hp hE hz htp hW hL hlog h28 h8
  obtain rfl : tp1 = tpOf E w' := y1.tp.symm.trans T.tp
  obtain ⟨G, PL, AL, t1, q1, p, y2, y3, y4⟩ := either_sp r (fun x hx => (T.heap x hx).symm.trans (y1.heap x hx)) y2
  exact ⟨m1, m2, M1, va1, _, G, PL, AL, t1, ρ, q1, p, N1, N2, T, y1, y2, y3, y4, fun b x hx => .kn (known_ofS y1 y3 (T.held b x hx)), y5⟩

/-- **For code with slots in registers**: it returns, be a collection for this thread or for all. -/
theorem stopped_returns_homes (hc : Settled E code base k a) (hc' : CollAtS code base a) (Hh : HomesOk hs C P P') (hP : Placed P' (blank code k) base ent obj adr cch) (hf : P'.fn f = some F)
    (h : Runs 𝐄 P f 0 z (start s up ce hd hd w) K (.ret r Kr w' gs))
    (hp : P'.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) : GoesK E.kern code base m0 l0 (Back 𝐄 gs L r Kr w' m0) :=
  returnsX_homes hc (either_does hc hc') Hh hP hf h hp hE hz htp hW hL hlog h28

/-- What a collection for all was, for such code: if the run comes to a GC check that finds no room, and all is ready there for such a one, then the collection there is what `SweptS` says.
Every word that the run's activations hold there, in V9-V13 apart, is one that it reached. -/
theorem stopped_gc_homes {W : Bool → UInt64 → Prop} (hc : Settled E code base k a) (hc' : CollAtS code base a) (Hh : HomesOk hs C P P') (hP : Placed P' (blank code k) base ent obj adr cch) (hf : P'.fn f = some F)
    (h : Runs 𝐄 P f 0 z (start s up ce hd hd w) K (.coll t Kt w' gs W)) (h17 : Kt 17 = false) (h18 : Kt 18 = false) (hv0 : t.reg 18 ≠ 0) (q : (𝐄.gc w'.length).pre t.mem (t.reg 17) (tpOf E w'))
    {G' : Geo} {PL' : Nat → List Ob} {AL' : List Ob} (r : ReadyS E G' PL' AL' t.mem (t.reg 17) (tpOf E w'))
    (hp : P'.pad f = none ∧ m0.pc.toNat = base + 4 * ent f ∨ m0.pc.toNat = base + 4 * obj f)
    (hE : @Entry (Loc.of F.n (hP.size f F hf)) E K s up ce m0) (hz : m0.sp.toNat = E.lo + z) (htp : m0.tp = tpOf E w) (hW : Win E.fs L m0.mem) (hL : L.length = hd + 1) (hlog : LogOkA E.O w l0)
    (h28 : m0.reg 28 = a) (h8 : m0.sp.toNat % 8 = 0) :
    ∃ t' Kt' W', Alike t Kt t' Kt' ∧ ∃ m1 m2 M1 va1 tp1 G PL AL t1 ρ q p N1 N2, AtColl 𝐄 m0 t' Kt' w' gs W' m1 ∧ AtGc E base a M1 va1 tp1 m1 ∧ HS G tp1 ∧ ReadyS E G PL AL M1 va1 tp1 ∧
      SweptS (rcxS E G PL AL m1 M1 code base a t1) (acW M1 tp1) m1 m2 ρ q p ∧ (∀ x, W false x → Reach G m1.mem ((rcxS E G PL AL m1 M1 code base a t1).KnS (acW M1 tp1) m1) x) ∧
      𝐄.gc w'.length = { gcM m2 ρ N1 N2 with pre := E.prX (either E H HS code base a) code base k a m0 l0 w'.length } := by
  obtain ⟨t', Kt', W', al, hw, m1, m2, M1, va1, tp1, ρ, N1, N2, T, y1, y2, y5⟩ := gcX_homes hc (either_does hc hc') Hh hP hf h h17 h18 hv0 q hp hE hz htp hW hL hlog h28 h8
  obtain rfl : tp1 = tpOf E w' := y1.tp.symm.trans T.tp
  obtain ⟨G, PL, AL, t1, q1, p, y2, y3, y4⟩ := either_sp r (fun x hx => by rw [← al.1, ← T.heap x hx, y1.heap x hx]) y2
  exact ⟨t', Kt', W', al, m1, m2, M1, va1, _, G, PL, AL, t1, ρ, q1, p, N1, N2, T, y1, y2, y3, y4, fun x hx => (hw x hx).elim fun h hx => .kn (known_ofS y1 y3 (T.held h x hx)), y5⟩
end
end A64proof.Gcr
