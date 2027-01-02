import A64proof.Proofs.CollObj

/-!
# `scan_word`

x9 is the address of a word.  The word is taken for a pointer (`Isp`) if its tag is a cons's or an object's, its address is in the space being left or in the lock
arena, an object starts there, and the object is a cons exactly if the tag says so.  Then it becomes a pointer to the copy.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc

/-- `w` is a pointer to the object at `x`, a cons if `k`. -/
structure Isp (G : Geo) (M : Nat → UInt8) (w : UInt64) (x : Nat) (k : Bool) : Prop where
  eq : w.toNat = x + tg k
  al : x % 16 = 0
  src : G.F x
  start : bitAt M G.b G.pb x = true
  kind : bitAt M G.c G.pb x = k

theorem Isp.uniq {G : Geo} {M : Nat → UInt8} {w : UInt64} {x y : Nat} {k j : Bool} (h : Isp G M w x k) (h' : Isp G M w y j) : x = y ∧ k = j := by
  have a := h.eq; have b := h'.eq; have := h.al; have := h'.al
  cases k <;> cases j <;> simp [tg] at a b ⊢ <;> omega

/-- The machine at the address `a`. -/
structure Mc (z : Fx) (a : UInt64) (M : Nat → UInt8) (R : Nat → UInt64) (m : A64proof.A) : Prop where
  pc : m.pc = a
  reg : ∀ i, i < 32 → m.rs i = R i
  mem : m.mem = M
  fx : (m.tp, m.q) = z
theorem Mc.pt {A pc : Nat} {z : Fx} {a : UInt64} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} (h : Mc z a M R m) (e : a = UInt64.ofNat (A + 4 * pc)) : Pt A z pc M R m := ⟨h.pc.trans e, h.reg, h.mem, h.fx⟩

section
variable {code : List UInt32} {base A : Nat} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} {G : Geo}

variable [Oth]

/-- `ret`. -/
theorem ret_ok {W : List UInt32} {T : List I} (hT : RtAx code base A W T) {pc : Nat} (hi : T[pc]? = some (.ret 30)) (H : Pt A z pc M R m) : Rch code base (Mc z (R 30) M R) m :=
  .one (hT.step hi H.pc) (by rw [hT.touch_at hi H.pc]; exact nofun) (n := hT.pl hi H.pc rfl) ⟨H.reg 30 (by decide), H.reg, H.mem, H.fx⟩

/-- The word at 0x10000FC8 may be another's to write: then the lock arena is as good as empty, its end being said to be 0, and what is found there does not matter. -/
structure Fre (G : Geo) (M : Nat → UInt8) : Prop where
  f : Oth.F
  hi : read64 M (arW M + 8) = 0
  e : G.la = G.lb

/-- What `scan_word` touches, but for the word it looks at, is not the others': the heap, the bytes with its marks, its own two words, and the words it finds the lock arena with. -/
structure Dj (G : Geo) (M : Nat → UInt8) (sp : Nat) : Prop where
  heap : ∀ y, G.H y → ¬ Oth.W y
  bm : ∀ k y, G.H y → ¬ Oth.W (G.base k + gr G.pb y / 8)
  sb : ∀ y, SB sp y → ¬ Oth.W y
  w1 : (∀ i : Nat, i < 8 → ¬ Oth.D (0x10000FC8 + i.toUInt64 : UInt64).toNat) ∨ Fre G M
  w2 : ∀ i : Nat, i < 8 → ¬ Oth.D (0x10000DA8 + i.toUInt64 : UInt64).toNat
  ar : ∀ i : Nat, i < 16 → ¬ Oth.D (arW M + i.toUInt64).toNat
theorem Dj.mv {G : Geo} {M M' : Nat → UInt8} {sp : Nat} (h : Dj G M sp) (e : arW M' = arW M) (e' : read64 M' (arW M + 8) = read64 M (arW M + 8)) : Dj G M' sp :=
  ⟨h.heap, h.bm, h.sb, h.w1.imp id fun q => ⟨q.f, by rw [e, e']; exact q.hi, q.e⟩, h.w2, by rw [e]; exact h.ar⟩

theorem Dj.hd {G : Geo} {M : Nat → UInt8} {sp : Nat} (h : Dj G M sp) : ∀ y, G.H y → ¬ Oth.D y := fun y q => Oth.nd (h.heap y q)
theorem Dj.bd {G : Geo} {M : Nat → UInt8} {sp : Nat} (h : Dj G M sp) : ∀ k y, G.H y → ¬ Oth.D (G.base k + gr G.pb y / 8) := fun k y q => Oth.nd (h.bm k y q)

/-- What holds at all pieces. -/
structure Cpx (code : List UInt32) (base A : Nat) (G : Geo) (sp : Nat) (M : Nat → UInt8) (R : Nat → UInt64) : Prop where
  tab : RtAt code base A scanW scanT
  ok : G.Ok
  rg : Rg G R
  mem : G.At M
  stk : G.Stk M sp
  dj : Dj G M sp

theorem Cpx.kp {sp : Nat} {R' : Nat → UInt64} (h : Cpx code base A G sp M R) (k : Kp R R') : Cpx code base A G sp M R' := ⟨h.tab, h.ok, h.rg.kp k, h.mem, h.stk, h.dj⟩

/-- From the load of the word at 0x10000FC8 on, if that is another's: it does not matter what it finds. -/
theorem sw_fre {sp : Nat} (hx : Cpx code base A G sp M R) (q : Fre G M) {m0 : A64proof.A} {s' : Cs} (k : Sm R (fun i => (s'.gs i).w (Vl.at A z M R)) [9, 10, 11, 12, 21, 30, 31])
    (H : Pt A z 16 M (fun i => (s'.gs i).w (Vl.at A z M R)) m0) : Rch code base (fun m' => ∃ R', Sm R R' [9, 10, 11, 12, 21, 30, 31] ∧ Pt A z 57 M R' m') m0 := by
  have hT := hx.tab
  refine .any q.f (hT.toRtAx.insAt (pc := 16) (i := .ldr 13 13 0) rfl H.pc) fun u => ?_
  have H1 := H.wn (q := 13) (by decide) u
  revert H1; generalize hR1 : upd (fun i => (s'.gs i).w (Vl.at A z M R)) 13 u = R1; intro H1
  have k1 : Sm R R1 [9, 10, 11, 12, 21, 30, 31] := by
    subst hR1
    have n1 : ∀ p ∈ kl, p ≠ 13 := by decide
    have n2 : ∀ p ∈ [9, 10, 11, 12, 21, 30, 31], p ≠ 13 := by decide
    exact ⟨fun p hp => by rw [upd_ne (n1 p hp)]; exact k.kp p hp, fun p hp => by rw [upd_ne (n2 p hp)]; exact k.sm p hp⟩
  have hr := hx.rg.kp k1.kp
  have go : ∀ {s2 : Cs}, (∀ p ∈ kl ++ [9, 10, 11, 12, 21, 30, 31], s2.gs p = Cs.c0.gs p ∧ p < 32) → ∀ {m' : A64proof.A}, Pt A z 57 M (fun i => (s2.gs i).w (Vl.at A z M R1)) m' → ∃ R', Sm R R' [9, 10, 11, 12, 21, 30, 31] ∧ Pt A z 57 M R' m' :=
    fun h _ H2 => let k2 := sm_ok (A := A) (z := z) (M := M) hr _ h; ⟨_, ⟨k1.kp.trans k2.kp, fun p hp => (k2.sm p hp).trans (k1.sm p hp)⟩, H2⟩
  have l13 : ((Ex.x 13).w (Vl.at A z M R1)).toNat = u.toNat := by show (R1 13).toNat = _; rw [← hR1, upd_eq]
  have l0 : ((Ex.k 0).w (Vl.at A z M R1)).toNat = 0 := rfl
  have l12 : ((Ex.x 12).w (Vl.at A z M R1)).toNat = (R1 12).toNat := rfl
  have e : readZ M 268438952 8 = read64 M 268438952 := readZ_8 _ _
  have o4 : OffE Oth.D (Vl.at A z M R1) [(.k 268438952, 8), (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952), 8), (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960), 8)] := by
    refine off_w rfl hx.dj.w2 (off_w (a := arW M) (congrArg (· + (77952 : UInt64)) e) (fun i hi => hx.dj.ar i (by omega)) (off_w (a := arW M + 8) ?_ (fun i hi => ?_) off_nil))
    · exact (congrArg (· + (77960 : UInt64)) e).trans (UInt64.add_assoc (read64 M 268438952) 77952 8).symm
    · have := hx.dj.ar (8 + i) (by omega)
      rwa [show arW M + 8 + i.toUInt64 = arW M + (8 + i).toUInt64 by rw [UInt64.add_assoc]; exact congrArg (arW M + ·) (UInt64.ofNat_add 8 i).symm]
  by_cases c4 : u.toNat = 0
  · exact (seg0 swG1 swG1T hT hr H1 (al_mem (q_eq l13 l0 (decide_eq_true c4)) nofun) off_nil).mono fun m' h' => go (by decide) h'
  · have g := q_eq l13 l0 (decide_eq_false c4)
    have lb : ((Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960)) 8).w (Vl.at A z M R1)).toNat = 0 := by
      show (readZ M (readZ M 268438952 8 + 77960) 8).toNat = 0
      rw [readZ_8, readZ_8, show read64 M 268438952 + 77960 = arW M + 8 from (UInt64.add_assoc (read64 M 268438952) 77952 8).symm, q.hi]; rfl
    have la' := fun t h => q_lt (t := t) l12 (rfl : ((Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).w (Vl.at A z M R1)).toNat = _) h
    by_cases c5 : (R1 12).toNat < ((Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).w (Vl.at A z M R1)).toNat
    · exact (seg0 swG2 swG2T hT hr H1 (al_mem g (al_mem (la' _ (decide_eq_true c5)) nofun)) o4).mono fun m' h' => go (by decide) h'
    · exact (seg0 swG3 swG3T hT hr H1 (al_mem g (al_mem (la' _ (decide_eq_false c5)) (al_mem (q_lt l12 lb (decide_eq_false (Nat.not_lt_zero _))) nofun))) o4).mono fun m' h' => go (by decide) h'

/-- Is the address where objects are taken from? -/
theorem sw_range {sp : Nat} (hx : Cpx code base A G sp M R) (H : Pt A z 9 M R m) {x : Nat} (h12 : (R 12).toNat = x) :
    Rch code base (fun m' => ∃ R', Sm R R' [9, 10, 11, 12, 21, 30, 31] ∧ ((G.F x ∧ Pt A z 29 M R' m') ∨ (¬ G.F x ∧ Pt A z 57 M R' m'))) m := by
  have hT := hx.tab; have hr := hx.rg
  have ne := hx.ok.ne; have lim := hx.ok.lim
  have l19 : ((Ex.x 19).w (Vl.at A z M R)).toNat = G.lo := hr.lo
  have l20 : ((Ex.x 20).w (Vl.at A z M R)).toNat = G.hi := hr.hi
  have l12 : ((Ex.x 12).w (Vl.at A z M R)).toNat = x := h12
  have l0 : ((Ex.k 0).w (Vl.at A z M R)).toNat = 0 := rfl
  have lf : ((Ex.ld (.mem 0) (.k 268439496) 8).w (Vl.at A z M R)).toNat = (read64 M 0x10000FC8).toNat := congrArg UInt64.toNat (readZ_8 _ _)
  have ar := hx.mem.ar
  have lo' : ∀ t, decide (x < G.lo) = t → (Cn.q (.lt (.x 12) (.x 19)) t).holds (Vl.at A z M R) := fun t h => q_lt l12 l19 h
  have hi' : ∀ t, decide (x < G.hi) = t → (Cn.q (.lt (.x 12) (.x 20)) t).holds (Vl.at A z M R) := fun t h => q_lt l12 l20 h
  rcases hx.dj.w1 with w1 | q
  case inr =>
    have e := q.e
    by_cases c1 : x < G.lo
    · exact (seg0 swF1 swF1T hT hr H (al_mem (lo' _ (decide_eq_true c1)) nofun) off_nil).trans fun m' h' => (sw_fre hx q (sm_ok hr _ (by decide)) h').mono fun m2 ⟨R', a, b⟩ => ⟨R', a, .inr ⟨by unfold Geo.F; omega, b⟩⟩
    · by_cases c2 : x < G.hi
      · exact (seg0 swA0 swA0T hT hr H (al_mem (lo' _ (decide_eq_false c1)) (al_mem (hi' _ (decide_eq_true c2)) nofun)) off_nil).mono fun m' h' => fin hr (.inl ⟨by unfold Geo.F; omega, h'⟩) []
      · exact (seg0 swF2 swF2T hT hr H (al_mem (lo' _ (decide_eq_false c1)) (al_mem (hi' _ (decide_eq_false c2)) nofun)) off_nil).trans fun m' h' => (sw_fre hx q (sm_ok hr _ (by decide)) h').mono fun m2 ⟨R', a, b⟩ => ⟨R', a, .inr ⟨by unfold Geo.F; omega, b⟩⟩
  have o1 : OffE Oth.D (Vl.at A z M R) [(.k 268439496, 8)] := off_w rfl w1 off_nil
  have o4 : OffE Oth.D (Vl.at A z M R) [(.k 268439496, 8), (.k 268438952, 8), (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952), 8), (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960), 8)] := by
    have e : readZ M 268438952 8 = read64 M 268438952 := readZ_8 _ _
    refine off_w rfl w1 (off_w rfl hx.dj.w2 (off_w (a := arW M) (congrArg (· + (77952 : UInt64)) e) (fun i hi => hx.dj.ar i (by omega)) (off_w (a := arW M + 8) ?_ (fun i hi => ?_) off_nil)))
    · exact (congrArg (· + (77960 : UInt64)) e).trans (UInt64.add_assoc (read64 M 268438952) 77952 8).symm
    · have := hx.dj.ar (8 + i) (by omega)
      rwa [show arW M + 8 + i.toUInt64 = arW M + (8 + i).toUInt64 by rw [UInt64.add_assoc]; exact congrArg (arW M + ·) (UInt64.ofNat_add 8 i).symm]
  have ga' : ∀ t, decide ((read64 M 0x10000FC8).toNat = 0) = t → (Cn.q (.eq (.ld (.mem 0) (.k 268439496) 8) (.k 0)) t).holds (Vl.at A z M R) := fun t h => q_eq lf l0 h
  by_cases c4 : read64 M 0x10000FC8 = 0
  · rw [ite_eq_left c4] at ar
    have g := ga' true (decide_eq_true (by rw [c4]; rfl))
    by_cases c1 : x < G.lo
    · exact (seg0 swA1 swA1T hT hr H (al_mem (lo' _ (decide_eq_true c1)) (al_mem g nofun)) o1).mono fun m' h' => fin hr (.inr ⟨by unfold Geo.F; omega, h'⟩) []
    · by_cases c2 : x < G.hi
      · exact (seg0 swA0 swA0T hT hr H (al_mem (lo' _ (decide_eq_false c1)) (al_mem (hi' _ (decide_eq_true c2)) nofun)) off_nil).mono fun m' h' => fin hr (.inl ⟨by unfold Geo.F; omega, h'⟩) []
      · exact (seg0 swB1 swB1T hT hr H (al_mem (lo' _ (decide_eq_false c1)) (al_mem (hi' _ (decide_eq_false c2)) (al_mem g nofun))) o1).mono fun m' h' => fin hr (.inr ⟨by unfold Geo.F; omega, h'⟩) []
  · rw [ite_eq_right c4] at ar
    have g := ga' false (decide_eq_false fun q => c4 (UInt64.toNat_inj.mp q))
    -- the bounds as they are in memory; what is in them is the arena, or nothing
    obtain ⟨a, b, la, lb, ab⟩ : ∃ a b, ((Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77952)) 8).w (Vl.at A z M R)).toNat = a ∧
        ((Ex.ld (.mem 0) (.add (.ld (.mem 0) (.k 268438952) 8) (.k 77960)) 8).w (Vl.at A z M R)).toNat = b ∧ ((a ≤ x ∧ x < b) ↔ (G.la ≤ x ∧ x < G.lb)) := by
      refine ⟨_, _, rfl, rfl, ?_⟩
      show ((readZ M (readZ M 268438952 8 + 77952) 8).toNat ≤ x ∧ x < (readZ M (readZ M 268438952 8 + 77960) 8).toNat) ↔ _
      rw [readZ_8, readZ_8, readZ_8, show read64 M 268438952 + 77952 = arW M from rfl, show read64 M 268438952 + 77960 = arW M + 8 from (UInt64.add_assoc (read64 M 268438952) 77952 8).symm]
      rcases ar with ar | ar
      · rw [ar.1, ar.2, on lim.2.2.1, on lim.2.2.2]
      · rw [ar.1, show (0 : UInt64).toNat = 0 from rfl]; omega
    have la' := fun t h => q_lt (t := t) l12 la h
    have lb' := fun t h => q_lt (t := t) l12 lb h
    by_cases c1 : x < G.lo
    · have q1 := lo' _ (decide_eq_true c1)
      by_cases c5 : x < a
      · exact (seg0 swA2 swA2T hT hr H (al_mem q1 (al_mem g (al_mem (la' _ (decide_eq_true c5)) nofun))) o4).mono fun m' h' => fin hr (.inr ⟨by unfold Geo.F; omega, h'⟩) []
      · by_cases c6 : x < b
        · exact (seg0 swA4 swA4T hT hr H (al_mem q1 (al_mem g (al_mem (la' _ (decide_eq_false c5)) (al_mem (lb' _ (decide_eq_true c6)) nofun)))) o4).mono fun m' h' => fin hr (.inl ⟨by unfold Geo.F; omega, h'⟩) []
        · exact (seg0 swA3 swA3T hT hr H (al_mem q1 (al_mem g (al_mem (la' _ (decide_eq_false c5)) (al_mem (lb' _ (decide_eq_false c6)) nofun)))) o4).mono fun m' h' => fin hr (.inr ⟨by unfold Geo.F; omega, h'⟩) []
    · have q1 := lo' _ (decide_eq_false c1)
      by_cases c2 : x < G.hi
      · exact (seg0 swA0 swA0T hT hr H (al_mem q1 (al_mem (hi' _ (decide_eq_true c2)) nofun)) off_nil).mono fun m' h' => fin hr (.inl ⟨by unfold Geo.F; omega, h'⟩) []
      · have q2 := hi' _ (decide_eq_false c2)
        by_cases c5 : x < a
        · exact (seg0 swB2 swB2T hT hr H (al_mem q1 (al_mem q2 (al_mem g (al_mem (la' _ (decide_eq_true c5)) nofun)))) o4).mono fun m' h' => fin hr (.inr ⟨by unfold Geo.F; omega, h'⟩) []
        · by_cases c6 : x < b
          · exact (seg0 swB4 swB4T hT hr H (al_mem q1 (al_mem q2 (al_mem g (al_mem (la' _ (decide_eq_false c5)) (al_mem (lb' _ (decide_eq_true c6)) nofun))))) o4).mono fun m' h' => fin hr (.inl ⟨by unfold Geo.F; omega, h'⟩) []
          · exact (seg0 swB3 swB3T hT hr H (al_mem q1 (al_mem q2 (al_mem g (al_mem (la' _ (decide_eq_false c5)) (al_mem (lb' _ (decide_eq_false c6)) nofun))))) o4).mono fun m' h' => fin hr (.inr ⟨by unfold Geo.F; omega, h'⟩) []

/-- Memory with `scan_word`'s two words. -/
def pushed (M : Nat → UInt8) (sp : Nat) (a b : UInt64) : Nat → UInt8 := write64 (write64 M (UInt64.ofNat (sp - 16)) a) (UInt64.ofNat (sp - 8)) b

omit [Oth] in
theorem pushed_off {sp : Nat} (h1 : 16 ≤ sp) (h2 : sp < 2 ^ 64) {a b : UInt64} {y : Nat} (h : ¬ SB sp y) : pushed M sp a b y = M y := by
  unfold SB at h
  unfold pushed; rw [wr_other (by omega) (by omega), wr_other (by omega) (by omega)]

/-- The marks. -/
theorem sw_bits {sp : Nat} (hx : Cpx code base A G sp M R) (hsp : (R 31).toNat = sp) (H : Pt A z 29 M R m) {x : Nat} {k : Bool} (h12 : (R 12).toNat = x) (h11 : (R 11).toNat = tg k) (hF : G.F x) :
    Rch code base (fun m' => ∃ R', Sm R R' [9, 10, 11, 12, 21] ∧
      (((bitAt M G.b G.pb x = true ∧ bitAt M G.c G.pb x = k) ∧ R' 30 = UInt64.ofNat (A + 4 * 55) ∧ (R' 31).toNat = sp - 16 ∧ Pt A z 58 (pushed M sp (R 9) (R 30)) R' m') ∨
       (¬ (bitAt M G.b G.pb x = true ∧ bitAt M G.c G.pb x = k) ∧ R' 30 = R 30 ∧ R' 31 = R 31 ∧ Pt A z 57 M R' m'))) m := by
  have hT := hx.tab; have hr := hx.rg; have ho := hx.ok
  have cx := ho.cov x (hF.elim .inl fun q => .inr (.inr q))
  have ga := gr_lt (B := G.toBm) cx.1 cx.2
  have ba := ho.bm.b; have bc := ho.bm.c
  have f1 := hx.stk.fit
  let bit : Ex := .shv (.k 1) (.and (.shr (.sub (.x 12) (.x 27)) 4) (.k 7))
  have Q : ∀ (r b : Nat), (R r).toNat = b → r < 32 → b + gr G.pb x / 8 < 2 ^ 64 → ∀ t, bitAt M b G.pb x = !t → (Cn.q (.eq (.and (.ld (.mem 0) (.add (.x r) (.shr (.sub (.x 12) (.x 27)) 7)) 1) bit) (.k 0)) t).holds (Vl.at A z M R) := by
    intro r b hb hr' hl t ht
    have e := gb_read (M := M) (rb := R r) h12 hr.pb hb cx.1 hl
    rw [ht, Bool.not_not] at e
    refine Eq.trans ?_ e
    show (_ == _) = _
    rw [Ex.w_and, Ex.w_ld, Ex.w_add, Ex.w_x]
    show (readZ M ((if r < 32 then R r else _) + _) 1 &&& _ == _) = _
    rw [ite_eq_left hr']; rfl
  have Qb := Q 28 G.b hr.b (by decide) (by omega)
  have Qc := Q 7 G.c hr.c (by decide) (by omega)
  have q1 : ((Ex.k 1).w (Vl.at A z M R)).toNat = 1 := rfl
  have qk : ∀ t, decide (tg k = 1) = t → (Cn.q (.eq (.x 11) (.k 1)) t).holds (Vl.at A z M R) := fun t h => q_eq (show ((Ex.x 11).w (Vl.at A z M R)).toNat = tg k from h11) q1 h
  have s1 : R 31 + 18446744073709551600 = UInt64.ofNat (sp - 16) := of_n (by rw [UInt64.toNat_add, hsp]; show (sp + 18446744073709551600) % 2 ^ 64 = _; have := hx.stk.lt; omega)
  have s2 : R 31 + 18446744073709551608 = UInt64.ofNat (sp - 8) := of_n (by rw [UInt64.toNat_add, hsp]; show (sp + 18446744073709551608) % 2 ^ 64 = _; have := hx.stk.lt; omega)
  have ob : ∀ (r b : Nat) (kd : Bool), (R r).toNat = b → r < 32 → b = G.toBm.base kd → ∀ l, OffE Oth.W (Vl.at A z M R) l → OffE Oth.W (Vl.at A z M R) ((.add (.x r) (.shr (.sub (.x 12) (.x 27)) 7), 1) :: l) := by
    intro r b kd hb hr' e l h
    have hl : b + gr G.pb x / 8 < 2 ^ 64 := by have := ho.bm.bk kd; rw [← e] at this; omega
    refine off_in (a := b + gr G.pb x / 8) ?_ (by omega) (fun y h1 h2 => ?_) h
    · refine (congrArg UInt64.toNat ?_).trans (on hl)
      refine Eq.trans ?_ (gb_addr h12 hr.pb hb cx.1 hl)
      show (if r < 32 then R r else _) + _ = _
      rw [ite_eq_left hr']; rfl
    · rw [show y = b + gr G.pb x / 8 by omega, e]; exact hx.dj.bm kd x (hF.elim .inl fun q => .inr (.inr q))
  have o1 := ob 28 G.b false hr.b (by decide) rfl _ off_nil
  have o2 := ob 28 G.b false hr.b (by decide) rfl _ (ob 7 G.c true hr.c (by decide) rfl _ off_nil)
  have o4 := ob 28 G.b false hr.b (by decide) rfl _ (ob 7 G.c true hr.c (by decide) rfl _ (off_in (e := .add (.x 31) (.k 18446744073709551600)) (n := 8) ((congrArg UInt64.toNat s1).trans (on (by have := hx.stk.lt; omega))) (by have := hx.stk.lt; omega)
    (fun y a b => hx.dj.sb y ⟨a, by omega⟩) (off_in (e := .add (.x 31) (.k 18446744073709551608)) (n := 8) ((congrArg UInt64.toNat s2).trans (on (by have := hx.stk.lt; omega))) (by have := hx.stk.lt; omega) (fun y a b => hx.dj.sb y ⟨by omega, by omega⟩) off_nil)))
  have hm : writeN (writeN M (R 31 + 18446744073709551600) (R 9) 8) (R 31 + 18446744073709551608) (R 30) 8 = pushed M sp (R 9) (R 30) := by rw [s1, s2]; rfl
  have e30 : UInt64.ofNat A + 220 = UInt64.ofNat (A + 4 * 55) := (UInt64.ofNat_add A 220).symm
  have e31 : (R 31 + 18446744073709551600).toNat = sp - 16 := by rw [s1, on (by have := hx.stk.lt; omega)]
  cases sb : bitAt M G.b G.pb x with
  | false => exact (seg0w swM0 swM0T hT hr H (al_mem (Qb true sb) nofun) o1).mono fun m' h' => fin hr (.inr ⟨by simp, rfl, rfl, h'⟩) []
  | true =>
    have qb := Qb false sb
    cases k with
    | true =>
      have qk := qk true rfl
      cases sc : bitAt M G.c G.pb x with
      | false => exact (seg0w swMc0 swMc0T hT hr H (al_mem qb (al_mem qk (al_mem (Qc true sc) nofun))) o2).mono fun m' h' => fin hr (.inr ⟨by simp, rfl, rfl, h'⟩) []
      | true =>
        exact (seg0w swMc1 swMc1T hT hr H (al_mem qb (al_mem qk (al_mem (Qc false sc) nofun))) o4).mono fun m' h' => by
            refine ⟨_, sm_ok hr _ ?_, .inl ⟨⟨rfl, rfl⟩, ?_, ?_, h'.of hm⟩⟩
            · decide
            · exact e30
            · exact e31
    | false =>
      have qk := qk false rfl
      cases sc : bitAt M G.c G.pb x with
      | true => exact (seg0w swMo0 swMo0T hT hr H (al_mem qb (al_mem qk (al_mem (Qc false sc) nofun))) o2).mono fun m' h' => fin hr (.inr ⟨by simp, rfl, rfl, h'⟩) []
      | false =>
        exact (seg0w swMo1 swMo1T hT hr H (al_mem qb (al_mem qk (al_mem (Qc true sc) nofun))) o4).mono fun m' h' => by
            refine ⟨_, sm_ok hr _ ?_, .inl ⟨⟨rfl, rfl⟩, ?_, ?_, h'.of hm⟩⟩
            · decide
            · exact e30
            · exact e31

/-- **What `scan_word` does** to memory `M` and the end `p` of the copies, for the word at `c`. -/
inductive Scan (G : Geo) (M : Nat → UInt8) (p c : Nat) : (Nat → UInt8) → Nat → Prop
  /-- it is no pointer -/
  | stay : (∀ x k, ¬ Isp G M (read64 M (UInt64.ofNat c)) x k) → Scan G M p c M p
  /-- its object has been copied, to `y` -/
  | seen {x y k} : Isp G M (read64 M (UInt64.ofNat c)) x k → read64 M (UInt64.ofNat x) = UInt64.ofNat (y + 15) → y % 16 = 0 → G.ts ≤ y → y < p →
      Scan G M p c (write64 M (UInt64.ofNat c) (UInt64.ofNat (y + tg k))) p
  /-- its object is copied -/
  | copy {x n k M1} : Isp G M (read64 M (UInt64.ofNat c)) x k → ¬ Fw G p (read64 M (UInt64.ofNat x)).toNat → Plc G x p n → osz k (read64 M (UInt64.ofNat x)).toNat = n → Cpd G M M1 x p n k →
      Scan G M p c (write64 M1 (UInt64.ofNat c) (UInt64.ofNat (p + tg k))) (p + n)

/-- The same memory but for the bytes `scan_word` keeps its two words in. -/
def Eo (sp : Nat) (M M' : Nat → UInt8) : Prop := ∀ a, ¬ SB sp a → M' a = M a

omit [Oth] in
/-- What was written under the stack does not count. -/
theorem Cpd.eo {sp : Nat} (ho : G.Ok) (hs : ∀ y, SB sp y → ¬ G.H y ∧ ¬ G.In y ∧ ¬ Low y) {N N' : Nat → UInt8} {x p n : Nat} {k : Bool} (hP : Plc G x p n) (hN : Eo sp M N) (h : Cpd G N N' x p n k) :
    ∃ M1, Cpd G M M1 x p n k ∧ Eo sp M1 N' := by
  have ⟨t1, t2⟩ := hP.top ho
  have n0 := hP.n0; have n16 := hP.n16
  let _ : ∀ y, Decidable (SB sp y) := fun y => by unfold SB; infer_instance
  let M1 : Nat → UInt8 := fun a => if SB sp a then M a else N' a
  have hM1 : ∀ a, ¬ SB sp a → M1 a = N' a := fun a h => ite_eq_right h
  have xs : ∀ a, x ≤ a → a < x + n → ¬ SB sp a := fun a h1 h2 q => (hs a q).1 (by have := hP.xH (a - x) (by omega); rwa [show x + (a - x) = a by omega] at this)
  have ps : ∀ a, p ≤ a → a < p + n → ¬ SB sp a := fun a h1 h2 q => (hs a q).1 (by have := hP.pH (a - p) (by omega); rwa [show p + (a - p) = a by omega] at this)
  have is : ∀ a, G.In a → ¬ SB sp a := fun a h q => (hs a q).2.1 h
  refine ⟨M1, ⟨?_, fun i hi => ?_, fun k' z h1 h2 => ?_, fun a h1 h2 h3 => ?_⟩, fun a ha => (hM1 a ha).symm⟩
  · rw [← h.fwd]; exact rd_agree (by omega) fun b h1 h2 => hM1 b (xs b h1 (by omega))
  · refine ((rd_agree (by omega) fun b h1 h2 => hM1 b (ps b (by omega) (by omega))).trans (h.wd i hi)).trans ?_
    exact rd_agree (by omega) fun b h1 h2 => hN b (xs b (by omega) (by omega))
  · rw [bitAt_agree (B := G.toBm) (M := N') k' h1 h2 fun a ha => hM1 a (is a ha), h.bit k' z h1 h2]
    congr 1
    exact bitAt_agree (B := G.toBm) k' h1 h2 fun a ha => hN a (is a ha)
  · by_cases q : SB sp a
    · exact ite_eq_left q
    · rw [hM1 a q, h.oth a h1 h2 h3, hN a q]

omit [Oth] in
theorem Eo.wr {sp : Nat} {M M' : Nat → UInt8} (h : Eo sp M M') (a v : UInt64) : Eo sp (write64 M a v) (write64 M' a v) := fun y hy => by
  unfold write64; split
  · rfl
  · exact h y hy

omit [Oth] in
theorem Eo.rd {sp : Nat} {M M' : Nat → UInt8} (h : Eo sp M M') {a : Nat} (ha : a + 8 ≤ 2 ^ 64) (hs : ∀ i, i < 8 → ¬ SB sp (a + i)) : read64 M' (UInt64.ofNat a) = read64 M (UInt64.ofNat a) :=
  rd_agree ha fun b h1 h2 => h b (by have := hs (b - a) (by omega); rwa [show a + (b - a) = b by omega] at this)

/-- After the call: the two words are read back, the word at `c` is written. -/
theorem sw_back (hT : RtAt code base A scanW scanT) (hr : Rg G R) (H : Pt A z 55 M R m) {sp : Nat} {a b : UInt64} (h1 : 16 ≤ sp) (h2 : sp < 2 ^ 64) (h31 : (R 31).toNat = sp - 16)
    (ha : read64 M (UInt64.ofNat (sp - 16)) = a) (hb : read64 M (UInt64.ofNat (sp - 8)) = b)
    (ds : ∀ y, SB sp y → ¬ Oth.W y) (da : ∀ i : Nat, i < 8 → ¬ Oth.D (a + i.toUInt64).toNat) (dr : ∀ i : Nat, i < 8 → ¬ Oth.R (a + i.toUInt64).toNat) :
    Rch code base (fun m' => ∃ R', Sm R R' [21] ∧ R' 9 = a ∧ R' 30 = b ∧ (R' 31).toNat = sp ∧ Mc z b (write64 M a (R 10)) R' m') m := by
  have e1 : readZ M (R 31) 8 = a := by rw [readZ_8, of_n h31]; exact ha
  have e2 : readZ M (R 31 + 8) 8 = b := by rw [readZ_8, of_n (addN (b := 8) h31 rfl (by omega)), show sp - 16 + 8 = sp - 8 by omega]; exact hb
  have e3 : (R 31 + 16).toNat = sp := (addN (b := 16) h31 rfl (by omega)).trans (by omega)
  have o : OffE Oth.D (Vl.at A z M R) [(.x 31, 8), (.add (.x 31) (.k 8), 8), (.ld (.mem 0) (.x 31) 8, 8)] :=
    off_in h31 (by omega) (fun y a b => Oth.nd (ds y ⟨a, by omega⟩)) (off_in (addN (b := 8) h31 rfl (by omega)) (by omega) (fun y a b => Oth.nd (ds y ⟨by omega, by omega⟩)) (off_w e1 da off_nil))
  refine (seg0 swR swRT hT hr H nofun o (off_w e1 dr off_nil)).trans fun m1 h' => (ret_ok hT.toRtAx (by rfl) h').mono fun m2 h2 => ⟨_, sm_ok hr _ ?_, ?_, ?_, ?_, ⟨h2.pc.trans e2, h2.reg, h2.mem.trans ?_, h2.fx⟩⟩
  · decide
  · exact e1
  · exact e2
  · exact e3
  · show writeN M (readZ M (R 31) 8) (R 10) 8 = _
    rw [e1]; rfl
end

section
variable {code : List UInt32} {base A : Nat} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A} {G : Geo}

/-- **`scan_word`.** -/
theorem sw_ok [Oth] {sp : Nat} (hx : Cpx code base A G sp M R) (hsp : (R 31).toNat = sp) (H : Pt A z 0 M R m) {p c : Nat} (hp : (R 21).toNat = p) (hc : (R 9).toNat = c) (hcl : c + 8 ≤ 2 ^ 64)
    (hco : ∀ i, i < 8 → ¬ SB sp (c + i)) (hcd : ∀ i, i < 8 → ¬ Oth.D (c + i)) (hcr : ∀ x k, Isp G M (read64 M (UInt64.ofNat c)) x k → ∀ i, i < 8 → ¬ Oth.R (c + i))
    (hs : ∀ x k, Isp G M (read64 M (UInt64.ofNat c)) x k → Fw G p (read64 M (UInt64.ofNat x)).toNat → ∃ y, read64 M (UInt64.ofNat x) = UInt64.ofNat (y + 15) ∧ y % 16 = 0 ∧ G.ts ≤ y ∧ y < p ∧ p ≤ G.te)
    (hn : ∀ x k, Isp G M (read64 M (UInt64.ofNat c)) x k → ¬ Fw G p (read64 M (UInt64.ofNat x)).toNat → Plc G x p (osz k (read64 M (UInt64.ofNat x)).toNat)) :
    Rch code base (fun m' => ∃ M' p' R', Scan G M p c M' p' ∧ Eo sp M' m'.mem ∧ Sm R R' [9, 30, 31] ∧ (R' 21).toNat = p' ∧ Mc z (R 30) m'.mem R' m') m := by
  have ho := hx.ok; have hT := hx.tab; have hr := hx.rg
  have fit := hx.stk.fit; have slt := hx.stk.lt
  generalize hw : read64 M (UInt64.ofNat c) = w at hs hn hcr
  have ld : readZ M (R 9) 8 = w := by rw [readZ_8, of_n hc, hw]
  have o : OffE Oth.D (Vl.at A z M R) [(.x 9, 8)] := off_in hc hcl (fun y a b => by have := hcd (y - c) (by omega); rwa [show c + (y - c) = y by omega] at this) off_nil
  have l15 : ((Ex.sub (.ld (.mem 0) (.x 9) 8) (.shl (.shr (.ld (.mem 0) (.x 9) 8) 4) 4)).w (Vl.at A z M R)).toNat = w.toNat % 16 := by
    show (readZ M (R 9) 8 - (readZ M (R 9) 8 >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = _
    rw [ld, lo4]
  have l60 : ((readZ M (R 9) 8 >>> (4 : UInt64)) <<< (4 : UInt64)).toNat = w.toNat / 16 * 16 := by rw [ld, hi4]
  have ptm : ∀ {pc : Nat} {R' : Nat → UInt64} {m' : A64proof.A}, scanT[pc]? = some (.ret 30) → Sm R R' [9, 21, 30, 31] → Pt A z pc M R' m' → (∀ x k, ¬ Isp G M w x k) →
      Rch code base (fun m' => ∃ M' p' R', Scan G M p c M' p' ∧ Eo sp M' m'.mem ∧ Sm R R' [9, 30, 31] ∧ (R' 21).toNat = p' ∧ Mc z (R 30) m'.mem R' m') m' := fun {pc R' m'} hi k h hno =>
    (ret_ok hT.toRtAx hi h).mono fun m2 h2 => ⟨M, p, R', .stay (by rw [hw]; exact hno), fun a _ => by rw [h2.mem], ⟨k.kp, fun q hq => k.sm q (by revert hq; simp; omega)⟩, by rw [k.sm 21 (by decide)]; exact hp,
      by rw [← k.sm 30 (by decide)]; exact h2.pc, h2.reg, rfl, h2.fx⟩
  have ptm' : ∀ {R' : Nat → UInt64} {m' : A64proof.A}, Pt A z 8 M R' m' → Sm R R' [9, 21, 30, 31] → (∀ x k, ¬ Isp G M w x k) →
      Rch code base (fun m' => ∃ M' p' R', Scan G M p c M' p' ∧ Eo sp M' m'.mem ∧ Sm R R' [9, 30, 31] ∧ (R' 21).toNat = p' ∧ Mc z (R 30) m'.mem R' m') m' := fun h k hno => ptm (by rfl) k h hno
  have q1 : ((Ex.k 1).w (Vl.at A z M R)).toNat = 1 := rfl
  have q9 : ((Ex.k 9).w (Vl.at A z M R)).toNat = 9 := rfl
  have main : ∀ (k : Bool) (R1 : Nat → UInt64) (m1 : A64proof.A), Pt A z 9 M R1 m1 → w.toNat % 16 = tg k → Sm R R1 [9, 21, 30, 31] → R1 10 = w → (R1 11).toNat = w.toNat % 16 → (R1 12).toNat = w.toNat / 16 * 16 →
      Rch code base (fun m' => ∃ M' p' R', Scan G M p c M' p' ∧ Eo sp M' m'.mem ∧ Sm R R' [9, 30, 31] ∧ (R' 21).toNat = p' ∧ Mc z (R 30) m'.mem R' m') m1 := by
    intro k R1 m1 H1 ht k1 a10 a11 a12
    have ew : w.toNat = w.toNat / 16 * 16 + tg k := by omega
    have x16 : w.toNat / 16 * 16 % 16 = 0 := by omega
    generalize w.toNat / 16 * 16 = x at a12 ew x16
    have ux : ∀ x' k', Isp G M w x' k' → x' = x ∧ k' = k := fun x' k' h => by
      have a := h.eq; have := h.al
      cases k <;> cases k' <;> simp [tg] at a ew ⊢ <;> omega
    refine (sw_range (hx.kp k1.kp) H1 a12).trans fun m2 ⟨R2, k2, h⟩ => ?_
    have k12 : Sm R R2 [9, 21, 30, 31] := ⟨k1.kp.trans k2.kp, fun q hq => (k2.sm q (by revert hq; simp; omega)).trans (k1.sm q hq)⟩
    rcases h with ⟨hF, H2⟩ | ⟨hF, H2⟩
    case inr => exact ptm (by rfl) k12 H2 fun x' k' q => hF (by have := (ux x' k' q).1; subst this; exact q.src)
    refine (sw_bits (k := k) (hx.kp k12.kp) (by rw [k12.sm 31 (by decide)]; exact hsp) H2 (by rw [k2.sm 12 (by decide)]; exact a12) (by rw [k2.sm 11 (by decide), a11, ht]) hF).trans fun m3 ⟨R3, k3, h⟩ => ?_
    rcases h with ⟨hS, b30, b31, H3⟩ | ⟨hS, b30, b31, H3⟩
    case inr =>
      refine ptm (by rfl) ⟨k12.kp.trans k3.kp, fun q hq => ?_⟩ H3 fun x' k' q => hS (by have := ux x' k' q; obtain ⟨rfl, rfl⟩ := this; exact ⟨q.start, q.kind⟩)
      have hm : q = 9 ∨ q = 21 ∨ q = 30 ∨ q = 31 := by simpa using hq
      rcases hm with rfl | rfl | rfl | rfl
      · rw [k3.sm 9 (by decide), k12.sm 9 (by decide)]
      · rw [k3.sm 21 (by decide), k12.sm 21 (by decide)]
      · rw [b30, k12.sm 30 (by decide)]
      · rw [b31, k12.sm 31 (by decide)]
    have hI : Isp G M w x k := ⟨ew, x16, hF, hS.1, hS.2⟩
    have k13 := k12.kp.trans k3.kp
    have r3 := hr.kp k13
    have c21 : (R3 21).toNat = p := by rw [k3.sm 21 (by decide), k12.sm 21 (by decide)]; exact hp
    have c10 : (R3 10).toNat = x + tg k := by rw [k3.sm 10 (by decide), k2.sm 10 (by decide), a10]; exact ew
    rw [k12.sm 9 (by decide), k12.sm 30 (by decide)] at H3
    have eN : Eo sp M (pushed M sp (R 9) (R 30)) := fun a ha => pushed_off fit slt ha
    have rN1 : read64 (pushed M sp (R 9) (R 30)) (UInt64.ofNat (sp - 16)) = R 9 := by
      unfold pushed; rw [rd_wr (by omega) (by omega) (by omega)]; exact read64_write64 _ _ _
    have rN2 : read64 (pushed M sp (R 9) (R 30)) (UInt64.ofNat (sp - 8)) = R 30 := read64_write64 _ _ _
    generalize pushed M sp (R 9) (R 30) = N at H3 eN rN1 rN2
    have al := ho.al
    have xH : ∀ i, i < 8 → G.H (x + i) := fun i hi => hF.elim (fun q => .inl ⟨by omega, by omega⟩) fun q => .inr (.inr ⟨by omega, by omega⟩)
    have xl : x + 8 ≤ 2 ^ 64 := by have := (ho.cov _ (xH 7 (by decide))).2; have := ho.bm.pe; omega
    have rx : read64 N (UInt64.ofNat x) = read64 M (UInt64.ofNat x) := eN.rd xl fun i hi q => (hx.stk.heap _ q).1 (xH i hi)
    refine (cp_first hT r3 H3 x16 c10 xl fun y a b => Oth.nd <| hx.dj.heap y (by have := xH (y - x) (by omega); rwa [show x + (y - x) = y by omega] at this)).trans fun m4 ⟨R4, k4, d11, d12, d13, H4⟩ => ?_
    rw [c21, rx] at H4
    rw [rx] at d13
    have k14 := k13.trans k4.kp
    have r4 := hr.kp k14
    -- the way back, and the word written
    have wr : ∀ {N1 M1 : Nat → UInt8} {R5 : Nat → UInt64} {v p' : Nat} {m5 : A64proof.A}, Kp R R5 → R5 30 = UInt64.ofNat (A + 4 * 55) → (R5 31).toNat = sp - 16 → (R5 21).toNat = p' → (R5 10).toNat = v →
        (∀ a, SB sp a → N1 a = N a) → Eo sp M1 N1 → Scan G M p c (write64 M1 (UInt64.ofNat c) (UInt64.ofNat v)) p' → Pt A z 192 N1 R5 m5 →
        Rch code base (fun m' => ∃ M' p' R', Scan G M p c M' p' ∧ Eo sp M' m'.mem ∧ Sm R R' [9, 30, 31] ∧ (R' 21).toNat = p' ∧ Mc z (R 30) m'.mem R' m') m5 := by
      intro N1 M1 R5 v p' m5 k5 e30 e31 e21 e10 g1 g2 hSc H5
      refine (ret_ok hT.toRtAx (by rfl) H5).trans fun m6 H6 => ?_
      refine (sw_back hT (hr.kp k5) (H6.pt e30) (sp := sp) (a := R 9) (b := R 30) fit slt e31 ?_ ?_ hx.dj.sb (fun i hi => by rw [of_n hc, an (by omega)]; exact hcd i hi) (fun i hi => by rw [of_n hc, an (by omega)]; exact hcr x k hI i hi)).mono fun m7 ⟨R7, k7, f9, f30, f31, H7⟩ => ?_
      · rw [← rN1]; exact rd_agree (by omega) fun b h1 h2 => g1 b ⟨by omega, by omega⟩
      · rw [← rN2]; exact rd_agree (by omega) fun b h1 h2 => g1 b ⟨by omega, by omega⟩
      · refine ⟨_, p', R7, hSc, ?_, ⟨k5.trans k7.kp, fun q hq => ?_⟩, by rw [k7.sm 21 (by decide)]; exact e21, H7.pc, H7.reg, rfl, H7.fx⟩
        · rw [H7.mem, of_n hc, of_n e10]; exact g2.wr _ _
        · have hm : q = 9 ∨ q = 30 ∨ q = 31 := by simpa using hq
          rcases hm with rfl | rfl | rfl
          · exact f9
          · exact f30
          · exact UInt64.toNat_inj.mp (f31.trans hsp.symm)
    have d30 : R4 30 = UInt64.ofNat (A + 4 * 55) := by rw [k4.sm 30 (by decide)]; exact b30
    have d31 : (R4 31).toNat = sp - 16 := by rw [k4.sm 31 (by decide)]; exact b31
    have d21 : (R4 21).toNat = p := by rw [k4.sm 21 (by decide)]; exact c21
    by_cases hf : Fw G p (read64 M (UInt64.ofNat x)).toNat
    · rw [ite_eq_left hf] at H4
      obtain ⟨y, y1, y2, y3, y4, y5⟩ := hs x k hI hf
      have hft := ho.ft
      have ycov := (ho.cov y (.inr (.inl ⟨y3, by omega⟩))).2
      have hpe := ho.bm.pe; have pal := ho.al
      have tk := tg_lt k
      have yt : y + 15 < 2 ^ 64 := by
        have := (ho.cov (y + 15) (.inr (.inl ⟨by omega, by omega⟩))).2; omega
      refine (cp_found hT r4 H4 (y := y) (t := tg k) (by rw [d13, y1, on yt]) y2 d12 tk (by omega)).trans fun m5 ⟨R5, k5, e10, H5⟩ => ?_
      exact wr (k14.trans k5.kp) (by rw [k5.sm 30 (by decide)]; exact d30) (by rw [k5.sm 31 (by decide)]; exact d31) (by rw [k5.sm 21 (by decide)]; exact d21) e10 (fun _ _ => rfl) eN
        (.seen (by rw [hw]; exact hI) y1 y2 y3 y4) H5
    · rw [ite_eq_right hf] at H4
      have hP := hn x k hI hf
      refine (cp_ok (k := k) hT ho r4 H4 hP d11 d12 d21 (by rw [d13]) hx.dj.heap hx.dj.bm).trans fun m5 ⟨R5, k5, e10, e21, H5⟩ => ?_
      have C := cpM_ok (M := N) ho hP k
      obtain ⟨M1, C1, g2⟩ := C.eo ho hx.stk.heap hP eN
      have ⟨tx, tp⟩ := hP.top ho
      refine wr (k14.trans k5.kp) (by rw [k5.sm 30 (by decide)]; exact d30) (by rw [k5.sm 31 (by decide)]; exact d31) e21 e10 (fun a ha => ?_) g2 (.copy (by rw [hw]; exact hI) hf hP rfl C1) H5
      have s := hx.stk.heap a ha
      have n0 := hP.n0; have n16 := hP.n16
      exact C.oth a (fun q => s.1 (by have := hP.xH (a - x) (by omega); rwa [show x + (a - x) = a by omega] at this)) (fun q => s.1 (by have := hP.pH (a - p) (by omega); rwa [show p + (a - p) = a by omega] at this)) s.2.1
  by_cases c1 : w.toNat % 16 = 1
  · exact (seg0 swT1 swT1T hT hr H (al_mem (q_eq l15 q1 (decide_eq_true c1)) nofun) o).trans fun m' h => by
        refine main true _ m' h c1 (sm_ok hr _ ?_) ?_ ?_ ?_
        · decide
        · exact ld
        · exact l15
        · exact l60
  · have t1 := q_eq l15 q1 (decide_eq_false c1)
    by_cases c9 : w.toNat % 16 = 9
    · exact (seg0 swT9 swT9T hT hr H (al_mem t1 (al_mem (q_eq l15 q9 (decide_eq_true c9)) nofun)) o).trans fun m' h => by
        refine main false _ m' h c9 (sm_ok hr _ ?_) ?_ ?_ ?_
        · decide
        · exact ld
        · exact l15
        · exact l60
    · refine (seg0 swT0 swT0T hT hr H (al_mem t1 (al_mem (q_eq l15 q9 (decide_eq_false c9)) nofun)) o).trans fun m' h => ptm' h ?_ fun x k q => ?_
      · exact sm_ok hr _ (by decide)
      · have a := q.eq; have := q.al
        cases k <;> simp [tg] at a <;> omega
end
end A64proof.Gcr
