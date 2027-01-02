import A64proof.Proofs.AmongCollA
import A64proof.Proofs.AmongEx

/-!
# A whole run that comes back from a collection, 2: the collection and the way back

From where it has waited for all (`b 402`) the thread would make far too many steps for the kernel to compute them: the stack alone is 65536 words.  That there are such steps the theorems about the collector say.

* `Ov`: a step that is the same whatever the second thread's word says.  `Stps`: some steps of the machine, one after another, each of them so, and none a STLXR that fails.
* `coll_`: the collection; `rel_`: the thread's space gets its frontier, and the flag is cleared; `out_`: the count goes down, the registers come back, and it returns.
* `tail_`: **it comes back to the program**, at the word where the call returns to.
-/
namespace A64proof
open Mvmproof Gcr
namespace DemoCo
open DemoAm
open DemoSt (env s1 readyS1)
attribute [local instance] Gcr.anyLoc
attribute [local irreducible] b

section
variable {κ : Nat → Ans} {code : List UInt32} {base : Nat} {D R : Nat → Prop}
/-- The log that a step leaves which goes from `x` to `y`, if memory was `M` and the log `lg`. -/
def lgn (x y : Sx) (M : Nat → UInt8) (lg : List KEv) : List KEv := if y.1.2.length = x.1.2.length then lg else ⟨clkCall false, M⟩ :: lg
/-- **The same step is made whatever the second thread's word says.** -/
def Ov (κ : Nat → Ans) (code : List UInt32) (base : Nat) (x y : Sx) : Prop := ∀ (G : Nat → UInt8) (lg : List KEv), lg.length = x.1.2.length →
  OwnX κ code base ((x.1.1.lay Q G, lg), x.2) ((y.1.1.lay Q G, lgn x y (x.1.1.lay Q G).mem lg), y.2) ∧ (lgn x y (x.1.1.lay Q G).mem lg).length = y.1.2.length
theorem mt_ins {m : A} {i : I} (h : insAt code base m = some i) : mtouch code base m = i.touch m := by
  unfold insAt at h; unfold mtouch; rw [h]
/-- A step that does not look at it, and is none of the kernel's but for the time. -/
theorem ov_of {x y : Sx} (o : OwnX κ code base x y) (h : Off Q (mtouch code base x.1.1)) (cl : (mstep code base x.1.1).isSome = true ∨ fetch code base x.1.1.pc.toNat = some clkW9) : Ov κ code base x y := by
  intro G lg hl
  have same : ∀ {m m' : A} {l : List KEv} {v v' : UInt64} (M : Nat → UInt8), lgn ((m, l), v) ((m', l), v') M lg = lg := fun _ => ite_eq_left rfl
  cases o with
  | @load m l v t n e =>
    have h : Off Q (I.touch (.ldaxr t n) m) := by rw [← mt_ins e]; exact h
    rw [same]
    refine ⟨?_, hl⟩
    have q := OwnX.load (κ := κ) (l := lg) (v := v) (show insAt code base (m.lay Q G) = _ from e)
    have r : read64 (m.lay Q G).mem ((m.lay Q G).rs n) = read64 m.mem (m.rs n) := read64_lay (fun i hi => h _ List.mem_cons_self i hi)
    rw [exec_lay _ _ h, r] at q; exact q
  | @store m l v s t n e hv =>
    have h : Off Q (I.touch (.stlxr s t n) m) := by rw [← mt_ins e]; exact h
    rw [same]
    refine ⟨?_, hl⟩
    have r : read64 (m.lay Q G).mem ((m.lay Q G).rs n) = read64 m.mem (m.rs n) := read64_lay (fun i hi => h _ List.mem_cons_self i hi)
    have q := OwnX.store (κ := κ) (l := lg) (show insAt code base (m.lay Q G) = _ from e) (r.trans hv)
    rw [exec_lay _ _ h] at q; exact q
  | @fail m l v s t n e =>
    rw [same]
    refine ⟨?_, hl⟩
    have q := OwnX.fail (κ := κ) (l := lg) (v := v) (show insAt code base (m.lay Q G) = _ from (e : _))
    have r : (m.lay Q G).stfail s = (m.stfail s).lay Q G := wz_lay { m with pc := m.pc + 4 } _ _
    rw [r] at q; exact q
  | @clrex m l v e =>
    rcases cl with n | n
    · rw [show mstep code base m = none from mstep_none e dec_clrex (.inl (by decide))] at n; cases n
    · have n : fetch code base m.pc.toNat = some clkW9 := n
      rw [e] at n; exact absurd (Option.some.inj n) (by decide)
  | @other x y v e nx =>
    obtain ⟨m, l⟩ := x
    cases hm : mstep code base m with
    | some m' =>
      rw [stepK_m hm] at e; cases e
      rw [same]
      exact ⟨.other (stepK_m (mstep_lay hm h)) nx, hl⟩
    | none =>
      have n : fetch code base m.pc.toNat = some clkW9 := cl.resolve_left (by rw [show mstep code base m = none from hm]; decide)
      rw [stepK_clk9 n] at e; cases e
      have hl : lg.length = l.length := hl
      have e : lgn ((m, l), v) ((m.clkret9 (κ l.length), ⟨clkCall false, m.mem⟩ :: l), v) (m.lay Q G).mem lg = ⟨clkCall false, (m.lay Q G).mem⟩ :: lg := ite_eq_right (by simp)
      have q := stepK_clk9 (κ := κ) (m := m.lay Q G) (l := lg) n
      rw [hl] at q
      dsimp only
      rw [e]
      exact ⟨.other q nx, by simp [hl]⟩

/-- Some steps, one after another, none of which looks at the second thread's word. -/
inductive Stps (κ : Nat → Ans) (code : List UInt32) (base : Nat) : Sx → Sx → Prop
  | refl (x : Sx) : Stps κ code base x x
  | step {x y z : Sx} (o : OwnX κ code base x y) (v : Ov κ code base x y) (r : Stps κ code base y z) : Stps κ code base x z
theorem Stps.trans {x y z : Sx} (h : Stps κ code base x y) (h' : Stps κ code base y z) : Stps κ code base x z := by
  induction h with
  | refl => exact h'
  | step o v _ ih => exact .step o v (ih h')
theorem Stps.one {x y z : Sx} (o : OwnX κ code base x y) (h : Off Q (mtouch code base x.1.1)) (n : (mstep code base x.1.1).isSome = true) (r : Stps κ code base y z) : Stps κ code base x z := .step o (ov_of o h (.inl n)) r
theorem off_sub {D D' : Nat → Prop} {l : List (UInt64 × Nat)} (h : Off D l) (s : ∀ y, D' y → D y) : Off D' l := fun p hp i hi q => h p hp i hi (s _ q)
/-- A piece that leaves alone what others read has no exclusive. -/
theorem QtK.stps (hR : ∃ y, R y) (hQ : ∀ y, Q y → D y) {k : Nat} {x y : A × List KEv} (h : QtK D R κ code base k x y) (v : UInt64) : Stps κ code base (x, v) (y, v) := by
  induction h with
  | refl => exact .refl _
  | step u e _ n _ ih => exact .one (.other (stepK_m e) (n.resolve_left fun q => hR.elim q)) (off_sub u hQ) (by dsimp only; rw [e]; rfl) ih
  | @clk k m l y f _ ih =>
    have o : OwnX κ code base ((m, l), v) ((m.clkret9 (κ l.length), ⟨clkCall false, m.mem⟩ :: l), v) := .other (stepK_clk9 f) fun i q => by
      unfold insAt at q; dsimp only at q; rw [f] at q; exact absurd (show decode clkW9.toNat = some i from q) (by rw [show decode clkW9.toNat = none by decide +kernel]; nofun)
    exact .step o (ov_of o (by unfold mtouch; dsimp only; rw [f, Option.bind_some, show decode clkW9.toNat = none by decide +kernel]; exact fun _ h => by cases h) (.inr f)) ih
theorem RchK.stps {m : A} {l : List KEv} {P : A → List KEv → Prop} (hR : ∃ y, R y) (hQ : ∀ y, Q y → D y) (h : @RchK ⟨D, R, False⟩ κ code base m l P) (v : UInt64) : ∃ m' l', Stps κ code base ((m, l), v) ((m', l'), v) ∧ P m' l' := by
  obtain ⟨k, m', l', h1, h2⟩ := @RchK.qt _ _ _ ⟨D, R, False⟩ _ _ _ id h; exact ⟨m', l', QtK.stps hR hQ h1 v, h2⟩
end

/-- The word is one that the others may write, on the way and in the collection. -/
theorem q_D {y : Nat} (h : Q y) : DemoAm.D y := .inr ⟨1, by decide, by decide, by
  show 0x24F00000 ≤ y ∧ y < 0x25000000
  unfold Q at h; omega⟩
theorem q_wS {y : Nat} (h : Q y) : L.wS 0 y := .inl ⟨1, .asleep, .sk 1, by decide, by decide, by decide, (by decide : 1 < 16), rfl, by
  show 0x24F00000 ≤ y ∧ y < 0x25000010
  unfold Q at h; omega⟩

theorem sx_eta (x : Sx) : ((x.1.1, x.1.2), x.2) = x := rfl
theorem am_at {C : Rcx} {D : Nat → Prop} (h : C.G.At C.M0) : (C.am D).G.At (C.am D).M0 := h
/-- **The collection**, others being at work, to where the flag is given back. -/
theorem coll_ : ∃ m' l', Stps κ0 code 0x400000 (b 402) ((m', l'), (b 402).2) ∧ ∃ L S p M1, Ended C L S p M1 ∧ C.AtRel ac p M1 m' := by
  have ha : acW s1.mem 0 = ac := DemoSt.ac_eq
  obtain ⟨c1, c2, c3, c4⟩ := coll.all (C.am D) rfl rfl rfl
  obtain ⟨c5, c6, c7⟩ := coll.stp (C.am D) rfl rfl rfl
  have Q := stops_of call readyS1 (code := code) (t := 0)
  have F := fs_of call readyS1 (code := code) (t := 0)
  rw [ha] at Q F
  have a1 := Q.am (D := D)
  have a2 := (als_of call readyS1 (code := code) (t := 0) fits).am (F := False) aw
  have a3 := (fin_of call readyS1 (code := code) (t := 0)).am oe
  have a4 := F.toFs0.am (D := D)
  have a5 : Pt ((C.am D).A + 4 * 1583) (C.am D).z 2 (write64 ((C.am D).sK ac N 16) ((C.am D).sa ac 5) 0) (b 402).1.1.rs (b 402).1.1 := at402
  have a6 : C.G.At C.M0 := at_of call readyS1 (code := code) (t := 0)
  have a6 := am_at (D := D) a6
  have oe' : @Rcx.Oe ⟨D, U, False⟩ C := @Rcx.Oe.mk ⟨D, U, False⟩ C (@Rcx.Oe.w ⟨D, U, True⟩ C oe) (@Rcx.Oe.x ⟨D, U, True⟩ C oe)
  have um' : @Rcx.Um ⟨D, U, False⟩ C ac := @Rcx.Um.mk ⟨D, U, False⟩ C ac (@Rcx.Um.s ⟨D, U, True⟩ C ac um) (@Rcx.Um.e ⟨D, U, True⟩ C ac um) (@Rcx.Um.f ⟨D, U, True⟩ C ac um)
  have h := @coll_mid (C.am D) _ _ _ _ _ _ _ _ ⟨D, U, False⟩ κ0 (b 402).1.2 a1 a2 a6 a3 a4 c1 c2 c3 c5 c6 c7
    (Rcx.Oe.am oe') os oF (Rcx.Um.am um') end_.1.2 end_.2.1 end_.2.2.1 a5
  obtain ⟨m', l', s, -, L, S, p, M1, e, r⟩ := RchK.stps ⟨(L.ad (.sh 0)).toNat, .inl ⟨Nat.le_refl _, by omega⟩⟩ (fun _ => q_D) h (b 402).2
  rw [show (C.am D).code = code from rfl, show (C.am D).base = 0x400000 from rfl, sx_eta] at s
  have e := e.unam
  have r := r.unam
  exact ⟨m', l', s, L, S, p, M1, e, r⟩
/-- **The thread's space gets its frontier and limit, and the flag is cleared.** -/
theorem rel_ {L0 : List Ob} {S : Nat → Prop} {p : Nat} {M1 : Nat → UInt8} {m : A} (he : Ended C L0 S p M1) (H : C.AtRel ac p M1 m) (l : List KEv) (v : UInt64) :
    ∃ m' R, Stps κ0 code 0x400000 ((m, l), v) ((m', l), v) ∧ R 31 = UInt64.ofNat C.sp ∧ Pt (C.A + 4 * 3427) C.z 0 m'.mem R m' ∧ read64 m'.mem (C.ea 26) = read64 m.mem (C.ea 26) := by
  have ha : acW s1.mem 0 = ac := DemoSt.ac_eq
  have HC := als_of call readyS1 fits
  have hC := HC.toAlb
  have hf := fin_of call readyS1 (code := code) (t := 0)
  have hF := fs_of call readyS1 (code := code) (t := 0)
  rw [ha] at hF
  obtain ⟨-, -, hv⟩ := coll.stp C rfl rfl rfl
  obtain ⟨M3, V3, R4, e3, v3, -, E, k4, e4, H4⟩ := H
  obtain ⟨-, w3⟩ := w3_of he hC hf hF.toFs0 e3
  have ev : ∀ i, 44 ≤ i → evV C (read64 M3 (C.fa ac 10) ≠ 0) (fun i => read64 M3 (C.fa ac i)) i = read64 M3 (C.fa ac i) := fun i hi => by
    unfold evV; split
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rfl
  have h := @rel_ok C ac p _ _ _ _ m ⟨Q, (· = 0), False⟩ hF hv k4 e4 ((ev 44 (by decide)).trans E.tb) ((ev 51 (by decide)).trans ((w3 51 (by decide) (by decide)).trans ((he.kw hC hF.wt.1).trans hF.wt.2))) H4
    (fun i hi j hj q => by
      obtain ⟨a, d⟩ := (by decide +kernel : ∀ i, i < 52 → (C.fa ac i).toNat + 8 ≤ 2 ^ 64 ∧ ((C.fa ac i).toNat + 8 ≤ 0x24FFFF00 ∨ 0x24FFFF08 ≤ (C.fa ac i).toNat)) i hi
      have q : Q (C.fa ac i + j.toUInt64).toNat := q
      rw [byt a hj] at q; unfold Q at q; omega) fun i hi j hj q => by
      obtain ⟨a, c⟩ := (by decide +kernel : ∀ i, i < 10 → 0 < (C.fa ac i).toNat ∧ (C.fa ac i).toNat + 8 ≤ 2 ^ 64) i hi
      have q : (C.fa ac i + j.toUInt64).toNat = 0 := q
      rw [byt c hj] at q; omega
  obtain ⟨m', l', s, ⟨R', V', k5, e5, -, -, H5⟩, rfl⟩ := RchK.stps (D := Q) (R := (· = 0)) ⟨0, rfl⟩ (fun _ => id) (@Rch.kt κ0 _ _ ⟨Q, (· = 0), False⟩ _ l _ h) v
  refine ⟨m', R', s, k5.sp, H5, rd_bytes (hf.loc.tp 26 (by decide)) fun y hy => ?_⟩
  have n : ∀ i, i < 44 → ¬ Bw (C.fa ac i) y := fun i hi => (hF.ae i (by omega) 26 (by decide) (.inl hi)).symm.not hy
  exact (e5.fr y n).trans (e4.fr y n).symm

/-- **The count goes down, the registers come back from the frame, and it returns.** -/
theorem out_ {m : A} {R : Nat → UInt64} (h31 : R 31 = UInt64.ofNat C.sp) (H : Pt (C.A + 4 * 3427) C.z 0 m.mem R m) (l : List KEv) (v : UInt64) :
    ∃ m' v', Stps κ0 code 0x400000 ((m, l), v) ((m', l), v') ∧ m'.pc = read64 m.mem (C.ea 26) := by
  letI : _root_.A64proof.Gcr.Oth := ⟨L.wS 0, E', False⟩
  have h : C.O3 := have o := okX'.o3; ⟨@Rcx.O3.loc ⟨L.wS 0, E', True⟩ C o, @Rcx.O3.f ⟨L.wS 0, E', True⟩ C o, @Rcx.O3.od ⟨L.wS 0, E', True⟩ C o, @Rcx.O3.sh ⟨L.wS 0, E', True⟩ C o⟩
  have hR : ∃ y, E' y := okX'.ex
  obtain ⟨m1, l1, s1, ⟨R1, H1, h10, h31', k⟩, rfl⟩ := RchK.stps (D := L.wS 0) (R := E') hR (fun _ => q_wS) (way_o1 (κ := κ0) (l := l) h H h31 ⟨rfl, rfl, rfl⟩ v) v
  have i1 : insAt code 0x400000 m1 = some (.ldaxr 11 10) := h.f.lies.ins (show finFT[3]? = some (.ldaxr 11 10) from rfl) nofun H1.pc
  generalize hu : read64 m1.mem (m1.rs 10) = u
  have t1 : Off Q (mtouch code 0x400000 m1) := by
    rw [mt_ins i1, show I.touch (.ldaxr 11 10) m1 = [(0x10000EE0, 8)] from congrArg (fun a => [(a, 8)]) ((H1.reg 10 (by decide)).trans h10)]; exact offb_ok (by decide +kernel)
  have s2 : OwnX κ0 code 0x400000 ((m1, l1), v) ((m1.wn 11 u, l1), u) := by rw [← hu]; exact .load i1
  have u0 : read64 m.mem 0x10000EE0 = u := by rw [← hu, H1.mem, H1.reg 10 (by decide), h10]
  obtain ⟨n, m2, q, H2⟩ := segN (D := L.wS 0) (K := E') oB oBT h.f.lies stopsF (by decide) (H1.wn (q := 11) (by decide) u) nofun off_nil off_nil
  obtain ⟨m2, l2, s3, H2, rfl⟩ := RchK.stps (D := L.wS 0) (R := E') hR (fun _ => q_wS) (Rch.kt (κ := κ0) (l := l1) (Rch.of_quiet q (fun _ => id) (fun _ => id) H2)) u
  have i2 : insAt code 0x400000 m2 = some (.stlxr 12 11 10) := h.f.lies.ins (show finFT[5]? = some (.stlxr 12 11 10) from rfl) nofun H2.pc
  have r10 : m2.rs 10 = 0x10000EE0 := (H2.reg 10 (by decide)).trans h10
  have t4 : Off Q (mtouch code 0x400000 m2) := by
    rw [mt_ins i2, show I.touch (.stlxr 12 11 10) m2 = [(0x10000EE0, 8)] from congrArg (fun a => [(a, 8)]) r10]; exact offb_ok (by decide +kernel)
  have s4 : OwnX κ0 code 0x400000 ((m2, l2), u) ((({ m2 with mem := write64 m2.mem (m2.rs 10) (m2.rz 11) } : A).wn 12 0, l2), u) :=
    .store i2 (by rw [r10, H2.mem]; exact u0)
  generalize hN : write64 m2.mem (m2.rs 10) (m2.rz 11) = N at s4
  have H3 : Pt (C.A + 4 * 3427) C.z 5 N _ { m2 with mem := N } := ⟨H2.pc, H2.reg, rfl, H2.fx⟩
  have z := Rch.cbnz h.f.lies (show finFT[6]? = some (.cbnzw 12 (-3)) from rfl) (by decide) (b := 3) rfl (H3.wn (q := 12) (by decide) 0) (.inl (upd_eq ..))
  obtain ⟨m4, l4, s5, H4, rfl⟩ := RchK.stps (D := L.wS 0) (R := E') hR (fun _ => q_wS) (Rch.kt (κ := κ0) (l := l2) z) u
  obtain ⟨m5, l5, s6, Q⟩ := RchK.stps (D := L.wS 0) (R := E') hR (fun _ => q_wS) (way_ret (κ := κ0) (l := l4) h.f h.od H4 h31' (R0 := _) ⟨rfl, rfl, rfl⟩) u
  obtain rfl := Q.log
  refine ⟨m5, u, s1.trans (.one s2 t1 (by show (mstep code 0x400000 m1).isSome = true; rw [mstep_ins i1]; rfl) (s3.trans (.one s4 t4 (by show (mstep code 0x400000 m2).isSome = true; rw [mstep_ins i2]; rfl) (s5.trans s6)))), Q.pc.trans ?_⟩
  rw [← hN, r10, H2.mem]
  exact rd_apart (by decide) (h.loc.tp 26 (by decide)) (h.loc.ap 30 (by decide) 26 (by decide)).symm

/-- **It comes back to the program**, at the word that x30 had at the call. -/
theorem tail_ : ∃ x, Stps κ0 code 0x400000 (b 402) x ∧ x.1.1.pc = 0x400000 := by
  have ha : acW s1.mem 0 = ac := DemoSt.ac_eq
  obtain ⟨m1, l1, s1, L0, S, p, M1, he, H⟩ := coll_
  obtain ⟨-, -, c3, -⟩ := coll.all C rfl rfl rfl
  obtain ⟨-, -, c7⟩ := coll.stp C rfl rfl rfl
  have Q := stops_of call readyS1 (code := code) (t := 0)
  have hF := fs_of call readyS1 (code := code) (t := 0)
  have hS := so_of call readyS1 (code := code) (t := 0)
  have tm : C.r 0x1000FF00 = (0 : UInt64) <<< (1 : Nat).toUInt64 := by
    exact (Q.kM.rd (Q.loc.tp 31 (by decide)) fun j hj => (eaS call readyS1 (show 31 < 52 by decide)).ap call readyS1 (saS call readyS1 (show j < 31 by omega)) ((by decide : ∀ j, j < 8 → (eaL 31).ap (saL j) = true) j hj)).trans (Q.em.v 31 (by decide))
  rw [ha] at Q hF hS
  obtain ⟨m9, B⟩ := atRel_back he H Q (als_of call readyS1 fits) (fin_of call readyS1) (pg_of call readyS1) hF hS c3 c7 tm
  obtain ⟨ρ, q, p', Sw⟩ := B.sw
  have r26 : read64 m1.mem (C.ea 26) = 0x400000 :=
    B.pc.symm.trans (Sw.pc.trans (Sw.mv.non _ (no_ptr readyS1.ok readyS1.stk (.inr (by decide +kernel)))))
  obtain ⟨m2, R, s2, r31, H2, e2⟩ := rel_ he H l1 (b 402).2
  obtain ⟨m3, v3, s3, e3⟩ := out_ r31 H2 l1 (b 402).2
  exact ⟨((m3, l1), v3), s1.trans (s2.trans s3), e3.trans (e2.trans r26)⟩
end DemoCo
end A64proof
