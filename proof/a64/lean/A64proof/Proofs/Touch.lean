import A64proof.Touch
import A64proof.Proofs.Cx

/-!
# Writes elsewhere can be moved past a run that does not touch them

* `exec_lay`: an instruction that touches none of `D` does the same whatever is in `D`, and leaves it there.
* `Qt D R`: a run none of whose steps touches `D` or changes what is in `R`.  `Qt.among`: if others write into `D` between its steps, whenever and whatever they like, it comes to the same machine but for what is in `D`.
* `Rt D R F Q`: a run that gets to where `Q` holds, and may also load words that others write (if `F`): then it gets there whatever it finds.
* `goes_qt`: a run on symbols (`Cs.goes`) is such a run, if the places that `Cs.goesT` lists are not in `D`.
-/
namespace A64proof
open Mvmproof
attribute [local instance] Gcr.anyLoc
variable {D : Nat → Prop} {g M : Nat → UInt8}

theorem lay_in {x : Nat} (h : D x) : lay D g M x = g x := by unfold lay; exact if_pos h
theorem lay_out {x : Nat} (h : ¬ D x) : lay D g M x = M x := by unfold lay; exact if_neg h
theorem lay_self : lay D M M = M := by funext x; unfold lay; split <;> rfl
theorem lay_lay {g' : Nat → UInt8} : lay D g' (lay D g M) = lay D g' M := by
  funext x; by_cases h : D x
  · rw [lay_in h, lay_in h]
  · rw [lay_out h, lay_out h, lay_out h]

theorem readZ_lay {a : UInt64} {w : Nat} (h : ∀ i : Nat, i < w → ¬ D (a + i.toUInt64).toNat) : readZ (lay D g M) a w = readZ M a w :=
  Gcr.rZ_congr fun i hi => lay_out (h i hi)
theorem read64_lay {a : UInt64} (h : ∀ i : Nat, i < 8 → ¬ D (a + i.toUInt64).toNat) : read64 (lay D g M) a = read64 M a := by
  rw [← readZ_8, ← readZ_8]; exact readZ_lay h
theorem writeN_lay {a v : UInt64} {w : Nat} (h : ∀ i : Nat, i < w → ¬ D (a + i.toUInt64).toNat) : writeN (lay D g M) a v w = lay D g (writeN M a v w) := by
  funext x
  by_cases c : (UInt64.ofNat x - a).toNat < w ∧ x < 2 ^ 64
  · have nd : ¬ D x := by
      have := h _ c.1
      rwa [show (UInt64.ofNat x - a).toNat.toUInt64 = UInt64.ofNat x - a from UInt64.toNat_inj.mp (by show (UInt64.ofNat _).toNat = _; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)),
        show a + (UInt64.ofNat x - a) = UInt64.ofNat x by rw [UInt64.add_comm, UInt64.sub_add_cancel], UInt64.toNat_ofNat', Nat.mod_eq_of_lt c.2] at this
    rw [lay_out nd]; unfold writeN; rw [if_pos c, if_pos c]
  · by_cases d : D x
    · rw [lay_in d]; unfold writeN; rw [if_neg c, lay_in d]
    · rw [lay_out d]; unfold writeN; rw [if_neg c, if_neg c, lay_out d]
theorem write64_lay {a v : UInt64} (h : ∀ i : Nat, i < 8 → ¬ D (a + i.toUInt64).toNat) : write64 (lay D g M) a v = lay D g (write64 M a v) := writeN_lay h

/-- The machine `m`, but `g` on `D`. -/
noncomputable def A.lay (m : A) (D : Nat → Prop) (g : Nat → UInt8) : A := { m with mem := A64proof.lay D g m.mem }

theorem wz_lay (m : A) (d : Nat) (w : UInt64) : (m.lay D g).wz d w = (m.wz d w).lay D g := by unfold A.wz; split <;> rfl
theorem ws_lay (m : A) (d : Nat) (w : UInt64) : (m.lay D g).ws d w = (m.ws d w).lay D g := by unfold A.ws; split <;> rfl

/-- **An instruction that touches none of `D` does not see it.** -/
theorem exec_lay (i : I) (m : A) (h : Off D (i.touch m)) : exec i (m.lay D g) = (exec i m).lay D g := by
  have hd : ∀ {p : UInt64 × Nat} {l : List (UInt64 × Nat)}, Off D (p :: l) → (∀ i : Nat, i < p.2 → ¬ D (p.1 + i.toUInt64).toNat) ∧ Off D l :=
    fun h => ⟨h _ List.mem_cons_self, fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
  have wz4 : ∀ (d : Nat) (w : UInt64), ({ m.lay D g with pc := m.pc + 4 } : A).wz d w = (({ m with pc := m.pc + 4 } : A).wz d w).lay D g := fun d w => wz_lay { m with pc := m.pc + 4 } d w
  have ws4 : ∀ (d : Nat) (w : UInt64), ({ m.lay D g with pc := m.pc + 4 } : A).ws d w = (({ m with pc := m.pc + 4 } : A).ws d w).lay D g := fun d w => ws_lay { m with pc := m.pc + 4 } d w
  have wzf : ∀ (f : Bool × Bool × Bool × Bool) (d : Nat) (w : UInt64), (({ m.lay D g with pc := m.pc + 4 } : A).setNZCV f).wz d w = ((({ m with pc := m.pc + 4 } : A).setNZCV f).wz d w).lay D g := by
    intro f d w; unfold A.wz; split <;> rfl
  have wzc : ∀ (t : Nat) {x y : UInt64}, x = y → ({ m.lay D g with pc := m.pc + 4 } : A).wz t x = (({ m with pc := m.pc + 4 } : A).wz t y).lay D g := fun t _ _ e => by rw [e]; exact wz4 _ _
  have br : ∀ (c : Prop) [Decidable c] (p q : UInt64), (if c then ({ m.lay D g with pc := p } : A) else { m.lay D g with pc := q }) = (if c then ({ m with pc := p } : A) else { m with pc := q }).lay D g := by
    intro c _ p q; split <;> rfl
  cases i with
  | addsub sub fl d n o => cases o <;> cases sub <;> cases fl <;> first | exact wz4 _ _ | exact ws4 _ _ | exact wzf _ _ _
  | logic op d n o => cases op <;> cases o <;> first | exact wz4 _ _ | exact ws4 _ _ | exact wzf _ _ _
  | subsasr d n r k => exact wzf _ _ _
  | bcond c off => exact br _ _ _
  | cbz t off => exact br _ _ _
  | cbzw t off => exact br _ _ _
  | cbnz t off => exact br _ _ _
  | cbnzw t off => exact br _ _ _
  | ldr t n off => exact wzc t (read64_lay (hd h).1)
  | ldaxr t n => exact wzc t (read64_lay (hd h).1)
  | ldrLit t n => exact wzc t (read64_lay (hd h).1)
  | ldur sz t n off => exact wzc t (readZ_lay (hd h).1)
  | ldrw t n off => exact wzc t (readZ_lay (hd h).1)
  | ldrb t n off => exact wzc t (readZ_lay (hd h).1)
  | ldx sz t n pre off =>
    exact (congrArg (fun x : A => x.ws n (m.rs n + UInt64.ofInt off)) (wzc t (readZ_lay (hd h).1))).trans (ws_lay _ _ _)
  | ldrPost t off => exact congrArg (fun x : A => ({ x with sp := m.sp + UInt64.ofInt off } : A)) (wzc t (read64_lay (hd h).1))
  | ldp t t2 n off =>
    refine (congrArg (fun x : A => x.wz t2 _) (wzc t (read64_lay (hd h).1))).trans ((wz_lay _ _ _).trans ?_)
    exact congrArg (fun x => ((({ m with pc := m.pc + 4 } : A).wz t (read64 m.mem (m.rs n + UInt64.ofInt off))).wz t2 x).lay D g) (read64_lay (hd (hd h).2).1)
  | ldpPost t t2 n off =>
    refine (congrArg (fun x : A => (x.wz t2 _).ws n _) (wzc t (read64_lay (hd h).1))).trans ((congrArg (fun x : A => x.ws n _) (wz_lay _ _ _)).trans ((ws_lay _ _ _).trans ?_))
    exact congrArg (fun x => (((({ m with pc := m.pc + 4 } : A).wz t (read64 m.mem (m.rs n))).wz t2 x).ws n (m.rs n + UInt64.ofInt off)).lay D g) (read64_lay (hd (hd h).2).1)
  | str t n off => exact congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A)) (write64_lay (hd h).1)
  | strw t n off => exact congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A)) (writeN_lay (hd h).1)
  | strb t n off => exact congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A)) (writeN_lay (hd h).1)
  | stur sz t n off => exact congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A)) (writeN_lay (hd h).1)
  | strPre t off => exact congrArg (fun x => ({ m with pc := m.pc + 4, mem := x, sp := m.sp + UInt64.ofInt off } : A)) (write64_lay (hd h).1)
  | stlxr q t n =>
    refine (congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A).wz q 0) (write64_lay (hd h).1)).trans ?_
    exact wz_lay { m with pc := m.pc + 4, mem := write64 m.mem (m.rs n) (m.rz t) } _ _
  | stx sz t n pre off =>
    refine (congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A).ws n (m.rs n + UInt64.ofInt off)) (writeN_lay (hd h).1)).trans ?_
    exact ws_lay { m with pc := m.pc + 4, mem := _ } _ _
  | stp t t2 n off => exact congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A)) ((congrArg (fun x => write64 x _ _) (write64_lay (hd h).1)).trans (write64_lay (hd (hd h).2).1))
  | stpPre t t2 n off =>
    refine (congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A).ws n (m.rs n + UInt64.ofInt off)) ((congrArg (fun x => write64 x _ _) (write64_lay (hd h).1)).trans (write64_lay (hd (hd h).2).1))).trans ?_
    exact ws_lay { m with pc := m.pc + 4, mem := _ } _ _
  | stpPost t t2 n off =>
    refine (congrArg (fun x => ({ m with pc := m.pc + 4, mem := x } : A).ws n (m.rs n + UInt64.ofInt off)) ((congrArg (fun x => write64 x _ _) (write64_lay (hd h).1)).trans (write64_lay (hd (hd h).2).1))).trans ?_
    exact ws_lay { m with pc := m.pc + 4, mem := _ } _ _
  | _ => first | exact wz4 _ _ | rfl

theorem mstep_lay {code : List UInt32} {base : Nat} {m m' : A} (e : mstep code base m = some m') (h : Off D (mtouch code base m)) :
    mstep code base (m.lay D g) = some (m'.lay D g) := by
  unfold mstep at e ⊢; unfold mtouch at h
  show (match fetch code base m.pc.toNat with | none => _ | some w => _) = _
  cases f : fetch code base m.pc.toNat with
  | none => rw [f] at e; cases e
  | some w =>
    rw [f] at e h
    dsimp only at e ⊢
    cases d : decode w.toNat with
    | some i => rw [d] at e; cases e; rw [Option.bind_some, d] at h; exact congrArg some (exec_lay i m h)
    | none =>
      rw [d] at e; dsimp only at e ⊢
      split at e
      · rename_i c; cases e; exact if_pos c
      · cases e

/-- The bytes in `R` are as they were. -/
def Keep (R : Nat → Prop) (M M' : Nat → UInt8) : Prop := ∀ y, R y → M' y = M y
theorem Keep.rfl {R : Nat → Prop} {M : Nat → UInt8} : Keep R M M := fun _ _ => Eq.refl _
theorem Keep.trans {R : Nat → Prop} {M M' M'' : Nat → UInt8} (h : Keep R M M') (h' : Keep R M' M'') : Keep R M M'' := fun y r => (h' y r).trans (h y r)

/-- It is at no LDAXR or STLXR; or that is not asked, for the others read nothing. -/
def NoX (R : Nat → Prop) (code : List UInt32) (base : Nat) (m : A) : Prop := (∀ y, ¬ R y) ∨ ∀ i, insAt code base m = some i → isEx i = false

/-- `k` steps, none of which touches `D`, or changes what is in `R`. -/
inductive Qt (D R : Nat → Prop) (code : List UInt32) (base : Nat) : Nat → A → A → Prop
  | refl (m : A) : Qt D R code base 0 m m
  | step {k : Nat} {m m1 m' : A} (h : Off D (mtouch code base m)) (e : mstep code base m = some m1) (w : Keep R m.mem m1.mem) (n : NoX R code base m) (r : Qt D R code base k m1 m') : Qt D R code base (k + 1) m m'

section
variable {R : Nat → Prop} {code : List UInt32} {base : Nat}
theorem Qt.run {k : Nat} {m m' : A} (h : Qt D R code base k m m') : A64proof.run code base k m = some m' := by
  induction h with
  | refl => rfl
  | step _ e _ _ _ ih => simp only [A64proof.run, e, Option.bind_some]; exact ih
theorem Qt.trans {k l : Nat} {a b c : A} (h : Qt D R code base k a b) (h' : Qt D R code base l b c) : Qt D R code base (k + l) a c := by
  induction h with
  | refl => rw [Nat.zero_add]; exact h'
  | step o e w n _ ih => rw [Nat.add_right_comm]; exact .step o e w n (ih h')
theorem Qt.sub {D' R' : Nat → Prop} (hD : ∀ x, D' x → D x) (hR : ∀ x, R' x → R x) {k : Nat} {m m' : A} (h : Qt D R code base k m m') : Qt D' R' code base k m m' := by
  induction h with
  | refl => exact .refl _
  | step o e w n _ ih => exact .step (fun p hp i hi x => o p hp i hi (hD _ x)) e (fun y r => w y (hR y r)) (n.imp_left fun n y r => n y (hR y r)) ih

/-- This machine and others that write into `D`: `none` is a step of this one, `some g` says what is in `D` from then on. -/
noncomputable def runO (D : Nat → Prop) (code : List UInt32) (base : Nat) : List (Option (Nat → UInt8)) → A → Option A
  | [], m => some m
  | none :: l, m => (mstep code base m).bind (runO D code base l)
  | some g :: l, m => runO D code base l (m.lay D g)

theorem A.lay_lay (m : A) (g g' : Nat → UInt8) : (m.lay D g).lay D g' = m.lay D g' := by unfold A.lay; dsimp only; rw [A64proof.lay_lay]
theorem A.lay_self (m : A) : m.lay D m.mem = m := by unfold A.lay; rw [A64proof.lay_self]

/-- What is in `D` in the end: what the others wrote last, or `g` if they wrote nothing. -/
def lastO : (Nat → UInt8) → List (Option (Nat → UInt8)) → Nat → UInt8
  | g, [] => g
  | g, none :: l => lastO g l
  | _, some g :: l => lastO g l

/-- **What others write into `D` in between can as well be written at the end.** -/
theorem Qt.among : ∀ {l : List (Option (Nat → UInt8))} {k : Nat} {m m' : A} (g : Nat → UInt8), Qt D R code base k m m' → l.countP (·.isNone) = k → runO D code base l (m.lay D g) = some (m'.lay D (lastO g l))
  | [], k, m, m', g, h, hk => by cases hk; cases h; rfl
  | some g1 :: l, k, m, m', g, h, hk => by
    rw [List.countP_cons_of_neg (by simp)] at hk
    unfold runO; rw [A.lay_lay]; exact Qt.among (l := l) g1 h hk
  | none :: l, k, m, m', g, h, hk => by
    rw [List.countP_cons_of_pos (by rfl)] at hk
    cases h with
    | refl => cases hk
    | step o e _ _ r => unfold runO; rw [mstep_lay e o]; exact Qt.among (l := l) g r (Nat.succ.inj hk)
end

theorem mstep_ins {i : I} (h : insAt code base m = some i) : mstep code base m = some (exec i m) := by
  unfold insAt at h; unfold mstep
  cases f : fetch code base m.pc.toNat with
  | none => rw [f] at h; cases h
  | some w => rw [f, Option.bind_some] at h; simp only [h]
/-- The next place, a word having been written to a register. -/
def A.wn (m : A) (r : Nat) (w : UInt64) : A := ({ m with pc := m.pc + 4 } : A).wz r w
theorem A.wn_mem {m : A} {r : Nat} {w : UInt64} : (m.wn r w).mem = m.mem := by unfold A.wn A.wz; split <;> rfl
theorem wn_lay (m : A) (r : Nat) (w : UInt64) : (m.lay D g).wn r w = (m.wn r w).lay D g := wz_lay { m with pc := m.pc + 4 } r w

/-- **A run that gets to where `Q` holds**, in `k` steps or less, whatever the others do.  None of its steps touches `D` or changes what is in `R`; but, if `F` is so, a LDR may load what others write: `any`, and then it gets there whatever was found. -/
inductive Rt (D R : Nat → Prop) (F : Prop) (code : List UInt32) (base : Nat) (Q : A → Prop) : Nat → A → Prop
  | done {k : Nat} {m : A} (h : Q m) : Rt D R F code base Q k m
  | step {k : Nat} {m m1 : A} (h : Off D (mtouch code base m)) (e : mstep code base m = some m1) (w : Keep R m.mem m1.mem) (n : NoX R code base m) (r : Rt D R F code base Q k m1) : Rt D R F code base Q (k + 1) m
  | any {k : Nat} {m : A} {t n off : Nat} (f : F) (i : insAt code base m = some (.ldr t n off)) (w : ∀ u, Rt D R F code base Q k (m.wn t u)) : Rt D R F code base Q (k + 1) m

section
variable {R : Nat → Prop} {F : Prop} {code : List UInt32} {base : Nat} {Q Q' : A → Prop}
theorem Rt.le {k : Nat} {m : A} (h : Rt D R F code base Q k m) : ∀ {l : Nat}, k ≤ l → Rt D R F code base Q l m := by
  induction h with
  | done h => exact fun _ => .done h
  | step o e w n _ ih => exact fun {l} q => match l, q with | l + 1, q => .step o e w n (ih (Nat.le_of_succ_le_succ q))
  | any f i _ ih => exact fun {l} q => match l, q with | l + 1, q => .any f i fun u => ih u (Nat.le_of_succ_le_succ q)
theorem Rt.bind {k j : Nat} {m : A} (h : Rt D R F code base Q k m) (f : ∀ m', Q m' → Rt D R F code base Q' j m') : Rt D R F code base Q' (k + j) m := by
  induction h with
  | done h => exact (f _ h).le (Nat.le_add_left ..)
  | step o e w n _ ih => rw [Nat.add_right_comm]; exact .step o e w n ih
  | any g i _ ih => rw [Nat.add_right_comm]; exact .any g i ih
theorem Rt.mono {k : Nat} {m : A} (h : Rt D R F code base Q k m) (f : ∀ m', Q m' → Q' m') : Rt D R F code base Q' k m := h.bind (j := 0) fun m' q => .done (f m' q)
theorem Rt.of_qt {k : Nat} {m m' : A} (h : Qt D R code base k m m') (q : Q m') : Rt D R F code base Q k m := by
  induction h with
  | refl => exact .done q
  | step o e w n _ ih => exact .step o e w n (ih q)
/-- No load of what others write: it is one run. -/
theorem Rt.qt (hF : ¬ F) {k : Nat} {m : A} (h : Rt D R F code base Q k m) : ∃ l m', Qt D R code base l m m' ∧ Q m' := by
  induction h with
  | done h => exact ⟨0, _, .refl _, h⟩
  | step o e w n _ ih => obtain ⟨l, m', a, b⟩ := ih; exact ⟨l + 1, m', .step o e w n a, b⟩
  | any f => exact absurd f hF
/-- A LDR, as a step. -/
theorem mstep_ldr {m : A} {t n off : Nat} (i : insAt code base m = some (.ldr t n off)) : mstep code base m = some (m.wn t (read64 m.mem (m.rs n + UInt64.ofNat off))) := mstep_ins i
/-- The run alone. -/
theorem Rt.run {k : Nat} {m : A} (h : Rt D R F code base Q k m) : ∃ l m', A64proof.run code base l m = some m' ∧ Q m' := by
  induction h with
  | done h => exact ⟨0, _, rfl, h⟩
  | step _ e _ _ _ ih => obtain ⟨l, m', a, b⟩ := ih; exact ⟨l + 1, m', by simp only [A64proof.run, e, Option.bind_some]; exact a, b⟩
  | any _ i _ ih => obtain ⟨l, m', a, b⟩ := ih _; exact ⟨l + 1, m', by simp only [A64proof.run, mstep_ldr i, Option.bind_some]; exact a, b⟩
/-- Whatever was found, one number of steps is enough. -/
theorem all_le (f : UInt64 → Nat) : ∃ k, ∀ u, f u ≤ k := by
  have : ∀ n : Nat, ∃ k, ∀ i, i < n → f (UInt64.ofNat i) ≤ k := by
    intro n
    induction n with
    | zero => exact ⟨0, fun i h => absurd h (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨k, h⟩ := ih
      refine ⟨max k (f (UInt64.ofNat n)), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | rfl
      · exact Nat.le_trans (h i q) (Nat.le_max_left ..)
      · exact Nat.le_max_right ..
  obtain ⟨k, h⟩ := this (2 ^ 64)
  exact ⟨k, fun u => by have := h u.toNat (UInt64.toNat_lt u); rwa [UInt64.ofNat_toNat] at this⟩
end

/-! ## On symbols -/

namespace Gcr
section
variable {ρ : Vl} {s : Cs} {m : A} {code : List UInt32} {base A : Nat} {W : List UInt32} {T : List I}

/-- None of these places, by their value, is in `D`. -/
def OffE (D : Nat → Prop) (ρ : Vl) (l : List (Ex × Nat)) : Prop := ∀ p ∈ l, ∀ i : Nat, i < p.2 → ¬ D ((p.1.w ρ) + i.toUInt64).toNat

theorem touch_ok (H : At ρ s m) {i : I} (hr : rok i = true) (h : OffE D ρ (s.touch i)) : Off D (i.touch m) := by
  have e : ∀ {l : List (UInt64 × Nat)}, l = (s.touch i).map (fun p => (p.1.w ρ, p.2)) → Off D l := fun e p hp => by
    rw [e] at hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact h q hq
  apply e
  cases i <;> try rfl
  all_goals simp only [rok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hr
  all_goals simp only [I.touch, Cs.touch, List.map_cons, List.map_nil, Ex.w_add', H.rs (show _ < 32 by first | exact hr | exact hr.2 | exact hr.2.1 | exact hr.2.2)]
  all_goals (first | rfl | done)

theorem RtAx.dec_at (hT : RtAx code base A W T) {m : A64proof.A} {pc : Nat} {i : I} (hi : T[pc]? = some i) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) :
    (fetch code base m.pc.toNat).bind (fun w => decode w.toNat) = some i := by
  obtain ⟨w, hw, hd⟩ := decAll_get hT.dec hi
  have hl : pc < W.length := (List.getElem?_eq_some_iff.mp hw).1
  have hge := hT.ge; have hal := hT.al; have htop := hT.top
  have e : m.pc.toNat = A + 4 * pc := by rw [hp, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have f : fetch code base m.pc.toNat = some w := by
    unfold fetch; rw [e, if_pos ⟨by omega, by omega⟩, show (A + 4 * pc - base) / 4 = (A - base) / 4 + pc by omega, hT.at_ pc hl, hw]
  rw [f]; exact hd
theorem RtAx.touch_at (hT : RtAx code base A W T) {m : A64proof.A} {pc : Nat} {i : I} (hi : T[pc]? = some i) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) : mtouch code base m = i.touch m := by
  unfold mtouch; rw [hT.dec_at hi hp]
theorem RtAx.pl (hT : RtAx code base A W T) {m : A64proof.A} {pc : Nat} {i : I} (hi : T[pc]? = some i) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) (n : isEx i = false) : NoX R code base m := .inr fun j h => by
  have f : insAt code base m = some i := hT.dec_at hi hp
  rw [f] at h; cases h; exact n

/-- Where a memory differs from the one it was made from. -/
def Ex.adr : Ex → List (Ex × Nat) | .wr m a _ n => (a, n) :: m.adr | _ => []

theorem wr_keep {R : Nat → Prop} {ρ : Vl} {m a v : Ex} {n : Nat} (h : OffE R ρ [(a, n)]) : Keep R (m.mm ρ) ((Ex.wr m a v n).mm ρ) := fun y r => by
  show writeN (m.mm ρ) (a.w ρ) (v.w ρ) n y = _
  by_cases l : y < 2 ^ 64
  · exact writeN_iff _ _ _ _ _ l fun i hi e => h _ List.mem_cons_self i hi (by dsimp only; rw [e]; exact r)
  · unfold writeN; exact if_neg fun c => l c.2

theorem sz_m {s : Cs} {d : Nat} {e : Ex} : (s.sz d e).m = s.m := by unfold Cs.sz; split <;> rfl
theorem pt_m {s : Cs} {d : Nat} {e : Ex} {o : Op2} : (s.pt d e o).m = s.m := by cases o; exact sz_m; rfl
theorem lod_m {s : Cs} {t n : Nat} {a : Ex} : (s.lod t a n).1.m = s.m := sz_m
theorem lod2_m {s : Cs} {t t2 : Nat} {a : Ex} : (s.lod2 t t2 a).1.m = s.m := sz_m.trans sz_m
/-- A step stores nothing, one thing, or two. -/
theorem ins_m {s s' : Cs} {i : I} {cs : List Cn} (e : s.ins i = some (s', cs)) : s'.m = s.m ∨ (∃ a v n, s'.m = .wr s.m a v n) ∨ ∃ a v n a' v' n', s'.m = .wr (.wr s.m a v n) a' v' n' := by
  unfold Cs.ins at e
  split at e
  all_goals first
    | (cases e; done)
    | (cases e; first | exact .inl rfl | exact .inl sz_m | exact .inl pt_m | exact .inl lod2_m | exact .inr (.inl ⟨_, _, _, rfl⟩) | exact .inr (.inl ⟨_, _, _, sz_m⟩) | exact .inr (.inr ⟨_, _, _, _, _, _, rfl⟩))
    | (have e := congrArg Prod.fst (Option.some.inj e); dsimp only at e; subst e; exact .inl lod_m)
    | (split at e <;> first | (cases e; done) | (cases e; exact .inl sz_m) | (have e := congrArg Prod.fst (Option.some.inj e); dsimp only at e; subst e; exact .inl lod_m))

theorem step_m {T : List I} {pc pc' : Nat} {s s' : Cs} {or or' : List Bool} {cs : List Cn} (e : Cs.step T pc s or = some (pc', s', or', cs)) :
    s'.m = s.m ∨ (∃ a v n, s'.m = .wr s.m a v n) ∨ ∃ a v n a' v' n', s'.m = .wr (.wr s.m a v n) a' v' n' := by
  have mp : ∀ {x : Cs} {f : Nat → Nat × Cs × List Bool × List Cn} {o : Option Nat}, (∀ u, (f u).2.1 = x) → o.map f = some (pc', s', or', cs) → s' = x := fun h e => by
    obtain ⟨u, -, e⟩ := Option.map_eq_some_iff.mp e; have := h u; rw [e] at this; exact this
  unfold Cs.step at e
  split at e
  · cases e
  · exact .inl (congrArg Cs.m (mp (x := s) (fun _ => rfl) e))
  · exact .inl (by rw [mp (x := s.ss 30 (wayTo (pc + 1))) (fun _ => rfl) e]; rfl)
  · split at e
    · cases e
    · split at e
      · split at e <;> cases e; exact .inl rfl
      · cases e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨q, p⟩, -, ⟨g, or2, cs2⟩, -, e⟩ := e
    dsimp only at e; split at e
    · exact .inl (congrArg Cs.m (mp (x := s) (fun _ => rfl) e))
    · cases e; exact .inl rfl
  · split at e
    · cases e
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨⟨g, or2, cs2⟩, -, e⟩ := e
      dsimp only at e; split at e
      · exact .inl (congrArg Cs.m (mp (x := s) (fun _ => rfl) e))
      · cases e; exact .inl rfl
  · split at e
    · cases e
    · split at e
      · split at e
        · cases e; exact .inl rfl
        · exact .inl (congrArg Cs.m (mp (x := s) (fun _ => rfl) e))
      · cases e
  · split at e
    · obtain ⟨⟨s2, cs2⟩, h, e⟩ := Option.map_eq_some_iff.mp e; cases e; exact ins_m h
    · cases e

theorem step_keep {R : Nat → Prop} {T : List I} {pc pc' : Nat} {s s' : Cs} {or or' : List Bool} {cs : List Cn} (e : Cs.step T pc s or = some (pc', s', or', cs)) :
    (∀ p ∈ s.m.adr, p ∈ s'.m.adr) ∧ (OffE R ρ s'.m.adr → Keep R (s.m.mm ρ) (s'.m.mm ρ)) := by
  rcases step_m e with h | ⟨a, v, n, h⟩ | ⟨a, v, n, a', v', n', h⟩ <;> rw [h]
  · exact ⟨fun _ h => h, fun _ => .rfl⟩
  · exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun o => wr_keep fun p hp => o p (by cases hp with | head => exact List.mem_cons_self | tail _ h => cases h)⟩
  · refine ⟨fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fun o => .trans (wr_keep fun p hp => o p ?_) (wr_keep fun p hp => o p ?_)⟩
    · cases hp with | head => exact List.mem_cons_of_mem _ List.mem_cons_self | tail _ h => cases h
    · cases hp with | head => exact List.mem_cons_self | tail _ h => cases h
theorem run_adr {T : List I} {stop : List Nat} : ∀ (n pc : Nat) (s : Cs) (or : List Bool), ∀ p ∈ s.m.adr, p ∈ (Cs.run T stop n pc s or).2.1.m.adr
  | 0, _, _, _, _, h => h
  | n + 1, pc, s, or, p, h => by
    unfold Cs.run
    cases e : Cs.step T pc s or with
    | none => exact h
    | some r =>
      obtain ⟨pc', s', or', cs⟩ := r
      have h' := (step_keep (R := fun _ => False) (ρ := ⟨fun _ => 0, fun _ _ => 0, fun _ => ⟨0, 0⟩⟩) e).1 p h
      dsimp only; split
      · exact h'
      · exact run_adr n pc' s' or' p h'

theorem run_qt (hT : RtAx code base A W T) (hx : (∀ y, ¬ R y) ∨ T.any isEx = false) (hA : ρ.x 40 = UInt64.ofNat A) {stop : List Nat} : ∀ (n pc : Nat) (s : Cs) (or : List Bool) (m : A64proof.A),
    m.pc = UInt64.ofNat (A + 4 * pc) → At ρ s m → (∀ c ∈ (Cs.run T stop n pc s or).2.2, c.holds ρ) → OffE D ρ (Cs.runT T stop n pc s or) → OffE R ρ (Cs.run T stop n pc s or).2.1.m.adr →
    ∃ k m', Qt D R code base k m m' ∧ m'.pc = UInt64.ofNat (A + 4 * (Cs.run T stop n pc s or).1) ∧ At ρ (Cs.run T stop n pc s or).2.1 m' := by
  intro n; induction n with
  | zero => intro pc s or m hp H _ _ _; exact ⟨0, m, .refl m, hp, H⟩
  | succ n ih =>
    intro pc s or m hp H hc ho hw
    unfold Cs.run at hc hw ⊢; unfold Cs.runT at ho
    cases e : Cs.step T pc s or with
    | none => exact ⟨0, m, .refl m, hp, H⟩
    | some r =>
      obtain ⟨pc', s', or', cs⟩ := r
      rw [e] at hc ho hw
      dsimp only at hc ho hw ⊢
      have kp : ∀ {m' : A64proof.A}, At ρ s' m' → OffE R ρ s'.m.adr → Keep R m.mem m'.mem := fun h o => by rw [h.mem, H.mem]; exact (step_keep e).2 o
      have off : OffE D ρ (match T[pc]? with | some i => s.touch i | none => []) → Off D (mtouch code base m) := by
        intro ho
        cases hi : T[pc]? with
        | none => unfold Cs.step at e; rw [hi] at e; cases e
        | some i =>
          rw [hi] at ho
          have f : (fetch code base m.pc.toNat).bind (fun w => decode w.toNat) = some i := hT.dec_at hi hp
          unfold mtouch; rw [f]
          by_cases hr : rok i = true
          · exact touch_ok H hr ho
          · unfold Cs.step at e; rw [hi] at e
            cases i <;> first | (intro p hp; cases hp; done) | (exact absurd rfl hr) | (dsimp only at e; rw [if_neg hr] at e; cases e)
      have pl : NoX R code base m := hx.imp_right fun hx i h => by
        cases hi : T[pc]? with
        | none => unfold Cs.step at e; rw [hi] at e; cases e
        | some j =>
          have f : insAt code base m = some j := hT.dec_at hi hp
          rw [f] at h; cases h
          exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hx _ (List.mem_of_getElem? hi))
      by_cases st : stop.contains pc' = true
      · rw [if_pos st] at hc ho hw ⊢
        obtain ⟨m', h1, h2, h3⟩ := step_ok hT hA hp H e hc
        exact ⟨1, m', .step (off ho) h1 (kp h3 hw) pl (.refl _), h2, h3⟩
      · rw [if_neg st] at hc ho hw ⊢
        obtain ⟨m', h1, h2, h3⟩ := step_ok hT hA hp H e fun c h => hc c (List.mem_append_left _ h)
        obtain ⟨k, m2, g1, g2, g3⟩ := ih pc' s' or' m' h2 h3 (fun c h => hc c (List.mem_append_right _ h)) (fun c h => ho c (List.mem_append_right _ h)) hw
        exact ⟨k + 1, m2, .step (off fun c h => ho c (List.mem_append_left _ h)) h1 (kp h3 fun p h => hw p (run_adr _ _ _ _ p h)) pl g1, g2, g3⟩
end

end Gcr
end A64proof
