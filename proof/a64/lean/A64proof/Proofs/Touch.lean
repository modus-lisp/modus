import A64proof.Touch
import A64proof.Proofs.Cx
import A64proof.Proofs.CollGeo

/-!
# Writes elsewhere can be moved past a run that does not touch them

* `exec_lay`: an instruction that touches none of `D` does the same whatever is in `D`, and leaves it there.
* `Qt D`: a run none of whose steps touches `D`.  `Qt.among`: if others write into `D` between its steps, whenever and whatever they like, it comes to the same machine but for what is in `D`.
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

/-- `k` steps, none of which touches `D`. -/
inductive Qt (D : Nat → Prop) (code : List UInt32) (base : Nat) : Nat → A → A → Prop
  | refl (m : A) : Qt D code base 0 m m
  | step {k : Nat} {m m1 m' : A} (h : Off D (mtouch code base m)) (e : mstep code base m = some m1) (r : Qt D code base k m1 m') : Qt D code base (k + 1) m m'

section
variable {code : List UInt32} {base : Nat}
theorem Qt.run {k : Nat} {m m' : A} (h : Qt D code base k m m') : A64proof.run code base k m = some m' := by
  induction h with
  | refl => rfl
  | step _ e _ ih => simp only [A64proof.run, e, Option.bind_some]; exact ih
theorem Qt.trans {k l : Nat} {a b c : A} (h : Qt D code base k a b) (h' : Qt D code base l b c) : Qt D code base (k + l) a c := by
  induction h with
  | refl => rw [Nat.zero_add]; exact h'
  | step o e _ ih => rw [Nat.add_right_comm]; exact .step o e (ih h')
theorem Qt.sub {D' : Nat → Prop} (hD : ∀ x, D' x → D x) {k : Nat} {m m' : A} (h : Qt D code base k m m') : Qt D' code base k m m' := by
  induction h with
  | refl => exact .refl _
  | step o e _ ih => exact .step (fun p hp i hi x => o p hp i hi (hD _ x)) e ih

/-- This machine and others that write into `D`: `none` is a step of this one, `some g` says what is in `D` from then on. -/
noncomputable def runO (D : Nat → Prop) (code : List UInt32) (base : Nat) : List (Option (Nat → UInt8)) → A → Option A
  | [], m => some m
  | none :: l, m => (mstep code base m).bind (runO D code base l)
  | some g :: l, m => runO D code base l (m.lay D g)

theorem A.lay_lay (m : A) (g g' : Nat → UInt8) : (m.lay D g).lay D g' = m.lay D g' := by unfold A.lay; dsimp only; rw [A64proof.lay_lay]
theorem A.lay_self (m : A) : m.lay D m.mem = m := by unfold A.lay; rw [A64proof.lay_self]

/-- **What others write into `D` in between can as well be written at the end.** -/
theorem Qt.among : ∀ {l : List (Option (Nat → UInt8))} {k : Nat} {m m' : A} (g : Nat → UInt8), Qt D code base k m m' → l.countP (·.isNone) = k → ∃ g', runO D code base l (m.lay D g) = some (m'.lay D g')
  | [], k, m, m', g, h, hk => by cases hk; cases h; exact ⟨g, rfl⟩
  | some g1 :: l, k, m, m', g, h, hk => by
    rw [List.countP_cons_of_neg (by simp)] at hk
    obtain ⟨g', e⟩ := Qt.among (l := l) g1 h hk
    exact ⟨g', by unfold runO; rw [A.lay_lay]; exact e⟩
  | none :: l, k, m, m', g, h, hk => by
    rw [List.countP_cons_of_pos (by rfl)] at hk
    cases h with
    | refl => cases hk
    | step o e r =>
      obtain ⟨g', e'⟩ := Qt.among (l := l) g r (Nat.succ.inj hk)
      exact ⟨g', by unfold runO; rw [mstep_lay e o]; exact e'⟩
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

theorem RtAt.dec_at (hT : RtAt code base A W T) {m : A64proof.A} {pc : Nat} {i : I} (hi : T[pc]? = some i) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) :
    (fetch code base m.pc.toNat).bind (fun w => decode w.toNat) = some i := by
  obtain ⟨w, hw, hd⟩ := decAll_get hT.dec hi
  have hl : pc < W.length := (List.getElem?_eq_some_iff.mp hw).1
  have hge := hT.ge; have hal := hT.al; have htop := hT.top
  have e : m.pc.toNat = A + 4 * pc := by rw [hp, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have f : fetch code base m.pc.toNat = some w := by
    unfold fetch; rw [e, if_pos ⟨by omega, by omega⟩, show (A + 4 * pc - base) / 4 = (A - base) / 4 + pc by omega, hT.at_ pc hl, hw]
  rw [f]; exact hd

theorem run_qt (hT : RtAt code base A W T) (hA : ρ.x 40 = UInt64.ofNat A) {stop : List Nat} : ∀ (n pc : Nat) (s : Cs) (or : List Bool) (m : A64proof.A),
    m.pc = UInt64.ofNat (A + 4 * pc) → At ρ s m → (∀ c ∈ (Cs.run T stop n pc s or).2.2, c.holds ρ) → OffE D ρ (Cs.runT T stop n pc s or) →
    ∃ k m', Qt D code base k m m' ∧ m'.pc = UInt64.ofNat (A + 4 * (Cs.run T stop n pc s or).1) ∧ At ρ (Cs.run T stop n pc s or).2.1 m' := by
  intro n; induction n with
  | zero => intro pc s or m hp H _ _; exact ⟨0, m, .refl m, hp, H⟩
  | succ n ih =>
    intro pc s or m hp H hc ho
    unfold Cs.run at hc ⊢; unfold Cs.runT at ho
    cases e : Cs.step T pc s or with
    | none => exact ⟨0, m, .refl m, hp, H⟩
    | some r =>
      obtain ⟨pc', s', or', cs⟩ := r
      rw [e] at hc ho
      dsimp only at hc ho ⊢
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
      by_cases st : stop.contains pc' = true
      · rw [if_pos st] at hc ho ⊢
        obtain ⟨m', h1, h2, h3⟩ := step_ok hT hA hp H e hc
        exact ⟨1, m', .step (off ho) h1 (.refl _), h2, h3⟩
      · rw [if_neg st] at hc ho ⊢
        obtain ⟨m', h1, h2, h3⟩ := step_ok hT hA hp H e fun c h => hc c (List.mem_append_left _ h)
        obtain ⟨k, m2, g1, g2, g3⟩ := ih pc' s' or' m' h2 h3 (fun c h => hc c (List.mem_append_right _ h)) (fun c h => ho c (List.mem_append_right _ h))
        exact ⟨k + 1, m2, .step (off fun c h => ho c (List.mem_append_left _ h)) h1 g1, g2, g3⟩
end

/-- The machine gets to where `Q` holds, and touches none of `D` on the way. -/
def RchQ (D : Nat → Prop) (code : List UInt32) (base : Nat) (Q : A → Prop) (m : A) : Prop := ∃ k m', Qt D code base k m m' ∧ Q m'
section
variable {code : List UInt32} {base : Nat} {Q Q' : A → Prop} {m : A}
theorem RchQ.done (h : Q m) : RchQ D code base Q m := ⟨0, m, .refl m, h⟩
theorem RchQ.mono (h : RchQ D code base Q m) (f : ∀ m', Q m' → Q' m') : RchQ D code base Q' m := h.imp fun _ h => h.imp fun m' h => ⟨h.1, f m' h.2⟩
theorem RchQ.trans (h : RchQ D code base Q m) (f : ∀ m', Q m' → RchQ D code base Q' m') : RchQ D code base Q' m := by
  obtain ⟨k, m1, h1, h2⟩ := h
  obtain ⟨l, m2, h3, h4⟩ := f m1 h2
  exact ⟨_, m2, h1.trans h3, h4⟩
theorem RchQ.rch (h : RchQ D code base Q m) : Rch code base Q m := by
  obtain ⟨k, m', h1, h2⟩ := h
  exact ⟨m', ⟨k, h1.run⟩, h2⟩
end

section
variable {code : List UInt32} {base A : Nat} {W : List UInt32} {T : List I} {z : Fx} {pc : Nat} {M : Nat → UInt8} {R : Nat → UInt64} {m : A64proof.A}

/-- **`seg`, with what it touches.** -/
theorem segQ {stop : List Nat} {pc' : Nat} {s0 s' : Cs} {or : List Bool} {cs : List Cn} {l : List (Ex × Nat)} (hg : Cs.goes T stop pc s0 or = (pc', s', cs)) (hl' : Cs.goesT T stop pc s0 or = l)
    (hT : RtAt code base A W T) (hl : s0.r.length = 32) (hf : s0.fl = none) (hm : s0.m = .mem 0) (h0 : ∀ i, i < 32 → (s0.gs i).w (Vl.at A z M R) = R i) (H : Pt A z pc M R m)
    (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE D (Vl.at A z M R) l) :
    RchQ D code base (Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R))) m := by
  have a : At (Vl.at A z M R) s0 m := by
    refine ⟨fun i hi => ?_, ?_, hl, by rw [hm]; exact H.mem, ?_, ?_, fun g h => by rw [hf] at h; cases h⟩
    · rw [h0 i (by omega), ← H.reg i (by omega)]; unfold A64proof.A.rs; rw [if_neg (by omega)]
    · rw [h0 31 (by decide), ← H.reg 31 (by decide)]; rfl
    · rw [← H.fx]; rfl
    · rw [← H.fx]; rfl
  subst hl'
  have r := run_qt (D := D) (stop := stop) hT (by rfl) 2000 pc s0 or m H.pc a
  rw [show Cs.run T stop 2000 pc s0 or = _ from hg] at r
  obtain ⟨k, m', h1, h2, h3⟩ := r hcs ho
  exact ⟨k, m', h1, h2, fun i hi => h3.rs hi, h3.mem, Prod.ext h3.tp h3.q⟩
end
macro "touch_def " n:ident " := " t:term : command => `(theorem $n : $t = touch_lit% $t := by kernel_rfl)
end Gcr
end A64proof
