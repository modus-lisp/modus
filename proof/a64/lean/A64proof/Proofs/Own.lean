import A64proof.Own
import A64proof.Proofs.TouchK

/-!
# On the way to a place, with others at work

`Quiet D K`: steps that touch nothing of `D`, write nothing of `K` and have no LDAXR or STLXR among them.  Such steps are the thread's own business: others may write into `D` meanwhile.
`Way D K Q`: the machine is on such a way to where `Q` holds, whatever is in `D` by then.  It stays so under what others write (`Way.oth`) and under its own steps, until it is there (`Way.own`).

`seg1`: a run on symbols whose first step may touch `D`, and the others not.
-/
namespace A64proof
open Mvmproof
variable {D K : Nat → Prop} {g M' : Nat → UInt8} {κ : Nat → Ans} {code : List UInt32} {base : Nat} {Q Q' : A → Prop} {m m1 m' : A}

inductive Quiet (D K : Nat → Prop) (code : List UInt32) (base : Nat) : Nat → A → A → Prop
  | refl (m : A) : Quiet D K code base 0 m m
  | step {k : Nat} {m m1 m' : A} (h : Off D (mtouch code base m)) (n : ∀ i, insAt code base m = some i → isEx i = false) (e : mstep code base m = some m1) (w : ∀ y, K y → m1.mem y = m.mem y) (r : Quiet D K code base k m1 m') : Quiet D K code base (k + 1) m m'

theorem touch_lay (i : I) (m : A) : i.touch (m.lay D g) = i.touch m := by cases i <;> rfl
theorem mtouch_lay (m : A) : mtouch code base (m.lay D g) = mtouch code base m := by
  unfold mtouch
  show (match (fetch code base m.pc.toNat).bind fun w => decode w.toNat with | some i => i.touch (m.lay D g) | none => []) = _
  cases (fetch code base m.pc.toNat).bind fun w => decode w.toNat
  · rfl
  · exact touch_lay _ _
theorem Quiet.lay {k : Nat} (h : Quiet D K code base k m m') (g : Nat → UInt8) : Quiet D K code base k (m.lay D g) (m'.lay D g) := by
  induction h with
  | refl => exact .refl _
  | step o n e w _ ih => exact .step (by rw [mtouch_lay]; exact o) n (mstep_lay e o) (fun y hy => by
      show A64proof.lay D g _ y = A64proof.lay D g _ y
      by_cases d : D y
      · rw [lay_in d, lay_in d]
      · rw [lay_out d, lay_out d]; exact w y hy) ih
theorem mstep_kept (e : mstep code base m = some m1) (h : Off D (mtouch code base m)) {y : Nat} (hy : D y) : m1.mem y = m.mem y := by
  have q := mstep_lay (g := m.mem) e h
  rw [A.lay_self, e] at q
  have q : m1.mem = A64proof.lay D m.mem m1.mem := congrArg A.mem (Option.some.inj q)
  rw [q]; exact lay_in hy
/-- What does not store leaves memory. -/
theorem exec_mem {i : I} (h : isSto i = false) (m : A) : (exec i m).mem = m.mem := by
  cases i
  all_goals first
    | (cases h; done)
    | (simp only [exec, A.wz, A.ws, A.setNZCV]; repeat' split
       all_goals rfl)

theorem dec_clrex : decode wClrex.toNat = none := by decide
theorem mstep_ins {i : I} (h : insAt code base m = some i) : mstep code base m = some (exec i m) := by
  unfold insAt at h; unfold mstep
  cases f : fetch code base m.pc.toNat with
  | none => rw [f] at h; cases h
  | some w => rw [f, Option.bind_some] at h; simp only [h]
/-- What is said of `Own` is said of `OwnX`. -/
theorem OwnX.own {x y : (A × List KEv) × UInt64} (h : OwnX κ code base x y) : Own κ code base x.1 y.1 := by
  cases h with
  | load e => exact .step (stepK_m (mstep_ins e))
  | store e _ => exact .step (stepK_m (mstep_ins e))
  | fail e => exact .fail e
  | clrex e => exact .clrex e
  | other e _ => exact .step e

/-- **On the way to `Q`.** -/
def Way (D K : Nat → Prop) (code : List UInt32) (base : Nat) (Q : A → Prop) (m : A) : Prop := ∃ k m', Quiet D K code base k m m' ∧ ∀ g, Q (m'.lay D g)

/-- Others write. -/
theorem Way.oth (h : Way D K code base Q m) (a : ∀ y, ¬ D y → M' y = m.mem y) : Way D K code base Q { m with mem := M' } := by
  obtain ⟨k, m1, q, f⟩ := h
  have e : ({ m with mem := M' } : A) = m.lay D M' := by
    unfold A.lay; congr 1; funext y
    by_cases d : D y
    · exact (lay_in d).symm
    · rw [lay_out d]; exact a y d
  rw [e]
  exact ⟨k, _, q.lay M', fun g => by rw [A.lay_lay]; exact f g⟩
/-- It is there, or its next step is one on the way, which writes nothing of `K`. -/
theorem Way.own {l : List KEv} {y : A × List KEv} (h : Way D K code base Q m) (o : Own κ code base (m, l) y) : Q m ∨ (y.2 = l ∧ Way D K code base Q y.1 ∧ ∀ a, K a → y.1.mem a = m.mem a) := by
  obtain ⟨k, m1, q, f⟩ := h
  cases q with
  | refl => left; have := f m.mem; rwa [A.lay_self] at this
  | step u n e w r =>
    right
    cases o with
    | step e' => rw [stepK_m e] at e'; cases e'; exact ⟨rfl, ⟨_, _, r, f⟩, w⟩
    | fail e' => exact absurd (n _ e') nofun
    | clrex e' => exact absurd (mstep_none e' dec_clrex (.inl (by decide))) (by rw [e]; nofun)
/-- It is there, or it can go on. -/
theorem Way.goes (h : Way D K code base Q m) : Q m ∨ ∃ m1, mstep code base m = some m1 := by
  obtain ⟨k, m1, q, f⟩ := h
  cases q with
  | refl => left; have := f m.mem; rwa [A.lay_self] at this
  | step u n e w r => exact .inr ⟨_, e⟩

namespace Gcr
/-- The routine `T` lies at `A`; what its `hole`s are is not said. -/
structure Lies (code : List UInt32) (base A : Nat) (T : List I) : Prop where
  top : A + 4 * T.length < 2 ^ 64
  at_ : ∀ (j : Nat) (i : I), T[j]? = some i → i ≠ hole → (fetch code base (A + 4 * j)).bind (fun w => decode w.toNat) = some i

section
variable {ρ : Vl} {s : Cs} {A : Nat} {T : List I} {stop : List Nat} {pc pc' : Nat} {i : I} {z : Fx} {M : Nat → UInt8} {R : Nat → UInt64} {or : List Bool} {s' : Cs} {cs : List Cn} {L : List (Ex × Nat)} {m : A64proof.A}

theorem Lies.pcN (hT : Lies code base A T) (hi : T[pc]? = some i) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) : m.pc.toNat = A + 4 * pc := by
  have := hT.top; have := (List.getElem?_eq_some_iff.mp hi).1
  rw [hp, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
theorem Lies.ins (hT : Lies code base A T) (hi : T[pc]? = some i) (hn : i ≠ hole) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) : insAt code base m = some i := by
  unfold insAt; rw [hT.pcN hi hp]; exact hT.at_ pc i hi hn
/-- The first step of a run, and its places. -/
theorem step_t (hT : Lies code base A T) (hA : ρ.x 40 = UInt64.ofNat A) (hp : m.pc = UInt64.ofNat (A + 4 * pc)) (H : At ρ s m) {or' : List Bool} (e : Cs.step T pc s or = some (pc', s', or', cs)) (hc : ∀ c ∈ cs, c.holds ρ) :
    ∃ i, T[pc]? = some i ∧ insAt code base m = some i ∧ mstep code base m = some (exec i m) ∧ (exec i m).pc = UInt64.ofNat (A + 4 * pc') ∧ At ρ s' (exec i m) ∧ (∀ D, OffE D ρ (s.touch i) → Off D (mtouch code base m)) := by
  cases hi : T[pc]? with
  | none => unfold Cs.step at e; rw [hi] at e; cases e
  | some i =>
    have hn : i ≠ hole := fun q => by subst q; unfold Cs.step at e; rw [hi] at e; cases e
    have a := hT.ins hi hn hp
    have b := mstep_ins a
    obtain ⟨m1, h1, h2, h3⟩ := step_ok1 (T := T) (code := code) (base := base) hA (fun {i'} q _ => by rw [hi] at q; cases q; exact b) hp H e hc
    rw [b] at h1; cases h1
    refine ⟨i, rfl, a, b, h2, h3, fun D ho => ?_⟩
    unfold mtouch
    have a' : (fetch code base m.pc.toNat).bind (fun w => decode w.toNat) = some i := a
    rw [a']
    by_cases hr : rok i = true
    · exact touch_ok H hr ho
    · unfold Cs.step at e; rw [hi] at e
      cases i <;> first | (intro p hp; cases hp; done) | (exact absurd rfl hr) | (dsimp only at e; rw [ite_eq_right hr] at e; cases e)

/-- What it does not write. -/
theorem keeps (b : mstep code base m = some (exec i m)) (h : ∀ D, OffE D ρ (s.touch i) → Off D (mtouch code base m)) (o : OffE K ρ (s.touchW i)) : ∀ y, K y → (exec i m).mem y = m.mem y := fun y hy => by
  cases c : isSto i with
  | false => rw [exec_mem c]
  | true => unfold Cs.touchW at o; rw [ite_eq_left c] at o; exact mstep_kept b (h _ o) hy

theorem run_qn (hT : Lies code base A T) (hA : ρ.x 40 = UInt64.ofNat A) (hs : ∀ j i, T[j]? = some i → isEx i = true → stop.contains j = true) : ∀ (n pc : Nat) (s : Cs) (or : List Bool) (m : A64proof.A),
    m.pc = UInt64.ofNat (A + 4 * pc) → (∀ i, T[pc]? = some i → isEx i = false) → At ρ s m → (∀ c ∈ (Cs.run T stop n pc s or).2.2, c.holds ρ) → OffE D ρ (Cs.runT T stop n pc s or) → OffE K ρ (Cs.runW T stop n pc s or) →
    ∃ k m', Quiet D K code base k m m' ∧ m'.pc = UInt64.ofNat (A + 4 * (Cs.run T stop n pc s or).1) ∧ At ρ (Cs.run T stop n pc s or).2.1 m' := by
  intro n; induction n with
  | zero => intro pc s or m hp _ H _ _ _; exact ⟨0, m, .refl m, hp, H⟩
  | succ n ih =>
    intro pc s or m hp hx H hc ho hw
    unfold Cs.run at hc ⊢; unfold Cs.runT at ho; unfold Cs.runW at hw
    cases e : Cs.step T pc s or with
    | none => exact ⟨0, m, .refl m, hp, H⟩
    | some r =>
      obtain ⟨pc', s', or', cs⟩ := r
      rw [e] at hc ho hw
      dsimp only at hc ho hw ⊢
      have cs' : ∀ c ∈ cs, c.holds ρ := by
        by_cases st : stop.contains pc' = true
        · rw [ite_eq_left st] at hc; exact hc
        · rw [ite_eq_right st] at hc; exact fun c h => hc c (List.mem_append_left _ h)
      obtain ⟨i, hi, a, b, h2, h3, h4⟩ := step_t hT hA hp H e cs'
      rw [hi] at ho hw
      have ns : ∀ i, insAt code base m = some i → isEx i = false := fun _ q => by rw [a] at q; cases q; exact hx _ hi
      by_cases st : stop.contains pc' = true
      · rw [ite_eq_left st] at ho hw ⊢
        exact ⟨1, _, .step (h4 _ ho) ns b (keeps b h4 hw) (.refl _), h2, h3⟩
      · rw [ite_eq_right st] at hc ho hw ⊢
        obtain ⟨k, m2, g1, g2, g3⟩ := ih pc' s' or' _ h2 (fun i q => by cases x : isEx i with | false => rfl | true => exact absurd (hs _ _ q x) st) h3 (fun c h => hc c (List.mem_append_right _ h))
          (fun c h => ho c (List.mem_append_right _ h)) (fun c h => hw c (List.mem_append_right _ h))
        exact ⟨k + 1, m2, .step (h4 _ fun c h => ho c (List.mem_append_left _ h)) ns b (keeps b h4 fun c h => hw c (List.mem_append_left _ h)) g1, g2, g3⟩

theorem Pt.at_ (H : Pt A z pc M R m) : At (Vl.at A z M R) Cs.init m := by
  refine ⟨fun i hi => ?_, ?_, rfl, H.mem, ?_, ?_, fun g h => by cases h⟩
  · have e : ∀ i, i < 32 → Cs.init.gs i = .x i := by decide
    rw [e i (by omega)]; show _ = (if i < 32 then R i else _); rw [ite_eq_left (by omega), ← H.reg i (by omega)]; unfold A64proof.A.rs; rw [ite_eq_right (by omega)]
  · exact H.reg 31 (by decide)
  · rw [← H.fx]; rfl
  · rw [← H.fx]; rfl
theorem Pt.of_at {k : Nat} (h2 : m.pc = UInt64.ofNat (A + 4 * k)) (h3 : At (Vl.at A z M R) s' m) : Pt A z k (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R)) m :=
  ⟨h2, fun i hi => h3.rs hi, h3.mem, Prod.ext h3.tp h3.q⟩

/-- **A quiet piece.** -/
theorem segN (hg : Cs.goes T stop pc Cs.init or = (pc', s', cs)) (hl : Cs.goesT T stop pc Cs.init or = L) (hT : Lies code base A T) (hs : ∀ j i, T[j]? = some i → isEx i = true → stop.contains j = true)
    (hx : ∀ i, T[pc]? = some i → isEx i = false) (H : Pt A z pc M R m) (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE D (Vl.at A z M R) L) (hw : OffE K (Vl.at A z M R) (Cs.runW T stop 2000 pc Cs.init or)) :
    ∃ k m', Quiet D K code base k m m' ∧ Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R)) m' := by
  subst hl
  have r := run_qn (D := D) (K := K) (stop := stop) hT (by rfl) hs 2000 pc Cs.init or m H.pc hx H.at_
  rw [show Cs.run T stop 2000 pc Cs.init or = _ from hg] at r
  obtain ⟨k, m', h1, h2, h3⟩ := r hcs ho hw
  exact ⟨k, m', h1, .of_at h2 h3⟩

/-- **A piece whose first step may touch `D`**: `n` of the places are that step's. -/
theorem seg1 {n n' : Nat} (hg : Cs.goes T stop pc Cs.init or = (pc', s', cs)) (hl : Cs.goesT T stop pc Cs.init or = L) (hT : Lies code base A T) (hs : ∀ j i, T[j]? = some i → isEx i = true → stop.contains j = true)
    (hi : T[pc]? = some i) (h1 : (Cs.step T pc Cs.init or).isSome = true) (hn : (Cs.init.touch i).length = n) (hn' : (Cs.init.touchW i).length = n') (H : Pt A z pc M R m) (hcs : ∀ c ∈ cs, c.holds (Vl.at A z M R)) (ho : OffE D (Vl.at A z M R) (L.drop n)) (hw : OffE K (Vl.at A z M R) ((Cs.runW T stop 2000 pc Cs.init or).drop n')) :
    insAt code base m = some i ∧ ∃ k m', Quiet D K code base k (exec i m) m' ∧ Pt A z pc' (s'.m.mm (Vl.at A z M R)) (fun i => (s'.gs i).w (Vl.at A z M R)) m' := by
  subst hl; subst hn; subst hn'
  have hg : Cs.run T stop (1999 + 1) pc Cs.init or = _ := hg
  have ho : OffE D (Vl.at A z M R) ((Cs.runT T stop (1999 + 1) pc Cs.init or).drop _) := ho
  have hw : OffE K (Vl.at A z M R) ((Cs.runW T stop (1999 + 1) pc Cs.init or).drop _) := hw
  unfold Cs.run at hg; unfold Cs.runT at ho; unfold Cs.runW at hw
  obtain ⟨⟨p1, s1, or1, cs1⟩, e⟩ := Option.isSome_iff_exists.mp h1
  rw [e] at hg ho hw
  dsimp only at hg ho hw
  rw [hi] at ho hw
  by_cases st : stop.contains p1 = true
  · rw [ite_eq_left st] at hg; cases hg
    obtain ⟨i', hi', a, b, h2, h3, -⟩ := step_t hT (ρ := Vl.at A z M R) rfl H.pc H.at_ e hcs
    rw [hi] at hi'; cases hi'
    exact ⟨a, 0, _, .refl _, .of_at h2 h3⟩
  · rw [ite_eq_right st] at hg ho hw
    rw [List.drop_left] at ho hw
    generalize hr : Cs.run T stop 1999 p1 s1 or1 = r at hg
    obtain ⟨q, s2, cs2⟩ := r
    cases hg
    obtain ⟨i', hi', a, b, h2, h3, -⟩ := step_t hT (ρ := Vl.at A z M R) rfl H.pc H.at_ e fun c h => hcs c (List.mem_append_left _ h)
    rw [hi] at hi'; cases hi'
    have r := run_qn (D := D) (K := K) (stop := stop) hT (ρ := Vl.at A z M R) rfl hs 1999 p1 s1 or1 _ h2 (fun i q => by cases x : isEx i with | false => rfl | true => exact absurd (hs _ _ q x) st) h3
    rw [hr] at r
    obtain ⟨k, m', g1, g2, g3⟩ := r (fun c h => hcs c (List.mem_append_right _ h)) ho hw
    exact ⟨a, k, m', g1, .of_at g2 g3⟩
end
end Gcr
end A64proof
