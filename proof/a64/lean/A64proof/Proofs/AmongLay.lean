import A64proof.Proofs.TourRun

/-!
# One thread's own run, and the others: a step

A thread runs a program; `m` is where its machine would be if nobody else were about (`stepK`, with the answers `κ'`).  Others write into `D`, where its steps look at nothing.  So the machine that is there is `m` with something else in `D` (`A.lay`), and `stepK_lay`: it makes the same step.
`Cut`: the code that the program is said to run has not all that is there: it has no step at the collector's first word, nor at the one to which that goes.
-/
namespace A64proof.Gcr
open Mvmproof A64proof
attribute [local instance] anyLoc
section
variable {D : Nat → Prop} {κ κ' : Nat → Ans} {code code' : List UInt32} {base : Nat} {m m1 : A64proof.A} {l l1 lg : List KEv} {g : Nat → UInt8}

/-- What a floating-point load or store looks at or writes, as `I.touch`. -/
def ftch (m : A64proof.A) : FA → List (UInt64 × Nat)
  | .ldur big _ n off | .stur big _ n off => [(m.rs n + UInt64.ofInt off, if big then 8 else 4)]
  | _ => []
/-- All that the next step looks at or writes. -/
def tch (code : List UInt32) (base : Nat) (m : A64proof.A) : List (UInt64 × Nat) :=
  mtouch code base m ++ match (fetch code base m.pc.toNat).bind fun w => decodeF w.toNat with | some i => ftch m i | none => []

theorem execF_lay (i : FA) (m : A64proof.A) (h : Off D (ftch m i)) : execF i (m.lay D g) = (execF i m).lay D g := by
  cases i with
  | movXD d n | fcvtzs d n | movWS d n => exact wz_lay { m with pc := m.pc + 4 } _ _
  | ldur big t n off =>
    have q : readZ (A64proof.lay D g m.mem) (m.rs n + UInt64.ofInt off) (if big then 8 else 4) = _ := readZ_lay (h _ List.mem_cons_self)
    show (m.lay D g).setV t ⟨readZ (A64proof.lay D g m.mem) (m.rs n + UInt64.ofInt off) (if big then 8 else 4), 0⟩ = _
    rw [q]; rfl
  | stur big t n off =>
    have q : writeN (A64proof.lay D g m.mem) (m.rs n + UInt64.ofInt off) (m.q t).lo (if big then 8 else 4) = _ := writeN_lay (h _ List.mem_cons_self)
    show ({ m with pc := m.pc + 4, mem := writeN (A64proof.lay D g m.mem) (m.rs n + UInt64.ofInt off) (m.q t).lo (if big then 8 else 4) } : A64proof.A) = _
    rw [q]; rfl
  | _ => rfl

/-- **The same step**, whatever others have written in `D`: the same is asked, and if the answers are the same it comes to the same machine but for `D`. -/
theorem stepK_lay (hκ : ∀ j M, (κ j).put M = M) (e : stepK κ' code base (m, l) = some (m1, l1)) (h : Off D (tch code base m)) (hs : fetch code base m.pc.toNat = some wSvc → nrOkA (m.reg 8) = true)
    (hk : ∀ y, stepK κ code base (m.lay D g, lg) = some y → y.2 ≠ lg → κ' l.length = κ lg.length) :
    ∃ L1, stepK κ code base (m.lay D g, lg) = some (m1.lay D g, L1) ∧ ((l1 = l ∧ L1 = lg) ∨ ∃ a b, l1 = a :: l ∧ L1 = b :: lg) := by
  have h1 : Off D (mtouch code base m) := fun p hp => h p (List.mem_append_left _ hp)
  cases hm : mstep code base m with
  | some m' =>
    rw [stepK_m hm] at e; cases e
    exact ⟨lg, stepK_m (mstep_lay hm h1), .inl ⟨rfl, rfl⟩⟩
  | none =>
    have hm' : mstep code base (m.lay D g) = none := by
      cases q : mstep code base (m.lay D g) with
      | none => rfl
      | some y =>
        have := mstep_lay (g := m.mem) q (by rw [mtouch_lay]; exact h1)
        rw [A.lay_lay, A.lay_self, hm] at this; cases this
    have ne : ∀ (b : KEv), b :: lg ≠ lg := fun b q => absurd (congrArg List.length q) (by simp)
    have fe : fetch code base (m.lay D g).pc.toNat = fetch code base m.pc.toNat := rfl
    unfold stepK at e hk ⊢
    dsimp only at e hk ⊢
    rw [hm] at e; rw [hm'] at hk ⊢
    dsimp only at e hk ⊢
    rw [fe] at hk ⊢
    by_cases c1 : fetch code base m.pc.toNat = some wSvc
    · have n := hs c1
      rw [if_pos ⟨c1, .inl n⟩] at e
      rw [if_pos ⟨c1, .inl (show nrOkA ((m.lay D g).reg 8) = true from n)⟩] at hk ⊢
      cases e
      have k := hk _ rfl (ne _)
      refine ⟨_, congrArg some (Prod.ext ?_ rfl), .inr ⟨_, _, rfl, rfl⟩⟩
      show (m.lay D g).sysret (κ lg.length) = (m.sysret (κ' l.length)).lay D g
      rw [k]; unfold A.sysret A.lay; dsimp only; rw [hκ, hκ]
    rw [if_neg fun q => c1 q.1] at e hk ⊢
    by_cases c2 : fetch code base m.pc.toNat = some (clkW false)
    · rw [if_pos c2] at e hk ⊢; cases e
      have k := hk _ rfl (ne _)
      exact ⟨_, by rw [k]; rfl, .inr ⟨_, _, rfl, rfl⟩⟩
    rw [if_neg c2] at e hk ⊢
    by_cases c3 : fetch code base m.pc.toNat = some (clkW true)
    · rw [if_pos c3] at e hk ⊢; cases e
      have k := hk _ rfl (ne _)
      exact ⟨_, by rw [k]; rfl, .inr ⟨_, _, rfl, rfl⟩⟩
    rw [if_neg c3] at e hk ⊢
    by_cases c4 : fetch code base m.pc.toNat = some wTp
    · rw [if_pos c4] at e hk ⊢; cases e
      exact ⟨_, rfl, .inr ⟨_, _, rfl, rfl⟩⟩
    rw [if_neg c4] at e hk ⊢
    by_cases c5 : fetch code base m.pc.toNat = some wAway
    · rw [if_pos c5] at e hk ⊢; cases e
      have k := hk _ rfl (ne _)
      refine ⟨_, congrArg some (Prod.ext ?_ rfl), .inr ⟨_, _, rfl, rfl⟩⟩
      show (m.lay D g).back (κ lg.length) = (m.back (κ' l.length)).lay D g
      rw [k]; unfold A.back A.lay; dsimp only; rw [hκ, hκ]
    rw [if_neg c5] at e hk ⊢
    by_cases c6 : fetch code base m.pc.toNat = some clkW9
    · rw [if_pos c6] at e hk ⊢; cases e
      have k := hk _ rfl (ne _)
      exact ⟨_, by rw [k]; rfl, .inr ⟨_, _, rfl, rfl⟩⟩
    rw [if_neg c6] at e ⊢
    obtain ⟨i, hi, q⟩ := Option.map_eq_some_iff.mp e
    cases q
    rw [hi]
    exact ⟨lg, congrArg some (Prod.ext (execF_lay i m fun p hp => h p (List.mem_append_right _ (by rw [hi]; exact hp))) rfl), .inl ⟨rfl, rfl⟩⟩

/-- Its step is one of `stepK`, if it is at no LDAXR, STLXR or CLREX. -/
theorem OwnX.stepK {x y : (A64proof.A × List KEv) × UInt64} (h : OwnX κ code base x y) (nx : ∀ i, insAt code base x.1.1 = some i → isEx i = false) (nc : fetch code base x.1.1.pc.toNat ≠ some wClrex) :
    A64proof.stepK κ code base x.1 = some y.1 := by
  cases h with
  | load e => exact absurd (nx _ e) nofun
  | store e _ => exact absurd (nx _ e) nofun
  | fail e => exact absurd (nx _ e) nofun
  | clrex e => exact absurd e nc
  | other e _ => exact e

/-- **The code without the collector's way in**: what steps there has the step in `code`; and there is none at the collector's first word, `a`, or at word 1278, to which that goes. -/
structure Cut (code code' : List UInt32) (base : Nat) (a : UInt64) : Prop where
  same : ∀ {κ : Nat → Ans} {x y : A64proof.A × List KEv}, A64proof.stepK κ code' base x = some y → A64proof.stepK κ code base x = some y
  no : ∀ {κ : Nat → Ans} {x : A64proof.A × List KEv}, x.1.pc = a ∨ x.1.pc = UInt64.ofNat (a.toNat + 4 + 4 * 1278) → A64proof.stepK κ code' base x = none

/-- `code` with the words `ks` blanked. -/
def blanks (code : List UInt32) (ks : List Nat) : List UInt32 := ks.foldl blank code
theorem step_blanks {x y : A64proof.A × List KEv} : ∀ {ks : List Nat} {code : List UInt32}, (∀ k ∈ ks, k < code.length ∧ code[k]? ≠ some wLit17) → A64proof.stepK κ (blanks code ks) base x = some y →
    A64proof.stepK κ code base x = some y ∧ ∀ k ∈ ks, x.1.pc.toNat ≠ base + 4 * k
  | [], _, _, e => ⟨e, fun _ h => by cases h⟩
  | k :: ks, code, h, e => by
    have len : (blank code k).length = code.length := List.length_set ..
    obtain ⟨e1, h1⟩ := step_blanks (ks := ks) (code := blank code k) (fun k' hk' => ⟨by rw [len]; exact (h k' (List.mem_cons_of_mem _ hk')).1, by
      by_cases c : k' = k
      · subst c; unfold blank; rw [List.getElem?_set_self (h _ List.mem_cons_self).1]; exact fun q => absurd (Option.some.inj q) (by unfold wLit17; decide)
      · unfold blank; rw [List.getElem?_set_ne (Ne.symm c)]; exact (h k' (List.mem_cons_of_mem _ hk')).2⟩) e
    have n : x.1.pc.toNat ≠ base + 4 * k := fun q => by
      have := step_blank0 (κ := κ) (code := code) (base := base) (m := x.1) (l := x.2) (h k List.mem_cons_self).1 q
      rw [show A64proof.stepK κ (blank code k) base x = A64proof.stepK κ (blank code k) base (x.1, x.2) from rfl, this] at e1; cases e1
    refine ⟨?_, fun k' hk' => (List.mem_cons.mp hk').elim (fun q => q ▸ n) (h1 k')⟩
    rw [← step_blank (m := x.1) (l := x.2) (h k List.mem_cons_self).1 (h k List.mem_cons_self).2 n]; exact e1

/-- With those two words blanked it is so, and with whatever others: the first words of traps that are one step (`trapT`). -/
theorem cut_blank {k : Nat} {ks : List Nat} {a : UInt64} (ha : a.toNat = base + 4 * k) (hb : base + 4 * (k + 1279) < 2 ^ 64) (h : ∀ i ∈ k :: (k + 1279) :: ks, i < code.length ∧ code[i]? ≠ some wLit17) :
    Cut code (blanks code (k :: (k + 1279) :: ks)) base a :=
  ⟨fun e => (step_blanks h e).1, fun {κ x} q => by
    cases e : A64proof.stepK κ (blanks code (k :: (k + 1279) :: ks)) base x with
    | none => rfl
    | some y =>
      have n := (step_blanks h e).2
      rcases q with q | q
      · exact absurd (by rw [q]; exact ha) (n k List.mem_cons_self)
      · exact absurd (by rw [q, UInt64.toNat_ofNat', ha]; omega) (n (k + 1279) (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- `pc` is at the first word of a trap that is one step in the code `code'`. -/
def Tp (code' : List UInt32) (base : Nat) (pc : UInt64) (out : Bool) : Prop := ∃ i, pc.toNat = base + 4 * i ∧ trapT out <+: code'.drop i
/-- There that code has no step. -/
theorem Tp.no {out : Bool} (h : Tp code' base m.pc out) : A64proof.stepK κ code' base (m, l) = none := by
  obtain ⟨i, e, t, et⟩ := h
  have w : code'[i]? = some 0 := by
    have := congrArg (·[0]?) et
    simp only [trapT, List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
    exact this.symm
  obtain ⟨hi, w'⟩ := List.getElem?_eq_some_iff.mp w
  have q := step_blank0 (κ := κ) (code := code') (base := base) (m := m) (l := l) hi e
  have b : blank code' i = code' := by unfold blank; rw [← w']; exact List.set_getElem_self hi
  rwa [b] at q
end
end A64proof.Gcr
