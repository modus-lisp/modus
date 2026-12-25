import A64proof.Proofs.SymFrm
import A64proof.SymImg

/-!
# A run of `Sym` is a run

`run_sound`: what `run` finds is a run (`Runs`) of the program that has the table's instructions, for all words with the facts, when what `run` wrote
down holds and there is the stack it asks for.
-/
namespace A64proof
namespace Sym
open Mvmproof

variable {ρ : Nat → UInt64} {F : List (C × Bool)} {V : Env} {P : Prog} {M : Nat → UInt8} {K : Nat → Bool} {B : Act} {s : Sy}

/-! ## Whole runs -/

theorem range_get {g : Nat → Option E} {r : Nat} {e : E} (h : ((((List.range 20).map g))[r]?).join = some e) : g r = some e := by
  rw [List.getElem?_map] at h
  by_cases hr : r < 20
  · rw [List.getElem?_range hr] at h; exact h
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem Rel.goIn (h : Rel ρ M s B K) : Rel ρ M s.goIn (B.goIn B.stack) (kIn K) where
  regs := ⟨by simp [Sy.goIn], fun r e he => by
    have := range_get (g := fun r => if 9 ≤ r ∧ r ≤ 15 then none else s.get r) he
    split at this
    · cases this
    · rename_i hr
      obtain ⟨g1, g2, g3⟩ := h.get this
      have hr' : ¬ (9 ≤ r ∧ r ≤ 15) := hr
      refine ⟨by simp only [kIn, g2, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega, ?_⟩
      show inReg B.s.reg r = _
      unfold inReg; rw [if_neg hr']; exact g3⟩
  cc := fun c h => by cases h
  stl := rfl
  st := fun i e h => by simp [Sy.goIn] at h
  sl := fun i e h => by cases h
  mem := h.mem
  hd := rfl

theorem Rel.back (h : Rel ρ M s B K) {r : Sy} {t : S} {Kt : Nat → Bool} (hr : Regs ρ r.reg t.reg Kt) (hm : t.mem = mems ρ M r.mem) :
    Rel ρ M (s.back r) (backA B t B.w) (kBack K Kt) where
  regs := ⟨by simp [Sy.back], fun q e he => by
    have := range_get (g := fun q => if 4 ≤ q ∧ q ≤ 15 then s.get q else if 16 ≤ q then r.get q else none) he
    simp only [backA, kBack]
    split at this
    · rename_i hq
      obtain ⟨g1, g2, g3⟩ := h.get this
      rw [if_pos hq, if_pos hq]; exact ⟨g2, g3⟩
    · rename_i hq; split at this
      · rename_i hq'
        rw [if_neg hq, if_neg hq, if_pos hq']; exact hr.2 q e this
      · cases this⟩
  cc := fun c h => by cases h
  stl := h.stl
  st := h.st
  sl := h.sl
  mem := hm
  hd := h.hd

theorem run_pad {T : Tbl} (hT : Has P T) {fuel f pc : Nat} {s : Sy} {x} (h : run T F fuel f pc s = some x) : P.pad f = none := by
  cases fuel with
  | zero => cases h
  | succ fuel =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i hat
      obtain ⟨_, _, _, hp, _⟩ := hT _ _ _ _ hat
      exact hp

theorem run_sound {T : Tbl} (hF : Facts F ρ) (hT : Has P T) (hfs : ρ fsI = V.fs) (hst : ρ stI = readZ M stopFlag 4) : ∀ (fuel f pc : Nat) (s : Sy) (B : Act) (K : Nat → Bool) (z : Nat) (r : Sy) (obs : List Ob) (need : Nat),
    run T F fuel f pc s = some (r, obs, need) → Rel ρ M s B K → tpOf V B.w = V.fs → (∀ x ∈ obs, x.holds V ρ) → need ≤ z →
    ∃ t Kt, Runs V P f pc z B K (.ret t Kt B.w) ∧ Regs ρ r.reg t.reg Kt ∧ t.mem = mems ρ M r.mem := by
  intro fuel
  induction fuel with
  | zero => intro f pc s B K z r obs need h; cases h
  | succ fuel ih =>
    intro f pc s B K z r obs need hr h htp hob hz
    simp only [run] at hr
    split at hr
    · cases hr
    · rename_i n i hat
      obtain ⟨Fn, hf, hn, hpad, hi⟩ := hT _ _ _ _ hat
      -- an instruction, and the run after it
      have go : ∀ {s' : Sy} {obs' obs : List Ob} {pc' need : Nat} {B' : Act} {K' : Nat → Bool}, (∀ x ∈ obs, x.holds V ρ) → need ≤ z →
          (match run T F fuel f pc' s' with
            | some (r, obs'', z) => some (r, obs' ++ obs'', max (112 + localsOf n + 16 * s.st.length + 16) z)
            | none => none) = some (r, obs, need) →
          ((∀ x ∈ obs', x.holds V ρ) → Rel ρ M s' B' K') → B'.w = B.w →
          ∃ t Kt, (Fits Fn.n B.stack.length z ∧ Runs V P f pc' z B' K' (.ret t Kt B.w)) ∧ Regs ρ r.reg t.reg Kt ∧ t.mem = mems ρ M r.mem := by
        intro s' obs' obs pc' need B' K' hob hz hr h' hw
        split at hr
        · rename_i r' o'' z' hr'
          cases hr
          obtain ⟨t, Kt, a, b, c⟩ := ih f pc' s' B' K' z _ _ _ hr' (h' fun x hx => hob x (List.mem_append_left _ hx)) (by rw [hw]; exact htp)
            (fun x hx => hob x (List.mem_append_right _ hx)) (Nat.le_trans (Nat.le_max_right _ _) hz)
          refine ⟨t, Kt, ⟨?_, hw ▸ a⟩, b, c⟩
          have := Nat.le_trans (Nat.le_max_left _ _) hz
          unfold Fits; rw [hn, ← h.stl]; exact this
        · cases hr
      have obl : ∀ {s' : Sy} {obs' : List Ob} {pc' : Nat},
          (match run T F fuel f pc' s' with
            | some (r, obs'', z) => some (r, obs' ++ obs'', max (112 + localsOf n + 16 * s.st.length + 16) z)
            | none => none) = some (r, obs, need) → ∀ x ∈ obs', x.holds V ρ := by
        intro s' obs' pc' hr
        split at hr
        · cases hr; exact fun x hx => hob x (List.mem_append_left _ hx)
        · cases hr
      split at hr
      · -- op
        split at hr
        · rename_i s' obs' ho
          obtain ⟨B', K', h', hw, g⟩ := op_sound (V := V) (P := P) (n := n) hF h ho (obl hr)
          obtain ⟨t, Kt, ⟨a1, a2⟩, b, c⟩ := go hob hz hr (fun _ => h') hw
          exact ⟨t, Kt, g hf hn a1 hi a2, b, c⟩
        · cases hr
      · -- a branch
        split at hr
        · rename_i s' ho
          obtain ⟨t', e1, e2, e3, e4, e5, h'⟩ := br_sound hF h ho
          obtain ⟨t, Kt, ⟨a1, a2⟩, b, c⟩ := go hob hz hr (fun _ => h') rfl
          exact ⟨t, Kt, .brJump hf a1 hi e2 e3 e4 e1 (by rw [e5]; exact a2), b, c⟩
        · rename_i s' ho
          obtain ⟨t', e1, e2, e3, e4, e5, h'⟩ := br_sound hF h ho
          obtain ⟨t, Kt, ⟨a1, a2⟩, b, c⟩ := go hob hz hr (fun _ => h') rfl
          exact ⟨t, Kt, .brNext hf a1 hi e2 e3 e4 e1 (by rw [e5]; exact a2), b, c⟩
        · cases hr
      · -- a bounds check
        split at hr
        · rename_i x d a _ _ _ k d' l obs' hx hv
          split at hr
          · rename_i g
            obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
            have hd' : d' = d := by
              simp only [val, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨_, _, rfl, _⟩ := hv; rfl
            subst hd'
            have q := val_sound hF h hv g4 (obl hr)
            obtain ⟨q1, q2, q3⟩ := h.get hx
            obtain ⟨t, Kt, ⟨a1, a2⟩, b, c⟩ := go (B' := { B with s := { B.s.set d' ((E.k l).ev ρ) with cc := none, v := none } }) (K' := kill K d') hob hz hr
              (fun _ => h.next (h.regs.set g4 fun e he => by cases he; rfl) (fun c h => by cases h) h.mem) rfl
            exact ⟨t, Kt, .bchkOn hf a1 hi q1 ⟨g2, g3⟩ q2 q.can q.st (by rw [q3]; simpa [S.set, upd, E.ev] using g6) (by rw [q.ka]; exact a2), b, c⟩
          · cases hr
        · cases hr
      · -- the frame
        split at hr
        · rename_i s' ho
          obtain ⟨B', K', h', hw, g⟩ := frm_sound (V := V) (P := P) h ho
          obtain ⟨t, Kt, ⟨a1, a2⟩, b, c⟩ := go hob hz hr (fun _ => h') hw
          exact ⟨t, Kt, g hf hn a1 hi a2, b, c⟩
        · cases hr
      · split at hr
        · rename_i s' obs' ho
          obtain ⟨B', K', h', hw, g⟩ := ext_sound (V := V) (P := P) (n := n) hF hfs hst htp h ho (obl hr)
          obtain ⟨t, Kt, ⟨a1, a2⟩, b, c⟩ := go hob hz hr (fun _ => h') hw
          exact ⟨t, Kt, g hf hn a1 hi a2, b, c⟩
        · cases hr
      · -- a call
        rename_i g
        split at hr
        · rename_i t obs1 z1 h1
          split at hr
          · rename_i r' obs' z' h2
            cases hr
            have ho1 : ∀ x ∈ obs1, x.holds V ρ := by
              split at h2
              · cases h2; exact fun x hx => hob x (List.mem_append_left _ hx)
              · cases h2
            obtain ⟨t1, K1, a, b, c⟩ := ih g 0 s.goIn (B.goIn B.stack) (kIn K) (down Fn.n B.stack.length z) _ _ _ h1 h.goIn htp ho1 (by
              have := Nat.le_trans (Nat.le_max_left _ _) hz
              unfold down; rw [hn, ← h.stl]; omega)
            obtain ⟨t2, K2, ⟨a1, a2⟩, b', c'⟩ := go hob (Nat.le_trans (Nat.le_max_right _ _) hz) h2 (fun _ => h.back b c) rfl
            exact ⟨t2, K2, .call hf a1 hi (run_pad hT h1) a a2, b', c'⟩
          · cases hr
        · cases hr
      · cases hr
        refine ⟨B.s, K, .ret hf ?_ hi h.hd, h.regs, h.mem⟩
        unfold Fits; rw [hn, ← h.stl]; exact hz
      · cases hr

end Sym
end A64proof
