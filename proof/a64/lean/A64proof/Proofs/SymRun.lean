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

theorem over_sound (hF : Facts F ρ) (hfs : ρ fsI = V.fs) (h : Rel ρ M s B K) {G : Option Nat} {o : XOp} {d g : Nat} {s1 : Sy} (ho : over F G s o = some (d, g, s1)) :
    ∃ a b off, o = .chk true d a b off ∧ G = some g ∧ d < 20 ∧ o.ok ∧ K a = false ∧ K b = false ∧ ¬ o.pre B.s ∧
      Rel ρ M s1 ((genU V B a b).goIn (none :: none :: B.stack)) (kIn (kGen K)) := by
  unfold over at ho; split at ho
  · rename_i d' a b off
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨g', hg, x, hx, y, hy, c, hc, ho⟩ := ho
    split at ho
    · rename_i hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨rfl, hd1, hd2⟩ := hd
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl⟩ := ho
      obtain ⟨g1, g2, g3⟩ := h.get hx; obtain ⟨n1, n2, n3⟩ := h.get hy
      have hc := dec_sound hF hc
      refine ⟨a, b, off, rfl, hg, hd1, ⟨hd1, g1, n1, hd2⟩, g2, n2, ?_, ⟨by simp, fun r e he => ?_⟩, fun c h => (by cases h), rfl, fun i e h => (by simp at h), fun i e h => (by cases h), ?_, rfl⟩
      · simp only [XOp.pre, g3, n3]
        intro q
        have q : subOv (x.ev ρ) (y.ev ρ) = false := q
        have hc : subOv (x.ev ρ) (y.ev ρ) = true := hc
        rw [q] at hc; cases hc
      · have := range_get (g := fun r => if r = 0 then some x else if r = 1 then some y else if 9 ≤ r ∧ r ≤ 16 then none else s.get r) he
        show kIn (kGen K) r = false ∧ inReg (fun v => if v = 0 then B.s.reg a else if v = 1 then B.s.reg b else B.s.reg v) r = _
        unfold kIn kGen inReg
        by_cases r0 : r = 0
        · subst r0; cases this; exact ⟨rfl, g3⟩
        · by_cases r1 : r = 1
          · subst r1; cases this; exact ⟨rfl, n3⟩
          · simp only [r0, r1, if_false] at this
            split at this
            · cases this
            · rename_i hr
              obtain ⟨_, q2, q3⟩ := h.get this
              have h16 : r ≠ 16 := by omega
              have h9 : ¬ (9 ≤ r ∧ r ≤ 15) := by omega
              refine ⟨?_, by rw [if_neg h9]; simp only [r0, r1, if_false]; exact q3⟩
              rw [if_neg (by omega), if_neg h16, q2, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
      · show writeN B.s.mem (V.fs + nargsA) 2 4 = writeN (mems ρ M s.mem) (ρ fsI + nargsA) 2 4
        rw [hfs, h.mem]
    · cases ho
  · cases ho

theorem got_sound (h : Rel ρ M s B K) {r : Sy} {t : S} {Kt : Nat → Bool} (hr : Regs ρ r.reg t.reg Kt) (hm : t.mem = mems ρ M r.mem) {d : Nat} (hd : d < 20) :
    Rel ρ M (s.got r d) (gotA B d t B.w) (kGot K Kt d) where
  regs := by
    refine Regs.set (g := fun v => if v ≤ 16 then B.s.reg v else t.reg v) (K := fun v => if v ≤ 16 then K v else Kt v) ⟨by simp, fun q e he => ?_⟩ hd fun e he => (hr.2 16 e he).2
    have := range_get (g := fun q => if q ≤ 16 then s.get q else r.get q) he
    simp only
    split at this
    · rename_i hq; rw [if_pos hq, if_pos hq]; exact (h.get this).2
    · rename_i hq; rw [if_neg hq, if_neg hq]; exact hr.2 q e this
  cc := fun c h => by cases h
  stl := h.stl
  st := h.st
  sl := h.sl
  mem := hm
  hd := h.hd

theorem run_pad {T : Tbl} {G : Option Nat} (hT : Has P T) {fuel f pc : Nat} {s : Sy} {x} (h : run T F G fuel f pc s = some x) : P.pad f = none := by
  cases fuel with
  | zero => cases h
  | succ fuel =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i hat
      obtain ⟨_, _, _, hp, _⟩ := hT _ _ _ _ hat
      exact hp

theorem run_sound {T : Tbl} {G : Option Nat} (hF : Facts F ρ) (hT : Has P T) (hG : ∀ g, G = some g → P.gen .sub = some g) (hfs : ρ fsI = V.fs) (hst : ρ stI = readZ M stopFlag 4) : ∀ (fuel f pc : Nat) (s : Sy) (B : Act) (K : Nat → Bool) (z : Nat) (r : Sy) (obs : List Ob) (need : Nat),
    run T F G fuel f pc s = some (r, obs, need) → Rel ρ M s B K → tpOf V B.w = V.fs → (∀ x ∈ obs, x.holds V ρ) → need ≤ z →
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
          (match run T F G fuel f pc' s' with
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
          (match run T F G fuel f pc' s' with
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
          obtain ⟨B', K', h', hw, g⟩ := op_sound (V := V) (P := P) (n := n) hF htp h ho (obl hr)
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
        · -- a checked difference that overflows
          split at hr
          · rename_i d g s1 hov
            split at hr
            · rename_i t obs1 z1 h1
              split at hr
              · rename_i e16 r' obs' z' h16 h2
                cases hr
                have ho1 : ∀ x ∈ Ob.own (.x fsI) nargsA 4 :: obs1, x.holds V ρ := by
                  split at h2
                  · cases h2; exact fun x hx => hob x (List.mem_append_left _ hx)
                  · cases h2
                obtain ⟨a, b, off, rfl, eg, hd, hok, ka, kb, hpre, h1'⟩ := over_sound (V := V) hF hfs h hov
                have hz1 := Nat.le_trans (Nat.le_max_left _ _) hz
                obtain ⟨t1, K1, a', b', c'⟩ := ih g 0 s1 _ _ (down Fn.n (2 + B.stack.length) z) _ _ _ h1 h1' htp (fun x hx => ho1 x (List.mem_cons_of_mem _ hx)) (by
                  unfold down; rw [hn, ← h.stl]; omega)
                obtain ⟨t2, K2, ⟨a1, a2⟩, b2, c2⟩ := go hob (Nat.le_trans (Nat.le_max_right _ _) hz) h2 (fun _ => got_sound h b' c' hd) rfl
                refine ⟨t2, K2, .slow hf a1 ⟨hi, ⟨.sub, rfl, hG g eg⟩, hok, ?_, htp, fun i hi => ?_, ka, kb, hpre⟩ a' (b'.2 16 _ h16).1 a2, b2, c2⟩
                · unfold Fits; rw [hn, ← h.stl]; omega
                · have := ho1 _ (List.mem_cons_self ..) i hi
                  simp only [E.ev, hfs] at this; exact this
              · cases hr
            · cases hr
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
