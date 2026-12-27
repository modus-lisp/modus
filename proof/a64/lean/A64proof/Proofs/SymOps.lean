import A64proof.Proofs.SymE

/-!
# The plain instructions of `Sym`

`Rel`: the machine's words are what the expressions say, where there is an expression.  `op_sound`: an instruction keeps it so.
-/
namespace A64proof
namespace Sym
open Mvmproof

variable {ρ : Nat → UInt64} {F : List (C × Bool)} {V : Env} {P : Prog} {M : Nat → UInt8} {K : Nat → Bool} {B : Act} {s : Sy}

/-- The registers are what `l` says. -/
def Regs (ρ : Nat → UInt64) (l : List (Option E)) (g : Nat → UInt64) (K : Nat → Bool) : Prop :=
  l.length = 20 ∧ ∀ r e, (l[r]?).join = some e → K r = false ∧ g r = e.ev ρ

theorem Regs.lt {l : List (Option E)} {g} (h : Regs ρ l g K) {r e} (hr : (l[r]?).join = some e) : r < 20 := by
  rw [← h.1]
  refine Nat.lt_of_not_le fun hl => ?_
  rw [List.getElem?_eq_none hl] at hr; cases hr

theorem set_get {l : List (Option E)} (hl : l.length = 20) {d : Nat} (hd : d < 20) (v : Option E) (r : Nat) :
    (((l.set (other d) none).set d v)[r]?).join = if r = d then v else if r = other d then none else (l[r]?).join := by
  rw [List.getElem?_set, List.getElem?_set, List.length_set]
  by_cases h1 : r = d
  · subst h1; simp [hl, hd]
  · rw [if_neg (Ne.symm h1), if_neg h1]
    by_cases h2 : r = other d
    · subst h2; simp; split <;> rfl
    · rw [if_neg (Ne.symm h2), if_neg h2]

theorem Regs.set {l : List (Option E)} {g} (h : Regs ρ l g K) {d : Nat} (hd : d < 20) {v : Option E} {w : UInt64} (hv : ∀ e, v = some e → w = e.ev ρ) :
    Regs ρ ((l.set (other d) none).set d v) (upd g d w) (kill K d) := by
  refine ⟨by simp [h.1], fun r e he => ?_⟩
  rw [set_get h.1 hd] at he
  unfold upd kill
  split at he
  · rename_i e1; rw [if_pos e1, if_pos e1]; exact ⟨rfl, hv _ he⟩
  · rename_i e1; split at he
    · cases he
    · rename_i e2; rw [if_neg e1, if_neg e1, if_neg e2]; exact h.2 r e he

theorem Regs.setU {l : List (Option E)} {g} (h : Regs ρ l g K) {d : Nat} (hd : d < 20) : Regs ρ ((l.set (other d) none).set d none) g (kU K d) := by
  refine ⟨by simp [h.1], fun r e he => ?_⟩
  rw [set_get h.1 hd] at he
  split at he
  · cases he
  · rename_i e1; split at he
    · cases he
    · rename_i e2; unfold kU
      have := h.2 r e he
      exact ⟨by simp [e1, e2, this.1], this.2⟩

structure Rel (ρ : Nat → UInt64) (M : Nat → UInt8) (s : Sy) (B : Act) (K : Nat → Bool) : Prop where
  regs : Regs ρ s.reg B.s.reg K
  cc : ∀ c, s.cc = some c → B.s.cc = some ⟨c.1.ev ρ, c.2.ev ρ⟩
  stl : s.st.length = B.stack.length
  st : ∀ (i : Nat) (e : E), s.st[i]? = some (some e) → B.stack[i]? = some (some (e.ev ρ))
  sl : ∀ (i : Nat) (e : E), slotOf s.sl i = some e → B.slot i = some (e.ev ρ)
  mem : B.s.mem = mems ρ M s.mem
  hd : B.hd = B.hd0

theorem Rel.get (h : Rel ρ M s B K) {r e} (hr : s.get r = some e) : r < 20 ∧ K r = false ∧ B.s.reg r = e.ev ρ :=
  ⟨h.regs.lt hr, h.regs.2 r e hr⟩

/-- An instruction that changes registers, flags and memory at most. -/
theorem Rel.next (h : Rel ρ M s B K) {l cc m} {t : S} {K' : Nat → Bool} (hr : Regs ρ l t.reg K') (hc : ∀ c, cc = some c → t.cc = some ⟨c.1.ev ρ, c.2.ev ρ⟩)
    (hm : t.mem = mems ρ M m) : Rel ρ M { s with reg := l, cc := cc, mem := m } { B with s := t } K' :=
  ⟨hr, hc, h.stl, h.st, h.sl, hm, h.hd⟩

theorem kAfter_d {o : Op} {d : Nat} (hd : defs o = [d]) (ha : aliasMov o = false) : kAfter o K = kill K d := by
  funext v
  simp only [kAfter, kdef, kO, hd, ha, List.mem_singleton]
  unfold kill
  by_cases h1 : v = d
  · simp [h1]
  · by_cases h2 : v = other d
    · simp [h2]
    · simp [h1, h2]
theorem kAfter_0 {o : Op} (hd : defs o = []) : kAfter o K = K := by
  funext v; simp [kAfter, kdef, kO, hd]

theorem canP {o : Op} {t : S} (ok : o.ok) (cov : Covered o = true) (us : ∀ v ∈ uses o, K v = false) (hr : Mvmproof.reads t o = [])
    (hw : Mvmproof.writes t o = []) (ha : InAlloc o = false) (hc : InCheck o = false) : Can V K t o :=
  ⟨ok, cov, us, (by rw [hr]; intro p hp; cases hp), (by rw [hw]; intro p hp; cases hp), (by rw [ha]; intro h; cases h), (by rw [hc]; intro h; cases h)⟩

/-- What `val` says of an instruction. -/
structure Val (ρ : Nat → UInt64) (V : Env) (B : Act) (K : Nat → Bool) (o : Op) (d : Nat) (v : E) : Prop where
  st : step B.s o = .next { (B.s.set d (v.ev ρ)) with cc := match o with | .li .. | .objRef .. | .car .. | .cdr .. => B.s.cc | _ => none, v := match o with | .li .. | .objRef .. | .car .. | .cdr .. => B.s.v | _ => none }
  can : Can V K B.s o
  nop : pairOf B.s.reg o = none
  bar : InBarrier o = false
  alc : InAlloc o = false
  ka : kAfter o K = kill K d

theorem word_sound (h : Rel ρ M s B K) {a : E} {v : E} {obs : List Ob} (hw : s.word a = some (v, obs)) (hob : ∀ x ∈ obs, x.holds V ρ) :
    read64 B.s.mem (a.ev ρ) = v.ev ρ ∧ ∀ i : Nat, i < 8 → V.O (a.ev ρ + i.toUInt64) := by
  simp only [Sy.word, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨⟨v', l⟩, h1, rfl, rfl⟩ := hw
  have := rd8 (M := M) h1 fun x hx => hob x (List.mem_cons_of_mem _ hx)
  rw [ev_split, Mvmproof.readZ_8] at this
  refine ⟨h.mem ▸ this, fun i hi => ?_⟩
  have := hob _ (List.mem_cons_self ..) i hi
  rwa [ev_split] at this

theorem hdr_sound (hF : Facts F ρ) (h : Rel ρ M s B K) {r : Nat} {f : UInt64 → UInt64} {v : E} {obs : List Ob} (hw : s.hdr F r f = some (v, obs))
    (hob : ∀ x ∈ obs, x.holds V ρ) : (r < 20 ∧ K r = false) ∧ (if isObj (B.s.reg r) then f (header B.s.mem (B.s.reg r)) else 0) = v.ev ρ ∧
      ∀ p ∈ (if isObj (B.s.reg r) then [(B.s.reg r - 9, 8)] else []), ∀ i : Nat, i < p.2 → V.O (p.1 + i.toUInt64) := by
  simp only [Sy.hdr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
  obtain ⟨e, he, b, hb, hw⟩ := hw
  obtain ⟨g1, g2, g3⟩ := h.get he
  have hb := dec_sound hF hb
  simp only [C.ev] at hb
  refine ⟨⟨g1, g2⟩, ?_⟩
  rw [g3, hb]
  cases b with
  | false => cases hw; exact ⟨rfl, fun p hp => by cases hp⟩
  | true =>
    simp only [if_true, Option.bind_eq_some_iff] at hw
    obtain ⟨⟨w, o⟩, h1, h2⟩ := hw
    simp only at h2; split at h2
    · cases h2
      have := word_sound h h1 hob
      rw [ev_plus, show e.ev ρ + (0 - 9) = e.ev ρ - 9 from by rw [UInt64.zero_sub, ← UInt64.sub_eq_add_neg]] at this
      refine ⟨by simp only [if_true, header, this.1]; rfl, fun p hp => ?_⟩
      simp only [if_true, List.mem_singleton] at hp; subst hp; exact this.2
    · cases h2

theorem val_sound (hF : Facts F ρ) (h : Rel ρ M s B K) {o : Op} {d : Nat} {v : E} {obs : List Ob} (hv : val F s o = some (d, v, obs)) (hd : d < 20)
    (hob : ∀ x ∈ obs, x.holds V ρ) : Val ρ V B K o d v := by
  unfold val at hv
  split at hv
  case h_1 => cases hv; exact ⟨rfl, canP hd rfl (fun v hv => by cases hv) rfl rfl rfl rfl, rfl, rfl, rfl, kAfter_d rfl rfl⟩
  case h_17 d' a =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨n, hn, x, hx, b, hb, hv⟩ := hv
    obtain ⟨g1, g2, g3⟩ := h.get hx
    obtain ⟨n1, n2, n3⟩ := h.get hn
    have hb := dec_sound hF hb
    simp only [C.ev] at hb
    split at hv
    · rename_i h19; cases hv
      refine ⟨?_, canP ⟨hd, g1, h19⟩ rfl (by simp [uses, g2, n2]) rfl rfl rfl rfl, rfl, rfl, rfl, kAfter_d rfl rfl⟩
      simp only [step, S.clobber, S.set, g3, n3, hb]
      cases b <;> rfl
    · cases hv
  case h_15 d' a =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨n, hn, x, hx, b, hb, hv⟩ := hv
    obtain ⟨g1, g2, g3⟩ := h.get hx
    obtain ⟨n1, n2, n3⟩ := h.get hn
    have hb := dec_sound hF hb
    simp only [C.ev] at hb
    split at hv
    · rename_i h19; cases hv
      refine ⟨?_, canP ⟨hd, g1, h19⟩ rfl (by simp [uses, g2, n2]) rfl rfl rfl rfl, rfl, rfl, rfl, kAfter_d rfl rfl⟩
      simp only [step, S.clobber, S.set, g3, n3, hb]
      cases b <;> rfl
    · cases hv
  case h_10 d' a =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := hv
    obtain ⟨g1, g2, g3⟩ := h.get hx
    refine ⟨?_, canP ⟨hd, g1⟩ rfl (by simp [uses, g2]) rfl rfl rfl rfl, rfl, rfl, rfl, kAfter_d rfl rfl⟩
    rw [ev_mkSub, ← g3]; rfl
  case h_11 d' =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := hv
    obtain ⟨g1, g2, g3⟩ := h.get hx
    refine ⟨?_, canP g1 rfl (by simp [uses, g2]) rfl rfl rfl rfl, rfl, rfl, rfl, kAfter_d rfl rfl⟩
    rw [ev_plus, ← g3]; rfl
  case h_12 d' =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := hv
    obtain ⟨g1, g2, g3⟩ := h.get hx
    refine ⟨?_, canP g1 rfl (by simp [uses, g2]) rfl rfl rfl rfl, rfl, rfl, rfl, kAfter_d rfl rfl⟩
    rw [ev_plus, ← g3, UInt64.zero_sub, ← UInt64.sub_eq_add_neg]; rfl
  case h_13 d' a =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨x, hx, ⟨v', o'⟩, h1, rfl, rfl, rfl⟩ := hv
    obtain ⟨g1, g2, g3⟩ := h.get hx
    have w := word_sound h h1 hob
    rw [ev_plus, ← g3, UInt64.zero_sub, ← UInt64.sub_eq_add_neg] at w
    refine ⟨?_, ⟨⟨hd, g1⟩, rfl, by simp [uses, g2], fun p hp => ?_, fun p hp => (by cases hp), fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl, rfl, kAfter_d rfl rfl⟩
    · simp only [step, S.set]; rw [w.1]
    · simp only [Mvmproof.reads, List.mem_singleton] at hp; subst hp; exact w.2
  case h_14 d' a =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨x, hx, ⟨v', o'⟩, h1, rfl, rfl, rfl⟩ := hv
    obtain ⟨g1, g2, g3⟩ := h.get hx
    have w := word_sound h h1 hob
    rw [ev_plus, ← g3] at w
    refine ⟨?_, ⟨⟨hd, g1⟩, rfl, by simp [uses, g2], fun p hp => ?_, fun p hp => (by cases hp), fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl, rfl, kAfter_d rfl rfl⟩
    · simp only [step, S.set]; rw [w.1]
    · simp only [Mvmproof.reads, List.mem_singleton] at hp; subst hp; exact w.2
  case h_18 d' a i =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨j, hj, hv⟩ := hv
    split at hv
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨x, hx, ⟨v', o'⟩, h1, rfl, rfl, rfl⟩ := hv
      rename_i j
      obtain ⟨g1, g2, g3⟩ := h.get hx
      obtain ⟨n1, n2, n3⟩ := h.get hj
      have ea : B.s.reg a + (B.s.reg i <<< (2 : UInt64)) + 7 = x.ev ρ + ((j <<< (2 : UInt64)) + 7) := by rw [g3, n3]; exact UInt64.add_assoc _ _ _
      have w := word_sound h h1 hob
      rw [ev_plus, ← ea] at w
      refine ⟨?_, ⟨⟨hd, g1, n1⟩, rfl, by simp [uses, g2, n2], fun p hp => ?_, fun p hp => (by cases hp), fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl, rfl, kAfter_d rfl rfl⟩
      · simp only [step, S.clobber, S.set]; rw [w.1]
      · simp only [Mvmproof.reads, List.mem_singleton] at hp; subst hp; exact w.2
    · cases hv
  case h_19 d' a i =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, ⟨v', o'⟩, h1, hv⟩ := hv
    split at hv
    · rename_i hi
      cases hv
      obtain ⟨g1, g2, g3⟩ := h.get hx
      have w := word_sound h h1 hob
      rw [ev_plus, ← g3] at w
      refine ⟨?_, ⟨⟨hd, g1, hi⟩, rfl, by simp [uses, g2], fun p hp => ?_, fun p hp => (by cases hp), fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl, rfl, kAfter_d rfl rfl⟩
      · simp only [step, S.set]; rw [w.1]
      · simp only [Mvmproof.reads, List.mem_singleton] at hp; subst hp; exact w.2
    · cases hv
  case h_20 d' a =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨⟨v', o'⟩, h1, rfl, rfl, rfl⟩ := hv
    obtain ⟨g, e, r⟩ := hdr_sound hF h h1 hob
    refine ⟨?_, ⟨⟨hd, g.1⟩, rfl, by simp [uses, g.2], r, fun p hp => (by cases hp), fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl, rfl, kAfter_d rfl rfl⟩
    simp only [step, S.clobber, S.set]; rw [e]
  case h_21 d' a =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨⟨v', o'⟩, h1, rfl, rfl, rfl⟩ := hv
    obtain ⟨g, e, r⟩ := hdr_sound hF h h1 hob
    refine ⟨?_, ⟨⟨hd, g.1⟩, rfl, by simp [uses, g.2], r, fun p hp => (by cases hp), fun h => (by cases h), fun h => (by cases h)⟩, rfl, rfl, rfl, kAfter_d rfl rfl⟩
    simp only [step, S.clobber, S.set]; rw [e]
  case h_22 => cases hv
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hv
    first
    | obtain ⟨x, hx, y, hy, rfl, rfl, rfl⟩ := hv
      obtain ⟨g1, g2, g3⟩ := h.get hx
      obtain ⟨n1, n2, n3⟩ := h.get hy
      refine ⟨?_, canP ⟨hd, g1, n1⟩ rfl (by simp [uses, g2, n2]) rfl rfl rfl rfl, rfl, rfl, rfl, kAfter_d rfl rfl⟩
      first
      | rw [ev_mkAdd, ← g3, ← n3]; rfl
      | rw [ev_mkSub, ← g3, ← n3]; rfl
      | rw [ev_mk2 (fun _ _ => rfl), ← g3, ← n3]; rfl
    | obtain ⟨x, hx, rfl, rfl, rfl⟩ := hv
      obtain ⟨g1, g2, g3⟩ := h.get hx
      refine ⟨?_, canP ⟨hd, g1⟩ rfl (by simp [uses, g2]) rfl rfl rfl rfl, rfl, rfl, rfl, kAfter_d rfl rfl⟩
      rw [ev_mk1 (fun _ => rfl), ← g3]; rfl

/-! ## The instructions -/

/-- From `B` the instruction `i` of a function with `n` slots goes on to `B'`. -/
def Goes (V : Env) (P : Prog) (n : Nat) (i : Ins) (B : Act) (K : Nat → Bool) (B' : Act) (K' : Nat → Bool) : Prop :=
  ∀ {f pc z Fn R}, P.fn f = some Fn → Fn.n = n → Fits Fn.n B.stack.length z → Fn.body[pc]? = some i → Runs V P f (pc + 1) z B' K' R → Runs V P f pc z B K R

theorem Regs.one {l : List (Option E)} {g g' : Nat → UInt64} {K' : Nat → Bool} (h : Regs ρ l g K) {d : Nat} (hd : d < 20) {v : Option E}
    (h1 : ∀ e, v = some e → K' d = false ∧ g' d = e.ev ρ) (h2 : ∀ r e, r ≠ d → (l[r]?).join = some e → K' r = false ∧ g' r = g r) : Regs ρ (l.set d v) g' K' := by
  refine ⟨by simp [h.1], fun r e he => ?_⟩
  rw [List.getElem?_set] at he
  by_cases e1 : r = d
  · subst e1; simp [h.1, hd] at he; exact h1 e he
  · rw [if_neg (Ne.symm e1)] at he
    have := h2 r e e1 he
    exact ⟨this.1, this.2.trans (h.2 r e he).2⟩

theorem mov_sound (h : Rel ρ M s B K) {d a n : Nat} (hd : d < 20) (ha : a < 20) :
    ∃ B' K', Rel ρ M (if a = other d then { s with reg := s.reg.set d (s.get a) } else s.set d (s.get a)) B' K' ∧ B'.w = B.w ∧ Goes V P n (.op (.mov d a)) B K B' K' := by
  by_cases hk : K a = true
  · -- a word that may be unknown
    have hn : s.get a = none := by
      cases hg : s.get a with
      | none => rfl
      | some e => rw [(h.get hg).2.1] at hk; cases hk
    refine ⟨B, kU K d, ?_, rfl, fun hf _ hz hi hr => .movU hf hz hi hd ha hk hr⟩
    rw [hn]
    split
    · rename_i e
      exact h.next (h.regs.one hd (fun _ h => by cases h) fun r e' hr he' => by
        have h2 : r ≠ other d := fun e2 => by
          rw [e2, ← e] at he'; have : s.get a = some e' := he'
          rw [hn] at this; cases this
        exact ⟨by simp [kU, hr, h2, (h.regs.2 r e' he').1], rfl⟩) h.cc h.mem
    · exact h.next (h.regs.setU hd) h.cc h.mem
  · have hk := Bool.eq_false_iff.mpr hk
    have hv : ∀ e, s.get a = some e → B.s.reg a = e.ev ρ := fun e he => (h.get he).2.2
    refine ⟨{ B with s := B.s.set d (B.s.reg a) }, kAfter (.mov d a) K, ?_, rfl, fun hf _ hz hi hr =>
      .op hf hz hi (canP ⟨hd, ha⟩ rfl (by simp [uses, hk]) rfl rfl rfl rfl) rfl (fun p hp => by cases hp) hr⟩
    split
    · rename_i e
      have hka : ∀ v, kAfter (.mov d a) K v = (K v && !decide (v ∈ [d])) := fun v => by simp [kAfter, kdef, kO, defs, aliasMov, e]
      refine h.next (h.regs.one hd (fun e' he' => ⟨by rw [hka]; simp, ?_⟩) fun r e' hr he' => ⟨by rw [hka, (h.regs.2 r e' he').1]; rfl, ?_⟩) h.cc h.mem
      · simp [S.set, upd, hv e' he']
      · simp [S.set, upd, hr]
    · rename_i e
      rw [kAfter_d (o := .mov d a) (d := d) rfl (by simpa [aliasMov] using e)]
      exact h.next (h.regs.set hd hv) h.cc h.mem

theorem mems_zeros {b : E} {o : UInt64} (l : List W) : ∀ n, mems ρ M (zeros b o n ++ l) = zeroW (mems ρ M l) (b.ev ρ + o) n
  | 0 => rfl
  | n + 1 => by
    simp only [zeros, List.cons_append, mems, zeroW, mems_zeros l n, write64_eq_writeN, UInt64.add_assoc]; rfl

theorem plain_sound (hF : Facts F ρ) {v : E} (h : plainW F v = some ()) : v.ev ρ &&& 5 ≠ 1 := by
  unfold plainW at h
  split at h
  · rename_i g
    have := bit0_sound hF g
    intro e
    have e2 : v.ev ρ &&& 1 = (v.ev ρ &&& 5) &&& 1 := by rw [UInt64.and_assoc]; rfl
    rw [e2, e] at this; exact absurd this (by decide)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, h2⟩ := h
    have := dec_sound hF h1
    cases b with
    | true => simp at h2
    | false =>
      simp only [C.ev, beq_eq_false_iff_ne] at this
      rwa [ev_mk2 (fun _ _ => rfl)] at this

/-- The shared-store guard lets the word go. -/
theorem goes_sound (hF : Facts F ρ) {v : E} (h : ∀ x ∈ goes F v, x.holds V ρ) : ∀ m t, V.Lets V.fs m (v.ev ρ) t := by
  intro m t
  unfold goes at h; split at h
  · rename_i hv; exact .inr (.inl (plain_sound hF hv))
  · rcases h .lone (List.mem_singleton.mpr rfl) with g | g
    · exact .inl g
    · exact .inr (.inr (.inl g))

theorem cmp_sound (h : Rel ρ M s B K) {o : Op} {c : C × C} {n : Nat} (hs : step B.s o = .next { B.s with cc := some ⟨c.1.ev ρ, c.2.ev ρ⟩, v := none })
    (hc : Can V K B.s o) (hp : pairOf B.s.reg o = none) (hb : InBarrier o = false) (ha : InAlloc o = false) (hd : defs o = []) :
    ∃ B' K', Rel ρ M { s with cc := some c } B' K' ∧ B'.w = B.w ∧ Goes V P n (.op o) B K B' K' :=
  ⟨{ B with s := { B.s with cc := some ⟨c.1.ev ρ, c.2.ev ρ⟩, v := none } }, K, h.next h.regs (fun c h => by cases h; rfl) h.mem, rfl, fun hf _ hz hi hr =>
    .op hf hz hi hc hs (fun p hp' => by rw [hp] at hp'; cases hp') (by simpa [outS, hb, ha, kAfter_0 hd] using hr)⟩

/-- The registers after an allocation of `n` bytes: Vd is VA and a tag, and VA is past it. -/
theorem alloc_regs (h : Rel ρ M s B K) {o : Op} {d : Nat} {a : E} {t w : UInt64} {g : Nat → UInt64} (hd : defs o = [d, 17]) (ha : aliasMov o = false) (hd16 : d < 16)
    (g3 : B.s.reg 17 = a.ev ρ) (hg : g = upd (upd B.s.reg d (B.s.reg 17 + t)) 17 (B.s.reg 17 + w)) :
    Regs ρ ((((s.reg.set (other d) none).set d (some (a.plus t))).set (other 17) none).set 17 (some (a.plus w))) g (kAfter o K) := by
  subst hg
  have hd17 : d ≠ 17 := by omega
  have r := (h.regs.set (d := d) (by omega) (v := some (a.plus t)) (w := B.s.reg 17 + t) fun e he => by cases he; rw [ev_plus, g3]).set (d := 17) (by omega)
    (v := some (a.plus w)) (w := B.s.reg 17 + w) fun e he => by cases he; rw [ev_plus, g3]
  refine ⟨r.1, fun q e he => ?_⟩
  obtain ⟨r1, r2⟩ := r.2 q e he
  refine ⟨?_, r2⟩
  simp only [kAfter, kdef, kO, hd, ha]
  unfold kill at r1 ⊢
  by_cases q1 : q = 17
  · subst q1
    have : 17 ≠ other d := by unfold other; repeat' split <;> try omega
    simp [this, hd17]
  · rw [if_neg q1] at r1
    split at r1
    · cases r1
    · split at r1
      · rename_i q2; subst q2; simp
      · rename_i q2; split at r1
        · cases r1
        · rename_i q3; simp [r1, q2, q3]

theorem op_sound (hF : Facts F ρ) (htp : tpOf V B.w = V.fs) (h : Rel ρ M s B K) {o : Op} {s' : Sy} {obs : List Ob} {n : Nat} (ho : op F s o = some (s', obs))
    (hob : ∀ x ∈ obs, x.holds V ρ) : ∃ B' K', Rel ρ M s' B' K' ∧ B'.w = B.w ∧ Goes V P n (.op o) B K B' K' := by
  unfold op at ho
  split at ho
  case h_1 d a =>
    split at ho
    · rename_i g; cases ho; exact mov_sound h g.1 g.2
    · cases ho
  case h_2 a b =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨x, hx, y, hy, x', hx', y', hy', rfl, rfl⟩ := ho
    rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
    obtain ⟨g1, g2, g3⟩ := h.get hx; obtain ⟨n1, n2, n3⟩ := h.get hy
    exact cmp_sound h (by simp only [step, CC.cmp, C.ev, g3, n3]) (canP ⟨g1, n1⟩ rfl (by simp [uses, g2, n2]) rfl rfl rfl rfl) rfl rfl rfl rfl
  case h_3 a w =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨x, hx, x', hx', rfl, rfl⟩ := ho
    rw [hx] at hx'; cases hx'
    obtain ⟨g1, g2, g3⟩ := h.get hx
    exact cmp_sound h (by simp only [step, CC.cmp, C.ev, E.ev, g3]) (canP g1 rfl (by simp [uses, g2]) rfl rfl rfl rfl) rfl rfl rfl rfl
  case h_4 a b =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨x, hx, y, hy, x', hx', y', hy', rfl, rfl⟩ := ho
    rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
    obtain ⟨g1, g2, g3⟩ := h.get hx; obtain ⟨n1, n2, n3⟩ := h.get hy
    exact cmp_sound h (by simp only [step, CC.test, C.ev, g3, n3]) (canP ⟨g1, n1⟩ rfl (by simp [uses, g2, n2]) rfl rfl rfl rfl) rfl rfl rfl rfl
  case h_5 a w =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨x, hx, x', hx', rfl, rfl⟩ := ho
    rw [hx] at hx'; cases hx'
    obtain ⟨g1, g2, g3⟩ := h.get hx
    exact cmp_sound h (by simp only [step, CC.test, C.ev, E.ev, g3]) (canP g1 rfl (by simp [uses, g2]) rfl rfl rfl rfl) rfl rfl rfl rfl
  case h_6 k w =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨a, ha, l, hl, ho⟩ := ho
    split at ho
    · rename_i hk
      simp only [Option.bind_eq_some_iff] at ho
      obtain ⟨b, hb, ho⟩ := ho
      have hb := dec_sound hF hb
      cases b with
      | false => simp at ho
      | true =>
        simp only [if_true, Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        obtain ⟨g1, g2, g3⟩ := h.get ha; obtain ⟨n1, n2, n3⟩ := h.get hl
        have l1 := hob _ (List.mem_cons_self ..)
        have l2 := hob _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [C.ev, Ob.holds, ev_plus] at hb l1 l2
        refine ⟨{ B with s := B.s.clobber }, K, h.next h.regs (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hr =>
          .op hf hz hi ⟨hk, rfl, by simp [uses, g2, n2], fun p hp => (by cases hp), fun p hp => (by cases hp), fun h => (by cases h), fun _ => ?_⟩
            (s' := B.s.clobber) (by simp only [step, check, g3, n3, hb, if_true]) (fun p hp => by cases hp)
            (by rw [kAfter_0 rfl]; exact hr)⟩
        exact ⟨by simpa only [endC, g3] using l1, n3 ▸ l2, fun r kind ex h => by cases h⟩
    · cases ho
  case h_7 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨a, ha, l, hl, b, hb, ho⟩ := ho
    have hb := dec_sound hF hb
    cases b with
    | false => simp at ho
    | true =>
      simp only [if_true, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      obtain ⟨g1, g2, g3⟩ := h.get ha; obtain ⟨n1, n2, n3⟩ := h.get hl
      have l1 := hob _ (List.mem_cons_self ..)
      have l2 := hob _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [C.ev, Ob.holds] at hb l1 l2
      refine ⟨{ B with s := B.s.clobber }, K, h.next h.regs (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hr =>
        .op hf hz hi ⟨trivial, rfl, by simp [uses, g2, n2], fun p hp => (by cases hp), fun p hp => (by cases hp), fun h => (by cases h), fun _ => ?_⟩
          (s' := B.s.clobber) (by simp only [step, check, g3, n3, hb, if_true]) (fun p hp => by cases hp)
          (by rw [kAfter_0 rfl]; exact hr)⟩
      exact ⟨by simpa only [endC, g3] using l1, n3 ▸ l2, fun r kind ex h => by cases h⟩
  case h_8 q kind w =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨a, ha, l, hl, x, hx, ho⟩ := ho
    split at ho
    · rename_i c
      split at ho
      · rename_i hk
        simp only [Option.bind_eq_some_iff] at ho
        obtain ⟨b, hb, ho⟩ := ho
        have hb := dec_sound hF hb
        cases b with
        | false => simp at ho
        | true =>
          simp only [if_true, Option.some.injEq, Prod.mk.injEq] at ho
          obtain ⟨rfl, rfl⟩ := ho
          obtain ⟨g1, g2, g3⟩ := h.get ha; obtain ⟨n1, n2, n3⟩ := h.get hl; obtain ⟨q1, q2, q3⟩ := h.get hx
          have l1 := hob _ (List.mem_cons_self ..)
          have l2 := hob _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have e : checkEnd (B.s.reg 17) (B.s.reg q) kind = a.ev ρ + ((if kind = 0 then c <<< 3 else sarW c 1) + 32) := by
            rw [q3, g3]; exact UInt64.add_comm _ _
          simp only [C.ev, Ob.holds, ev_plus, ← e] at hb l1 l2
          refine ⟨{ B with s := B.s.clobber }, K, h.next h.regs (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hr =>
            .op hf hz hi ⟨q1, rfl, by simp [uses, g2, n2, q2], fun p hp => (by cases hp), fun p hp => (by cases hp), fun h => (by cases h), fun _ => ?_⟩
              (s' := B.s.clobber) (by simp only [step, check, n3, hb, if_true]) (fun p hp => by cases hp)
              (by rw [kAfter_0 rfl]; exact hr)⟩
          exact ⟨l1, n3 ▸ l2, fun r kind ex h => by cases h; exact ⟨hk.1, fun _ => by rw [q3]; exact hk.2⟩⟩
      · cases ho
    · cases ho
  case h_9 d x y =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨a, ha, v, hv, w, hw, ho⟩ := ho
    split at ho
    · rename_i hd
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      obtain ⟨g1, g2, g3⟩ := h.get ha; obtain ⟨v1, v2, v3⟩ := h.get hv; obtain ⟨w1, w2, w3⟩ := h.get hw
      have l1 := hob _ (List.mem_cons_self ..)
      have l2 := hob _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [Ob.holds, ev_split, ← g3] at l1 l2
      refine ⟨{ B with s := outS (.cons d x y) B.s { B.s.alloc d (B.s.reg 17 + 1) 16 with
          mem := write64 (write64 B.s.mem (B.s.reg 17) (B.s.reg x)) (B.s.reg 17 + 8) (B.s.reg y) } }, kAfter (.cons d x y) K, ?_, rfl, fun hf _ hz hi hr =>
        .op hf hz hi ⟨⟨by unfold okReg; omega, by omega, v1, w1⟩, rfl, by simp [uses, g2, v2, w2], fun p hp => (by cases hp), fun p hp => ?_, fun _ => ⟨l1.1, l1.2, l2⟩, fun h => (by cases h)⟩
          rfl (fun p hp => by cases hp) hr⟩
      · refine h.next (t := outS (.cons d x y) B.s _) (K' := kAfter (.cons d x y) K) ?_ (fun c h => by cases h) ?_
        · exact alloc_regs h rfl rfl hd g3 rfl
        · simp only [outS, InBarrier, InAlloc, objA, mems]
          rw [← UInt64.add_assoc, ev_split, ← h.mem, ← g3, ← v3, ← w3, write64_eq_writeN, write64_eq_writeN]; rfl
      · simp only [Mvmproof.writes, List.mem_singleton] at hp; subst hp; exact l2
    · cases ho
  case h_10 d q =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨a, ha, x, hx, ho⟩ := ho
    split at ho
    · rename_i c
      split at ho
      · rename_i hk
        simp only [Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        obtain ⟨g1, g2, g3⟩ := h.get ha; obtain ⟨q1, q2, q3⟩ := h.get hx
        have q3 : B.s.reg q = c := q3
        have l1 := hob _ (List.mem_cons_self ..)
        have l2 := hob _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [Ob.holds, ev_split, ← g3] at l1 l2
        have hsz : Vec.bytes .array c.toNat = objSize c.toNat := by simp only [Vec.bytes, Vec.esize, objSize]; omega
        have hn : Vec.count .array (B.s.reg q) = c.toNat := by rw [q3]; rfl
        have l3 := hob _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        simp only [Ob.holds, ← g3] at l3
        have hlim : (B.s.reg 17).toNat + objSize c.toNat < 2 ^ 64 := by unfold objSize; omega
        refine ⟨{ B with s := outS (.allocVec .array d q) B.s { B.s.alloc d (B.s.reg 17 + 9) (Vec.bytes .array c.toNat) with
            mem := Vec.mem .array B.s.mem (B.s.reg 17) c.toNat } }, kAfter (.allocVec .array d q) K, ?_, rfl, fun hf _ hz hi hr =>
          .op hf hz hi ⟨⟨by unfold okReg; omega, by omega, q1⟩, rfl, by simp [uses, g2, q2], fun p hp => (by cases hp), fun p hp => (by simp only [Mvmproof.writes, List.mem_singleton, reduceCtorEq, if_false] at hp; subst hp; rw [hn, hsz]; exact l2),
              fun _ => ⟨l1.1, l1.2, by simp only [sizeA, hn, hsz]; exact l2⟩, fun h => (by cases h)⟩
            (by simp only [step, hn, hsz]; rw [if_pos ⟨by omega, hlim⟩]) (fun p hp => by cases hp) hr⟩
        refine h.next (t := outS (.allocVec .array d q) B.s _) (K' := kAfter (.allocVec .array d q) K) ?_ (fun c h => by cases h) ?_
        · exact alloc_regs h rfl rfl (by omega) g3 (by simp only [outS, InBarrier, InAlloc, S.alloc, S.clobber, S.set, hsz]; rfl)
        · rw [mems_zeros]
          simp only [outS, InBarrier, InAlloc, objA, mems, hn, vecM, Vec.esize, Vec.subtag]
          rw [← UInt64.add_assoc, ev_split, ← h.mem, ← g3, show (8 * c.toNat + 7) / 8 = c.toNat by omega]; rfl
      · cases ho
    · cases ho
  case h_11 d k t =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    split at ho
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      obtain ⟨g1, g2, g3⟩ := h.get ha
      have l1 := hob _ (List.mem_cons_self ..)
      have l2 := hob _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [Ob.holds, ev_split, ← g3] at l1 l2
      have hsz : 8 * objWords k + 8 = objSize k := by unfold objWords objSize; omega
      have hd17 : d ≠ 17 := by omega
      refine ⟨{ B with s := outS (.allocObj d k t) B.s { B.s.alloc d (B.s.reg 17 + 9) (8 * objWords k + 8) with
          mem := zeroW (write64 B.s.mem (B.s.reg 17) (objHeader k t)) (B.s.reg 17 + 8) (objWords k) } }, kAfter (.allocObj d k t) K, ?_, rfl, fun hf _ hz hi hr =>
        .op hf hz hi ⟨⟨by unfold okReg; omega, hd17, hk.2.1, hk.2.2⟩, rfl, by simp [uses, g2], fun p hp => (by cases hp), fun p hp => ?_, fun _ => ⟨l1.1, l1.2, l2⟩, fun h => (by cases h)⟩
          rfl (fun p hp => by cases hp) hr⟩
      · refine h.next (t := outS (.allocObj d k t) B.s _) (K' := kAfter (.allocObj d k t) K) ?_ (fun c h => by cases h) ?_
        · exact alloc_regs h rfl rfl (by omega) g3 (by simp only [outS, InBarrier, InAlloc, S.alloc, S.clobber, S.set, hsz]; rfl)
        · rw [mems_zeros]
          simp only [outS, InBarrier, InAlloc, objA, mems]
          rw [← UInt64.add_assoc, ev_split, ← h.mem, ← g3]; rfl
      · simp only [Mvmproof.writes, List.mem_singleton] at hp; subst hp
        rw [hsz]; exact l2
    · cases ho
  case h_12 a i r =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨o, ho1, j, hj, v, hv, ho⟩ := ho
    split at ho
    · simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      rename_i j
      obtain ⟨g1, g2, g3⟩ := h.get ho1; obtain ⟨i1, i2, i3⟩ := h.get hj; obtain ⟨v1, v2, v3⟩ := h.get hv
      have hu := goes_sound hF fun x hx => hob x (List.mem_cons_of_mem _ hx)
      have l1 := hob _ (List.mem_cons_self ..)
      simp only [Ob.holds, ev_split, ev_plus] at l1
      have ea : B.s.reg a + (B.s.reg i <<< (2 : UInt64)) + 7 = o.ev ρ + ((j <<< (2 : UInt64)) + 7) := by rw [g3, i3]; exact UInt64.add_assoc _ _ _
      refine ⟨{ B with s := { B.s with mem := write64 B.s.mem (B.s.reg a + (B.s.reg i <<< (2 : UInt64)) + 7) (B.s.reg r) }.clobber }, K, h.next h.regs (fun c h => by cases h) ?_, rfl, fun hf _ hz hi hr =>
        .op hf hz hi ⟨⟨g1, i1, v1⟩, rfl, by simp [uses, g2, i2, v2], fun p hp => (by cases hp), fun p hp => ?_, fun h => (by cases h), fun h => (by cases h)⟩
          rfl (fun p hp => ?_) (by rw [kAfter_0 rfl]; exact hr)⟩
      · simp only [S.clobber, mems]
        rw [ev_split, ev_plus, ← ea, ← h.mem, ← v3, write64_eq_writeN]
      · simp only [Mvmproof.writes, List.mem_singleton] at hp; subst hp
        rw [ea]; exact l1
      · cases hp; rw [htp, v3]; exact hu _ _
    · cases ho
  case h_13 a i r =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨o, ho1, v, hv, ho⟩ := ho
    split at ho
    · rename_i hi
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      obtain ⟨g1, g2, g3⟩ := h.get ho1; obtain ⟨v1, v2, v3⟩ := h.get hv
      have hu := goes_sound hF fun x hx => hob x (List.mem_cons_of_mem _ hx)
      have l1 := hob _ (List.mem_cons_self ..)
      simp only [Ob.holds, ev_split, ev_plus, ← g3] at l1
      refine ⟨{ B with s := { B.s with mem := write64 B.s.mem (B.s.reg a + UInt64.ofNat (8 * i + 7)) (B.s.reg r) }.clobber }, K, h.next h.regs (fun c h => by cases h) ?_, rfl, fun hf _ hz hi' hr =>
        .op hf hz hi' ⟨⟨g1, v1, hi⟩, rfl, by simp [uses, g2, v2], fun p hp => (by cases hp), fun p hp => ?_, fun h => (by cases h), fun h => (by cases h)⟩
          rfl (fun p hp => ?_) (by rw [kAfter_0 rfl]; exact hr)⟩
      · simp only [S.clobber, mems]
        rw [ev_split, ev_plus, ← g3, ← h.mem, ← v3, write64_eq_writeN]
      · simp only [Mvmproof.writes, List.mem_singleton] at hp; subst hp; exact l1
      · cases hp; rw [htp, v3]; exact hu _ _
    · cases ho
  case h_14 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨⟨d, v, obs'⟩, hv, ho⟩ := ho
    split at ho
    · rename_i hd
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      have g := val_sound hF h hv hd hob
      refine ⟨_, _, ?_, ?_, fun hf _ hz hi hr => .op hf hz hi g.can g.st (fun p hp => by rw [g.nop] at hp; cases hp) hr⟩
      · rw [g.ka]
        simp only [outS, g.bar, g.alc]
        refine h.next (h.regs.set hd fun e he => by cases he; exact (nm_sound hF v).symm) ?_ h.mem
        intro c hc
        cases o <;> first | exact h.cc c hc | cases hc
      · rfl
    · cases ho

end Sym
end A64proof
