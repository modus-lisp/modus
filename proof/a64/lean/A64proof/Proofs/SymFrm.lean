import A64proof.Proofs.SymOps

/-!
# The branches, the frame's instructions and the thread's words of `Sym`
-/
namespace A64proof
namespace Sym
open Mvmproof

variable {ρ : Nat → UInt64} {F : List (C × Bool)} {V : Env} {P : Prog} {M : Nat → UInt8} {K : Nat → Bool} {B : Act} {s : Sy}

theorem br_sound (hF : Facts F ρ) (h : Rel ρ M s B K) {o : Op} {s' : Sy} {b : Bool} (ho : br F s o = some (b, s')) :
    ∃ t, step B.s o = (if b then .jump t else .next t) ∧ o.isBr = true ∧ o.ok ∧ (∀ v ∈ uses o, K v = false) ∧ kAfter o K = K ∧ Rel ρ M s' { B with s := t } K := by
  have X : ∀ {c : C × C}, s.cc = some c → B.s.cc = some ⟨c.1.ev ρ, c.2.ev ρ⟩ := fun h1 => h.cc _ h1
  have R : Rel ρ M s { B with s := B.s } K := h
  unfold br at ho
  split at ho
  case h_1 => cases ho; exact ⟨B.s, rfl, rfl, trivial, fun v hv => (by cases hv), kAfter_0 rfl, R⟩
  case h_10 => cases ho
  case h_8 r | h_9 r =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨x, hx, n, hn, b', hb, rfl, rfl⟩ := ho
    obtain ⟨g1, g2, g3⟩ := h.get hx; obtain ⟨n1, n2, n3⟩ := h.get hn
    have hb := dec_sound hF hb
    simp only [C.ev, ← g3, ← n3] at hb
    refine ⟨B.s.clobber, ?_, rfl, g1, by simp [uses, g2, n2], kAfter_0 rfl, h.next h.regs (fun c h => by cases h) h.mem⟩
    simp only [step, bne, hb, branch]
    cases b' <;> rfl
  case h_6 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨c, hc, ho⟩ := ho
    have two : ∀ {b1 b2}, c.1.dec F = some b1 → c.2.dec F = some b2 → step B.s .ble = (if (b1 || b2) then .jump B.s else .next B.s) := fun h1 h2 => by
      simp only [step, X hc, Option.map, dec_sound hF h1, dec_sound hF h2, branch]
      cases ‹Bool› <;> cases ‹Bool› <;> rfl
    split at ho
    · split at ho
      · rename_i g; obtain ⟨rfl, rfl⟩ := g
        split at ho
        · rename_i a b _ r hr; cases ho
          have hr := look_sound hF hr
          refine ⟨B.s, ?_, rfl, trivial, fun v hv => (by cases hv), kAfter_0 rfl, R⟩
          simp only [C.ev] at hr
          simp only [step, X hc, Option.map, branch, C.ev]
          rw [← hr]
          generalize (a.ev ρ == b.ev ρ) = p; generalize slt (a.ev ρ) (b.ev ρ) = q
          cases p <;> cases q <;> rfl
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
          obtain ⟨b1, h1, b2, h2, rfl, rfl⟩ := ho
          exact ⟨B.s, two h1 h2, rfl, trivial, fun v hv => (by cases hv), kAfter_0 rfl, R⟩
      · cases ho
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨b1, h1, b2, h2, rfl, rfl⟩ := ho
      exact ⟨B.s, two h1 h2, rfl, trivial, fun v hv => (by cases hv), kAfter_0 rfl, R⟩
  case h_7 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨c, hc, ho⟩ := ho
    have two : ∀ {b1 b2}, c.1.dec F = some b1 → c.2.dec F = some b2 → step B.s .bgt = (if (!b1 && !b2) then .jump B.s else .next B.s) := fun h1 h2 => by
      simp only [step, X hc, Option.map, dec_sound hF h1, dec_sound hF h2, branch]
      cases ‹Bool› <;> cases ‹Bool› <;> rfl
    split at ho
    · split at ho
      · rename_i g; obtain ⟨rfl, rfl⟩ := g
        split at ho
        · rename_i a b _ r hr; cases ho
          have hr := look_sound hF hr
          refine ⟨B.s, ?_, rfl, trivial, fun v hv => (by cases hv), kAfter_0 rfl, R⟩
          simp only [C.ev] at hr
          simp only [step, X hc, Option.map, branch, C.ev]
          rw [← hr]
          generalize (a.ev ρ == b.ev ρ) = p; generalize slt (a.ev ρ) (b.ev ρ) = q
          cases p <;> cases q <;> rfl
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
          obtain ⟨b1, h1, b2, h2, rfl, rfl⟩ := ho
          exact ⟨B.s, two h1 h2, rfl, trivial, fun v hv => (by cases hv), kAfter_0 rfl, R⟩
      · cases ho
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨b1, h1, b2, h2, rfl, rfl⟩ := ho
      exact ⟨B.s, two h1 h2, rfl, trivial, fun v hv => (by cases hv), kAfter_0 rfl, R⟩
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨c, hc, b1, h1, rfl, rfl⟩ := ho
    refine ⟨B.s, ?_, rfl, trivial, fun v hv => (by cases hv), kAfter_0 rfl, R⟩
    simp only [step, X hc, Option.map, dec_sound hF h1, branch]
    cases b1 <;> rfl

theorem frm_sound (h : Rel ρ M s B K) {o : FOp} {s' : Sy} {n : Nat} (ho : frm n s o = some s') :
    ∃ B' K', Rel ρ M s' B' K' ∧ B'.w = B.w ∧ Goes V P n (.fr o) B K B' K' := by
  have kn : ∀ {r e}, s.get r = some e → known K B.s r = some (e.ev ρ) := fun hr => by
    obtain ⟨g1, g2, g3⟩ := h.get hr
    simp [known, g2, g3]
  unfold frm at ho
  split at ho
  · -- push
    rename_i r
    split at ho
    · rename_i hr; cases ho
      refine ⟨{ B with stack := known K B.s r :: B.stack }, K, ⟨h.regs, h.cc, by simp [h.stl], ?_, h.sl, h.mem, h.hd⟩, rfl, fun hf hn hz hi hR =>
        .fr hf hz hi hr (fun v hv => by cases hv) rfl hR⟩
      intro i e he
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he ⊢; exact kn he
      | succ i => simp only [List.getElem?_cons_succ] at he ⊢; exact h.st i e he
    · cases ho
  · -- pop
    rename_i d
    split at ho
    · cases ho
    · rename_i v l hst
      split at ho
      · rename_i hd; cases ho
        have hl := h.stl; have hs := h.st
        rw [hst] at hl hs
        cases hB : B.stack with
        | nil => rw [hB] at hl; cases hl
        | cons w W =>
          rw [hB] at hl hs
          have hs' : ∀ (i : Nat) (e : E), l[i]? = some (some e) → W[i]? = some (some (e.ev ρ)) := fun i e he => by
            have := hs (i + 1) e (by simpa using he); simpa using this
          cases w with
          | none =>
            have hv : v = none := by
              cases v with
              | none => rfl
              | some e => have := hs 0 e (by simp); simp at this
            subst hv
            refine ⟨{ B with stack := W }, kU K d, ⟨h.regs.setU hd, h.cc, by simpa using hl, hs', h.sl, h.mem, h.hd⟩, rfl, fun hf hn hz hi hR =>
              .fr (B' := { B with stack := W }) hf hz hi hd (fun v hv => by cases hv) (by simp [stepF, hB]) (by simpa [kF, hB] using hR)⟩
          | some w =>
            refine ⟨{ B.set d w with stack := W }, kill K d, ⟨h.regs.set hd fun e he => ?_, h.cc, by simpa using hl, hs', h.sl, h.mem, h.hd⟩, rfl, fun hf hn hz hi hR =>
              .fr (B' := { B.set d w with stack := W }) hf hz hi hd (fun v hv => by cases hv) (by simp [stepF, hB]) (by simpa [kF, hB] using hR)⟩
            subst he
            have := hs 0 e (by simp); simpa using this
      · cases ho
  · -- a slot read
    rename_i d i
    split at ho
    · rename_i v hv
      split at ho
      · rename_i hd; cases ho
        refine ⟨B.set d (v.ev ρ), kill K d, ⟨h.regs.set hd.1 fun e he => by cases he; rfl, h.cc, h.stl, h.st, h.sl, h.mem, h.hd⟩, rfl, fun hf hn hz hi hR =>
          .fr hf hz hi hd.1 (fun v hv => by cases hv) (by simp [stepF, hn, hd.2, h.sl i v hv]) hR⟩
      · cases ho
    · cases ho
  · -- a slot written
    rename_i i r
    split at ho
    · rename_i hr; cases ho
      refine ⟨{ B with slot := fun j => if j = i then known K B.s r else B.slot j }, K, ⟨h.regs, h.cc, h.stl, h.st, ?_, h.mem, h.hd⟩, rfl, fun hf hn hz hi hR =>
        .fr hf hz hi hr.2 (fun v hv => by cases hv) (by simp [stepF, hn, hr.1]) hR⟩
      intro j e he
      simp only [slotOf] at he
      by_cases hj : i = j
      · subst hj; simp only [if_true] at he ⊢; exact kn he
      · rw [if_neg hj] at he; simp only [if_neg (Ne.symm hj)]; exact h.sl j e he
    · cases ho
  · -- the entry
    rename_i np
    split at ho
    · rename_i hn4; cases ho
      have e0 : np - 4 = 0 := by omega
      refine ⟨B, K, h, rfl, fun hf hn hz hi hR => .fr hf hz hi ?_ (fun v hv => by cases hv) (by simp only [stepF, e0, hn, hn4.2, Nat.zero_le, and_self, if_true, enterSlots]) hR⟩
      trivial
    · cases ho
  · cases ho

theorem Rel.wr (h : Rel ρ M s B K) (x : W) {m : Nat → UInt8} (hm : m = mems ρ M (x :: s.mem)) : Rel ρ M { s with mem := x :: s.mem } { B with s := { B.s with mem := m } } K :=
  ⟨h.regs, h.cc, h.stl, h.st, h.sl, hm, h.hd⟩

/-- Nothing written there. -/
theorem quiet_mem {l : List W} (h : ∀ w ∈ l, ∀ i j : Nat, i < 4 → j < w.n → stopFlag + i.toUInt64 ≠ w.b.ev ρ + w.o + j.toUInt64) :
    readZ (mems ρ M l) stopFlag 4 = readZ M stopFlag 4 := by
  refine readZ_agree fun i hi => ?_
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [mems]
    rw [writeN_other _ _ _ _ _ (Nat.le_of_not_lt fun hlt => h w (List.mem_cons_self ..) i _ hi hlt (by
      show _ = _ + UInt64.ofNat _
      rw [UInt64.ofNat_toNat, UInt64.add_comm (w.b.ev ρ + w.o), UInt64.sub_add_cancel]))]
    exact ih fun w hw => h w (List.mem_cons_of_mem _ hw)

theorem ext_sound (hF : Facts F ρ) (hfs : ρ fsI = V.fs) (hst : ρ stI = readZ M stopFlag 4) (htp : tpOf V B.w = V.fs) (h : Rel ρ M s B K) {o : XOp} {s' : Sy} {obs : List Ob} {n : Nat}
    (ho : ext F s o = some (s', obs)) (hob : ∀ x ∈ obs, x.holds V ρ) : ∃ B' K', Rel ρ M s' B' K' ∧ B'.w = B.w ∧ Goes V P n (.x o) B K B' K' := by
  unfold ext at ho
  split at ho
  · cases ho
    exact ⟨B, K, h, rfl, fun hf _ hz hi hR => .x hf hz hi trivial (fun h => by cases h) (fun v hv => by cases hv) (fun i hi => by cases hi) (fun i hi => by cases hi) trivial hR⟩
  · -- a poll
    rename_i off pk
    split at ho
    · rename_i hk; cases ho
      have l1 := hob _ (List.mem_cons_self ..)
      obtain ⟨l0, l2, l1⟩ := l1
      have hz0 : readZ B.s.mem stopFlag 4 = 0 := by rw [h.mem, quiet_mem l1, ← hst, l0]
      exact ⟨{ B with s := stepX V.fs B.s (.poll off pk) }, K, h.next h.regs (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hR =>
        .x hf hz hi hk (fun h => by cases h) (fun v hv => by cases hv) l2 (fun i hi => by cases hi) hz0 hR⟩
    · cases ho
  · rename_i k
    split at ho
    · rename_i hk; cases ho
      have l1 := hob _ (List.mem_cons_self ..)
      simp only [Ob.holds, E.ev, hfs] at l1
      have e : stepX V.fs B.s (.tls (.setNargs k)) = { B.s with mem := writeN B.s.mem (V.fs + nargsA) (UInt64.ofNat k) 4 } := rfl
      refine ⟨{ B with s := { B.s with mem := writeN B.s.mem (V.fs + nargsA) (UInt64.ofNat k) 4 } }, K, h.wr _ ?_, rfl, fun hf _ hz hi hR =>
        .x hf hz hi hk (fun _ => htp) (fun v hv => by cases hv) l1 (fun i hi => by cases hi) trivial (by rw [e]; exact hR)⟩
      show writeN B.s.mem (V.fs + nargsA) (UInt64.ofNat k) 4 = writeN (mems ρ M s.mem) (ρ fsI + nargsA) (UInt64.ofNat k) 4
      rw [hfs, ← h.mem]
    · cases ho
  · rename_i k
    split at ho
    · rename_i hk; cases ho
      have l1 := hob _ (List.mem_cons_self ..)
      simp only [Ob.holds, E.ev, hfs] at l1
      have e : stepX V.fs B.s (.tls (.setMv k)) = { B.s with mem := writeN B.s.mem (V.fs + mvA) (UInt64.ofNat (2 * k)) 8 } := rfl
      refine ⟨{ B with s := { B.s with mem := writeN B.s.mem (V.fs + mvA) (UInt64.ofNat (2 * k)) 8 } }, K, h.wr _ ?_, rfl, fun hf _ hz hi hR =>
        .x hf hz hi hk (fun _ => htp) (fun v hv => by cases hv) l1 (fun i hi => by cases hi) trivial (by rw [e]; exact hR)⟩
      show writeN B.s.mem (V.fs + mvA) (UInt64.ofNat (2 * k)) 8 = writeN (mems ρ M s.mem) (ρ fsI + mvA) (UInt64.ofNat (2 * k)) 8
      rw [hfs, ← h.mem]
    · cases ho
  · rename_i d
    split at ho
    · rename_i w l hw
      split at ho
      · rename_i hd; cases ho
        have l1 := hob _ (List.mem_cons_self ..)
        simp only [Ob.holds, E.ev, hfs] at l1
        have l2 := rd4 (M := M) hw (fun x hx => hob x (List.mem_cons_of_mem _ hx)) hd.2
        simp only [E.ev, hfs, ← h.mem] at l2
        refine ⟨{ B with s := stepX V.fs B.s (.tls (.getNargs d)) }, kill K d, h.next (h.regs.set hd.1 fun e he => ?_) (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hR =>
          .x hf hz hi hd.1 (fun _ => htp) (fun v hv => by cases hv) l1 (fun i hi => by cases hi) trivial hR⟩
        cases he; rw [l2]; rfl
      · cases ho
    · cases ho
  · -- a word of the window read
    rename_i d a
    split at ho
    · rename_i w hw
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
      obtain ⟨⟨v, l⟩, hv, ho⟩ := ho
      simp only at ho
      obtain ⟨g1, g2, g3⟩ := h.get hw
      split at ho
      · rename_i hd; cases ho
        have l1 := hob _ (List.mem_cons_self ..)
        simp only [Ob.holds, E.ev, hfs] at l1
        have l2 := rd8 (M := M) hv (fun x hx => hob x (List.mem_cons_of_mem _ hx))
        simp only [E.ev, hfs, ← h.mem] at l2
        have g3 : B.s.reg a = w := g3
        refine ⟨{ B with s := stepX V.fs B.s (.tls (.load d a 3)) }, kill K d, h.next (h.regs.set hd fun e he => ?_) h.cc h.mem, rfl, fun hf _ hz hi hR =>
          .x hf hz hi ⟨hd, g1, by decide⟩ (fun _ => htp) (by simp [XOp.uses, TOp.uses, g2]) (by simp only [XOp.span, TOp.span, g3]; exact l1) (fun i hi => by cases hi) trivial hR⟩
        cases he; rw [g3]; exact l2
      · cases ho
    · cases ho
  · -- one written
    rename_i a v
    split at ho
    · rename_i w hw
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨e, he, rfl, rfl⟩ := ho
      obtain ⟨g1, g2, g3⟩ := h.get hw; obtain ⟨v1, v2, v3⟩ := h.get he
      have g3 : B.s.reg a = w := g3
      have l1 := hob _ (List.mem_cons_self ..)
      simp only [Ob.holds, E.ev, hfs] at l1
      have e' : stepX V.fs B.s (.tls (.store a v 3)) = { B.s with mem := writeN B.s.mem (V.fs + B.s.reg a) (B.s.reg v) 8 } := rfl
      refine ⟨{ B with s := { B.s with mem := writeN B.s.mem (V.fs + B.s.reg a) (B.s.reg v) 8 } }, K, h.wr _ ?_, rfl, fun hf _ hz hi hR =>
        .x hf hz hi ⟨g1, v1, by decide⟩ (fun _ => htp) (by simp [XOp.uses, TOp.uses, g2, v2]) (by simp only [XOp.span, TOp.span, g3]; exact l1) (fun i hi => by cases hi) trivial
          (by rw [e']; exact hR)⟩
      rw [g3, v3]
      show writeN B.s.mem (V.fs + w) (e.ev ρ) 8 = writeN (mems ρ M s.mem) (ρ fsI + w) (e.ev ρ) 8
      rw [hfs, ← h.mem]
    · cases ho
  · -- a checked sum or difference
    rename_i sub d a b off
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨x, hx, y, hy, c, hc, ho⟩ := ho
    obtain ⟨g1, g2, g3⟩ := h.get hx; obtain ⟨n1, n2, n3⟩ := h.get hy
    have hc := dec_sound hF hc
    split at ho
    · cases ho
    · rename_i hc'
      split at ho
      · rename_i hd; cases ho
        have hc' := Bool.eq_false_iff.mpr hc'
        subst hc'
        refine ⟨{ B with s := stepX V.fs B.s (.chk sub d a b off) }, kill K d, h.next (h.regs.set hd.1 fun e' he' => ?_) (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hR =>
          .x hf hz hi ⟨hd.1, g1, n1, hd.2⟩ (fun h => by cases h) (by simp [XOp.uses, g2, n2]) (fun i hi => by cases hi) (fun i hi => by cases hi) ?_ hR⟩
        · cases he'; rw [nm_sound hF, g3, n3]
          cases sub
          · exact (ev_mkAdd _ _).symm
          · exact (ev_mkSub _ _).symm
        · simp only [XOp.pre, g3, n3]
          cases sub <;> exact hc
      · cases ho
  · -- a checked product
    rename_i d a b off
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨x, hx, y, hy, c, hc, ho⟩ := ho
    obtain ⟨g1, g2, g3⟩ := h.get hx; obtain ⟨n1, n2, n3⟩ := h.get hy
    have hc := dec_sound hF hc
    split at ho
    · cases ho
    · rename_i hc'
      split at ho
      · rename_i hd; cases ho
        have hc' := Bool.eq_false_iff.mpr hc'
        subst hc'
        refine ⟨{ B with s := stepX V.fs B.s (.mulc d a b off) }, kill K d, h.next (h.regs.set hd.1 fun e' he' => ?_) (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hR =>
          .x hf hz hi ⟨hd.1, g1, n1, hd.2⟩ (fun h => by cases h) (by simp [XOp.uses, g2, n2]) (fun i hi => by cases hi) (fun i hi => by cases hi) ?_ hR⟩
        · cases he'; rw [nm_sound hF, g3, n3, ev_mk2 (fun _ _ => rfl)]
        · simp only [XOp.pre, g3, n3]; exact hc
      · cases ho
  · -- a product
    rename_i d a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨x, hx, y, hy, ho⟩ := ho
    obtain ⟨g1, g2, g3⟩ := h.get hx; obtain ⟨n1, n2, n3⟩ := h.get hy
    split at ho
    · rename_i hd; cases ho
      refine ⟨{ B with s := stepX V.fs B.s (.arith .mul d a b) }, kill K d, h.next (h.regs.set hd fun e' he' => ?_) (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hR =>
        .x hf hz hi ⟨hd, g1, n1⟩ (fun h => by cases h) (by simp [XOp.uses, g2, n2]) (fun i hi => by cases hi) (fun i hi => by cases hi) trivial hR⟩
      cases he'; rw [nm_sound hF, g3, n3, ev_mk2 (fun _ _ => rfl)]; rfl
    · cases ho
  · rename_i k d a w
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨e, he, ho⟩ := ho
    obtain ⟨g1, g2, g3⟩ := h.get he
    split at ho
    · rename_i hd; cases ho
      refine ⟨{ B with s := stepX V.fs B.s (.logi k d a w) }, kill K d, h.next (h.regs.set hd fun e' he' => ?_) (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hR =>
        .x hf hz hi ⟨hd, g1⟩ (fun h => by cases h) (by simp [XOp.uses, g2]) (fun i hi => by cases hi) (fun i hi => by cases hi) trivial hR⟩
      cases he'; rw [nm_sound hF, g3]
      cases k <;> (simp only; rw [ev_mk2 (fun _ _ => rfl)]; rfl)
    · cases ho
  · rename_i d a k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨e, he, ho⟩ := ho
    obtain ⟨g1, g2, g3⟩ := h.get he
    split at ho
    · rename_i hd; cases ho
      refine ⟨{ B with s := stepX V.fs B.s (.addi d a k) }, kill K d, h.next (h.regs.set hd fun e' he' => ?_) (fun c h => by cases h) h.mem, rfl, fun hf _ hz hi hR =>
        .x hf hz hi ⟨hd, g1⟩ (fun h => by cases h) (by simp [XOp.uses, g2]) (fun i hi => by cases hi) (fun i hi => by cases hi) trivial hR⟩
      cases he'; rw [nm_sound hF, g3, ev_plus]
    · cases ho
  · cases ho

end Sym
end A64proof
