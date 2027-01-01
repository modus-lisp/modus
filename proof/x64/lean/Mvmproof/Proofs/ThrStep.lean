import Mvmproof.Proofs.ThrIns

/-!
# A thread that is on a table stays on it

`chk_ok`: if `Env.chk` says yes, then wherever the thread is on the table, whatever it does next leads to a place of the table again, by a step that `mv` allows; or it returns; if it is not where the routine is over (`Env.stop`).  `goes_ok`: it is never stuck.
-/
namespace Mvmproof.Thr
open Mvmproof
variable [Gca]
section
variable {E : Env} {ρ : Vl} {code : List UInt8} {base A : Nat} {n n' : Nd} {m m' : X} {κ : Nat → Ans} {l l' : List KEv} {pc : Nat}

theorem findAt_ok {pc o : Nat} {b : List UInt8} {i : Ri} : ∀ {l : List (Nat × Rt)}, findAt pc l = some (o, b, i) → ∃ T t, (o, T) ∈ l ∧ o ≤ pc ∧ T.from (pc - o) = some ((b, i) :: t)
  | [], h => by cases h
  | (o', T) :: l, h => by
    unfold findAt at h
    split at h
    · rename_i x t e
      cases h
      split at e
      · rename_i c; exact ⟨T, t, List.mem_cons_self, c, e⟩
      · cases e
    · obtain ⟨T, t, a, b⟩ := findAt_ok h
      exact ⟨T, t, List.mem_cons_of_mem _ a, b⟩
theorem fetch_of (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {o : Nat} {b : List UInt8} {i : Ri} (h : E.at n.pc = some (o, b, i)) (hi : i ≠ .raw) :
    base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (i.at (A + o), b.length) := by
  obtain ⟨T, t, a, c, e⟩ := findAt_ok h
  have R := ok.at_ _ a
  have q := from_tail (Tail.start R.ok) e
  rw [Nat.zero_add] at q
  have g := q.fetch R hi
  have eq : A + o + (n.pc - o) = m.rip := by rw [H.rip]; omega
  dsimp only at g
  rw [eq] at g
  exact ⟨by have := R.ge; dsimp only at this; omega, g⟩
/-- No address of the code wraps. -/
theorem at_lt (ok : E.Ok ρ code base A) {pc : Nat} (h : (E.at pc).isSome = true) : A + pc < 2 ^ 64 := by
  obtain ⟨⟨o, b, i⟩, h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨T, t, a, c, e⟩ := findAt_ok h
  have R := ok.at_ _ a
  have q := (from_tail (Tail.start R.ok) e).2.2
  have := R.top
  dsimp only at this q; omega

/-- An instruction that is no call of the kernel is what the machine does. -/
theorem step_ex {i : Instr} {k : Nat} (h : fetch m.rip (code.drop (m.rip - base)) = some (i, k)) (h1 : i ≠ .syscall) (h2 : ∀ j, i ≠ .sse j) (h3 : ∀ q : CpuQ, i ≠ q.ins) (st : StepK κ code base m l m' l') : l' = l ∧ Exec (m.rip + k) i m m' := by
  cases st with
  | step s => obtain ⟨i', k', _, hf, x⟩ := s; rw [h] at hf; cases hf; exact ⟨rfl, x⟩
  | sys s _ => have := h.symm.trans s.2; cases this; exact absurd rfl h1
  | cpu s => have := h.symm.trans s.2.1; cases this; exact absurd rfl (h3 _)
  | sse s => have := h.symm.trans s.2; cases this; exact absurd rfl (h2 _)

theorem ins_no {x : Instr} {L : List (Nd × List Ev)} (e : n.ins E x = some L) : (∀ j, x ≠ .sse j) ∧ ∀ q : CpuQ, x ≠ q.ins := by
  refine ⟨fun j h => ?_, fun q h => ?_⟩
  · subst h; cases e
  · subst h; cases q <;> cases e

/-- After the kernel's answer. -/
theorem Sat.called (H : Sat E ρ A n m) (hf : n.ftx = true) {k : Nat} {a : Ans} (ha : ∀ M, a.put M = M) {r11 : UInt64} {z s c o : Bool} : Sat E ρ A (n.called.to (n.pc + k)) (m.back k a r11 z s c o) := by
  have r0 : m.reg 0 = 202 := by have := H.reg 0 (by decide); rw [beq_iff_eq.mp hf] at this; exact this
  have mem : (m.back k a r11 z s c o).mem = m.mem := by
    show (a.on m.kcall).put m.mem = m.mem
    unfold Ans.on; rw [ite_eq_right (by show ¬ m.reg 0 = 1; rw [r0]; decide)]; exact ha _
  have b : ∀ v, m.sb.after m.kcall v = m.sb := fun v => by unfold Bases.after; exact ite_eq_right fun q => absurd (r0.symm.trans q.1) (by decide)
  have sg : Sg3 (m.back k a r11 z s c o) = Sg3 m := by
    show ((m.sb.after m.kcall a.ret).fs, (m.sb.after m.kcall a.ret).gs, m.xmm) = _
    rw [b]; rfl
  have l1 : (n.set 1 .any).r.length = 16 := (List.length_set ..).trans H.len
  have l2 : ((n.set 1 .any).set 11 .any).r.length = 16 := (List.length_set ..).trans l1
  exact {
    rip := by show m.rip + k = A + (n.pc + k); rw [H.rip]; omega
    sg := sg.trans H.sg
    len := (List.length_set ..).trans l2
    reg := fun i hi => by
      show ((((n.set 1 .any).set 11 .any).set 0 .any).g i).is E ρ _ (upd (upd (upd m.reg 1 _) 11 _) 0 _ i)
      rw [mem, g_set l2 (by decide), g_set l1 (by decide), g_set H.len (by decide)]; unfold upd
      by_cases e0 : i = 0
      · rw [ite_eq_left e0]; exact trivial
      · rw [ite_eq_right e0, ite_eq_right e0]
        by_cases e1 : i = 11
        · rw [ite_eq_left e1]; exact trivial
        · rw [ite_eq_right e1, ite_eq_right e1]
          by_cases e2 : i = 1
          · rw [ite_eq_left e2]; exact trivial
          · rw [ite_eq_right e2, ite_eq_right e2]; exact H.reg i hi
    f := nofun
    c := nofun
    kn := fun p hp => by rw [mem]; exact H.kn p hp }

/-- What was asked of the kernel, if anything. -/
def Logged (E : Env) (n : Nd) (m : X) (l l' : List KEv) (ev : List Ev) : Prop := (l' = l ∧ .sys ∉ ev) ∨ (l' = .sys m.kcall m.mem :: l ∧ .sys ∈ ev ∧ n.atSys E = true)

theorem Sat.at_ {t : Nat} (H : Sat E ρ A n m) (h : m' = { m with rip := A + t }) : Did E ρ A (n.to t) [] m m' := by
  subst h; exact ⟨H.stay (f := n.f) (c := n.c) rfl rfl rfl rfl H.f H.c, nofun, fun _ _ => rfl⟩

theorem rip_t (A o t : Nat) : (((A + o + t : Nat) : Int)).toNat = A + (o + t) := by omega

theorem back_ok (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {x : Ex} {w : Nat} (e : n.back E = some (x, w)) : m.reg 4 = x.w ρ ∧ (read64 m.mem (m.reg 4)).toNat = A + w := by
  unfold Nd.back at e
  split at e
  · rename_i y g
    split at e
    · rename_i k q
      split at e
      · rename_i c; cases e
        obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp c
        obtain ⟨i, q1, q2⟩ := Option.bind_eq_some_iff.mp q
        have a := H.reg 4 (by decide); rw [g] at a
        have a : m.reg 4 = x.w ρ := a
        have q3 := (idx_w (ρ := ρ) q1).2
        rw [Ex.w_add'] at q3
        have q3 : E.w ρ i = m.reg 4 := q3.trans (by rw [a]; exact UInt64.add_zero _)
        have v := (H.kn _ (look_mem q2)).2
        dsimp only at v; rw [q3] at v
        have v : read64 m.mem (m.reg 4) = ρ.x 40 + k := v
        refine ⟨a, ?_⟩
        have nU : E.U ≠ [] := fun q => by rw [q] at c2; cases c2
        have lt := at_lt ok c1
        rw [v, ok.a40 nU, UInt64.toNat_add, UInt64.toNat_ofNat']; omega
      · cases e
    · cases e
  · cases e

/-- **One step of the machine.** -/
theorem step_ok (ok : E.Ok ρ code base A) (hκ : ∀ j M, (κ j).put M = M) (H : Sat E ρ A n m) {L : List (Nd × List Ev)} (e : n.step E = some (.go L)) (st : StepK κ code base m l m' l') :
    ∃ p ∈ L, Did E ρ A p.1 p.2 m m' ∧ Logged E n m l l' p.2 := by
  unfold Nd.step at e
  split at e
  · rename_i o b x hT
    obtain ⟨L', e', q⟩ := Option.map_eq_some_iff.mp e
    cases q; clear e; rename n.ins E x = some L' => e
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    have hf : fetch m.rip (code.drop (m.rip - base)) = some (x, b.length) := hf
    by_cases hs : x = .syscall
    · subst hs
      have q : n.atSys E = true := by unfold Nd.atSys; rw [hT]
      unfold Nd.ins at e; dsimp only at e
      split at e
      · rename_i ft; cases e
        cases st with
        | step s => obtain ⟨i', k', _, hf', x⟩ := s; rw [hf] at hf'; cases hf'; cases x
        | sys s _ =>
          have := hf.symm.trans s.2; cases this
          refine ⟨_, List.mem_cons_self, ⟨H.called ft (hκ l.length), fun e h => by cases List.mem_singleton.mp h; exact trivial, fun y _ => ?_⟩, .inr ⟨rfl, List.mem_cons_self, q⟩⟩
          have r0 : m.reg 0 = 202 := by have := H.reg 0 (by decide); rw [beq_iff_eq.mp ft] at this; exact this
          show ((κ l.length).on m.kcall).put m.mem y = _
          unfold Ans.on; rw [ite_eq_right (by show ¬ m.reg 0 = 1; rw [r0]; decide), hκ]
        | @cpu _ q _ s => have := hf.symm.trans s.2.1; cases q <;> cases this
        | sse s => have := hf.symm.trans s.2; cases this
      · cases e
    · obtain ⟨h1, h2⟩ := ins_no e
      obtain ⟨rfl, x'⟩ := step_ex hf hs h1 h2 st
      rw [H.rip, Nat.add_assoc] at x'
      obtain ⟨p, hp, d, k⟩ := ins_ok ok H hs e x'
      exact ⟨_, List.mem_map_of_mem hp, d, .inl ⟨rfl, k⟩⟩
  · rename_i o b t hT
    cases e
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
    cases x
    exact ⟨_, List.mem_cons_self, H.at_ (by rw [rip_t]), .inl ⟨rfl, nofun⟩⟩
  · rename_i o b t hT
    cases e
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
    cases x
    have w : { m with rip := if Cc.e.holds m then ((A + o + t : Nat) : Int).toNat else m.rip + b.length } = { m with rip := A + if m.zf then o + t else n.pc + b.length } := by
      rw [rip_t, H.rip]; show { m with rip := if m.zf = true then _ else _ } = _; cases m.zf <;> simp only [↓reduceIte, Nat.add_assoc, Bool.false_eq_true]
    cases f : n.f with
    | some z => exact ⟨_, List.mem_cons_self, H.at_ (by rw [w, H.f _ f]), .inl ⟨rfl, nofun⟩⟩
    | none =>
      rcases Bool.eq_false_or_eq_true m.zf with z | z
      · exact ⟨_, List.mem_cons_self, H.at_ (by rw [w, z]; rfl), .inl ⟨rfl, nofun⟩⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, H.at_ (by rw [w, z]; rfl), .inl ⟨rfl, nofun⟩⟩
  · rename_i o b t hT
    cases e
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
    cases x
    have w : { m with rip := if Cc.ne.holds m then ((A + o + t : Nat) : Int).toNat else m.rip + b.length } = { m with rip := A + if m.zf then n.pc + b.length else o + t } := by
      rw [rip_t, H.rip]; show { m with rip := if (!m.zf) = true then _ else _ } = _; cases m.zf <;> simp only [↓reduceIte, Nat.add_assoc, Bool.false_eq_true, Bool.not_false, Bool.not_true]
    cases f : n.f with
    | some z => exact ⟨_, List.mem_cons_self, H.at_ (by rw [w, H.f _ f]), .inl ⟨rfl, nofun⟩⟩
    | none =>
      rcases Bool.eq_false_or_eq_true m.zf with z | z
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, H.at_ (by rw [w, z]; rfl), .inl ⟨rfl, nofun⟩⟩
      · exact ⟨_, List.mem_cons_self, H.at_ (by rw [w, z]; rfl), .inl ⟨rfl, nofun⟩⟩
  · rename_i o b t hT
    cases e
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
    cases x
    have w : { m with rip := if Cc.ae.holds m then ((A + o + t : Nat) : Int).toNat else m.rip + b.length } = { m with rip := A + if m.cf then n.pc + b.length else o + t } := by
      rw [rip_t, H.rip]; show { m with rip := if (!m.cf) = true then _ else _ } = _; cases m.cf <;> simp only [↓reduceIte, Nat.add_assoc, Bool.false_eq_true, Bool.not_false, Bool.not_true]
    cases f : n.c with
    | some z => exact ⟨_, List.mem_cons_self, H.at_ (by rw [w, H.c _ f]), .inl ⟨rfl, nofun⟩⟩
    | none =>
      rcases Bool.eq_false_or_eq_true m.cf with z | z
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, H.at_ (by rw [w, z]; rfl), .inl ⟨rfl, nofun⟩⟩
      · exact ⟨_, List.mem_cons_self, H.at_ (by rw [w, z]; rfl), .inl ⟨rfl, nofun⟩⟩
  · rename_i o b t hT
    split at e
    · cases e
    · rename_i c
      split at e
      · rename_i y g
        obtain ⟨i, q, e⟩ := Option.map_eq_some_iff.mp e
        cases e
        obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
        obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
        have nU : E.U ≠ [] := fun q => c (by rw [q]; rfl)
        have lt := at_lt ok (pc := n.pc) (by rw [hT]; rfl)
        cases x
        have v : UInt64.ofNat (m.rip + b.length) = (Ex.add (.x 40) (.k (UInt64.ofNat (n.pc + b.length)))).w ρ := by
          show _ = ρ.x 40 + _
          rw [ok.a40 nU, H.rip, Nat.add_assoc]; exact UInt64.ofNat_add ..
        obtain ⟨p, hp, d, k⟩ := psh ok H (pc := o + t) g q (v := .e (.add (.x 40) (.k (UInt64.ofNat (n.pc + b.length))))) (w := UInt64.ofNat (m.rip + b.length)) v
          (m' := { m with rip := (((A + o + t : Nat)) : Int).toNat, reg := upd m.reg 4 (m.reg 4 - 8), mem := write64 m.mem (m.reg 4 - 8) (UInt64.ofNat (m.rip + b.length)) }) (rip_t ..) rfl rfl rfl rfl rfl
        cases List.mem_singleton.mp hp
        exact ⟨_, List.mem_cons_self, d, .inl ⟨rfl, k⟩⟩
      · cases e
  · rename_i o b hT
    split at e
    · rename_i y w q
      cases e
      obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
      obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
      cases x
      obtain ⟨a1, a2⟩ := back_ok ok H q
      refine ⟨_, List.mem_cons_self, ⟨H.set (d := 4) (f := n.f) (c := n.c) (v := .e (y.add' (.k 8))) (by decide) (by show m.reg 4 + 8 = _; rw [Ex.w_add', ← a1]; rfl) a2 rfl rfl rfl H.f H.c, nofun, fun _ _ => rfl⟩, .inl ⟨rfl, nofun⟩⟩
    · cases e
  · cases e

/-- After a return. -/
def retd (m : X) : X := { m with rip := (read64 m.mem (m.reg 4)).toNat, reg := upd m.reg 4 (m.reg 4 + 8) }
theorem step_ret (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) (e : n.atRet E = true) (st : StepK κ code base m l m' l') : l' = l ∧ m' = retd m := by
  unfold Nd.atRet at e
  split at e
  · rename_i o b hT
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
    cases x; exact ⟨rfl, rfl⟩
  · cases e
theorem ret_at (e : n.step E = some .ret) : n.atRet E = true := by
  unfold Nd.step at e; unfold Nd.atRet
  split at e
  · obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.mp e; cases q
  · cases e
  · cases e
  · cases e
  · cases e
  · split at e
    · cases e
    · split at e
      · obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.mp e; cases q
      · cases e
  · rename_i h
    split at e
    · cases e
    · rename_i q; rw [h, q]; rfl
  · cases e

/-! ## There is a step -/

theorem ins_ex {x : Instr} {L : List (Nd × List Ev)} {k : Nat} (e : n.ins E x = some L) (hs : x ≠ .syscall) : ∃ m', Exec k x m m' := by
  cases x with
  | pop r =>
    unfold Nd.ins at e; dsimp only at e; split at e
    · cases e
    · rename_i c; exact ⟨_, .pop (Classical.not_not.mp c).2⟩
  | push r => exact ⟨_, .push⟩
  | load d b o => exact ⟨_, .load⟩
  | loadAbs d a => exact ⟨_, .loadAbs⟩
  | loadGsAbs d a => exact ⟨_, .loadGsAbs⟩
  | store b o s => exact ⟨_, .store⟩
  | storeI b o w => exact ⟨_, .storeI⟩
  | movRR d s => exact ⟨_, .movRR⟩
  | movImm d w => exact ⟨_, .movImm⟩
  | movImm32 d w => exact ⟨_, .movImm32⟩
  | movImmZ d w => exact ⟨_, .movImmZ⟩
  | lea d b o => exact ⟨_, .lea⟩
  | xor32 d s => exact ⟨_, .xor32⟩
  | aluImm op d w => cases op with
    | add => exact ⟨_, .aluImm nofun⟩
    | cmp => exact ⟨_, .cmpImm⟩
    | sub => exact ⟨_, .aluImm nofun⟩
    | _ => cases e
  | alu op d s => cases op with
    | add => exact ⟨_, .alu nofun⟩
    | cmp => exact ⟨_, .cmp⟩
    | _ => cases e
  | storeFsAbs a s => exact ⟨_, .storeFsAbs⟩
  | storeAbsI a w => exact ⟨_, .storeAbsI⟩
  | cmpFsAbs d a => exact ⟨_, .cmpFsAbs⟩
  | shImm s d c => exact ⟨_, .shImm (zf := false) (sf := false) (cf := false) (of := false)⟩
  | cmpAbs64 a w => exact ⟨_, .cmpAbs64⟩
  | cmpMI b o w => exact ⟨_, .cmpMI⟩
  | cmpAbs32 a w => exact ⟨_, exec1_exec rfl nofun⟩
  | mfence => exact ⟨_, .mfence⟩
  | xchgM b o s => exact ⟨_, .xchgM⟩
  | gc i => exact ⟨_, .gc (z := false) (s := false) (o := false)⟩
  | syscall => exact absurd rfl hs
  | _ => cases e

/-- **It is never stuck.** -/
theorem goes_ok (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) (e : n.step E ≠ none) : ∃ m' l', StepK κ code base m l m' l' := by
  unfold Nd.step at e
  split at e
  · rename_i o b x hT
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    have hf : fetch m.rip (code.drop (m.rip - base)) = some (x, b.length) := hf
    cases q : n.ins E x with
    | none => rw [q] at e; exact absurd rfl e
    | some L =>
      by_cases hs : x = .syscall
      · subst hs
        unfold Nd.ins at q; dsimp only at q; split at q
        · rename_i ft
          have r0 : m.reg 0 = 202 := by have := H.reg 0 (by decide); rw [beq_iff_eq.mp ft] at this; exact this
          exact ⟨_, _, .sys (r11 := 0) (zf := false) (sf := false) (cf := false) (of := false) ⟨hb, hf⟩ (KCall.ok.comes (by unfold KCall.ok; rw [show m.kcall.nr = 202 from r0]; rfl))⟩
        · cases q
      · obtain ⟨m', x'⟩ := ins_ex (m := m) (k := m.rip + b.length) q hs
        exact ⟨m', l, .step ⟨_, _, hb, hf, x'⟩⟩
  · rename_i hT; obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun; exact ⟨_, l, .step ⟨_, _, hb, hf, .jmp⟩⟩
  · rename_i hT; obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun; exact ⟨_, l, .step ⟨_, _, hb, hf, .jcc⟩⟩
  · rename_i hT; obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun; exact ⟨_, l, .step ⟨_, _, hb, hf, .jcc⟩⟩
  · rename_i hT; obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun; exact ⟨_, l, .step ⟨_, _, hb, hf, .jcc⟩⟩
  · rename_i o b t hT
    split at e
    · exact absurd rfl e
    · rename_i c
      obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
      refine ⟨_, l, .step ⟨_, _, hb, hf, .call ?_⟩⟩
      have := (ok.at_ (0, E.T) List.mem_cons_self).gca (o + t) fun q => c (Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr q)))
      rw [rip_t]; exact this
  · rename_i hT; obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun; exact ⟨_, l, .step ⟨_, _, hb, hf, .ret⟩⟩
  · exact absurd rfl e

/-- At a call of the kernel, RAX is the number of `futex`. -/
theorem sys_ftx (hs : n.atSys E = true) (q : n.step E ≠ none) (H : Sat E ρ A n m) : m.reg 0 = 202 := by
  unfold Nd.atSys at hs; unfold Nd.step at q
  split at hs
  · rename_i hT; rw [hT] at q; dsimp only [Nd.ins] at q
    split at q
    · rename_i ft; have := H.reg 0 (by decide); rw [beq_iff_eq.mp ft] at this; exact this
    · exact absurd rfl q
  · cases hs

/-- One piece of code, with nothing that it calls. -/
theorem at1 {T : Rt} (h : RtAt code base A T) : ∀ s ∈ [(0, T)], RtAt code base (A + s.1) s.2 := fun _ hs => by cases List.mem_singleton.mp hs; exact h

/-! ## The table -/

theorem Av.le_ok {u v : Av} (h : u.le v = true) {M : Nat → UInt8} {x : UInt64} (hx : u.is E ρ M x) : v.is E ρ M x := by
  unfold Av.le at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [beq_iff_eq.mp h]; exact trivial
    · rwa [← beq_iff_eq.mp h]
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [beq_iff_eq.mp h1]
    split at h2
    · rw [show x = _ from hx]; exact bne_iff_ne.mp h2
    · cases h2
theorem Nd.le_ok {k : Nd} (h : n.le k = true) (hu : ∀ i ∈ k.uses, i < E.W.length) (H : Sat E ρ A n m) : Sat E ρ A k m := by
  unfold Nd.le at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩, h5'⟩, h6⟩, -⟩ := h
  refine ⟨by rw [← beq_iff_eq.mp h1]; exact H.rip, H.sg, beq_iff_eq.mp h3, fun i hi => (List.all_eq_true.mp h4 i (List.mem_range.mpr hi)) |> fun q => Av.le_ok q (H.reg i hi), fun b hb => ?_, fun b hb => ?_, fun p hp => ⟨hu _ (mem_uses_kn hp), ?_⟩⟩
  · rw [hb] at h5; exact H.f b (beq_iff_eq.mp h5)
  · rw [hb] at h5'; exact H.c b (beq_iff_eq.mp h5')
  · have q := List.all_eq_true.mp h6 p hp
    rcases Bool.or_eq_true_iff.mp q with q | q
    · rcases Bool.or_eq_true_iff.mp q with q | q
      · rw [beq_iff_eq.mp q]; exact trivial
      · rw [beq_iff_eq.mp q]; exact ⟨hu _ (mem_uses_kn hp), rfl⟩
    · split at q
      · rename_i u g; exact Av.le_ok q (H.kn _ (look_mem g)).2
      · cases q

/-! ## A number that may change -/

/-- `.x 30` is now `t`. -/
def _root_.Mvmproof.Vl.j (ρ : Vl) (t : UInt64) : Vl := { ρ with x := fun i => if i = 30 then t else ρ.x i }
theorem fr_ok (t : UInt64) : ∀ {x : Ex}, x.fr = true → x.w (ρ.j t) = x.w ρ
  | .x i, h => ite_eq_right (bne_iff_ne.mp h)
  | .k _, _ | .gs, _ => rfl
  | .add a b, h => by have h := Bool.and_eq_true_iff.mp h; show a.w _ + b.w _ = _; rw [fr_ok t h.1, fr_ok t h.2]; rfl
  | .sub a b, h => by have h := Bool.and_eq_true_iff.mp h; show a.w _ - b.w _ = _; rw [fr_ok t h.1, fr_ok t h.2]; rfl
  | .and a b, h => by have h := Bool.and_eq_true_iff.mp h; show a.w _ &&& b.w _ = _; rw [fr_ok t h.1, fr_ok t h.2]; rfl
  | .shl a _, h => by rw [Ex.w_shl, Ex.w_shl, fr_ok (x := a) t h]
  | .shr a _, h => by show a.w _ >>> _ = a.w _ >>> _; rw [fr_ok (x := a) t h]
  | .or .., h | .xor .., h | .sar .., h | .bts .., h | .ld .., h | .mem .., h | .wr .., h | .cp .., h | .fl .., h | .fb .., h => by cases h
theorem frw_ok (t : UInt64) {i : Nat} (h : E.fr i = true) : E.w (ρ.j t) i = E.w ρ i := fr_ok t h
theorem Av.leS_ok {s : Ex} {u v : Av} (h : u.leS E s v = true) {M : Nat → UInt8} {x : UInt64} (hx : u.is E ρ M x) : v.is E (ρ.j (s.w ρ)) M x := by
  unfold Av.leS at h; split at h
  · rename_i e; subst e; rw [beq_iff_eq.mp h] at hx; exact hx
  · obtain ⟨f, h⟩ := Bool.and_eq_true_iff.mp h
    have K := Av.le_ok h hx
    cases v with
    | e y => exact Eq.trans K (fr_ok _ f).symm
    | wd i => exact ⟨K.1, by rw [frw_ok _ f]; exact K.2⟩
    | _ => exact K
theorem Nd.leS_ok {k : Nd} {s : Ex} (h : n.leS E s k = true) (hu : ∀ i ∈ k.uses, i < E.W.length) (H : Sat E ρ A n m) : Sat E (ρ.j (s.w ρ)) A k m := by
  unfold Nd.leS at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩, h5'⟩, h6⟩, -⟩ := h
  refine ⟨by rw [← beq_iff_eq.mp h1]; exact H.rip, H.sg, beq_iff_eq.mp h3, fun i hi => (List.all_eq_true.mp h4 i (List.mem_range.mpr hi)) |> fun q => Av.leS_ok q (H.reg i hi), fun b hb => ?_, fun b hb => ?_, fun p hp => ⟨hu _ (mem_uses_kn hp), ?_⟩⟩
  · rw [hb] at h5; exact H.f b (beq_iff_eq.mp h5)
  · rw [hb] at h5'; exact H.c b (beq_iff_eq.mp h5')
  · obtain ⟨f, q⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h6 p hp)
    rcases Bool.or_eq_true_iff.mp q with q | q
    · rcases Bool.or_eq_true_iff.mp q with q | q
      · rw [beq_iff_eq.mp q]; exact trivial
      · rw [beq_iff_eq.mp q]; exact ⟨hu _ (mem_uses_kn hp), rfl⟩
    · split at q
      · rename_i u g; rw [frw_ok _ f]; exact Av.leS_ok q (H.kn _ (look_mem g)).2
      · cases q

/-! ## The checks -/

variable {own : Nat → List Nat} {en : Nd → Bool} {L : List Nd}
theorem uses_nd {l : List Nat} {t : List Nat} (a : (l.all fun i => decide (i < E.W.length) && t.contains i) = true) {i : Nat} (hi : i ∈ l) : i < E.W.length ∧ i ∈ t := by
  have := List.all_eq_true.mp a i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, List.contains_iff_mem.mp this.2⟩
theorem chk_nd {mv : Nat → Nat → List Ev → Bool} (h : E.chk own mv en L = true) (hn : n ∈ L) : (∀ i ∈ n.uses, i < E.W.length ∧ i ∈ own n.tag) ∧ en n = true ∧ (n.pc ∉ E.stop → n.step E ≠ none) := by
  have q := List.all_eq_true.mp h n hn
  simp only [Bool.and_eq_true] at q
  obtain ⟨⟨a, b⟩, c⟩ := q
  refine ⟨fun i hi => uses_nd a hi, b, fun s z => ?_⟩
  rw [z, Bool.or_false] at c; exact s (List.contains_iff_mem.mp c)

/-- **Whatever the thread does next**, it is on the table again, or has returned.  `ev` is all it did to memory. -/
theorem chk_ok {mv : Nat → Nat → List Ev → Bool} (ok : E.Ok ρ code base A) (hκ : ∀ j M, (κ j).put M = M) (h : E.chk own mv en L = true) (hn : n ∈ L) (hs : n.pc ∉ E.stop) (H : Sat E ρ A n m) (st : StepK κ code base m l m' l') :
    (n.atRet E = true ∧ l' = l ∧ m' = retd m) ∨ ∃ k ∈ L, ∃ ev, mv n.tag k.tag ev = true ∧ Did E ρ A k ev m m' ∧ Logged E n m l l' ev := by
  have q := List.all_eq_true.mp h n hn
  simp only [Bool.and_eq_true] at q
  obtain ⟨-, c⟩ := q
  have c := (Bool.or_eq_true_iff.mp c).resolve_left fun q => hs (List.contains_iff_mem.mp q)
  cases e : n.step E with
  | none => rw [e] at c; cases c
  | some o =>
    rw [e] at c
    cases o with
    | ret => exact .inl ⟨ret_at e, step_ret ok H (ret_at e) st⟩
    | go l1 =>
      obtain ⟨p, hp, d, g⟩ := step_ok ok hκ H e st
      have q := List.all_eq_true.mp c p hp
      obtain ⟨-, q⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨k, hk, q⟩ := List.any_eq_true.mp q
      obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
      exact .inr ⟨k, hk, p.2, q2, ⟨Nd.le_ok q1 (fun i hi => ((chk_nd h hk).1 i hi).1) d.sat, d.so, d.kept⟩, g⟩

theorem chkL_nd {mv : Nat → Nat → Option Ex → List Ev → Bool} {ss : List Ex} (h : E.chkL own mv en ss L = true) (hn : n ∈ L) : (∀ i ∈ n.uses, i < E.W.length ∧ i ∈ own n.tag) ∧ en n = true ∧ (n.pc ∉ E.stop → n.step E ≠ none) := by
  have q := List.all_eq_true.mp h n hn
  simp only [Bool.and_eq_true] at q
  obtain ⟨⟨a, b⟩, c⟩ := q
  refine ⟨fun i hi => uses_nd a hi, b, fun s z => ?_⟩
  rw [z, Bool.or_false] at c; exact s (List.contains_iff_mem.mp c)
/-- What `.x 30` is after the step. -/
def _root_.Mvmproof.Vl.up (ρ : Vl) : Option Ex → Vl | none => ρ | some s => ρ.j (s.w ρ)
/-- The same for a loop. -/
theorem chkL_ok {mv : Nat → Nat → Option Ex → List Ev → Bool} {ss : List Ex} (ok : E.Ok ρ code base A) (hκ : ∀ j M, (κ j).put M = M) (h : E.chkL own mv en ss L = true) (hn : n ∈ L) (hs : n.pc ∉ E.stop) (H : Sat E ρ A n m) (st : StepK κ code base m l m' l') :
    (n.atRet E = true ∧ l' = l ∧ m' = retd m) ∨ ∃ k ∈ L, ∃ s ev, mv n.tag k.tag s ev = true ∧ Sat E (ρ.up s) A k m' ∧ (∀ e ∈ ev, e.So E ρ m.mem) ∧ (∀ y, (∀ i, .wr i ∈ ev → ¬ Bw (E.w ρ i) y) → m'.mem y = m.mem y) ∧ Logged E n m l l' ev := by
  have q := List.all_eq_true.mp h n hn
  simp only [Bool.and_eq_true] at q
  obtain ⟨-, c⟩ := q
  have c := (Bool.or_eq_true_iff.mp c).resolve_left fun q => hs (List.contains_iff_mem.mp q)
  cases e : n.step E with
  | none => rw [e] at c; cases c
  | some o =>
    rw [e] at c
    cases o with
    | ret => exact .inl ⟨ret_at e, step_ret ok H (ret_at e) st⟩
    | go l1 =>
      obtain ⟨p, hp, d, g⟩ := step_ok ok hκ H e st
      have q := List.all_eq_true.mp c p hp
      obtain ⟨-, q⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨k, hk, q⟩ := List.any_eq_true.mp q
      have hu := fun i hi => ((chkL_nd h hk).1 i hi).1
      rcases Bool.or_eq_true_iff.mp q with q | q
      · obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
        exact .inr ⟨k, hk, none, p.2, q2, Nd.le_ok q1 hu d.sat, d.so, d.kept, g⟩
      · obtain ⟨s, -, q⟩ := List.any_eq_true.mp q
        obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
        exact .inr ⟨k, hk, some s, p.2, q2, Nd.leS_ok q1 hu d.sat, d.so, d.kept, g⟩
end
/-- What the word that says which region is active holds, `w`, when that is the region whose block is at `rb`: the address, or for region 0 also 0. -/
def Rg (rb w : UInt64) : Prop := w = rb ∨ rb = 0x10000040 ∧ w = 0
theorem Rg.x {rb w : UInt64} (h : Rg rb w) (v : Vl) (hv : v.x 22 = rb) : ∃ z, w = (rgX (rb == 0x10000040) z).w v := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · refine ⟨false, ?_⟩
    cases r : w == 0x10000040
    · exact hv.symm
    · exact beq_iff_eq.mp r
  · exact ⟨true, rfl⟩
end Mvmproof.Thr
