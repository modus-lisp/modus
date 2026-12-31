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

theorem tail_of (ok : E.Ok ρ code base A) {t : Rt} (h : E.T.from n.pc = some t) : Tail E.T n.pc t := by
  have := from_tail (Tail.start ok.at_.ok) h
  rwa [Nat.zero_add] at this
theorem fetch_of (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) {b : List UInt8} {i : Ri} {t : Rt} (h : E.T.from n.pc = some ((b, i) :: t)) (hi : i ≠ .raw) :
    base ≤ m.rip ∧ fetch m.rip (code.drop (m.rip - base)) = some (i.at A, b.length) := by
  rw [H.rip]
  exact ⟨by have := ok.at_.ge; omega, (tail_of ok h).fetch ok.at_ hi⟩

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
    kn := fun p hp => by rw [mem]; exact H.kn p hp }

/-- What was asked of the kernel, if anything. -/
def Logged (E : Env) (n : Nd) (m : X) (l l' : List KEv) (ev : List Ev) : Prop := (l' = l ∧ .sys ∉ ev) ∨ (l' = .sys m.kcall m.mem :: l ∧ .sys ∈ ev ∧ n.atSys E = true)

theorem Sat.at_ {t : Nat} (H : Sat E ρ A n m) (h : m' = { m with rip := A + t }) : Did E ρ A (n.to t) [] m m' := by
  subst h; exact ⟨H.stay (f := n.f) rfl rfl rfl rfl H.f, nofun, fun _ _ => rfl⟩

/-- **One step of the machine.** -/
theorem step_ok (ok : E.Ok ρ code base A) (hκ : ∀ j M, (κ j).put M = M) (H : Sat E ρ A n m) {L : List (Nd × List Ev)} (e : n.step E = some (.go L)) (st : StepK κ code base m l m' l') :
    ∃ p ∈ L, Did E ρ A p.1 p.2 m m' ∧ Logged E n m l l' p.2 := by
  unfold Nd.step at e
  split at e
  · rename_i b x t hT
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
  · rename_i b t r hT
    cases e
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
    cases x
    exact ⟨_, List.mem_cons_self, H.at_ rfl, .inl ⟨rfl, nofun⟩⟩
  · rename_i b t r hT
    cases e
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
    cases x
    have ex : ∀ k, k = (if m.zf then t else n.pc + b.length) → Did E ρ A (n.to k) [] m { m with rip := if Cc.e.holds m then ((A + t : Nat) : Int).toNat else m.rip + b.length } := fun k hk => H.at_ (by
      subst hk; congr 1
      show (if m.zf then A + t else m.rip + b.length) = _
      rw [H.rip]; cases m.zf
      · exact Nat.add_assoc ..
      · rfl)
    cases f : n.f with
    | some z => exact ⟨_, List.mem_cons_self, ex _ (by rw [H.f _ f]), .inl ⟨rfl, nofun⟩⟩
    | none =>
      by_cases z : m.zf = true
      · exact ⟨_, List.mem_cons_self, ex t (by rw [z]; rfl), .inl ⟨rfl, nofun⟩⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ex (n.pc + b.length) (by rw [Bool.eq_false_iff.mpr z]; rfl), .inl ⟨rfl, nofun⟩⟩
  · rename_i b t r hT
    cases e
    obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun
    obtain ⟨rfl, x⟩ := step_ex hf nofun nofun (fun q => by cases q <;> nofun) st
    cases x
    have ex : ∀ k, k = (if m.zf then n.pc + b.length else t) → Did E ρ A (n.to k) [] m { m with rip := if Cc.ne.holds m then ((A + t : Nat) : Int).toNat else m.rip + b.length } := fun k hk => H.at_ (by
      subst hk; congr 1
      show (if !m.zf then A + t else m.rip + b.length) = _
      rw [H.rip]; cases m.zf
      · rfl
      · exact Nat.add_assoc ..)
    cases f : n.f with
    | some z => exact ⟨_, List.mem_cons_self, ex _ (by rw [H.f _ f]), .inl ⟨rfl, nofun⟩⟩
    | none =>
      by_cases z : m.zf = true
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ex (n.pc + b.length) (by rw [z]; rfl), .inl ⟨rfl, nofun⟩⟩
      · exact ⟨_, List.mem_cons_self, ex t (by rw [Bool.eq_false_iff.mpr z]; rfl), .inl ⟨rfl, nofun⟩⟩
  · cases e
  · cases e

/-- After a return. -/
def retd (m : X) : X := { m with rip := (read64 m.mem (m.reg 4)).toNat, reg := upd m.reg 4 (m.reg 4 + 8) }
theorem step_ret (ok : E.Ok ρ code base A) (H : Sat E ρ A n m) (e : n.atRet E = true) (st : StepK κ code base m l m' l') : l' = l ∧ m' = retd m := by
  unfold Nd.atRet at e
  split at e
  · rename_i b t hT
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
  · rename_i h; rw [h]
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
    | _ => cases e
  | storeFsAbs a s => exact ⟨_, .storeFsAbs⟩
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
  · rename_i b x t hT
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
  · rename_i hT; obtain ⟨hb, hf⟩ := fetch_of ok H hT nofun; exact ⟨_, l, .step ⟨_, _, hb, hf, .ret⟩⟩
  · exact absurd rfl e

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
  obtain ⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  refine ⟨by rw [← beq_iff_eq.mp h1]; exact H.rip, H.sg, beq_iff_eq.mp h3, fun i hi => (List.all_eq_true.mp h4 i (List.mem_range.mpr hi)) |> fun q => Av.le_ok q (H.reg i hi), fun b hb => ?_, fun p hp => ⟨hu _ (mem_uses_kn hp), ?_⟩⟩
  · rw [hb] at h5; exact H.f b (beq_iff_eq.mp h5)
  · have q := List.all_eq_true.mp h6 p hp
    rcases Bool.or_eq_true_iff.mp q with q | q
    · rcases Bool.or_eq_true_iff.mp q with q | q
      · rw [beq_iff_eq.mp q]; exact trivial
      · rw [beq_iff_eq.mp q]; exact ⟨hu _ (mem_uses_kn hp), rfl⟩
    · split at q
      · rename_i u g; exact Av.le_ok q (H.kn _ (look_mem g)).2
      · cases q

variable {own : Nat → List Nat} {mv : Nat → Nat → List Ev → Bool} {en : Nd → Bool} {L : List Nd}
theorem chk_nd (h : E.chk own mv en L = true) (hn : n ∈ L) : (∀ i ∈ n.uses, i < E.W.length ∧ i ∈ own n.tag) ∧ en n = true ∧ (n.pc ∉ E.stop → n.step E ≠ none) := by
  have q := List.all_eq_true.mp h n hn
  simp only [Bool.and_eq_true] at q
  obtain ⟨⟨a, b⟩, c⟩ := q
  refine ⟨fun i hi => ?_, b, fun s z => by rw [z] at c; exact s (List.contains_iff_mem.mp c)⟩
  have := List.all_eq_true.mp a i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, List.contains_iff_mem.mp this.2⟩

/-- **Whatever the thread does next**, it is on the table again, or has returned.  `ev` is all it did to memory. -/
theorem chk_ok (ok : E.Ok ρ code base A) (hκ : ∀ j M, (κ j).put M = M) (h : E.chk own mv en L = true) (hn : n ∈ L) (hs : n.pc ∉ E.stop) (H : Sat E ρ A n m) (st : StepK κ code base m l m' l') :
    (n.atRet E = true ∧ l' = l ∧ m' = retd m) ∨ ∃ k ∈ L, ∃ ev, mv n.tag k.tag ev = true ∧ Did E ρ A k ev m m' ∧ Logged E n m l l' ev := by
  have q := List.all_eq_true.mp h n hn
  simp only [Bool.and_eq_true] at q
  obtain ⟨-, c⟩ := q
  cases e : n.step E with
  | none => rw [e] at c; exact absurd (List.contains_iff_mem.mp c) hs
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
end
end Mvmproof.Thr
