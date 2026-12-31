import Mvmproof.Proofs.Park

/-!
# Being on a table

`On E ρ A L t m`: the machine is at one of the lines of `L` whose tag is `t`.  What `Proofs/ThrStep.lean` says of lines, said of tags, for routines that end at a place (`Env.stop`) and not with a return.
-/
namespace Mvmproof.Thr
open Mvmproof
variable [Gca]

def On (E : Env) (ρ : Vl) (A : Nat) (L : List Nd) (t : Nat) (m : X) : Prop := ∃ k ∈ L, k.tag = t ∧ Sat E ρ A k m

/-- What a step asked of the kernel: nothing; or it was at a line that asks. -/
def Asked (E : Env) (ρ : Vl) (A : Nat) (L : List Nd) (t : Nat) (m : X) (l l' : List KEv) : Prop :=
  l' = l ∨ (l' = .sys m.kcall m.mem :: l ∧ m.reg 0 = 202 ∧ ∃ k ∈ L, k.tag = t ∧ k.atSys E = true ∧ Sat E ρ A k m)

section
variable {E : Env} {ρ : Vl} {code : List UInt8} {base A : Nat} {n k : Nd} {m m' : X} {κ : Nat → Ans} {l l' : List KEv} {M' : Nat → UInt8} {L : List Nd} {t : Nat}
  {own : Nat → List Nat} {mv : Nat → Nat → List Ev → Bool} {en : Nd → Bool}

theorem Sat.lk (H : Sat E ρ A k m) {i : Nat} {x : Ex} (h : (look i k.kn == some (.e x)) = true) : read64 m.mem (E.w ρ i) = x.w ρ := (H.kn _ (look_mem (beq_iff_eq.mp h))).2
theorem Sat.lkW (H : Sat E ρ A k m) {i j : Nat} (h : (look i k.kn == some (.wd j)) = true) : read64 m.mem (E.w ρ i) = read64 m.mem (E.w ρ j) := (H.kn _ (look_mem (beq_iff_eq.mp h))).2.2
theorem Sat.rgE (H : Sat E ρ A k m) {i : Nat} {x : Ex} (h : (k.g i == .e x) = true) (hi : i < 16) : m.reg i = x.w ρ := by
  have := H.reg i hi; rw [beq_iff_eq.mp h] at this; exact this
theorem Sat.rgZ (H : Sat E ρ A k m) {i : Nat} (h : (k.g i == .nz) = true) (hi : i < 16) : m.reg i ≠ 0 := by
  have := H.reg i hi; rw [beq_iff_eq.mp h] at this; exact this

/-- **Others write**, but not to the words that are the thread's own there. -/
theorem On.oth (ok : E.Ok ρ code base A) (u : ∀ k ∈ L, ∀ i ∈ k.uses, i < E.W.length ∧ i ∈ own k.tag) (h : On E ρ A L t m) (a : ∀ i ∈ own t, i < E.W.length → ∀ y, Bw (E.w ρ i) y → M' y = m.mem y) : On E ρ A L t { m with mem := M' } := by
  obtain ⟨k, hk, rfl, H⟩ := h
  refine ⟨k, hk, rfl, H.oth fun i hi => ?_⟩
  obtain ⟨q1, q2⟩ := u k hk i hi
  exact read64_agree fun j hj => a i q2 q1 _ (Bw.of (ok.ln i q1) hj)

/-- Only these words have changed. -/
def Keeps (E : Env) (ρ : Vl) (l : List Nat) (M M' : Nat → UInt8) : Prop := ∀ y, (∀ i ∈ l, ¬ Bw (E.w ρ i) y) → M' y = M y
/-- So a word that is none of them has not. -/
theorem Keeps.rd (ok : E.Ok ρ code base A) {l : List Nat} {M M' : Nat → UInt8} (h : Keeps E ρ l M M') {j : Nat} (lj : j < E.W.length) (hl : (l.all fun i => decide (i < E.W.length) && i != j) = true) : read64 M' (E.w ρ j) = read64 M (E.w ρ j) := by
  refine read64_agree fun b hb => h _ fun i hi hw => ?_
  have q := List.all_eq_true.mp hl i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at q
  have a := ok.ap i q.1 j lj q.2
  have b1 := Bw.of (ok.ln j lj) hb
  unfold Ap at a; unfold Bw at hw b1; omega

/-- **It is never stuck** before the end. -/
theorem On.goes (ok : E.Ok ρ code base A) (c : E.chk own mv en L = true) (h : On E ρ A L t m) (ne : ∀ s ∈ E.stop, m.rip ≠ A + s) : ∃ m' l', StepK κ code base m l m' l' := by
  obtain ⟨k, hk, -, H⟩ := h
  exact goes_ok ok H ((chk_nd c hk).2.2 fun q => ne _ q H.rip)

/-- **Whatever the thread does next**: `ev` is what it did, and `mv` allows it. -/
theorem On.did (ok : E.Ok ρ code base A) (hκ : ∀ j M, (κ j).put M = M) (c : E.chk own mv en L = true) (nr : (L.all fun k => !k.atRet E) = true) (h : On E ρ A L t m) (ne : ∀ s ∈ E.stop, m.rip ≠ A + s) (o : StepK κ code base m l m' l') :
    ∃ t' ev, mv t t' ev = true ∧ On E ρ A L t' m' ∧ (∀ e ∈ ev, e.So E ρ m.mem) ∧ (∀ y, (∀ i, .wr i ∈ ev → ¬ Bw (E.w ρ i) y) → m'.mem y = m.mem y) ∧ Asked E ρ A L t m l l' := by
  obtain ⟨k, hk, rfl, H⟩ := h
  have ns : k.pc ∉ E.stop := fun q => ne _ q H.rip
  rcases chk_ok ok hκ c hk ns H o with ⟨r, -⟩ | ⟨k', hk', ev, mv, d, g⟩
  · have := List.all_eq_true.mp nr k hk; rw [r] at this; cases this
  · refine ⟨_, ev, mv, ⟨k', hk', rfl, d.sat⟩, d.so, d.kept, ?_⟩
    rcases g with ⟨g, -⟩ | ⟨g, -, hs⟩
    · exact .inl g
    · exact .inr ⟨g, sys_ftx hs ((chk_nd c hk).2.2 ns) H, k, hk, rfl, hs, H⟩

/-- Whenever the word `i` is written it is `x` that is put there. -/
def Puts (E : Env) (L : List Nd) (i : Nat) (x : Ex) : Bool := L.all fun n => match n.step E with | some (.go l) => l.all fun p => !p.2.contains (.wr i) || look i p.1.kn == some (.e x) | _ => true
/-- `On.did`, and what is in such a word afterwards. -/
theorem On.didP {i : Nat} {x : Ex} (ok : E.Ok ρ code base A) (hκ : ∀ j M, (κ j).put M = M) (c : E.chk own mv en L = true) (nr : (L.all fun k => !k.atRet E) = true) (pt : Puts E L i x = true) (h : On E ρ A L t m) (ne : ∀ s ∈ E.stop, m.rip ≠ A + s) (o : StepK κ code base m l m' l') :
    ∃ t' ev, mv t t' ev = true ∧ On E ρ A L t' m' ∧ (∀ e ∈ ev, e.So E ρ m.mem) ∧ (∀ y, (∀ i, .wr i ∈ ev → ¬ Bw (E.w ρ i) y) → m'.mem y = m.mem y) ∧ Asked E ρ A L t m l l' ∧ (.wr i ∈ ev → read64 m'.mem (E.w ρ i) = x.w ρ) := by
  obtain ⟨k, hk, rfl, H⟩ := h
  have ns : k.pc ∉ E.stop := fun q => ne _ q H.rip
  have q := List.all_eq_true.mp c k hk
  have pt := List.all_eq_true.mp pt k hk
  simp only [Bool.and_eq_true] at q
  have q := (Bool.or_eq_true_iff.mp q.2).resolve_left fun q => ns (List.contains_iff_mem.mp q)
  have nr := List.all_eq_true.mp nr k hk
  cases e : k.step E with
  | none => rw [e] at q; cases q
  | some r =>
    cases r with
    | ret => rw [ret_at e] at nr; cases nr
    | go l1 =>
      rw [e] at q pt
      obtain ⟨p, hp, d, g⟩ := step_ok ok hκ H e o
      have q := List.all_eq_true.mp q p hp
      have pt := List.all_eq_true.mp pt p hp
      obtain ⟨-, q⟩ := Bool.and_eq_true_iff.mp q
      obtain ⟨k', hk', q⟩ := List.any_eq_true.mp q
      obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.mp q
      refine ⟨_, p.2, q2, ⟨k', hk', rfl, Nd.le_ok q1 (fun i hi => ((chk_nd c hk').1 i hi).1) d.sat⟩, d.so, d.kept, ?_, fun w => ?_⟩
      · rcases g with ⟨g, -⟩ | ⟨g, -, hs⟩
        · exact .inl g
        · exact .inr ⟨g, sys_ftx hs ((chk_nd c hk).2.2 ns) H, k, hk, rfl, hs, H⟩
      · exact d.sat.lk ((Bool.or_eq_true_iff.mp pt).resolve_left (by rw [List.contains_iff_mem.mpr w]; decide))

/-! ## The same for a loop -/
variable {mvL : Nat → Nat → Option Ex → List Ev → Bool} {ss : List Ex}
theorem On.goesL (ok : E.Ok ρ code base A) (c : E.chkL own mvL en ss L = true) (h : On E ρ A L t m) (ne : ∀ s ∈ E.stop, m.rip ≠ A + s) : ∃ m' l', StepK κ code base m l m' l' := by
  obtain ⟨k, hk, -, H⟩ := h
  exact goes_ok ok H ((chkL_nd c hk).2.2 fun q => ne _ q H.rip)
theorem On.didL (ok : E.Ok ρ code base A) (hκ : ∀ j M, (κ j).put M = M) (c : E.chkL own mvL en ss L = true) (nr : (L.all fun k => !k.atRet E) = true) (h : On E ρ A L t m) (ne : ∀ s ∈ E.stop, m.rip ≠ A + s) (o : StepK κ code base m l m' l') :
    ∃ t' s ev, mvL t t' s ev = true ∧ On E (ρ.up s) A L t' m' ∧ (∀ e ∈ ev, e.So E ρ m.mem) ∧ (∀ y, (∀ i, .wr i ∈ ev → ¬ Bw (E.w ρ i) y) → m'.mem y = m.mem y) ∧ Asked E ρ A L t m l l' := by
  obtain ⟨k, hk, rfl, H⟩ := h
  have ns : k.pc ∉ E.stop := fun q => ne _ q H.rip
  rcases chkL_ok ok hκ c hk ns H o with ⟨r, -⟩ | ⟨k', hk', s, ev, mv, sat, so, kp, g⟩
  · have := List.all_eq_true.mp nr k hk; rw [r] at this; cases this
  · refine ⟨_, s, ev, mv, ⟨k', hk', rfl, sat⟩, so, kp, ?_⟩
    rcases g with ⟨g, -⟩ | ⟨g, -, hs⟩
    · exact .inl g
    · exact .inr ⟨g, sys_ftx hs ((chkL_nd c hk).2.2 ns) H, k, hk, rfl, hs, H⟩
end
end Mvmproof.Thr
